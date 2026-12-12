#!/usr/bin/env python3
"""Read-only scan of local Git snapshots. Run: python3 scan_candidates.py RESEARCH OMA [--ref HEAD] [--live]

JSON on stdout. New/shorter versions are proposals. Recheck current main, prerequisites,
open PRs (including batches), leases, and the Lean checker before submitting anything.
No fetch, checkout, branch update, or submission. --live sends proof paths to LTS.
"""
import argparse
import collections
import datetime as dt
import http.client
import json
import re
import subprocess
import sys
import urllib.parse
import urllib.request

SOURCE = re.compile(r"lean/(?:submissions/|batches/[^/]+/)?proofs/([^/]+)\.lean")
ID = re.compile(r"[A-Za-z0-9_.'-]{1,200}")
HANDLE = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}(?:\[bot\])?")


def git(repo, *args):
    # A missing blob in a partial clone must not trigger a download or write.
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", str(repo), *args])


def tree(repo, sha, *paths):
    for record in git(repo, "ls-tree", "-rz", sha, "--", *paths).split(b"\0"):
        if record:
            info, path = record.decode().split("\t", 1)
            mode, kind, oid = info.split()
            if kind == "blob" and mode.startswith("100"):
                yield path, oid


def prooflen(data):
    """Match tools/prooflen.py at upstream 4b4ef1c6 without executing repository code."""
    src = data.decode("utf-8", "replace").replace("\r\n", "\n").replace("\r", "\n")
    i = depth = size = 0
    while i < len(src):
        pair = src[i:i+2]
        if pair == "/-":
            depth += 1
            i += 2
        elif depth:
            depth -= int(pair == "-/")
            i += 2 if pair == "-/" else 1
        elif pair == "--":
            end = src.find("\n", i)
            i = len(src) if end == -1 else end
        elif src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            size += len(re.sub(r"\s", "", src[i:j+1]))
            i = j + 1
        else:
            size += not src[i].isspace()
            i += 1
    return size


def classify(old, new):
    if old is None:
        return "new"
    if new == old:
        return "identical"
    a, b = prooflen(old), prooflen(new)
    return "shorter" if b <= a * .95 and a - b >= 20 else "below_threshold"


def scan(research, oma, ref="HEAD"):
    base = git(oma, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    refs = git(research, "for-each-ref", "--format=%(refname:strip=2) %(objectname)",
               "refs/remotes/origin/").decode().splitlines()
    heads = dict(line.split() for line in refs)
    heads.pop("origin/HEAD", None)
    if "origin/main" not in heads:
        raise ValueError("The research clone needs origin/main")
    versions = {}
    for name in sorted(heads, key=lambda r: (r != "origin/main", r)):
        for path, oid in tree(research, heads[name], "lean"):
            hit = SOURCE.fullmatch(path)
            if hit:
                if not ID.fullmatch(hit[1]):
                    raise ValueError("Unsupported proof path " + path)
                versions.setdefault((hit[1], oid), (name, path))
    upstream = dict(tree(oma, base, "proofs"))
    rows = []
    for (problem, oid), (name, path) in sorted(versions.items()):
        target = "proofs/" + problem + ".lean"
        prior = upstream.get(target)
        data = git(research, "cat-file", "blob", oid)
        old = git(oma, "cat-file", "blob", prior) if prior else None
        rows.append(dict(id=problem, blob=oid, source_ref=name, source_path=path,
                         source_commit=heads[name], target=target, upstream_blob=prior,
                         length=prooflen(data), upstream_length=prooflen(old) if prior else None,
                         classification=classify(old, data)))
    return dict(upstream_commit=base, origin_main=heads["origin/main"], branches=len(heads),
                ids=len({r["id"] for r in rows}), counts=collections.Counter(
                    r["classification"] for r in rows), versions=rows,
                notice="Proposals only. Recheck current main, open PRs and batches, prerequisites, leases and Lean.")


def timestamp(value):
    if not isinstance(value, str) or "T" not in value:
        raise ValueError("Invalid timestamp")
    stamp = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
    if stamp.tzinfo is None:
        raise ValueError("Missing timezone")
    return stamp


def fetch(url):
    with urllib.request.urlopen(url, timeout=25) as reply:
        if reply.status != 200:
            raise ValueError(f"HTTP {reply.status}")
        return json.load(reply)


def validate(data, service, paths):
    if (not isinstance(data, dict) or not isinstance(data.get("earliest"), dict)
            or any(data.get(k) for k in ("error", "truncated", "partial", "incomplete",
                                          "incomplete_results", "next", "hasMore", "degraded"))
            or data.get("complete", True) is not True):
        raise ValueError("Missing or incomplete earliest index")
    if service == "queue":
        if data.get("enabled") is not True or data.get("live") is not True:
            raise ValueError("Queue is offline")
        fields = ("seq", "handle", "receivedAt")
    else:
        stamp = timestamp(data["asOf"])
        coverage = timestamp(data["listedFrom"]) if "listedFrom" in data else stamp
        now = dt.datetime.now(dt.timezone.utc)
        if not now - dt.timedelta(hours=1) <= coverage <= stamp <= now + dt.timedelta(minutes=5):
            raise ValueError("Stale or inconsistent pending snapshot")
        fields = ("pr", "by", "since")
    for path, record in data["earliest"].items():
        if path not in paths or not isinstance(record, dict):
            raise ValueError("Unexpected path or record")
        entries = [record]
        if service == "queue" and "other" in record:
            entries.append(record["other"])
        for entry in entries:
            n, who, when = (entry[k] for k in fields)
            if type(n) is not int or n < 1 or not HANDLE.fullmatch(who):
                raise ValueError("Malformed index entry")
            timestamp(when)


def live(paths, read=fetch):
    # Pending requires an excluded author. Two different exclusions preserve every
    # author's earliest result, including our own. Queue supports an unfiltered GET.
    paths = sorted(set(paths))
    result = {}
    for start in range(0, len(paths), 24):  # under 6 KB even for maximum-length IDs
        group = paths[start:start+24]
        encoded = ",".join(urllib.parse.quote(path, safe="") for path in group)
        hits = {path: {} for path in group}
        errors, snapshots = [], []
        for service, suffix in (("pending", "&by=portfolio-scan-a"),
                                ("pending", "&by=portfolio-scan-b"), ("queue", "")):
            try:
                data = read(f"https://lefttosolve.com/api/{service}?view=earliest&paths={encoded}{suffix}")
                validate(data, service, group)
                if service == "pending":
                    snapshots.append(data["asOf"])
                for path, item in data["earliest"].items():
                    if service == "queue" or service not in hits[path] or item["pr"] < hits[path][service]["pr"]:
                        hits[path][service] = item
            except (OSError, ValueError, TypeError, KeyError, http.client.HTTPException) as exc:
                errors.append(f"{service}: {exc}")
        for path, found in hits.items():
            state = "unknown" if errors else "indexed" if found else "no_indexed_match"
            result[path] = dict(state=state, pending_as_of=sorted(set(snapshots)), errors=errors, **found)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research")
    parser.add_argument("oma")
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--live", action="store_true")
    args = parser.parse_args()
    try:
        report = scan(args.research, args.oma, args.ref)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    if args.live:
        report["indexes"] = live(r["target"] for r in report["versions"])
    print(json.dumps(report, indent=2))
    return 2 if any(x["state"] == "unknown" for x in report.get("indexes", {}).values()) else 0


if __name__ == "__main__":
    sys.exit(main())
