"""Find exact open PR matches for proposals from scan_candidates.py --live.

Read JSON from stdin. Requires an authenticated GitHub CLI with read access.
Every request is GET. No matches in search does not prove the queue is clear.
"""
import json
import subprocess
import sys
from urllib.parse import urlencode

from scan_candidates import ID

UPSTREAM = "lefttosolve2/open-math-agents"


def read(endpoint):
    return json.loads(subprocess.check_output(
        ["gh", "api", "--method", "GET", endpoint], timeout=60))


def groups(ids):
    group = []
    for item in sorted(set(ids)):
        if not ID.fullmatch(item):
            raise ValueError("Invalid catalog ID")
        if group and (len(group) == 3 or sum(map(len, group + [item])) > 205):
            yield group
            group = []
        group.append(item)
    if group:
        yield group


def lookup(ids, get=read):
    paths = {"proofs/" + item + ".lean": [] for item in ids}
    seen = set()
    for group in groups(ids):
        terms = " OR ".join('"' + item + '"' for item in group)
        q = f"repo:{UPSTREAM} is:pr is:open base:main in:title,body,comments ({terms})"
        response = get("search/issues?" + urlencode({"q": q, "per_page": 100}))
        total, items = response["total_count"], response["items"]
        if (response["incomplete_results"] is not False or type(total) is not int
                or len(items) != total or len({x["number"] for x in items}) != total):
            raise ValueError("Search incomplete for " + str(group))
        for item in items:
            number = item["number"]
            if type(number) is not int or number <= 0 or "pull_request" not in item:
                raise ValueError("Unexpected issue search result")
            if number in seen:
                continue
            seen.add(number)
            prefix = f"repos/{UPSTREAM}/pulls/{number}"
            pr = get(prefix)
            if pr["base"]["ref"] != "main" or pr["state"] != "open":
                continue
            count = pr["changed_files"]
            if type(count) is not int or not 1 <= count <= 3000:
                raise ValueError(f"Cannot enumerate PR {number}")
            files = []
            for page in range(1, (count + 99)//100 + 1):
                files.extend(get(prefix + f"/files?per_page=100&page={page}"))
            if len(files) != count or len({f["filename"] for f in files}) != count:
                raise ValueError(f"Incomplete file list for PR {number}")
            end = get(prefix)
            if (pr["head"]["sha"] != end["head"]["sha"] or pr["base"]["sha"] != end["base"]["sha"]
                    or end["state"] != "open" or end["changed_files"] != count):
                raise ValueError(f"PR {number} changed while reading")
            for f in files:
                if f["status"] != "removed" and f["filename"] in paths:
                    paths[f["filename"]].append(number)
    return paths


def shortlist(report):
    ids = set()
    for row in report["versions"]:
        if row["classification"] in ("new", "shorter"):
            state = report["indexes"][row["target"]]["state"]
            if state == "no_indexed_match":
                ids.add(row["id"])
            elif state != "indexed":
                raise ValueError("Incomplete queue data")
    return ids


if __name__ == "__main__":
    try:
        hits = lookup(shortlist(json.load(sys.stdin)))
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit("Inconclusive. No paths cleared. " + str(exc))
    print(json.dumps({"open_pr_matches": hits,
                      "notice": "An empty list means no exact match found in search. Verify upstream before filing."},
                     indent=2))
