"""Offline checks for the archived source bytes and local verdicts.

Run without arguments to audit this folder, or provide the path of a clean
Left to Solve checkout at the submission base to compare every target.
An independent Lean build still requires the upstream tools/check.sh.
"""
from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def require(condition, description):
    if not condition:
        raise ValueError(description)


def blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args]).decode().strip()


def audit(root=None):
    bundle = json.loads((HERE / "manifest.json").read_text())
    if root:
        require(git(root, "rev-parse", "HEAD") == bundle["parent"], "Wrong upstream revision")
        require(not git(root, "status", "--porcelain", "--untracked-files=no"), "Modified upstream files")
        for name, expected in bundle["imports"].items():
            require(git(root, "rev-parse", "HEAD:" + name) == expected, name + " dependency")
            require(blob((root / name).read_bytes()) == expected, name + " checked out copy")
    entries = bundle["files"]
    paths = {entry["path"] for entry in entries}
    require(len(paths) == len(entries) and paths, "Empty batch or repeated file")
    for entry in entries:
        path = entry["path"]
        require(re.fullmatch(r"(proofs|reductions)/[A-Za-z0-9_.-]+\.lean", path), path)
        data = (HERE / path).read_bytes()
        require(blob(data) == entry["blob"], path + " git blob")
        require(sha256(data).hexdigest() == entry["sha256"], path + " digest")
        raw_check = (HERE / "checks" / (Path(path).name + ".json")).read_bytes()
        require(sha256(raw_check).hexdigest() == entry["checkSha256"], path + " receipt digest")
        verdict = json.loads(raw_check)
        require(verdict["file"] == path and verdict["ok"] and not verdict["errors"], path + " lint")
        require(verdict["verdict"] == "accepted" and "OMA guard: ok" in verdict["log"], path + " verdict")
        require("axioms" in verdict["log"] and "axioms within" in verdict["reason"], path + " axiom audit")
        require(verdict.get("target") == entry["target"], path + " target")
        parent = entry["prerequisite"]
        require(verdict.get("prerequisite") == parent, path + " prerequisite")
        if parent and parent not in paths:
            require(parent in bundle["imports"], path + " missing parent")
        if "previous" in entry:
            old, new = entry["previous"], entry["length"]
            require(old - new >= 20 and 100 * new <= 95 * old, path + " length threshold")
        if root:
            upstream = git(root, "ls-tree", "HEAD", "--", path)
            require(bool(upstream) == ("previous" in entry), path + " upstream existence")
            if upstream:
                require(git(root, "rev-parse", "HEAD:" + path) == entry["priorBlob"], path + " old proof")
                check = subprocess.check_output(
                    ["python3", "-I", root / "tools/prooflen.py", root / path, HERE / path], text=True
                ).split()
                require(check == ["shorter", str(entry["length"]), str(entry["previous"])], path + " prooflen")
    print(f"Verified {len(entries)} files and their recorded local verdicts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, nargs="?")
    audit(parser.parse_args().upstream)
