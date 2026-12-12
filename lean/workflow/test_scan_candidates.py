"""Offline tests. Run with python3 -m unittest test_scan_candidates.py."""
import datetime as dt
import subprocess
import tempfile
import unittest
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

import scan_candidates as scan


class Portfolio(unittest.TestCase):
    def test_length_and_both_cutoffs(self):
        self.assertEqual(scan.prooflen('α /- outer /- inner -/ -/ -- skip\n "a--b"'.encode()), 7)
        for a, b, label in [(400, 380, "shorter"), (300, 281, "below_threshold"),
                            (500, 480, "below_threshold"), (500, 475, "shorter")]:
            self.assertEqual(scan.classify(b"x"*a, b"x"*b), label)
        self.assertEqual(scan.classify(b"x", b"x"), "identical")
        self.assertEqual(scan.classify(b"x", b"x -- comment"), "below_threshold")
        self.assertEqual(scan.classify(None, b"x"), "new")

    def test_all_versions_and_ref(self):
        with tempfile.TemporaryDirectory() as tmp:
            research, oma = Path(tmp)/"research", Path(tmp)/"oma"

            def git(repo, *args):
                return subprocess.check_output(
                    ["git", "-C", str(repo), "-c", "user.name=Test", "-c",
                     "user.email=test@example.org", "-c", "commit.gpgsign=false", *args])

            def commit(repo, path, text):
                file = repo/path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text)
                git(repo, "add", path)
                git(repo, "commit", "-qm", "fixture")

            for repo in (research, oma):
                repo.mkdir()
                git(repo, "init", "-q")
            commit(oma, "proofs/A.lean", "a"*100)
            git(oma, "tag", "early")
            commit(oma, "proofs/B.lean", "b")
            commit(research, "lean/proofs/A.lean", "a"*100)
            git(research, "update-ref", "refs/remotes/origin/main", "HEAD")
            commit(research, "lean/submissions/proofs/A.lean", "a"*70)
            commit(research, "lean/batches/2026-12-12/proofs/B.lean", "b")
            commit(research, "lean/batches/2026-12-12/proofs/A.lean", "a"*70)
            commit(research, "lean/other/proofs/X.lean", "unrelated")
            git(research, "update-ref", "refs/remotes/origin/other", "HEAD")
            (oma/"proofs/B.lean").write_text("local edit")
            result = scan.scan(research, oma)
            self.assertEqual(result["branches"], 2)
            self.assertEqual(result["ids"], 2)
            self.assertEqual(result["counts"], {"identical": 2, "shorter": 1})
            self.assertEqual(scan.scan(research, oma, "early")["counts"]["new"], 1)
            self.assertEqual((oma/"proofs/B.lean").read_text(), "local edit")


class LiveChecks(unittest.TestCase):
    path = "proofs/A.lean"

    def setUp(self):
        self.now = dt.datetime.now(dt.timezone.utc).isoformat()
        self.pending = dict(asOf=self.now, earliest={})
        self.queue = dict(enabled=True, live=True, earliest={})

    def lookup(self, url):
        return self.pending if urlsplit(url).path.endswith("pending") else self.queue

    def test_owner_is_not_filtered(self):
        def read(url):
            by = parse_qs(urlsplit(url).query).get("by")
            if urlsplit(url).path.endswith("queue"):
                self.assertIsNone(by)
                return dict(self.queue, earliest={self.path: dict(
                    seq=1, handle="seanm27lol", receivedAt=self.now)})
            self.assertNotEqual(by, ["seanm27lol"])
            return dict(self.pending, earliest={self.path: dict(
                pr=14, by="seanm27lol", since=self.now)})

        row = scan.live([self.path], read)[self.path]
        self.assertEqual(row["state"], "indexed")
        self.assertEqual((row["pending"]["pr"], row["queue"]["seq"]), (14, 1))

    def test_offline_stale_truncated_or_malformed_is_unknown(self):
        self.assertEqual(scan.live([self.path], self.lookup)[self.path]["state"], "no_indexed_match")
        for bad in [{}, dict(self.queue, live=False), dict(self.queue, partial=True),
                    dict(self.queue, earliest={"wrong": {}}),
                    dict(self.queue, earliest={self.path: dict(
                        seq=True, handle="a", receivedAt=self.now)})]:
            def read(url):
                return bad if "queue?" in url else self.pending
            self.assertEqual(scan.live([self.path], read)[self.path]["state"], "unknown")
        self.pending["asOf"] = "2000-01-01T00:00:00Z"
        self.assertEqual(scan.live([self.path], self.lookup)[self.path]["state"], "unknown")

        def fail(_):
            raise TimeoutError("offline")

        self.assertEqual(scan.live([self.path], fail)[self.path]["state"], "unknown")


if __name__ == "__main__":
    unittest.main()
