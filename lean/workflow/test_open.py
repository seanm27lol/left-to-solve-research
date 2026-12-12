import unittest

import check_open


class OpenSearch(unittest.TestCase):
    def test_search(self):
        first, second = "example.R1.H1", "example.R1.H2"
        search = dict(total_count=1, incomplete_results=False,
                      items=[dict(number=7, pull_request={})])
        files = [dict(filename="proofs/example.R1.H1.lean", status="added"),
                 dict(filename="proofs/example.R1.H2.lean", status="removed"),
                 dict(filename="reductions/example.R1.H2.R1.lean", status="added")]
        pr = dict(base=dict(ref="main", sha="base"), head=dict(sha="tip"),
                  changed_files=3, state="open")

        def fixture(endpoint):
            if endpoint.startswith("search/"):
                return search
            return files if "/files?" in endpoint else pr

        result = check_open.lookup([first, second], fixture)
        self.assertEqual(result, {"proofs/example.R1.H1.lean": [7],
                                  "proofs/example.R1.H2.lean": []})
        search["incomplete_results"] = True
        with self.assertRaises(ValueError):
            check_open.lookup([first], fixture)
        search["incomplete_results"] = False
        files.pop()
        with self.assertRaises(ValueError):
            check_open.lookup([first], fixture)

    def test_unknown(self):
        report = dict(versions=[dict(id="foo", target="foo", classification="new")],
                      indexes={"foo": dict(state="unknown")})
        with self.assertRaises(ValueError):
            check_open.shortlist(report)

    def test_groups(self):
        ids = ["a"*200, "b"*200, "a", "b", "c", "d"]
        groups = list(check_open.groups(ids))
        self.assertEqual(sorted(ids), sum(groups, []))
        self.assertTrue(all(1 <= len(g) <= 3 and sum(map(len, g)) <= 205 for g in groups))


if __name__ == "__main__":
    unittest.main()
