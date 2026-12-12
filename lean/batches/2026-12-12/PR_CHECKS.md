# Submission checks · 12 December 2026

These are local checks and GitHub observations. All three pull requests were open at review. Only the first is a new filing from this session.

| Pull request | Check | Result |
|---|---|---|
| [#266452](https://github.com/lefttosolve2/open-math-agents/pull/266452) | [Batch manifest](manifest.json) | GitHub reported `seanm27lol` as the author, base `main`, and head `f962f5095a16c82f2f5005ea16740b3d1a21bad5`. All 13 paths and the Git tree matched the checked sources. No upstream verdict yet. |
| [#220544](https://github.com/lefttosolve2/open-math-agents/pull/220544) | [New checker receipt](PR_220544.json) | Verified the exact seven-dimensional sphere-packing step with full upstream imports. The guard, kernel and axiom audit passed. There was one unused-variable warning. |
| [#199846](https://github.com/lefttosolve2/open-math-agents/pull/199846) | [December 5 receipt](https://github.com/seanm27lol/left-to-solve-research/blob/7197c50a7c3cd4a075b25ff06563338fa004155e/lean/checks/oeis-a099143.R1.H2.R1.H2.json) | Compared the submitted A099143 proof blob and three dependency blobs with the existing accepted local run. All four matched. No fresh compile of this file. |

The existing PRs were left unchanged.
