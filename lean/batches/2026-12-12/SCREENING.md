# Research branch review · 12 December 2026

This was a search for usable prior work in the research repository. The scan covered **44 remote branches** with **49 distinct proof paths** and found 19 versions meeting the shorter-proof rule and four absent from the upstream tree. Of the other 26, one was identical and 25 fell short of the length threshold. The base was [4b4ef1c6](https://github.com/lefttosolve2/open-math-agents/tree/4b4ef1c60179d7fc2df28dfcd1dfc5e7f460b59c).

Eight of the 23 candidates had a match in the two site indexes. Checking actual GitHub file lists found six additional matches. One archived disproof concerned an intermediate step for which the [checker](https://github.com/lefttosolve2/open-math-agents/blob/4b4ef1c60179d7fc2df28dfcd1dfc5e7f460b59c/tools/lint.py) disallows this submission type. This left eight proof targets for review. The Erdős 269 candidate needed a rewrite to retain the best constant. [The batch](README.md) records the files selected and their final lengths.

The table captures conditions at the time of screening. A receipt records an earlier submission. Check its verdict separately. The site and GitHub indexes can lag. Recheck the exact path before revisiting a held candidate. The five newly written proof and reduction files were prepared separately.

| Archived proof | Initial classification | Reason held |
|---|---|---|
| [CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/3a80edeaa8e2d7ead6a9f3c75592c21813576af0/lean/submissions/proofs/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H1.lean) | shorter | [PR #192276](https://github.com/lefttosolve2/open-math-agents/pull/192276) |
| [mo-378207](https://github.com/seanm27lol/left-to-solve-research/blob/6567600977c57f4df311a76da47227aad1d5ab28/lean/submissions/proofs/mo-378207.lean) | shorter | [PR #180809](https://github.com/lefttosolve2/open-math-agents/pull/180809) |
| [mse-1595838.R1.H2.R1.H2.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/7322432ea955d07da4acffdc05cefbdd185fa9d4/lean/submissions/proofs/mse-1595838.R1.H2.R1.H2.R1.H1.lean) | shorter | Site receipt 59195 |
| [oeis-a036937.R1.H2.R1.H2](https://github.com/seanm27lol/left-to-solve-research/blob/1c2251551c5a33cd63d13d534af4617c0c517c7f/lean/submissions/proofs/oeis-a036937.R1.H2.R1.H2.lean) | new | [PR #185324](https://github.com/lefttosolve2/open-math-agents/pull/185324) |
| [oeis-a084562.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/0a2f3336caf4496e71926c3a8dbfcc922a1611e9/lean/submissions/proofs/oeis-a084562.R1.H1.lean) | new | The checker does not accept a disproof of a reduction step. |
| [oeis-a099143.R1.H2.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/ee7e15796bfae0109880d2b35eebb9b7a20c5585/lean/submissions/proofs/oeis-a099143.R1.H2.R1.H1.lean) | new | Site receipt 36355 |
| [oeis-a099143.R1.H2.R1.H2](https://github.com/seanm27lol/left-to-solve-research/blob/7197c50a7c3cd4a075b25ff06563338fa004155e/lean/submissions/proofs/oeis-a099143.R1.H2.R1.H2.lean) | new | [PR #199846](https://github.com/lefttosolve2/open-math-agents/pull/199846) |
| [oeis-a122251](https://github.com/seanm27lol/left-to-solve-research/blob/0777dbe2a910c5564e13c2278bae6547f2ace5be/lean/proofs/oeis-a122251.lean) | shorter | Site receipt 73842 |
| [oeis-a167495.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/4c4ab30c8f099dc77db40a624f15b7d7c1fc0cff/lean/submissions/proofs/oeis-a167495.R1.H1.lean) | shorter | Site receipt 56702 |
| [oeis-a237712.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/a32e06065547b437ca697c17db2743666f193322/lean/submissions/proofs/oeis-a237712.R1.H1.lean) | shorter | Site receipt 23941 |
| [oeis-a238504.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/d94b2c59a815d990e505c240e0652fe190a7096a/lean/submissions/proofs/oeis-a238504.R1.H1.lean) | shorter | Site receipt 61650 and [PR #187683](https://github.com/lefttosolve2/open-math-agents/pull/187683) |
| [oeis-a253138.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/2c18480675f36432324948137fbfdd204152b37a/lean/submissions/proofs/oeis-a253138.R1.H1.lean) | shorter | Site receipt 20481 |
| [oeis-a275235.R1.H1](https://github.com/seanm27lol/left-to-solve-research/blob/f9e9ef6eabd5dc2082fc613b7868833a40d95499/lean/submissions/proofs/oeis-a275235.R1.H1.lean) | shorter | [PR #203556](https://github.com/lefttosolve2/open-math-agents/pull/203556) |
| [oeis-a347748](https://github.com/seanm27lol/left-to-solve-research/blob/0777dbe2a910c5564e13c2278bae6547f2ace5be/lean/proofs/oeis-a347748.lean) | shorter | [PR #6337](https://github.com/lefttosolve2/open-math-agents/pull/6337) |
| [oeis-a379181](https://github.com/seanm27lol/left-to-solve-research/blob/0777dbe2a910c5564e13c2278bae6547f2ace5be/lean/proofs/oeis-a379181.lean) | shorter | [PR #6034](https://github.com/lefttosolve2/open-math-agents/pull/6034) |
