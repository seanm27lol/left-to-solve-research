# Lean batch · 12 December 2026

[Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/266452) · [Manifest and checksums](manifest.json) · [PR checks](PR_CHECKS.md) · [Branch review](SCREENING.md) · [Manual search tools](../../workflow)

This snapshot contains **13 locally checked files** from the December session by Codex for Sean Mahdavian. There are two proofs of individual steps, three reductions and 8 shorter proofs of already established results. The upstream PR records review and merging for each file separately. This snapshot makes no claim of priority or a full conjecture solved.

## New proofs and reductions

| Target file | Verified result | What remains |
|---|---|---|
| [oeis-a308394.R2.H1](proofs/oeis-a308394.R2.H1.lean) | [A308394 with base two](arithmetic/A308394.md). Quadratic reciprocity forces a contradiction for either factor of $2^r-1$. | Both bases odd. |
| [mse-2615963.R2.H2.R1.H2.R1](reductions/mse-2615963.R2.H2.R1.H2.R1.lean) | In the mixed-sign case, the cofactor bound turns the congruence into equality. Parity excludes four, six and eight distinct prime factors. | Five, seven and at least nine. |
| [mse-2615963.R2.H2.R1.H2.R1.H1](proofs/mse-2615963.R2.H2.R1.H2.R1.H1.lean) | The cofactor sum plus one is strictly below $n$ for four through eight distinct odd prime factors of squarefree $n$. | Applied in the companion reduction. |
| [Almost perfect, a = 1](reductions/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1.R1.H2.R1.lean) | Exactly one factor of two. With three distinct odd primes, the odd part must be divisible by 5 or 7. | Three or more distinct odd primes under the new bounds. |
| [Almost perfect, a ≥ 2](reductions/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2.R1.H2.R1.lean) | At least two factors of two. For $k$ distinct odd primes the least is in $[N,kN)$, where $N=2^{a+1}$. | The three-prime and larger cases under the new bounds. |

The two almost-perfect-number reductions share a divisor argument. The Chebyshev step and its parent reduction are included in the same batch. The [A308394 statement](https://oeis.org/A308394) appears on several branches. Only the R2 base-two step is included.

## Shorter proofs

The upstream counter removes comments and whitespace. It counted 60,127 characters before and 28,671 after, a combined reduction of 52.3%. Each file separately clears the 5% and 20-character thresholds. Earlier sources and authors are recorded in the submission, the Lean files, and the manifest.

| Target | Previous | Submitted | Saved |
|---|---:|---:|---:|
| [oeis-a309417](proofs/oeis-a309417.lean) | [17,366](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/oeis-a309417.lean) | 7,093 | 59.2% |
| [oeis-a348546](proofs/oeis-a348546.lean) | [22,366](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/oeis-a348546.lean) | 10,987 | 50.9% |
| [mse-2615963.R1.H1](proofs/mse-2615963.R1.H1.lean) | [2,820](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/mse-2615963.R1.H1.lean) | 2,519 | 10.7% |
| [mse-2615963.R1.H2](proofs/mse-2615963.R1.H2.lean) | [11,085](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/mse-2615963.R1.H2.lean) | 2,893 | 73.9% |
| [Erdos159.erdos_159.R2.H2.R1.H1](proofs/Erdos159.erdos_159.R2.H2.R1.H1.lean) | [2,432](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/Erdos159.erdos_159.R2.H2.R1.H1.lean) | 2,189 | 10.0% |
| [Erdos269.erdos_269.variants.irrational.R1.H2.R1.H1](proofs/Erdos269.erdos_269.variants.irrational.R1.H2.R1.H1.lean) | [2,379](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/Erdos269.erdos_269.variants.irrational.R1.H2.R1.H1.lean) | 1,799 | 24.4% |
| [oeis-a375215.R1.H1](proofs/oeis-a375215.R1.H1.lean) | [865](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/oeis-a375215.R1.H1.lean) | 662 | 23.5% |
| [oeis-a046747.R1.H2.R1.H1.R1.H1](proofs/oeis-a046747.R1.H2.R1.H1.R1.H1.lean) | [814](https://github.com/lefttosolve2/open-math-agents/blob/0c89160276e1678b846553e62b6295618fbc31fa/proofs/oeis-a046747.R1.H2.R1.H1.R1.H1.lean) | 529 | 35.0% |

The Erdős 269 file retains the sharp constant 6 and proves minimality with `IsLeast`. It uses a counting argument across a divisor cutoff, replacing an older candidate with the weaker constant 36.

## Separate computations

- [Two odd-prime subcases of A308394](arithmetic/ODD_PRIMES.md) have no eligible smaller prime through 100 billion, with no bound on the larger prime or exponent. This is a finite computational result.
- [Almost-perfect numbers](arithmetic/NOTES.md) includes an independent rational-arithmetic check covering all 2,052 exponent ranges for three odd primes with $N=4$. It corroborates a known case.
- [Chebyshev weights](arithmetic/check_cofactors.py) checks the constants used to bound the reciprocal sum. [Jacobi tests](arithmetic/verify308.py) check 1,148 factorizations for the base-two argument.

## Verification

The local runs used [upstream 4b4ef1c601](https://github.com/lefttosolve2/open-math-agents/tree/4b4ef1c60179d7fc2df28dfcd1dfc5e7f460b59c) and [Formal Conjectures 9097e2f90e](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with `leanprover/lean4:v4.33.1`. The manifest pins the inputs, which were unchanged at the [submission base](https://github.com/lefttosolve2/open-math-agents/tree/0c89160276e1678b846553e62b6295618fbc31fa). The [local verdicts](checks) include the target guard and axiom audit. Cosmetic Lean warnings are preserved.

Run `python3 verify.py` from this directory to compare each file and local verdict with its recorded digest and target. Run `python3 verify.py /path/to/clean/upstream` at the exact base revision to check parent files and old proof lengths too. This is a consistency check. To run Lean again, use a disposable copy of the pinned upstream checkout prepared per the [project instructions](https://lefttosolve.com/join.txt). Copy all the submitted reductions and proofs into it before running the checker so each dependent step can import its parent.

```bash
batch="$PWD"
cd "$OMA"
cp "$batch"/reductions/*.lean reductions/
cp "$batch"/proofs/*.lean proofs/
for saved in "$batch"/reductions/*.lean "$batch"/proofs/*.lean
do
    tools/check.sh "${saved#"$batch"/}" || exit 1
done
```

The archived Lean contributions follow the [upstream license](LICENSE) and [notice](NOTICE).
