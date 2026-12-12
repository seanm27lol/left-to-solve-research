# Two reductions of the even almost-perfect equation

For an odd integer \(m>1\), put \(N=2^{a+1}\), \(S=\sigma(m)-m\), and \(A=\sum_{p\mid m,\ p\text{ prime}}m/p\).
The equation for \(2^a m\) to be almost perfect gives \(m=1+(N-1)S\) and \(\sigma(m)-1=NS\).

Each \(m/p\) is a distinct proper divisor, so \(A\le S\). Conversely, every proper divisor \(d\) admits a prime \(p\mid m/d\). For each fixed prime the map \(d\mapsto pd\) is injective into the divisors of \(m\) other than 1. Weight each image by \(m/p\), sum over the primes, and obtain \(mS\le A(\sigma(m)-1)=ANS\). Since \(S>0\) and \(m\) is odd while \(N\) is even, this gives the strict bounds

\[
 (N-1)A<m<NA, \qquad \frac1N < \sum_{p\mid m,\ p\text{ prime}}\frac1p < \frac1{N-1}.
\]

For \(k\) distinct primes this forces the least one into \([N,kN)\). For \(N=4\) and \(k=3\), omitting both 5 and 7 gives an upper bound of \(1/11+2/13=35/143<1/4\), a contradiction.

The two Lean files split the cases \(a=1\) and \(a\ge2\) into three-prime and at-least-four-prime hypotheses subject to those restrictions. Both parent claims remain conditional.

## Independent finite check for three primes when N = 4

The script `certificate.py` assumes the just-proved restrictions and that \(m=p^i q^j r^k\) with \(p<q<r\) and all exponents positive and even. The least prime must be 5 or 7. The reciprocal lower bound gives \((p-4)q<8p\). Remove pairs for which \(3(1+1/p+1/p^2)(1+1/q+1/q^2)\ge4\). For every remaining pair the script checks \(C=4(p-1)(q-1)-3pq>0\). The geometric series bound on \(\sigma(m)/m\), together with \((p-1)(q-1)(r-1)<m\), gives \(C(r-1)<3pq+1\).

The 76 remaining prime triples each give 27 cases, with each exponent equal to 2, equal to 4, or at least 6. For the last range, bound the corresponding geometric sum between its value at 6 and the infinite series. For the correction term \(1/m\) use the smallest exponent in the range to bound it above. Of 2,052 cases, the lower bound excludes 1,603 and the upper bound excludes 449. All calculations use integers and rational numbers.

Run `python3 certificate.py` to reproduce the exact check and `python3 validate.py` for sample checks of the two divisor inequalities. These computations are separate from the Lean reductions. [Shnoudi’s overview](https://doi.org/10.5281/zenodo.23674490) reports a wider computational range for three primes. The finite check here independently reproduces one case.

## Target records

- [Case a = 1](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1.R1.H2)
- [Case a ≥ 2](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2.R1.H2)
