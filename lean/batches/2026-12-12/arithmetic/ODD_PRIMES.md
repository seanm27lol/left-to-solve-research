# A308394 with odd primes and an even exponent on the smaller base

**Computational bound.** In hypotheses H1 and H2 of [Eloitor’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/4b4ef1c60179d7fc2df28dfcd1dfc5e7f460b59c/reductions/oeis-a308394.R2.H2.R1.lean), the smaller prime would have to exceed **100 billion**. This calculation leaves both hypotheses open above that bound. It does not cover H3 or H4. It is separate from the base-two proof in Lean.

The two hypotheses have primes $73\le p<q$, $p\equiv1\pmod{24}$, an odd positive $r$, and $b=3$ or $5$. They require

$$
p^{r+1}-p=q^b-q, \qquad \gcd(b,r+1)=1.
$$

Set $k=(r+1)/2$. Then $b\nmid k$. In the quintic case $q^5-q$ is a multiple of 5 by Fermat and a multiple of 16 since $q$ is odd. Thus $p^r\equiv1\pmod{80}$. Every unit modulo 80 has fourth power 1. Since $r$ is odd, $p\equiv1\pmod{80}$ and hence $p\equiv1\pmod{240}$.

## Eliminating all exponents for one prime

At a period $M$ consider all possible classes of $k$ modulo $M$ with $b\nmid k$. For each auxiliary odd prime $\ell$ with $\ell-1\mid 2M$, form the entire set

$$
S_{\ell,b}=\{x^b-x\bmod\ell : 0\le x<\ell\}.
$$

If $p\ne\ell$, Fermat makes $p^{2k}\bmod\ell$ constant throughout the class. When $p=\ell$, this power is zero because $k>0$. A class fails whenever $p^{2k}-p\bmod\ell$ is outside $S_{\ell,b}$. Every possible integer $q$ is represented in this test. Allowing different values of $x$ at different primes can only leave extra classes alive.

Each new period is a multiple of the previous one. The program tests every lift of each surviving class and counts a prime as eliminated only after the last class disappears. There is **no cutoff on $q$ or the exponent**. The two starting sets overlap and their counts should not be added.

| Period for $k$ | Cubic primes left | Quintic primes left |
|---:|---:|---:|
| Initial | 514,742,404 | 64,339,543 |
| 60 | 252,464,748 | 31,646,797 |
| 360 | 124,587,926 | 14,272,381 |
| 2,520 | 23,355,284 | 1,833,770 |
| 27,720 | 383,761 | 14,857 |
| 55,440 | 21,841 | 446 |
| 720,720 | 0 | 0 |

## Reproduction

From this folder, compile with a C++17 compiler that provides the GCC bit operations. The full run uses a segmented prime sieve. A second program uses positive even exponent classes directly and an ordinary odd-prime sieve up to one billion. The Python implementation uses explicit lists up to ten million and limits the auxiliary primes to 120,001. The independent implementations agree on elimination over their common ranges.

```bash
g++ -std=c++17 -O3 -Wall -Wextra -pedantic bennett.cpp -o /tmp/bennett
/tmp/bennett 100000000000 > /tmp/full.txt
diff -u bennett.txt /tmp/full.txt
g++ -std=c++17 -O3 audit.cpp -o /tmp/audit-b
/tmp/audit-b > /tmp/audit.txt
diff -u audit.txt /tmp/audit.txt
python3 prime_collisions.py > /tmp/prime_collisions.json
diff -u prime_collisions.json /tmp/prime_collisions.json
```

The [original conjecture](https://oeis.org/A308394) concerns repeated representations as a prime power minus the prime. The collision $3^7-3=13^3-13=2184$ is outside these hypotheses because $r=6$ is even.

[Independent prime counts](progressions.txt) at the full bound come from [a separate program](progressions.cpp) that marks multiples through modular inverses in two independent progressions. The [one-billion run](billion.txt) and [independent audit](audit.txt) agree at every nonempty stage and at the first empty stage. In the audit output the first row gives the number of primes before testing any exponent classes. The remaining rows list the period, surviving prime count and surviving exponent class count.

```bash
g++ -std=c++17 -O3 progressions.cpp -o /tmp/count-primes
/tmp/count-primes > /tmp/counts.txt
diff -u progressions.txt /tmp/counts.txt
/tmp/bennett 1000000000 > /tmp/billion.txt
diff -u billion.txt /tmp/billion.txt
```
