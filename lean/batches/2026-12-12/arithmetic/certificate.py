"""Verify the reduced N = 4 case with three distinct odd primes.

The input bounds are proved in the companion Lean reduction. No floating-point
comparisons are used. A cutoff e denotes every even exponent at least e.
This reproduces one case covered by Shnoudi (doi:10.5281/zenodo.23674490).
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod
import json


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def viable():
    # 1/4 < 1/p + 1/q + 1/r, p < q < r, p = 5 or 7.
    # In particular q < 8p/(p-4).
    for p in (5, 7):
        for q in range(p + 1, 8*p // (p - 4) + 1):
            if not prime(q) or (p - 4)*q >= 8*p:
                continue
            if 3*(p*p + p + 1)*(q*q + q + 1) >= 4*p*p*q*q:
                continue
            # From 3 sigma(m)/m + 1/m = 4 and the geometric-series bound,
            # [4(p-1)(q-1)-3pq] (r-1) < 3pq + 1.
            # Here (p-1)(q-1)(r-1) < m.
            c = 4*(p - 1)*(q - 1) - 3*p*q
            if c <= 0:
                raise ArithmeticError(f'No finite bound for {(p,q)}')
            for r in range(q + 1, 3*p*q // c + 2):
                if not prime(r):
                    continue
                M = p*q*r
                A = q*r + p*r + p*q
                if 3*A < M < 4*A:
                    yield (p, q, r)


@cache
def interval(p, e, cutoff):
    pe = p**e
    lo = F(p*pe - 1, pe*(p-1))
    hi = F(p, p-1) if e == cutoff else lo
    return lo, hi, pe


def check(cutoff=6):
    if cutoff < 2 or cutoff % 2:
        raise ValueError('Expected a positive even cutoff')
    triples = list(viable())
    counts = dict(lower=0, upper=0, exact=0)
    unresolved = []
    for bases in triples:
        for exponents in product(range(2, cutoff + 1, 2), repeat=3):
            lo, hi, powers = zip(*(interval(p, e, cutoff)
                                   for p,e in zip(bases, exponents)))
            if 3*prod(lo) >= 4:
                counts['lower'] += 1
            elif 3*prod(hi) + F(1, prod(powers)) < 4:
                counts['upper'] += 1
            elif cutoff not in exponents and 3*prod(lo) + F(1, prod(powers)) != 4:
                counts['exact'] += 1
            else:
                unresolved.append([bases, exponents])
    return dict(cutoff=cutoff, triples=len(triples),
                boxes=len(triples)*(cutoff//2)**3,
                excluded=counts, unresolved=unresolved)


if __name__ == '__main__':
    report = check()
    print(json.dumps(report, indent=2))
    if (report['triples'] != 76 or report['boxes'] != 2052 or
            report['unresolved'] or sum(report['excluded'].values()) != report['boxes']):
        raise SystemExit('Verification failed')
