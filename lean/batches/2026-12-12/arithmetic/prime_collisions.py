"""Finite sieve for the odd-r cubic and quintic hypotheses of A308394.

This is an independent arithmetic check, separate from the base-two Lean
proof. The default check is over p <= 10^7. There is no cutoff on r or q.
"""
from collections import Counter
from functools import cache
import json
from math import isqrt

PERIODS = (60, 360, 2520, 27720, 55440, 720720, 4324320)


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\0\0"
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit - d*d)//d + 1)
    return sieve


@cache
def stages():
    small_primes = primes_to(120001)
    unused = [p for p in range(3, len(small_primes), 2) if small_primes[p]]
    result = []
    for period in PERIODS:
        moduli = [l for l in unused if 2*period % (l-1) == 0]
        result.append((period, moduli))
        unused = [l for l in unused if 2*period % (l-1)]
    return result


@cache
def images(ell, degree):
    return {(pow(x, degree, ell) - x) % ell for x in range(ell)}


def eliminated_at(p, degree):
    # k = (r+1)/2, degree does not divide k. Only lift surviving classes.
    residues, old = [0], 1
    for period, moduli in stages():
        if period % old or period % degree:
            raise ArithmeticError("Incompatible periods")
        residues = [x+y for x in residues for y in range(0, period, old)
                    if (x+y) % degree != 0]
        for ell in moduli:
            possible = images(ell, degree)
            # A positive representative also covers p = ell.
            residues = [k for k in residues
                        if (pow(p, 2*(k or period), ell) - p) % ell in possible]
            if not residues:
                return period
        old = period
    return None


def verify(limit=10_000_000):
    prime = primes_to(limit)
    result = {"limit": limit}
    for b, step in ((3, 24), (5, 240)):
        counts, remaining = Counter(), []
        for p in range(1, limit+1, step):
            if prime[p]:
                stage = eliminated_at(p, b)
                if stage is None:
                    remaining.append(p)
                else:
                    counts[stage] += 1
        result[b] = {"tested": sum(counts.values()) + len(remaining),
                     "excluded_by_period": dict(sorted(counts.items())),
                     "remaining": remaining}
    return result


if __name__ == "__main__":
    report = verify()
    print(json.dumps(report, indent=2))
    if any(report[b]["remaining"] for b in (3, 5)):
        raise SystemExit("Sieve inconclusive")
