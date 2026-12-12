"""Exact check for the finite reciprocal-weight certificate used by H1."""
from fractions import Fraction
from math import prod, isqrt
def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
P=[p for p in range(3,24) if is_prime(p)]
D=prod(P)
B=D//23
A=sum(D//p-B for p in P)
assert (D,B,A)==(111546435,4849845,72631222)
assert max(P)==23 and all((B+(D//p-B))*p==D for p in P)
assert B*23==D
for r in range(4,9):
    cap=A+min(8,max(7,r))*B
    margin=Fraction(D-cap,D)*3**r
    assert margin>1
    print(r,'prime factors, margin at least',margin)
