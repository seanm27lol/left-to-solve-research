"""Independent integer checks of the two almost-perfect reductions."""
from fractions import Fraction

from itertools import combinations
import json

def check():
    limit = 100000
    ps = [[] for _ in range(limit+1)]
    sums = [0] * (limit+1)
    for d in range(1,limit+1):
        prime = d > 1 and sums[d] == 1
        for i in range(2*d,limit+1,d):
            sums[i] += d
            if prime: ps[i].append(d)
        if prime: ps[d].append(d)
    test = 0
    for m in range(2,limit+1):
        A = sum(m//p for p in ps[m]); S = sums[m]
        assert A <= S
        assert m*S <= A*(m+S-1)
        if m%2 and (m-1)%S == 0:
            N=1+(m-1)//S
            if N>1 and N&(N-1)==0:
                test+=1
                assert (N-1)*A<m<N*A
    primes=[p for p in range(5,201) if ps[p]==[p]]
    assert Fraction(1,11) + Fraction(2,13) == Fraction(35,143)<Fraction(1,4)
    samples={}
    for N in [4,8,16,32,64]:
        seen=kept=0
        for P in combinations(primes,3):
            seen+=1
            D=P[0]*P[1]*P[2]
            A=sum(D//p for p in P)
            if (N-1)*A < D < N*A:
                kept+=1
                assert all(p>=N for p in P) and min(P)<3*N
                if N==4: assert 5 in P or 7 in P
        samples[N]=dict(tested=seen,survived=kept,eliminated=seen-kept)
    return {'m_first':2,'m_last':limit,'inequality_pairs_tested':limit-1,'actual_odd_solutions_in_range':test,'prime_triples_between_5_and_200':samples}
if __name__ == '__main__':
    print(json.dumps(check(),indent=2))
