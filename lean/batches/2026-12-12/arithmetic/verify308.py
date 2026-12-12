from sympy import primerange, jacobi_symbol
from collections import Counter
from pathlib import Path
import json
# Finite regression checks for both branches of the reciprocity argument.
counts=Counter()
for q in primerange(3,20000):
    if q%8 != 3: continue
    counts['primes']+=1
    assert jacobi_symbol(2,q) == -1 and jacobi_symbol(-2,q) == 1
    for r in range(1,1001):
        if (2**r - 1)%q: continue
        h=(2**r-1)//q
        if h==1:
            assert (q,r)==(3,2)
            continue
        assert h%2 == 1 and r%2 == 0 and r >=4
        t=2**(r//2)
        m=t+1 if (t-1)%q == 0 else t-1
        assert h%m == 0 and jacobi_symbol(q,m) == -1
        counts['plus' if m == t+1 else 'minus']+=1
        z=2*h+1
        while z%q==0: z//=q
        assert z>1
print(json.dumps(dict(counts),indent=2))
