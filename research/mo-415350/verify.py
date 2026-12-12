"""Independent count of quadratic roots over all b <= B (including b=1)."""
from math import isqrt
from functools import lru_cache
import sys

@lru_cache(None)
def weighted(N):
    # sum_{i*j<=N, 3 does not divide i} chi_3(j)
    s = 0
    r = isqrt(N)
    for i in range(1, r+1):
        q = N//i
        if i%3:
            s += int(q%3 == 1) - int(r%3 == 1)
            s += (1 if i%3 == 1 else -1)*(q-q//3)
    return s

def count(B):
    M = isqrt(B)
    mu = [1]*(M+1)
    seen = set()
    for p in range(2,M+1):
        if p in seen: continue
        for j in range(p,M+1,p):
            seen.add(j)
            mu[j] *= -1
        for j in range(p*p,M+1,p*p): mu[j] = 0
    return sum(mu[k]*weighted(B//(k*k)) for k in range(1,M+1) if k%3 and mu[k])

if __name__ == "__main__":
    for b in range(1,32):
        roots = sum((x*x-x+1)%(b**3)==0 for x in range(b**3))
        assert count(b)-count(b-1)==roots
    print(count(int(sys.argv[1]))-1)
