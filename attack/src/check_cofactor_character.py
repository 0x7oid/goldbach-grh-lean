"""Check the finite-period countermodel and genuine parity controls at n=2p."""
from collections import defaultdict
from math import gcd, isqrt
from check_clipped_cofactor_rows import coefficients


def check(p, D):
    assert p > 2 and all(p % k for k in range(2,isqrt(p)+1))
    chi = [0] + [-1]*(p-1)
    for i in range(1,p):
        chi[i*i % p] = 1
    assert all(sum(v * chi[(i+h) % p] for i,v in enumerate(chi)) ==
               (p-1 if h == 0 else -1) for h in range(p))
    n = 2*p
    assert 2*D < p
    fs = coefficients(2*D)
    true = [0,0,0]
    total = 0
    chars = defaultdict(int)
    sizes = defaultdict(int)
    for x in range(D+1,2*D+1):
        hits = []
        for a in range(1,(n-D-1)//x + 1):
            m = n-a*x
            for b in range(1,(m-1)//D + 1):
                y,r = divmod(m,b)
                if r == 0 and y <= 2*D:
                    hits.append((a,b,y))
        twisted = sum(chi[a*b % p]*chi[y] for a,b,y in hits)
        assert twisted == chi[-x % p]*len(hits)
        for order in (2,4,8):
            assert twisted**order == len(hits)**order
        for a,b,y in hits:
            for c,d,z in hits:
                if a == c:
                    continue
                g = gcd(a*d,b*c)
                t,u = a*d//g,b*c//g
                assert (t*z-u*y) % p == 0 and t*z != u*y
                weight = chi[y]*chi[z]
                assert weight == chi[t*u%p]
                sizes[t,u] += 1
                chars[t,u] += weight
                for j,f in enumerate(fs):
                    true[j] += f[y]*f[z]
                total += 1
    assert sum(map(abs,chars.values())) == total
    print(n,D,len(sizes),total,sum(chars.values()),*true)


if __name__ == '__main__':
    for p,D in ((127,30),(509,70),(1009,105),(2003,210)):
        check(p,D)
