"""Check the divisor-and-quotient encoding with denominator of the slope free."""
from collections import defaultdict
from math import gcd
from check_clipped_cofactor_rows import coefficients


def test(n, D, E, limit):
    fs = coefficients(2*E)
    mass = [0,0,0]
    count = low = 0
    for x in range(D+1,2*D+1):
        q = x//gcd(x,n)
        hits = []
        for a in range(1,(n-E-1)//x+1):
            m = n-a*x
            for b in range(1,(m-1)//E+1):
                y,r = divmod(m,b)
                if r == 0 and y <= 2*E:
                    hits.append((a,b,y))
        codes = defaultdict(set)
        for a,b,y in hits:
            for c,d,z in hits:
                if a == c:
                    continue
                common = gcd(a*d,b*c)
                t,u = a*d//common,b*c//common
                assert (t*b*n) % d == 0
                code = (b,d,z//q)
                assert code not in codes[a,t]
                codes[a,t].add(code)
                assert z//q <= 2*E//q
                count += 1
                if min(t,u) <= limit:
                    low += 1
                    for j,f in enumerate(fs):
                        mass[j] += f[y]*f[z]
    assert sum(gcd(x,n) for x in range(D+1,2*D+1)) <= 2*D*sum(n%k == 0 for k in range(1,n+1))
    print(n,D,E,limit,count,low,*mass)


if __name__ == '__main__':
    for box in ((2020,100,201,2),(4096,150,150,2),(12000,500,700,3),(10000,250,250,3)):
        test(*box)
