"""Check the divisor encoding of fixed-slope-ratio cofactor pairs."""
from collections import Counter, defaultdict
from math import gcd
from check_clipped_cofactor_rows import coefficients


def check(n, left, right, height):
    mu, plus, minus = coefficients(2*right)
    counts = Counter()
    totals = [0, 0, 0]
    all_pairs = 0
    for x in range(left + 1, 2*left + 1):
        hits = []
        for a in range(1, n // x + 1):
            m = n - a*x
            for b in range(1, (m-1)//right + 1):
                y, rem = divmod(m, b)
                if rem == 0 and y <= 2*right:
                    hits.append((a, b, y))
        for a, b, y in hits:
            codes = defaultdict(set)
            for c, d, z in hits:
                if a == c:
                    continue
                all_pairs += 1
                g = gcd(a*d, b*c)
                t, u = a*d//g, b*c//g
                assert (n-a*x) % b == 0
                assert t*b*n == d*(u*a*x + t*b*z)
                assert t*b*n % d == 0
                assert (u*a*d)//(t*b) == c and (n-c*x)//d == z
                assert d not in codes[t,u]
                codes[t,u].add(d)
                counts[t,u] += 1
                if max(t, u) <= height:
                    for j,f in enumerate((mu,plus,minus)):
                        totals[j] += f[y]*f[z]
    low = sum(v for k,v in counts.items() if max(k) <= height)
    print(n,left,right,height,all_pairs,len(counts),max(counts.values()),low,*totals)


if __name__ == '__main__':
    for box in ((2020,100,201,2), (4096,150,150,2), (12000,500,700,3),
                (10000,250,250,3)):
        check(*box)
