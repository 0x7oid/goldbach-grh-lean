"""Check the divisor encoding of an ordinary difference in the cofactor square."""
from collections import Counter, defaultdict
from math import gcd, lcm
from check_clipped_cofactor_rows import coefficients


def check(n, D, E):
    weights = coefficients(2*E)
    seen = defaultdict(set)
    shifts = Counter()
    signed = [0, 0, 0]
    omitted = 0
    for x in range(D+1, 2*D+1):
        hits = []
        for a in range(1, (n-E-1)//x + 1):
            rem = n-a*x
            for b in range(1, (rem-1)//E + 1):
                y, r = divmod(rem, b)
                if not r and y <= 2*E:
                    hits.append((a, b, y))
        for a, b, y in hits:
            for c, d, z in hits:
                if a == c or z < y:
                    continue
                h = z-y
                M = n*b - n*d - b*d*h
                assert M == x*(b*c-a*d)
                if M == 0:
                    omitted += 1
                    continue
                m = lcm(x//gcd(x,b), x//gcd(x,d))
                assert m == x//gcd(x,gcd(b,d))
                assert abs(M)%x == 0
                key = b,d,h
                code = x,y//m
                assert code not in seen[key]
                seen[key].add(code)
                shifts[h] += 1
                if h <= 3:
                    for i, f in enumerate(weights):
                        signed[i] += f[y]*f[z]
    print(n, D, E, omitted, sum(shifts.values()), len(shifts),
          max(shifts.values()), sum(shifts[h] for h in range(4)), *signed)


if __name__ == '__main__':
    for box in ((2020,100,201), (4096,150,150), (12000,500,700), (10000,250,250)):
        check(*box)
