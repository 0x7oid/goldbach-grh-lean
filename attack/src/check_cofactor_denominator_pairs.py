"""Check fixed-denominator counts and the high Fourier band of the separated rows."""
from cmath import exp
from math import gcd, isqrt, pi

from check_clipped_cofactor_rows import coefficients


def divisor_count(n):
    return 2 * sum(n % k == 0 for k in range(1, isqrt(n) + 1)) - (isqrt(n)**2 == n)


def check(n, A, B, X):
    models = coefficients(max(2*A, 2*B, n))
    H = max(B, B*B//X)
    physical = [0]*3
    remainder_weights = [0]*3
    largest_ratio = [0.0]*3
    count = full = pairs = 0
    for b in range(B, 2*B):
        for d in range(B, 2*B):
            if gcd(b, d) != 1:
                continue
            L, M = (2*A+b-1)//b, (2*A+d-1)//d
            edge_count = 0
            for x in range(1, X+1):
                left = [a for a in range(L*b) if (a*x-n) % b == 0]
                right = [c for c in range(M*d) if (c*x-n) % d == 0]
                edge_count += len(left)*len(right)
                for a in left:
                    if not A <= a < 2*A or a*x >= n:
                        continue
                    y = (n-a*x)//b
                    for c in right:
                        if a == c or not A <= c < 2*A or c*x >= n:
                            continue
                        z = (n-c*x)//d
                        full += 1
                        if abs(b-d) <= 2:
                            count += 1
                            for j, w in enumerate(models):
                                physical[j] += w[a]*w[b]*w[c]*w[d]
                                remainder_weights[j] += w[y]*w[z]
            assert edge_count <= L*M*X*divisor_count(gcd(n, b*d))
            if abs(b-d) > 2:
                continue
            pairs += 1
            for j, w in enumerate(models):
                def spectrum(q, partner):
                    inv = [(pow(a*partner,-1,q), w[a]) for a in range(A,2*A)
                           if gcd(a,q) == 1]
                    return [sum(v*exp(2j*pi*((n*h*i)%q)/q) for i,v in inv)
                            for h in range(q)]
                sb, sd = spectrum(b,d), spectrum(d,b)
                observed = sum(abs(sb[h%b]*sd[h%d]) for h in range(H,2*H))
                # An interval of length H meets at most ceil(H/q) periods in mass.
                # Collision count per coefficient is at most ceil(A*g/q).
                def budget(q):
                    m = (A*gcd(n,q)+q-1)//q
                    return ((H+q-1)//q)*q*m*sum(w[a]**2 for a in range(A,2*A) if gcd(a,q)==1)
                bound = (budget(b)*budget(d))**0.5
                assert observed <= bound + 1e-7*max(1,bound)
                if bound:
                    largest_ratio[j] = max(largest_ratio[j], observed/bound)
    print(n, A, B, X, pairs, full, count, physical, remainder_weights, [round(v,4) for v in largest_ratio])


if __name__ == '__main__':
    for box in ((360,16,12,9), (1024,29,19,16), (2310,42,27,19), (8192,60,36,24)):
        check(*box)
