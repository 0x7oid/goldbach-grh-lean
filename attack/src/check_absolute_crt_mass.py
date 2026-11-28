"""Measure unsigned and signed W38 discrepancy on coprime dyadic boxes."""
from math import gcd, log
from check_clipped_cofactor_rows import coefficients


def test(n, left, right):
    assert 2*left <= n and 2*right <= n and left*right >= 2*n
    fs = coefficients(2*max(left,right))
    hits = endpoint = count = 0
    baseline, unsigned, signed = [0.]*3, [0.]*3, [0.]*3
    for a in range(left+1,2*left+1):
        for b in range(right+1,2*right+1):
            if gcd(a,b) != 1:
                continue
            count += 1
            x = a*((n*pow(a,-1,b)) % b)
            hit = int(x<n)
            hits += hit
            endpoint += (x==0)
            d = n/(a*b)
            assert abs(hit-d) >= d
            assert abs(abs(hit-d) - (d+hit*(1-2*d))) < 1e-14
            for i,f in enumerate(fs):
                weight = f[a]*f[b]*log(a)*log(b)
                baseline[i] += abs(weight)*d
                unsigned[i] += abs(weight)*abs(hit-d)
                signed[i] += weight*(hit-d)
    K,L = n//left,n//right
    sigma = sum(1/g for g in range(1,n+1) if n%g==0)
    assert hits-endpoint <= K*L+4*n*sigma
    assert all(m >= lo-1e-7 for m,lo in zip(unsigned,baseline))
    print(n,left,right,count,hits,endpoint,
          'baseline',*[round(t/n,4) for t in baseline],
          'unsigned',*[round(t/n,4) for t in unsigned],
          'signed',*[round(t/n,4) for t in signed])


if __name__ == '__main__':
    for args in ((1024,96,96),(4096,180,192),(5040,192,224),
                 (12000,300,320),(1024,510,512)):
        test(*args)
