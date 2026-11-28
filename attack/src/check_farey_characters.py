"""Compare primitive Farey, divisor, and odd-character forms at prime moduli."""
from cmath import exp
from math import gcd, log, pi, sin, tan
from check_clipped_cofactor_rows import coefficients


def cot_residue(r,q):
    r %= q
    return 0.0 if r == 0 else 1/tan(pi*r/q)


def test(Q,p,n):
    residues = range(1,p)
    generator = next(g for g in residues
                     if len({pow(g,e,p) for e in range(p-1)}) == p-1)
    powers = [pow(generator,e,p) for e in range(p-1)]
    logs = {v:k for k,v in enumerate(powers)}
    root = exp(2j*pi/(p-1))
    if n % p:
        saw = [p - 2*((n*pow(r,-1,p)) % p) for r in residues]
        assert sum(map(abs,saw)) == (p-1)**2//2
        for r,s in zip(residues,saw):
            integrated = sum(sin(2*pi*n*a/p)*cot_residue(a*r,p) for a in residues)
            assert abs(integrated-s) < 1e-7
    for i,model in enumerate(coefficients(Q)):
        w = [model[m]*log(m) if m > Q//2 else 0. for m in range(Q+1)]
        alpha = [0.] + [sum(w[m]/m for m in range(r,Q+1,r)) for r in range(1,Q+1)]
        bins = [sum(w[m] for m in range(r,Q+1,p)) for r in range(p)]
        kernel = [cot_residue(a,p) for a in range(p)]
        direct = [sum(alpha[q]*sum(cot_residue(a*q-p*b,p*q) for b in range(q)
                                    if gcd(b,q)==1) for q in range(1,Q+1)) for a in residues]
        fast = [sum(bins[r]*kernel[a*r%p] for r in residues) for a in residues]
        error = max(abs(x-y) for x,y in zip(direct,fast))
        assert error < 1e-7
        spectral = 0j
        for j in range(p-1):
            char = [0j] + [root**((j*logs[v])%(p-1)) for v in residues]
            eigen = sum(char[r]*kernel[r] for r in residues)
            twisted = sum(char[r].conjugate()*bins[r] for r in residues)
            assert abs(eigen*twisted-sum(char[a]*fast[a-1] for a in residues)) < 1e-7
            if j%2 == 0:
                assert abs(eigen) < 1e-9
                continue
            spectral += eigen*twisted*sum(char[a].conjugate()*sin(2*pi*n*a/p) for a in residues)/(p-1)
        row = sum(sin(2*pi*n*a/p)*v for a,v in zip(residues,direct))
        assert abs(spectral-row) < 1e-7
        print(Q,p,n,i,round(row,6),format(error,'.2g'))


if __name__ == '__main__':
    for block in ((22,17,100),(46,31,512),(64,43,1000),(64,43,1032)):
        test(*block)
