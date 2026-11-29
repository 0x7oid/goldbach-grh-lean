"""Measure one common quadratic reflection mode in the actual critical prime cells."""
import json
import sys
from cmath import exp
from math import gcd, isqrt, log, pi

from check_clipped_cofactor_rows import coefficients
from check_cofactor_switch_matching import least_factors


def jacobi(a, modulus):
    value = 1
    a %= modulus
    while a:
        while a % 2 == 0:
            a //= 2
            if modulus % 8 in (3,5):
                value = -value
        if a % 4 == modulus % 4 == 3:
            value = -value
        a, modulus = modulus % a, a
    return value if modulus == 1 else 0


def experiment(n):
    if n < 512 or n % 2:
        raise ValueError("choose an even target of at least 512")
    least = least_factors(n)
    root = isqrt(n-1)+1
    primes = [p for p in range((root+1)//2,root+1)
              if least[p] == p and p % 4 == 3 and n % p]
    if len(primes) < 2:
        raise ValueError("need two critical primes congruent to 3 modulo 4")
    _, plus, minus = coefficients(n)
    raw = [[0.]*(n+1) for _ in range(3)]
    margin = [0.]*(n+1)
    for m in range(2,n+1):
        p = least[m]
        if p == m and n % p:
            k = p
            while k <= n:
                raw[0][k] = log(p)
                k *= p
        if p**3 > n:
            margin[m] = 7. if p == m else -1.
        if m < n and gcd(n,m) == 1:
            rest, w = m, 1.
            while rest > 1:
                p = least[rest]
                w *= (p-1)/(p-2)
                while rest % p == 0:
                    rest //= p
            raw[1][n-m], raw[2][n-m] = w*plus[m], w*minus[m]
    squarefree = [0,1]
    for j in range(2,n+1):
        p = least[j]
        squarefree.append(squarefree[j//(p*p)] if (j//p) % p == 0 else p*squarefree[j//p])
    cutoff = isqrt(isqrt(n**3))
    sparse = [squarefree[abs(2*j-n)] <= cutoff for j in range(n+1)]
    ratios = []
    for w in raw:
        u = sum(w[n-m] for m in range(2,n) if margin[m])
        total = sum(v*w[n-m] for m,v in enumerate(margin))
        ratios.append((3-total/u)/4)
    assert abs(ratios[1]-1) < 1e-10 and abs(ratios[2]+1) < 1e-10
    tables = {}
    integrated = [[0.]*3 for _ in raw]
    integral_diff = 0.
    for p in primes:
        squares = {k*k % p for k in range(1,p)}
        f = [0 if t in (0,n%p) or (2*t-n)%p == 0
             else 1 if (2*t-n)%p in squares else -1 for t in range(p)]
        assert sum(f) == 0 and sum(v*v for v in f) == p-3
        tables[p] = f
        mode = [f[k % p] for k in range(n+1)]
        # Reconstruct from signed squarefree parts and subtract the two endpoint classes.
        for w in [margin, *raw]:
            signed = 0.
            for k,v in enumerate(w):
                diff = 2*k-n
                if diff:
                    d = squarefree[abs(diff)]
                    if isqrt(abs(diff)//d) % p:
                        signed += (1 if diff > 0 else -1)*jacobi(d,p)*v
            signed -= jacobi(n,p)*(sum(w[n%p::p])-sum(w[0::p]))
            assert abs(signed-sum(a*b for a,b in zip(w,mode))) < 1e-8*n
        half = 1/(2*p*root)
        steps = 16
        fine = [[0.]*3 for _ in raw]
        coarse = [[0.]*3 for _ in raw]
        active = [[(j,v,mode[j],sparse[j]) for j,v in enumerate(w) if v]
                  for w in [margin, *raw]]
        for i in range(steps+1):
            beta = i*half/steps
            phase = [exp(2j*pi*(j-n/2)*beta) for j in range(n+1)]
            arrays, modes, high = [], [], []
            for support in active:
                residues = [0j]*p
                partial = 0j
                for j,v,sign,low in support:
                    z = phase[j]*v
                    residues[j%p] += z
                    if not low:
                        partial += sign*z
                mean = sum(residues[1:])/(p-1)
                centered = [0j]+[z-mean for z in residues[1:]]
                arrays.append(centered)
                modes.append(sum(z*s for z,s in zip(centered,f)))
                high.append(partial)
            v = arrays[0]
            for idx,u in enumerate(arrays[1:],1):
                reflected = [v[(n-t)%p] for t in range(p)]
                full = p*sum(x*y for x,y in zip(u,reflected))
                rank = -p/(p-3)*modes[0]*modes[idx]
                large = -p/(p-3)*high[0]*high[idx]
                orthogonal = sum((u[t]-modes[idx]*f[t]/(p-3))*
                                 (reflected[t]+modes[0]*f[t]/(p-3)) for t in range(p))
                assert abs(full-rank-p*orthogonal) < 1e-7*max(1,abs(full))
                for j,z in enumerate([full,rank,large]):
                    for skip,acc in ((1,fine),(2,coarse)):
                        if i%skip == 0:
                            coeff = 1 if i in (0,steps) else 4 if (i//skip)%2 else 2
                            acc[idx-1][j] += z.real*coeff*(2*half*skip/(3*steps))
        for i in range(3):
            for j in range(3):
                integral_diff = max(integral_diff,abs(fine[i][j]-coarse[i][j]))
                integrated[i][j] += fine[i][j]
    max_gram = [0.]*3
    for idx,p in enumerate(primes):
        for q in primes[:idx]:
            modulus = p*q
            f1, f2 = tables[p], tables[q]
            gram = [0.]*3
            for j in range(n+1):
                product = f1[j%p]*f2[j%q]
                off_endpoints = gcd(j*(j-n),modulus) == 1
                assert product == (jacobi(2*j-n,modulus) if off_endpoints else 0)
                for k,w in enumerate(raw):
                    gram[k] += product*w[j]
            for k,w in enumerate(raw):
                max_gram[k] = max(max_gram[k],abs(gram[k])/sum(w))
    return dict(n=n,primes=primes,kernel_cutoff=cutoff,integrals_full_rank_large=integrated,
                max_offdiagonal_gram_over_input_mass=max_gram,issue_ratios=ratios,
                max_cell_quadrature_difference=integral_diff)


if __name__ == '__main__':
    for n in map(int,sys.argv[1:] or (4096,16384,30030)):
        print(json.dumps(experiment(n)),flush=True)
