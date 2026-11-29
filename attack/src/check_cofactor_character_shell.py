"""Resolve the complete sharp upper shell for two distinct prime denominators."""
import json
import sys
from cmath import exp
from math import gcd, isqrt, log, pi, sin

from check_clipped_cofactor_rows import coefficients
from check_cofactor_folded_band import detector, frequency_kernel
from check_parity_core_switch import iroot


def primitive_root(p):
    order = p-1
    factors = []
    left = order
    for j in range(2,isqrt(order)+1):
        if left%j==0:
            factors.append(j)
            while left%j==0:
                left //= j
    if left>1:
        factors.append(left)
    return next(g for g in range(2,p) if all(pow(g,order//j,p)!=1 for j in factors))


def spectra(p,B,w):
    g = primitive_root(p)
    m = p-1
    units = [pow(g,i,p) for i in range(m)]
    logs = {r:i for i,r in enumerate(units)}
    roots = [exp(2j*pi*i/m) for i in range(m)]
    additive = [exp(2j*pi*i/p) for i in range(p)]
    values = [0.0]*m
    for a in range(B,2*B):
        if a!=p:
            values[logs[a%p]] = w[a]*log(a)
    coeff = [sum(x*roots[-(i*k)%m] for i,x in enumerate(values))/m for k in range(m)]
    assert abs(sum(abs(z)**2 for z in coeff)-sum(x*x for x in values)/m)<1e-7
    gauss = [sum(additive[r]*roots[-(i*k)%m] for i,r in enumerate(units)) for k in range(m)]
    spec = [[0j]*p for _ in range(3)]  # principal, quadratic, and nonreal characters
    spec[0][0] = m*coeff[0]
    for j,r in enumerate(units):
        direct = sum(x*additive[(r*units[-i])%p] for i,x in enumerate(values))
        spec[0][r] = -coeff[0]
        spec[1][r] = coeff[m//2]*gauss[m//2]*((-1)**j)
        spec[2][r] = sum(coeff[k]*gauss[k]*roots[(j*k)%m] for k in range(1,m) if k!=m//2)
        assert abs(sum(s[r] for s in spec)-direct)<1e-7*max(1,abs(direct))
    spectrum = sorted((abs(c)**2 for c in coeff[1:]),reverse=True)
    k = iroot(B,3)
    return spec,sum(spectrum[:k])/sum(spectrum)


def experiment(n):
    if n<64 or n%2:
        raise ValueError('expected an even target of at least 64')
    B = iroot(n**3,5)
    X = n//(4*B)
    H = iroot(n**4,5)
    lo = H//2+1
    primes = [p for p in range((9*B+4)//5,2*B) if n%p and all(p%j for j in range(2,isqrt(p)+1))]
    if len(primes)<2:
        raise ValueError('choose a box containing two eligible primes')
    models = coefficients(2*B)
    transforms = {p:[spectra(p,B,w) for w in models] for p in primes}
    entries = {p:[(a,n*pow(a,-1,p)%p,[w[a]*log(a) for w in models]) for a in range(B,2*B) if a!=p] for p in primes}
    det_cut, gcd_cut = iroot(n**3,10),iroot(n,10)
    sectors = ('pp','pq','pc','qq','qc','cc')
    totals = [{s:0.0 for s in (*sectors,'physical','outside','cut_removed','cut_absolute','uncut','cut','primitive_cc')} for _ in models]
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            Q = p*q
            p_inv, q_inv = pow(p,-1,q),pow(q,-1,p)
            factor = 2*log(p)*log(q)  # two distinct ordered orientations
            kernel = frequency_kernel(Q,lo,H,X)
            full = [0.0]*3
            for a,rp,wa in entries[p]:
                for c,rq,wc in entries[q]:
                    r = rp+p*((rq-rp)*p_inv%q)
                    physical = 1<=r<=X
                    removed = a==c or abs(a*q-p*c)<=det_cut or gcd(a,c)>gcd_cut
                    for idx,tot in enumerate(totals):
                        term = factor*wa[idx]*wc[idx]*kernel[r]
                        full[idx] += term
                        tot['physical' if physical else 'outside'] += term
                        if removed:
                            tot['cut_removed'] += term
                            tot['cut_absolute'] += abs(term)
                        else:
                            tot['cut'] += term
            spectral = [0.0]*3
            for h in range(lo,H+1):
                vp,vq = n*h*q_inv%p,n*h*p_inv%q
                angle = pi*h/Q
                sharp = (2*factor/Q)*exp(-1j*(X+1)*angle)*sin(X*angle)/sin(angle)
                for idx,tot in enumerate(totals):
                    u = [row[vp] for row in transforms[p][idx][0]]
                    v = [row[vq] for row in transforms[q][idx][0]]
                    terms = [u[0]*v[0],u[0]*v[1]+u[1]*v[0],u[0]*v[2]+u[2]*v[0],
                             u[1]*v[1],u[1]*v[2]+u[2]*v[1],u[2]*v[2]]
                    for s,value in zip(sectors,terms):
                        z = (sharp*value).real
                        tot[s] += z
                        spectral[idx] += z
                        if s=='cc' and vp and vq:
                            tot['primitive_cc'] += z
            for idx,tot in enumerate(totals):
                assert abs(spectral[idx]-full[idx]) < 1e-6*max(1,abs(full[idx]))
                tot['uncut'] += full[idx]
    for tot in totals:
        assert abs(tot['cut']+tot['cut_removed']-tot['uncut']) < 1e-6*max(1,abs(tot['uncut']))
    return dict(n=n,B=B,X=X,H=H,primes=len(primes),scale=B*B*X,
                top_fraction=[sum(transforms[p][i][1] for p in primes)/len(primes) for i in range(3)],
                shell=[{k:v/(B*B*X) for k,v in t.items()} for t in totals],rough_ratios=detector(n))


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or (510,2048,3000,4096,6000,8192,12000)):
        print(json.dumps(experiment(n)),flush=True)
