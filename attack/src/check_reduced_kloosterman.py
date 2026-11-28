"""Compare original and reduced reciprocal phases, bilinear energy and three weights."""
from cmath import exp
from math import gcd, pi, sqrt
from check_clipped_cofactor_rows import coefficients


def root(residue, modulus):
    return exp(2j*pi*(residue % modulus)/modulus)


def check(n, D, U, V, H, R):
    fs = coefficients(max(2*D, 4*U*V))
    signed = [0j, 0j, 0j]
    component = [0j, 0j, 0j]
    peak = drops = 0
    for h in range(1, H+1):
        residues = {}
        for q in range(D+1, 2*D+1):
            g = gcd(q, n*h)
            if g < R:
                continue
            s = q//g
            c = n*h//g
            assert gcd(c,s) == 1
            assert (g,s) not in residues
            residues[g,s] = q
            assert n*h % g == 0 and s <= 2*D//R
            drops += 1
            for i,f in enumerate(fs):
                bins_u, bins_v = [0]*s, [0]*s
                us = [u for u in range(U+1,2*U+1) if gcd(u,q)==1]
                vs = [v for v in range(V+1,2*V+1) if gcd(v,q)==1]
                for u in us:
                    bins_u[c*pow(u,-1,s)%s] += f[u]
                for v in vs:
                    bins_v[pow(v,-1,s)] += f[v]
                direct = whole = 0j
                for u in us:
                    for v in vs:
                        phase = root(n*h*pow(u*v,-1,q), q)
                        assert abs(phase-root(c*pow(u,-1,s)*pow(v,-1,s),s)) < 1e-10
                        direct += f[u]*f[v]*phase
                        whole += f[u*v]*phase
                grouped=sum(a*b*root(x*y,s) for x,a in enumerate(bins_u) if a
                            for y,b in enumerate(bins_v) if b)
                assert abs(grouped-direct)<1e-8
                budget=s*sum(a*a for a in bins_u)*sum(b*b for b in bins_v)
                assert abs(direct)**2 <= budget+1e-7
                if budget:
                    peak=max(peak,abs(direct)/sqrt(budget))
                signed[i] += f[q]*whole
                component[i] += f[q]*direct
    print(n,D,U,V,H,R,drops,round(peak,5),*[round(abs(z),4) for z in signed],
          *[round(abs(z),4) for z in component])


if __name__ == '__main__':
    for args in ((1024,48,4,12,3,4),(2020,64,7,10,4,6),
                 (4096,112,8,16,6,8),(12000,220,12,20,8,10)):
        check(*args)
