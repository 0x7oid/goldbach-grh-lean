"""Resolve critical prime-modulus cells of the actual one-sided margin."""
from argparse import ArgumentParser
from cmath import exp
from math import gcd, isqrt, log, pi, sin, sqrt
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_switch_matching import least_factors
from check_cofactor_character_shell import primitive_root
from check_rough_balanced_convolution import transform


def local_prime_table(n, p):
    """Test a local, positive prime table and its own multiplicative convolution."""
    squares = {i*i%p for i in range(1,p)}
    f = [0 if t in (0,n%p) or (2*t-n)%p==0 else
         1 if (2*t-n)%p in squares else -1 for t in range(p)]
    assert sum(f)==0 and sum(v*v for v in f)==p-3
    assert all(f[(n-t)%p] == -v for t,v in enumerate(f))
    generator = primitive_root(p)
    units = [pow(generator,j,p) for j in range(p-1)]
    roots = [exp(2j*pi*k/(p-1)) for k in range(p-1)]
    twists = [abs(sum(f[t]*roots[(k*j)%(p-1)] for j,t in enumerate(units))) for k in range(1,p-1)]
    assert max(twists) <= sqrt(p)+1+1e-8
    perturb = sqrt(p*log(n)/n)
    W = [0.] + [(1+perturb*v)/(p-1) for v in f[1:]]
    assert min(W)>=0 and abs(sum(W)-1)<1e-10
    product = [0.]*p
    for u in units:
        for v in units:
            product[(u*v)%p] += W[u]*W[v]
    assert abs(sum(product)-1)<1e-9
    L = [n*w for w in W]
    D = [n*(7*w-log(2)*s)/log(n) for w,s in zip(W,product)]
    lm,dm = sum(L)/(p-1),sum(D)/(p-1)
    U = [0.] + [v-lm for v in L[1:]]
    V = [0.] + [v-dm for v in D[1:]]
    cov = p*sum(u*V[(n-i)%p] for i,u in enumerate(U))
    base = 7*p*(p-3)/(p-1)**2
    assert abs(cov/(n*p)+base)<=log(2)*perturb*base/7+1e-8
    return dict(p=p,scaled_covariance=cov/(n*p),max_character_twist=max(twists))


def experiment(n):
    if n < 512 or n%2:
        raise ValueError("expected an even target of at least 512")
    least = least_factors(n)
    mu, plus, minus = coefficients(n)
    root = isqrt(n-1)+1
    denominators = [p for p in range((root+1)//2,root+1) if least[p]==p]
    margin = [0.]*(n+1)
    lam = [0.]*(n+1)
    models = [[0.]*(n+1) for _ in range(2)]
    for m in range(2,n+1):
        p = least[m]
        if p == m and n%p:
            v = p
            while v <= n:
                lam[v] = log(p)
                v *= p
        if p**3>n:
            margin[m] = 7. if m==p else -1.
        if m<n and gcd(m,n)==1:
            w, rest = 1., m
            while rest>1:
                p = least[rest]
                w *= (p-1)/(p-2)
                while rest%p==0:
                    rest //= p
            models[0][n-m], models[1][n-m] = w*plus[m], w*minus[m]
    size = 1<<(2*n).bit_length()
    margin_ft = transform(margin+[0.]*(size-n-1))
    data = []
    for idx,raw in enumerate([lam]+models):
        actual = sum(v*raw[n-m] for m,v in enumerate(margin))
        unsigned = sum(raw[n-m] for m,v in enumerate(margin) if v)
        if idx:
            assert abs(actual-(-1 if idx==1 else 7)*unsigned)<1e-8*max(unsigned,1)
        ft = transform(raw+[0.]*(size-n-1))
        convolution = transform([a*b for a,b in zip(ft,margin_ft)],inverse=True)
        assert abs(convolution[n]-actual)<1e-7*max(1,abs(actual))
        sums = [0.]*3
        signs = [0,0]
        absolute = 0.
        for p in denominators:
            half = 1/(2*p*root)
            steps = 24
            integrated = [0.]*3
            for j in range(steps+1):
                # Conjugation accounts for the negative half of the arc.
                beta = half*j/steps
                phase, step = 1.+0j, exp(2j*pi*beta)
                L, D = [0j]*p, [0j]*p
                for k,(l,d) in enumerate(zip(raw,margin)):
                    i = k%p
                    L[i] += l*phase
                    D[i] += d*phase
                    phase *= step
                lm, dm = sum(L[1:])/(p-1), sum(D[1:])/(p-1)
                L0, D0 = L[0]-lm, D[0]-dm
                L = [0j]+[v-lm for v in L[1:]]
                D = [0j]+[v-dm for v in D[1:]]
                phase_n = exp(-2j*pi*n*beta)
                ram = p-1 if n%p==0 else -1
                pieces = (ram*L0*D0, p*(L0*D[n%p]+D0*L[n%p]),
                          p*sum(L[t]*D[(n-t)%p] for t in range(p)))
                coef = 1 if j in (0,steps) else 2 if j%2==0 else 4
                for i,v in enumerate(pieces):
                    integrated[i] += coef*(phase_n*v).real
            main,cross,cov = [v*(2*half/(3*steps)) for v in integrated]
            exact = 0.
            for k,value in enumerate(convolution[:2*n+1]):
                h = k-n
                sinc = 2*half if h==0 else sin(2*pi*h*half)/(pi*h)
                exact += value.real*(p-1 if h%p==0 else -1)*sinc
            assert abs(exact-main-cross-cov)<2e-5*max(1,abs(exact),abs(cov))
            for i,v in enumerate((main,cross,cov)):
                sums[i] += v
            absolute += abs(cov)
            signs[cov>0] += 1
        data.append(dict(margin=actual,unsigned=unsigned,ratio=(3-actual/unsigned)/4,
                         scalar=sums[0],cross=sums[1],covariance=sums[2],
                         abs_covariance=absolute,sign_counts=signs))
    local = [local_prime_table(n,p) for p in denominators if p%4==3 and n%p]
    return dict(n=n,moduli=denominators,rows=data,local_tables=local)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('targets',nargs='*',type=int,default=[1024,4096,8192,16384,30030])
    for n in parser.parse_args().targets:
        print(json.dumps(experiment(n)),flush=True)
