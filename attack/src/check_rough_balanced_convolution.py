"""Check the cube-root-rough issue detector and a centered semiprime convolution."""
from bisect import bisect_left, bisect_right
from cmath import exp
from math import gcd, isqrt, log, pi
from statistics import median
import json
import sys

from check_cofactor_folded_band import detector


def transform(seq, inverse=False):
    a = list(seq)
    n = len(a)
    j = 0
    for i in range(1,n):
        bit = n//2
        while j & bit:
            j ^= bit
            bit //= 2
        j ^= bit
        if i<j:
            a[i],a[j] = a[j],a[i]
    size = 2
    while size<=n:
        half = size//2
        roots = [exp((2j if inverse else -2j)*pi*k/size) for k in range(half)]
        for base in range(0,n,size):
            for k,root in enumerate(roots):
                i=base+k
                left,right=a[i],root*a[i+half]
                a[i],a[i+half]=left+right,left-right
        size *= 2
    return [v/n for v in a] if inverse else a


def experiment(x):
    if x<8 or x%2:
        raise ValueError('expected an even lower endpoint of at least eight')
    limit = 2*x
    least = list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if least[p]==p:
            for m in range(p*p,limit+1,p):
                if least[m]==m:
                    least[m]=p
    mangoldt = [0.0]*(limit+1)
    odds = []
    for p in range(2,limit+1):
        if least[p]!=p:
            continue
        power=p
        while power<=limit:
            mangoldt[power]=log(p)
            if p%2:
                odds.append((power,p,log(p)))
            power *= p
    odds.sort()
    powers = [v for v,_,_ in odds]
    primes,semis = [0.0]*limit,[0.0]*limit
    for m in range(3,limit,2):
        r=least[m]
        stop=min(limit-1,r**3-1)
        if stop<x or stop<=m:
            continue
        if r==m:
            dest=primes
        else:
            assert least[m//r]==m//r
            dest=semis
        for v,p,weight in odds[bisect_left(powers,max(1,x-m)):bisect_right(powers,stop-m)]:
            if m%p:
                dest[m+v]+=weight
    ratios = {n:(semis[n]-primes[n])/(semis[n]+primes[n]) for n in range(x,limit,2) if semis[n]+primes[n]>0}
    test_targets = {min(ratios,key=ratios.get),max(ratios,key=ratios.get),x,limit-2}
    for n in test_targets:
        obs=detector(n)
        assert obs[0] is not None and abs(ratios[n]-obs[0])<1e-9
        assert all(v is None or v==s for v,s in zip(obs[1:],(1,-1)))
    size=1<<(2*limit+1).bit_length()
    A=transform(mangoldt+[0.0]*(size-limit-1))
    results=[]
    for cube in (x,2*x):
        g=[0.0]*size
        for m in range(2,limit+1):
            r=least[m]
            if r**3<=cube:
                continue
            if m==r and m**3>cube**2:
                g[m]=-log(3*log(m)/log(cube)-1)
            elif r!=m and least[m//r]==m//r:
                g[m]=1.0
        G=transform(g)
        signal=transform([a*b for a,b in zip(A,G)],inverse=True)
        for n in test_targets:
            direct=sum(mangoldt[n-m]*g[m] for m in range(2,n))
            assert abs(signal[n].real-direct)<1e-7*max(1,abs(direct))
        diagonal=sum(a*b for a,b in zip(mangoldt,g))
        inner=sum(a*b.conjugate() for a,b in zip(A,G))/size
        absolute=sum(abs(a*b) for a,b in zip(A,G))/size
        assert abs(diagonal-inner)<1e-7*max(1,abs(diagonal)) and absolute>=abs(diagonal)-1e-8
        results.append(dict(cube=cube,diagonal_over_x=diagonal/x,fourier_abs_over_x=absolute/x))
    return dict(x=x,positive_targets=len(ratios),min_ratio=min(ratios.values()),median_ratio=median(ratios.values()),
                max_ratio=max(ratios.values()),max_at=max(ratios,key=ratios.get),frozen=results)


if __name__=='__main__':
    for x in map(int,sys.argv[1:] or (1024,4096,16384)):
        print(json.dumps(experiment(x)),flush=True)
