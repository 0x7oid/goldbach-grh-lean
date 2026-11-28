"""Check the empty reciprocal bands and the isolated prime-factor term."""
from math import gcd, isqrt, log
from check_clipped_cofactor_rows import coefficients


def primes_to(n):
    sieve=bytearray(b'\1')*(n+1)
    sieve[:2]=b'\0\0'
    for k in range(2,isqrt(n)+1):
        if sieve[k]:
            sieve[k*k::k]=b'\0'*((n-k*k)//k+1)
    return sieve


def check(n,h):
    lo,hi=n//(h+1)+1,(n-1)//h
    model=coefficients(hi)
    prime=primes_to(hi)
    ps=[p for p in range(lo,hi+1) if prime[p]]
    for a in range(lo,hi+1):
        for x in range(0,n,a):
            v=n-x
            assert all(v%b for b in range(lo,hi+1))
    xi=[sum(f[p]*log(p)/p for p in ps)**2 -
        sum((f[p]*log(p)/p)**2 for p in ps) for f in model]
    for i,f in enumerate(model):
        direct=sum(-f[a]*f[b]*log(a)*log(b)/(a*b)
                   for a in ps for b in ps if gcd(a,b)==1)
        assert abs(direct+xi[i])<1e-10
    assert abs(xi[2]-4*xi[0])<1e-10 and xi[1]==0
    print(n,h,lo,hi,len(ps),*[round(-v,7) for v in xi])


if __name__=='__main__':
    for n,h in ((512,1),(512,3),(2048,2),(4096,6),(6000,9)):
        check(n,h)
    for n in (10000,100000,1000000):
        primes=primes_to(n)
        for h in (1,2,5):
            weights=[log(p)/p for p in range(n//(h+1)+1,(n-1)//h+1) if primes[p]]
            print('asymptotic',n,h, round(sum(weights)**2-sum(x*x for x in weights),7),
                  round(log(1+1/h)**2,7))
