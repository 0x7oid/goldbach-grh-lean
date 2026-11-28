"""Check the coupled amplifier exponents and sharp counts in both orientations."""
from cmath import exp
from fractions import Fraction as F
from math import gcd, pi
from check_clipped_cofactor_rows import coefficients


def thresholds(a,b):
    return ((a+b-1)/3, (3*b-2*a)/8, (7*b-3*a-1)/25, b/9)


def exponents(a,b,t,L):
    return (1+3*t-a-b, t+a-b-L, 2*t+a/2-b-L/2, 3*(t-L)/2,
            2*t-a+b/2+2*L+max(0,1+t+3*a-3*b-8*L,6*a-4*b-14*L)/8)


def test_geometry():
    cutoff=F(11,250)
    for j in range(60,101):
        a=F(j,100)
        for k in range(60,j+1):
            b=F(k,100)
            end=min(thresholds(a,b))
            if end<=0:
                continue
            for t in (F(0), end/2, end-F(1,100000)):
                base=t+a-b
                hi=min((a-b/2-2*t)/2, (5*a-b-1-17*t)/8, a-8*t)
                assert hi>base and max(exponents(a,b,t,(base+hi)/2))<0
            assert max(exponents(a,b,end,end+a-b))==0
            if 2*a+b<=2:
                assert end>=cutoff
    assert min(thresholds(F(7,10),F(3,5)))==cutoff
    assert min(thresholds(F(3,5),F(3,5)))==F(7,125)
    print('kite',cutoff,'balanced',F(7,125))


def original(n,D,E,Y):
    weights=coefficients(2*max(D,E))
    sharp=[0j]*3
    simple=[0j]*3
    for q in range(D+1,2*D+1):
        for m in range(E+1,2*E+1):
            if gcd(q,m)>1:
                continue
            j=(n+m-1)//m
            u=pow(m,-1,q)
            v=pow(q,-1,m)
            for h in range(1,Y+1):
                phase=exp(2j*pi*(n*h*u%q)/q)
                reverse=exp(-2j*pi*(n*h*v%m)/m)*exp(2j*pi*n*h/(m*q))
                assert abs(phase-reverse)<1e-10
                K=sum(exp(-2j*pi*h*i/q) for i in range(j))/q
                approx=n/(q*m)
                assert abs(K-approx)<=1/q+pi*h*j*(j-1)/q**2+1e-10
                for k,w in enumerate(weights):
                    sharp[k]+=w[q]*w[m]*phase*K
                    simple[k]+=w[q]*w[m]*phase*approx
    print(n,D,E,Y,*[round(2*z.real/n,7) for z in sharp],
          *[round(2*z.real/n,7) for z in simple])


if __name__=='__main__':
    test_geometry()
    for n,D,E,Y in ((256,28,48,2),(1024,64,128,2),(2048,95,170,3)):
        original(n,D,E,Y)
        original(n,E,D,Y)
