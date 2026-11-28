"""Test the low Fourier shell of the sharp count and the amplifier cutoffs."""
from cmath import exp
from fractions import Fraction as F
from math import gcd, pi
from check_clipped_cofactor_rows import coefficients


def exponents(t, ell, theta):
    return ((3*t+1)/2-F(3,5), (t-ell)/2, 3*(t-ell)/4,
            t+ell-F(3,20)+max(0,1+t-8*ell)/16
            +theta*max(0,F(3,5)-7*ell)/2)


def test_exponents():
    for theta,cutoff in ((F(7,64),F(7,151)), (F(0),F(7,125))):
        for t in [F(0), cutoff/2, cutoff-F(1,100000)]:
            ell=t+(cutoff-t)/4
            assert max(exponents(t,ell,theta))<0
        assert max(exponents(cutoff,cutoff,theta))==0
        assert exponents(F(1,5),F(1,5),theta)[0]==F(1,5)
        print('threshold',theta,cutoff)


def sample(n, M, Y):
    models=coefficients(2*M)
    sharp=[0j]*3
    main=[0j]*3
    majorant=[0.]*3
    for m in range(M+1,2*M+1):
        length=(n+m-1)//m
        for q in range(M+1,2*M+1):
            if gcd(m,q)>1:
                continue
            pos=n*pow(m,-1,q)%q
            for h in range(1,Y+1):
                phase=exp(2j*pi*((pos*h)%q)/q)
                kernel=sum(exp(-2j*pi*h*t/q) for t in range(length))/q
                approx=n/(m*q)
                bound=1/q+pi*h*length*(length-1)/q**2
                assert abs(kernel-approx)<=bound+1e-12
                for i,f in enumerate(models):
                    w=f[q]*f[m]
                    sharp[i]+=w*phase*kernel
                    main[i]+=w*phase*approx
                    majorant[i]+=abs(w)*bound
    for x,y,b in zip(sharp,main,majorant):
        assert abs(x-y)<=b+1e-7
    print(n, M, Y, *[round(2*z.real/n,7) for z in sharp],
          *[round(2*z.real/n,7) for z in main])


if __name__=='__main__':
    test_exponents()
    for args in ((256,28,2),(1024,64,2),(2048,96,3),(4096,144,3)):
        sample(*args)
