"""Check cofactor spacing when the two right remainders share a divisor."""
from collections import defaultdict
from math import gcd
from check_clipped_cofactor_rows import coefficients


def test(n,D,E,R):
    fs=coefficients(2*E)
    cnt=chosen=max_g=0
    totals=[0,0,0]
    for x in range(D+1,2*D+1):
        by_a=defaultdict(list)
        K=n//x
        for a in range(1,K+1):
            row=n-a*x
            for b in range(1,(row-1)//E+1):
                y,r=divmod(row,b)
                if not r and E<y<=2*E:
                    by_a[a].append((b,y))
        for a,hits in by_a.items():
            codes=defaultdict(set)
            for c,hits2 in by_a.items():
                if c<=a:
                    continue
                g=gcd(n-a*x,n-c*x)
                step=g//gcd(g,x)
                assert gcd(x,n)%gcd(g,x)==0
                assert (c-a)%step==0
                idx=(c-a)//step
                assert 0<idx<=K//step and idx not in codes[g]
                codes[g].add(idx)
                cnt+=len(hits)*len(hits2)
                max_g=max(max_g,g)
                if g>=R:
                    chosen+=len(hits)*len(hits2)
                    for b,y in hits:
                        for d,z in hits2:
                            assert g%gcd(y,z)==0 and g%gcd(b,z)==0
                            for i,f in enumerate(fs):
                                totals[i]+=f[y]*f[z]
    print(n,D,E,R,cnt,chosen,max_g,*totals)


if __name__=='__main__':
    for args in ((2020,100,201,16),(4096,150,150,24),
                 (12000,500,700,100),(10000,250,250,40)):
        test(*args)
