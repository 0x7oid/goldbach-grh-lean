"""Evaluate the signed rough margin over every unit multiplier at one even target."""
from math import fsum, gcd, log
from argparse import ArgumentParser
import json

from check_rough_balanced_convolution import transform
from check_cofactor_switch_matching import least_factors
from check_rough_local_windows import rough_type


def arrays(n):
    least=least_factors(n)
    lam=[0.]*n
    for p in range(2,n):
        if least[p]==p and n%p:
            j=p
            while j<n:
                lam[j]=log(p)
                j*=p
    kinds=[rough_type(m,n,least) if gcd(m,n)==1 else 0 for m in range(n)]
    controls=[[0.,0.] for _ in range(2)]
    for m,kind in enumerate(kinds):
        if kind:
            p=least[m]
            v=(p-1)/(p-2)
            q=m//p
            if q!=1 and q!=p:
                v*=(q-1)/(q-2)
            i=int(kind==1)
            controls[i][0]+=2*v
            controls[i][1]+=-2*kind*v
    assert controls[0][0]==controls[0][1] and controls[1][0]==-controls[1][1]
    return lam,kinds,[b/u if u else None for u,b in controls]


def cyclic_layers(n):
    if n>=8 and n & (n-1)==0:
        L=n//4
        pos=[1]
        for _ in range(1,L):
            pos.append(5*pos[-1]%n)
        return [pos, [(-v)%n for v in pos]]
    p=n//2
    if p>2 and p==least_factors(p)[p] and not ((p-1)&(p-2)):
        gen=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
        pos=[]
        y=1
        for _ in range(p-1):
            pos.append(y if y%2 else y+p)
            y=y*gen%p
        return [pos]
    return None


def experiment(n):
    if n<10 or n%2:
        raise ValueError("need an even target of at least ten")
    lam,kinds,controls=arrays(n)
    units=[x for x in range(1,n) if gcd(x,n)==1]
    N=len(units)
    prime=[m for m in units if kinds[m]==1]
    semi=[m for m in units if kinds[m]==-1]
    def direct(t,A):
        return fsum(lam[t*m%n] for m in A)
    layers=cyclic_layers(n)
    if layers:
        assert set(v for ls in layers for v in ls)==set(units)
        fl=[transform([lam[x] for x in g]) for g in layers]
        def values(kind):
            fa=[transform([kinds[x]==kind for x in g]) for g in layers]
            amounts={}
            norm=0.
            for s,grp in enumerate(layers):
                spec=[sum(f[j].conjugate()*fl[(i+s)%len(layers)][j]
                          for i,f in enumerate(fa)) for j in range(len(grp))]
                norm+=sum(abs(z)**2 for z in spec)/len(grp)
                vals=transform(spec,inverse=True)
                assert max(abs(z.imag) for z in vals)<1e-7*n
                amounts.update({t:z.real for t,z in zip(grp,vals)})
            assert abs(norm-fsum(v*v for v in amounts.values()))<1e-7*norm
            return amounts
        P,S=values(1),values(-1)
    else:
        if n>10000:
            raise ValueError("use small general moduli or a supported cyclic decomposition")
        P={t:direct(t,prime) for t in units}
        S={t:direct(t,semi) for t in units}
    for t in (1,n-1,units[N//3],units[N//2]):
        assert abs(P[t]-direct(t,prime))<1e-7*n and abs(S[t]-direct(t,semi))<1e-7*n
    meanp,means=[len(A)*fsum(lam)/N for A in (prime,semi)]
    assert abs(fsum(P.values())/N-meanp)<1e-7*n and abs(fsum(S.values())/N-means)<1e-7*n
    ratio=lambda t:(S[t]-P[t])/(S[t]+P[t]) if S[t]+P[t]>1e-7 else None
    bad=[t for t in units if 7*P[t]+1e-7<S[t]]
    margin_mean=7*meanp-means
    dist=fsum((7*P[t]-S[t]-margin_mean)**2 for t in units)
    deficits=[max(0.,1-(7*P[t]-S[t])/margin_mean) for t in units]
    return dict(n=n,units=N,model_means=[meanp,means],issue_ratios=[ratio(n-1)]+controls,
                at_identity=ratio(1),worst_ratio=max(ratio(t) for t in units if ratio(t)!=None),
                bad_count=len(bad),first_bad=bad[:6],margin_second_moment_in_mean_units=dist/margin_mean**2,
                identity_contribution=(7*P[1]-S[1]-margin_mean)**2/margin_mean**2,
                negative_moments=[fsum(v**k for v in deficits) for k in (2,4,6)],
                reflection_deficit=max(0.,1-(7*P[n-1]-S[n-1])/margin_mean))


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("targets",type=int,nargs="+")
    args=parser.parse_args()
    for n in args.targets:
        print(json.dumps(experiment(n)),flush=True)
