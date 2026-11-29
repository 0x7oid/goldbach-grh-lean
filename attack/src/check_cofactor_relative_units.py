"""Check the all-target relative-unit pairing and the common character across shifts."""
from argparse import ArgumentParser
from array import array
from collections import defaultdict
from math import fsum, gcd, isqrt, log, sqrt
import json

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors


def divisors(n):
    small = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return small + [n//d for d in reversed(small) if d*d != n]


def row_data(n, M, X, g, j, weights):
    rows = defaultdict(list)
    for c in range((37*M+19)//20, (39*M+19)//20):
        if weights[0][c] == 0:
            continue
        for a in range(M+(c-M)%j, (11*M+9)//10, j):
            k = (c-a)//j
            if weights[0][a] == 0 or not X <= g*k <= 2*X:
                continue
            t = gcd(k,c)
            if (n//g)%t == 0:
                rows[t].append((a//t,c//t,k//t,tuple(w[a]*w[c]*log(a)*log(c) for w in weights)))
    return rows


def ray_table(rows, opposite, modulus, right, n, scale):
    counts, values = defaultdict(int), {}
    for a,c,k,weights in rows:
        if gcd(a*c*k,opposite)>1 or gcd(a*c*k,modulus)>1:
            continue
        if right and n % (scale*k)==0:
            continue
        z = -k*pow(c,-1,modulus) % modulus
        counts[z] += 1
        if z not in values:
            values[z] = [0.]*3
        for i,v in enumerate(weights):
            values[z][i] += v
    return counts, values


def ordinary_lines(n,M,X,weights):
    count = 0
    signed = [0.]*3
    for r in range(X, 2*X+1):
        if n%r == 0:
            continue
        for k in range(X, 2*X+1):
            g = gcd(r,k)
            if n%g:
                continue
            mod = k//g
            a0 = n//g*pow(r//g,-1,mod) % mod
            low, high = [], []
            for a in range(M+(a0-M)%mod, 2*M, mod):
                b = (n-r*a)//k
                if not M<=b<2*M or gcd(a,b)!=1 or not (weights[0][a] and weights[0][b]):
                    continue
                if 10*a<11*M and 37*M<=20*b<39*M:
                    low.append((a,b))
                if 37*M<=20*a<39*M and 10*b<11*M:
                    high.append((a,b))
            for a,b in low:
                for c,d in high:
                    j = (c-a)//mod
                    if 12*M*M<=5*j*(n//g)<=13*M*M:
                        assert b-d == r//g*j and b*c-a*d == j*(n//g)
                        count += 1
                        for i,w in enumerate(weights):
                            signed[i] += w[a]*w[b]*w[c]*w[d]*log(a)*log(b)*log(c)*log(d)
    return count, signed


def box(n):
    M = iroot(n**3,5)
    X = n//(4*M)
    w = coefficients(2*M)
    signed = [0.]*3
    total = split = repeated = max_mult = 0
    for g in divisors(n):
        if g>2*X:
            break
        N = n//g
        for j in range((12*M*M+5*N-1)//(5*N), 13*M*M//(5*N)+1):
            rows = row_data(n,M,X,g,j,w)
            for t in rows:
                for u in rows:
                    if gcd(t,u)>1 or N%(t*u):
                        continue
                    m = N//(t*u)
                    cnt, left = ray_table(rows[t],u,m,False,n,g*t)
                    cnt2, right = ray_table(rows[u],t,m,True,n,g*u)
                    if cnt:
                        max_mult = max(max_mult,max(cnt.values()))
                    for z,W in left.items():
                        assert gcd(1+j*z,m)==1
                        inv = -z*pow(1+j*z,-1,m)%m
                        if inv not in right:
                            continue
                        assert (z+inv+j*z*inv)%m==0
                        num = cnt[z]*cnt2[inv]
                        total += num
                        if t*u>1 or g>1:
                            split += num
                        if num>1:
                            repeated += num
                        for i,v in enumerate(W):
                            signed[i] += v*right[inv][i]
    exact, direct = ordinary_lines(n,M,X,w)
    assert exact == total and all(abs(v-u) < 1e-7*max(1.,abs(u)) for v,u in zip(signed,direct))
    return dict(n=n,M=M,X=X,count=total,nontrivial_split=split,max_ray_multiplicity=max_mult,
                matched_from_multiple_ray=repeated,normalized=[v/M**2 for v in signed])


def prime_rows(n):
    p=n//2
    if n!=2*p or p<5 or any(p%d==0 for d in range(2,isqrt(p)+1)):
        raise ValueError("cross-shift test requires twice an odd prime")
    M=iroot(n**3,5)
    X=n//(4*M)
    coeffs=coefficients(2*M)
    rows={}
    for j in range(2,13*M*M//(5*n)+1,2):
        if 5*j*n<12*M*M:
            continue
        data=row_data(n,M,X,1,j,coeffs)
        points={}
        for a,c,k,weight in data.get(1,[]):
            if gcd(a*c*k,n)>1:
                continue
            s=a*pow(c,-1,p)%p
            assert s not in points
            points[s]=(a,c,k,weight)
        rows[j]=points
    return M,p,rows


def cross_shift(n):
    M,p,rows=prime_rows(n)
    inv=array('I',[0])*p
    inv[1]=1
    for i in range(2,p):
        inv[i]=p-(p//i)*inv[p%i]%p
    output=[]
    for j,T in rows.items():
        if j+2 not in rows:
            continue
        V=rows[j+2]
        overlap=set(T)&set(V)
        exact_fraction=sum(T[s][0]*V[s][1]==T[s][1]*V[s][0] for s in overlap)
        assert exact_fraction==0
        cases=[]
        for mode in range(3):
            hs=[]
            for row in (T,V):
                h=array('d',[0.])*p
                points=[(s,val[-1][mode]) for s,val in row.items() if val[-1][mode]]
                for pos,(s,value) in enumerate(points):
                    h[s*s%p]+=value*value
                    for r,other in points[:pos]:
                        h[s*r%p]+=2*value*other
                physical=sum(val[-1][mode]*row[inv[s]][-1][mode] for s,val in row.items() if inv[s] in row)
                assert abs(physical-h[1])<1e-7*max(1.,abs(physical))
                hs.append(h)
            left,right=hs
            cross=fsum(v*w for v,w in zip(left,right))
            x2=fsum(a*a for a in left)
            y2=fsum(a*a for a in right)
            combined=fsum((a+b)**2 for a,b in zip(left,right))
            assert abs(x2+y2+2*cross-combined)<1e-8*max(1.,combined)
            cases.append(dict(signed_per_shift=[h[1]/M**2 for h in hs],
                              shared_character_correlation=cross/sqrt(x2*y2) if x2*y2 else None,
                              common_character_rms=sqrt(combined)/M**2))
        output.append(dict(shifts=[j,j+2],common_residues=len(overlap),equal_rationals=exact_fraction,
                           results=cases))
    return dict(n=n,M=M,prime=p,shift_comparisons=output)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("targets",type=int,nargs="+")
    parser.add_argument("--cross",action="store_true")
    args=parser.parse_args()
    for target in args.targets:
        out=cross_shift(target) if args.cross else box(target)
        print(json.dumps(out),flush=True)
