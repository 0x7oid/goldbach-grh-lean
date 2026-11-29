"""Check the target Fourier expansion and coherent zero-defect terms in issue 9."""
from argparse import ArgumentParser
from cmath import exp
from functools import lru_cache
from math import gcd, isqrt, log, pi
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_auxiliary_arcs import kernel
from check_cofactor_folded_band import detector
from check_parity_core_switch import iroot


def target_arcs(n, Q, compare_full=False):
    M,H=iroot(n**3,5),iroot(n**4,5)
    X=n//(4*M)
    if 2*Q*Q>=n:
        raise ValueError("need disjoint circular arcs")
    mu,plus,minus=coefficients(2*M)
    inputs=[a for a in range(M,2*M) if mu[a]]
    denominators=[b for b in inputs if 5*b>=9*M]
    weights=[[f[j]*log(j) if j else 0. for j in range(2*M)] for f in (mu,plus,minus)]
    tables={}
    for b in denominators:
        phases=[exp(-2j*pi*k/b) for k in range(b)]
        allowed=[a for a in inputs if gcd(a,b)==1]
        tables[b]=[[sum(w[a]*phases[k*a%b] for a in allowed) for k in range(b)] for w in weights]
    actual=[0.]*3
    bands=[[0j]*3 for _ in range(3)]  # exact center, noncenter, and optional complete circle
    records=[0]*2
    for pos,b in enumerate(denominators):
        for d in denominators[pos+1:]:
            if gcd(b,d)>1:
                continue
            q=b*d
            inv_d,inv_b=pow(d,-1,b),pow(b,-1,d)
            frequencies={}
            for v in range(1,Q+1):
                for u in range(v):
                    if gcd(u,v)>1:
                        continue
                    radius=Q*q//n
                    for k in range(-((radius-u*q)//v),(u*q+radius)//v+1):
                        index=k%q
                        assert index not in frequencies
                        frequencies[index]=int(v*k!=u*q)
            for r in range((X+1)//2,X+1):
                if gcd(b,r)!=gcd(b,n) or gcd(d,r)!=gcd(d,n):
                    continue
                K=2*kernel(q,H,X,r)
                outer=[K*w[b]*w[d] for w in weights]
                for j,w in enumerate(weights):
                    left=sum(w[a] for a in inputs if gcd(a,b)==1 and (n-a*r)%b==0)
                    right=sum(w[c] for c in inputs if gcd(c,d)==1 and (n-c*r)%d==0)
                    actual[j]+=outer[j]*left*right
                for k in (range(q) if compare_full else frequencies):
                    bucket=frequencies.get(k)
                    angle=exp(2j*pi*(k*n%q)/q)/q
                    if bucket is not None:
                        records[bucket]+=2
                    for j in range(3):
                        value=(outer[j]*angle*tables[b][j][k*r*inv_d%b]
                               *tables[d][j][k*r*inv_b%d])
                        if bucket is not None:
                            bands[bucket][j]+=value
                        if compare_full:
                            bands[2][j]+=value
    norm=M*M*X
    assert max(abs(z.imag) for row in bands for z in row)<1e-8*norm
    if compare_full:
        assert all(abs(a-z)<1e-8*norm for a,z in zip(actual,bands[2]))
    return dict(n=n,M=M,X=X,Q=Q,records=records,exact_center=[v.real/norm for v in bands[0]],
                noncenter=[v.real/norm for v in bands[1]],actual=[a/norm for a in actual],
                complement=[(a-z.real-v.real)/norm for a,z,v in zip(actual,*bands[:2])],
                full_spectrum_checked=compare_full,issue_ratios=detector(n) if n<=65536 else None)


def internal_arcs(n, cutoff):
    """Project the actual two input frequencies at each common row."""
    M, H = iroot(n**3, 5), iroot(n**4, 5)
    X = n//(4*M)
    if cutoff < 1 or 2*cutoff**2 >= M:
        raise ValueError("need disjoint internal arcs")
    coeffs = coefficients(2*M)
    inputs = [a for a in range(M, 2*M) if coeffs[0][a]]
    denominators = [b for b in inputs if 5*b >= 9*M]
    weights = [[w[j]*log(j) for j in range(1, 2*M)] for w in coeffs]
    weights = [[0.] + w for w in weights]
    rows = {r: {} for r in range((X+1)//2, X+1)}
    hits = 0
    max_fraction = 0.
    for b in denominators:
        allowed = [a for a in inputs if gcd(a, b) == 1]
        phases = [exp(-2j*pi*t/b) for t in range(b)]
        arc = set()
        for v in range(1, cutoff+1):
            radius = cutoff*b//M
            for u in range(v):
                if gcd(u,v) == 1:
                    arc.update(t % b for t in range(-((radius-u*b)//v), (u*b+radius)//v+1))
        use = range(b) if n <= 4096 else arc
        transforms = {t: [sum(w[a]*phases[t*a % b] for a in allowed) for w in weights]
                      for t in use}
        for r, row in rows.items():
            if gcd(b,r) != gcd(b,n):
                continue
            actual_inputs = [a for a in allowed if (n-a*r) % b == 0]
            full = [sum(w[a] for a in actual_inputs) for w in weights]
            low = [0.]*3
            validation = [0.]*3
            for k in range(b):
                t = k*r % b
                if t not in transforms:
                    continue
                multiplier = phases[-k*n % b]/b
                for j, value in enumerate(transforms[t]):
                    contribution = (multiplier*value).real
                    if t in arc:
                        low[j] += contribution
                    if n <= 4096:
                        validation[j] += contribution
            if n <= 4096:
                assert all(abs(x-y)<1e-8 for x,y in zip(full,validation))
            if len(actual_inputs)==1 and gcd(b,r)==1:
                hits += 1
                max_fraction = max(max_fraction, abs(low[0]/full[0]))
            row[b] = full, low
    totals = [[0.]*3 for _ in range(3)]
    for r, row in rows.items():
        for pos, b in enumerate(denominators):
            if b not in row:
                continue
            for d in denominators[pos+1:]:
                if d not in row or gcd(b, d)>1:
                    continue
                K = 2*kernel(b*d, H, X, r)
                left, left_low = row[b]
                right, right_low = row[d]
                for j, w in enumerate(weights):
                    scale = K*w[b]*w[d]
                    totals[0][j] += scale*left[j]*right[j]
                    totals[1][j] += scale*(left[j]-left_low[j])*(right[j]-right_low[j])
                    totals[2][j] += scale*left_low[j]*right_low[j]
    full, high, low = [[v/(M*M*X) for v in values] for values in totals]
    return dict(n=n, M=M, X=X, cutoff=cutoff, actual=full, both_internal_minor=high,
                both_internal_major=low, unit_singleton_hits=hits,
                max_genuine_major_fraction_at_singleton=max_fraction if hits else None,
                checked_direct_inverse=n<=4096, issue_ratios=detector(n) if n<=65536 else None)


def progression(lo,hi,modulus,residue,k,m):
    start=lo+(residue-lo)%modulus
    count=max(0,(hi-start)//modulus+1)
    step=(k*modulus)%m
    phase=exp(-2j*pi*(k*start%m)/m)
    if not step:
        return count*phase
    return phase*(1-exp(-2j*pi*(step*count%m)/m))/(1-exp(-2j*pi*step/m))


def join(x,m,y,p):
    return x+m*((y-x)*pow(m,-1,p)%p),m*p


def hit_packet(n,b,d,f,g,t0,k,m):
    # b=fu and d=gv; the exact tests at u,v force s=t-t0 to be a multiple of uv.
    small=(b//f)*(d//g)
    value=0j
    for i,ci in ((0,1),(None,-1/(f-1)),(-t0,1/(f-1))):
        for j,cj in ((0,1),(None,-1/(g-1)),(-t0,1/(g-1))):
            x,modulus=0,small
            if i is not None:
                x,modulus=join(x,modulus,i,f)
            if j is not None:
                x,modulus=join(x,modulus,j,g)
            value+=ci*cj*progression(-t0,n-t0,modulus,x,k,m)
    if n<=65536:
        direct=0j
        for s in range(-t0+t0%small,n-t0+1,small):
            left=int(s%f==0)-int((s+t0)%f!=0)/(f-1)
            right=int(s%g==0)-int((s+t0)%g!=0)/(g-1)
            direct+=left*right*exp(-2j*pi*(k*s%m)/m)
        assert abs(value-direct)<1e-8
    return value


@lru_cache(maxsize=None)
def mobius(j):
    sign=1
    p=2
    while p*p<=j:
        if j%p==0:
            j//=p
            if j%p==0:
                return 0
            sign=-sign
        p=3 if p==2 else p+2
    return sign if j==1 else -sign


def packets(n):
    M=iroot(n**3,5)
    X=n//(4*M)
    summaries=[]
    for u,v in ((1,1),(3,5)):
        def candidates(s):
            primes=(p for p in range((9*M+5*s-1)//(5*s),(2*M-1)//s+1)
                    if p>s and gcd(n,s*p)==1 and all(p%j for j in range(2,isqrt(p)+1)))
            vals=[]
            for p in primes:
                vals.append((p,s*p))
                if len(vals)==6:
                    break
            return vals
        first,second=candidates(u),candidates(v)
        max_gap=0.
        counts=[0,0]
        min_real=1.
        for r in range((X+1)//2,3*X//4+1):
            for f,b in first:
                if gcd(r,b)>1:
                    continue
                a=M+(n*pow(r,-1,b)-M)%b
                if a>=2*M or not mobius(a):
                    continue
                for g,d in second:
                    if gcd(b,d)>1 or gcd(r,d)>1:
                        continue
                    c=M+(n*pow(r,-1,d)-M)%d
                    if c>=2*M or not mobius(c) or gcd(c,b)>1 or gcd(a,d)>1:
                        continue
                    t0=n-(a+c)*r
                    assert 0<=t0<=n and gcd(t0,b*d)==1
                    counts[int(mobius(a)*mobius(c)<0)]+=1
                    for k,m in ((0,1),(1,2),(2,7),(19,103),(112,3511)):
                        z=hit_packet(n,b,d,f,g,t0,k,m)
                        max_gap=max(max_gap,abs(z-1))
                        min_real=min(min_real,z.real)
                    if sum(counts)>=20:
                        break
                if sum(counts)>=20:
                    break
            if sum(counts)>=20:
                break
        summaries.append(dict(small_factors=[u,v],same_opposite=counts,
                              maximum_distance_from_one=max_gap if sum(counts) else None,
                              minimum_real_part=min_real if sum(counts) else None))
    return dict(n=n,packets=summaries)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("targets",nargs="+",type=int)
    parser.add_argument("--cutoff",type=int,default=4)
    parser.add_argument("--full-spectrum",action="store_true")
    parser.add_argument("--packets",action="store_true")
    parser.add_argument("--internal",action="store_true")
    args=parser.parse_args()
    for n in args.targets:
        if args.packets:
            result = packets(n)
        elif args.internal:
            result = internal_arcs(n, args.cutoff)
        else:
            result = target_arcs(n, args.cutoff, args.full_spectrum)
        print(json.dumps(result),flush=True)
