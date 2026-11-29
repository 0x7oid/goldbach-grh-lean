# Reflection squareclasses for the signed margin at a fixed target

Research checkpoint for B-012, 2026-11-29. The exact issue theorem still has no strict-checker verdict. Write P and S for the prime-left and semiprime-left masses on the B-003 §4 rough units, each weighted by Λ(n−m) once. Then B=S−P and U=S+P. The sufficient choice c=1/4 requires 7P−S≥0 at every required n.

## The split-prime test on the previous handoff

Put N=n/2. Cover the low half by contiguous integer intervals starting at a and ending at b=min(N−1,⌊N²/(n−a)⌋). Pair each with [n−b,n−a] and include the reversed rectangles. The inequality a(n−a)≤N² ensures that each interval advances. Every physical pair is retained, and mv≤N² throughout. For the genuine units equality is impossible since mv is coprime to N for N>1. Thus the extra rational squareclass −3(1−mv/N²) is strictly negative. This removes the progression-specific alias for the basic cubic kernel in the previous note.

At n=1006, the 80 rectangles removed all aliases in the genuine bulk tuples. For the low and high halves the signed kernel scores 7 times the prime score less the semiprime score were (97.12352, 94.84989) at ℓ=103 and (−528.97148, −360.41241) at ℓ=139. These are two primes in the same split progression with the original logarithmic weights and the ramified orbit terms retained. Bounding each probe below by zero fails.

## When two reflection labels coincide

For a squarefree rough unit x, let σ(x) be the squarefree part of x(n−x). Independent signs ε(p) on the primes, extended completely multiplicatively, give Yₓ=ε(x(n−x)). Then E[YₓYᵧ] is exactly the indicator of equal labels.

Write x=gu and y=gv, where g=gcd(x,y) and x≠y. If σ(x)=σ(y), every prime factor of v must divide n−gu since it cannot divide n−gv or gu. Likewise u divides n−gv. Set A=(n−gu)/v and D=(n−gv)/u. The two equations for n imply v(A−g)=u(D−g), so A=g+tu and D=g+tv for some integer t. After canceling the square factors in the product of the two labels one gets

    n=g(u+v)+tuv,      AD=g²+tn is a square.

Conversely these equations and positive A,D imply equal labels. False hits include n=1012 with x=13,y=37 and t=2, and n=260 with x=161,y=253 and t=−2. If y is a prime above n^(2/3), it cannot divide a distinct squarefree rough x since any cofactor is above n^(1/3). Then g=1 and xy>n. The identity |n−x−y|<n forces t=0. Equal labels therefore give exactly the physical pairs with that reflected prime after discarding x=y.

## What higher moments amplify

Choose H>1 with H³<n and even r≥2 with H^r<n−1. Retain squarefree rough units x>n/H, with the reflected prime also above n/H. Let A be the sum of Yₚ over the retained prime inputs, G the sum with weight log p, and C the sum of Yₛ over retained semiprime inputs. The individual input lists are formed before testing the reflection. Denote their physical prime-left and semiprime-left masses by P_H,S_H and the unpaired total prime-input weight by G₀=Σₚ log p, summing every retained prime.

For a product of at most r prime sign variables, cancel repeated inputs in pairs. Each remaining distinct prime must divide a reflected factor n−x for the expectation to survive. Such a slot has room for one large prime and has cofactor k<H. The assignments form cycles. Along any cycle of length j, multiplication of the congruences at the fixed unit gives n dividing 1−(−1)^j∏k. Since ∏k≤H^r<n−1, every cycle is even and all its multipliers are 1. These are genuine reflection pairs.

With one additional semiprime s=uv there is one extra slot beyond those required for the large primes. Each large prime must occur an odd number of times, so the extra slot is free of them. Both distinct u,v exceed n^(1/3) and divide none of the occupied cofactors. Both must divide that free slot, which thus equals ks with k<H. This closes the permutation on all inputs, including s, with the same cycle argument. The argument uses only valuations above n^(1/3) and therefore also holds with signs at all smaller primes fixed.

Through degree r, moments with at most one semiprime input agree with independent signs indexed by the unordered physical reflection pairs and singletons. Let κ denote joint cumulant, the coefficient obtained by differentiating the log of the joint moment generating function. Write κᵣ for the rth cumulant of one fair sign, and A^[j] for j copies. Cumulants add over independent signs. Each prime-prime pair contributes two copies to A, while a prime linked to a semiprime contributes one. Consequently

    K_P = κ(G,A^[r−1])/κᵣ = G₀ + (2^(r−1)−1) P_H,
    K_S = κ(G,C,A^[r−2])/κᵣ = S_H.

The even κᵣ are nonzero, as seen from the alternating nonzero coefficients of tanh, the derivative of log cosh. The recurrence tanh′=1−tanh² gives the alternating signs by induction. With H=(log n)^a, a>3, the discarded physical mass is O(n log n/H+√n log² n) by counting the small endpoints, left squares and reflected proper powers. Taking r even of order log log n with sufficiently large constant makes the unpaired contribution G₀/(2^(r−1)−1) negligible against n/log n. At n=1006,H=3 the order-four and order-six values of K_P were 1251.136606 and 3331.973657. Both K_S were 18.910843. The diagnostic obtains the cumulants from products of prime-parity vectors independently of the physical pair sum.

The missing input is a uniform signed estimate, for instance 7K_P/(2^(r−1)−1)−K_S≥η n/log n for some fixed η>0 at all large even n, followed by the finite bridge. Erasing the weights in G at primes v with n−v prime preserves the sign identities by multilinearity, but then the prime-pair term in K_P vanishes while K_S survives. This erasure test shows where the use of the actual Λ weights must enter an independent estimate. On the original support the plus and minus controls still give B=U and B=−U respectively. The moment identities for genuine primes do not give a signed lower bound for the issue.

One untested direction is the fourth joint cumulant with two semiprime slots. Separate semiprimes sharing a factor from those having four distinct factors and count connected nonphysical square products before estimating the signed prime correlation.

## Finite replay

From the repository root run the following. The first program uses the two helper imports embedded in the preceding audit.

```sh
rep=$(mktemp -d)
python3 - "$rep" <<'PYTHON'
from pathlib import Path
import re, sys
dest = Path(sys.argv[1])
for name in ('B012_PRODUCT_SQUARE_TEST', 'B012_REFLECTION_SIGNATURES'):
    source = Path('attack/audit', name + '.md').read_text()
    for filename, code in re.findall(r'^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^```$', source, re.M | re.S):
        (dest / filename).write_text(code)
PYTHON
python3 "$rep/b012_cubic_rectangles.py"
python3 "$rep/b012_reflection_signatures.py"
```

#### b012_cubic_rectangles.py

```python
"""Cubic-orbit majority checks on the two bulk rectangles, with signs and weights."""
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import fsum,gcd,isqrt,log,prod
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from b012_repeated_matchings import data
from b012_localized_probe import rational_square


def family(n,windows):
    kind,g,controls=data(n)
    least=least_factors(n);N=n//2
    for side in (0,1):
        A=[]
        for m,k in enumerate(kind):
            if not k or m**6<=n**5 or m==N or int(m>N)!=side:continue
            p=least[m]
            xs=(m,) if k==1 else (p,m//p)
            if len(set(xs))==len(xs):A.append((m,k,xs))
        V=[v for v,b in g.items() if v==b and v**6>n**5 and v!=N and int(v>N)!=side]
        for m,k,xs in A:
            for v in V:
                if windows and n-m not in windows.get(m,()):raise AssertionError('uncovered row')
                if windows and v not in windows[m]:continue
                yield side,k,m,v,(*xs,v)


def boxes(n):
    # Greedy exact cover of the lower half by positive integral intervals.
    # A singleton is also permitted at the midpoint's neighbors.
    N=n//2;lo=1; rows={};count=0
    while lo<N:
        hi=min(N-1,N*N//(n-lo))
        assert hi>=lo
        for m in range(lo,hi+1):
            rows[m]=range(n-hi,n-lo+1)
            rows[n-m]=range(lo,hi+1)
        lo=hi+1;count+=1
    return rows,count


def probe(n,ells):
    N=n//2
    kind,g,controls=data(n)
    assert all(sum(d[n-m] for m,k in enumerate(kind) if k and n-m in d)>0 for d in controls)
    for sg,d in zip((1,-1),controls):
        assert sum((-kind[n-v])*w for v,w in d.items())==sg*sum(d.values())
    rows,count=boxes(n)
    all_tuples=list(family(n,None));cut=list(family(n,rows))
    assert all(m*v<=N*N for _,_,m,v,_ in cut)
    assert sum(m+v==n for _,_,m,v,_ in cut)==sum(m+v==n for _,_,m,v,_ in all_tuples)
    for label,ts in [('half',all_tuples),('boxes',cut)]:
        physical=Counter();aliases=Counter();examples={}
        for side,k,m,v,xs in ts:
            z=Fraction(m*v,N*N)
            assert rational_square(1-z)==(m+v==n)
            if rational_square(-3*(1-z)):
                aliases[(side,k)]+=log(v);examples.setdefault((side,k),(m,v))
                assert all(p%3==1 for p in xs)
            if m+v==n:physical[(side,k)]+=log(v)
        print(n,label,'rectangles/tuples',2 if label=='half' else 2*count,len(ts),'alias log mass',
              [round(aliases[s,k],5) for s in (0,1) for k in (1,-1)],examples)
        if label=='boxes':assert not examples
        for ell in ells:
            if n%ell==0:continue
            chi=[0]+[(1 if pow(i,(ell-1)//2,ell)==1 else -1) for i in range(1,ell)]
            w0=pow(N*N,-1,ell);roots=[t for t in range(1,ell) if t**3%ell==1]
            score=Counter();both=Counter();tot=Counter();occ=Counter()
            for side,k,m,v,xs in ts:
                if any(x%ell==0 for x in xs):continue
                w=m*v*w0%ell
                a=chi[(1-w)%ell];b=chi[(1+w+w*w)%ell]
                delta=a*(1-b)
                weight=log(v)
                assert delta==a-chi[(1-pow(w,3,ell))%ell]
                score[side,k]+=delta*weight
                if len(roots)==3:
                    orbit=[chi[(1-w*t)%ell] for t in roots]
                    if all(orbit):
                        majority=1 if sum(orbit)>0 else -1
                        assert delta==(2*majority if a==majority and abs(sum(orbit))==1 else 0)
                        if delta:both[side,k,majority]+=weight
                    else:occ[side,k]+=delta*weight
                tot[side,k]+=weight
            if len(roots)==3:
                assert all(abs(score[s,k]-occ[s,k]-2*(both[s,k,1]-both[s,k,-1]))<1e-7 for s in (0,1) for k in (1,-1))
            margins=[7*score[s,1]-score[s,-1] for s in (0,1)]
            print('majority',n,label,ell,ell%3,*[round(x,5) for x in margins],
                  'P-majority positive/negative log mass',*[round(sum(both[s,1,sign] for s in (0,1)),5) for sign in (1,-1)])
    return cut


if __name__=='__main__':
    for n in (430,1006,2048):
        probe(n,(101,103,107,109,139))
```

#### b012_reflection_signatures.py

```python
"""Exact coincidence counts, false-pair parametrization, and joint sign cumulants."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
from math import factorial,fsum,gcd,isqrt,log
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def dataset(n):
    least=least_factors(n)
    lam,kind,ctrl=arrays(n)
    assert ctrl==[1.,-1.]
    codes={};sf=[0]*(n+1)
    for t in range(2,n+1):
        p=least[t]
        if p not in codes:codes[p]=1<<len(codes)
        sf[t]=sf[t//p]^codes[p]
    labels={m:sf[m]^sf[n-m] for m in range(1,n) if kind[m] and
            (kind[m]==1 or least[m]**2!=m)}
    return lam,kind,labels


def collision(n):
    lam,k,sig=dataset(n)
    bins=defaultdict(list)
    for m,key in sig.items(): bins[key].append(m)
    hits=Counter();seen=[]
    for group in bins.values():
        for a,b in combinations(group,2):
            if a+b==n:continue
            g=gcd(a,b);u=a//g;v=b//g
            assert (n-g*(u+v))%(u*v)==0
            t=(n-g*(u+v))//(u*v)
            z2=g*g+t*n
            assert t and z2>0 and isqrt(z2)**2==z2 and (g+t*u)*(g+t*v)==z2
            hits[tuple(sorted((k[a],k[b])))]+=1
            seen.append((a,b,g,t,isqrt(z2)))
    if n==260:assert (161,253,23,-2,3) in seen
    if n==1012:assert (13,37,1,2,45) in seen
    # Direct target vs label aggregate for a reflected prime above n^(2/3).
    central=sum((7 if k[m]==1 else -1)*lam[n-m] for m in sig if k[n-m]==1 and (n-m)**3>n*n)
    reconstructed=0.
    for v in sig:
        if k[v]!=1 or v**3<=n*n:continue
        for m in bins[sig[v]]:
            if m==v:continue
            assert m+v==n
            reconstructed+=(7 if k[m]==1 else -1)*log(v)
    assert abs(reconstructed-central)<1e-6
    full=fsum((7 if sg==1 else -1)*lam[n-m] for m,sg in enumerate(k) if sg)
    print('labels',n,'nonphysical by type',dict(hits),'examples',seen[:3],
          'restricted,full margin',round(central,6),round(full,6))


def cumulants(n,H,order):
    lam,k,sig=dataset(n)
    assert H**order<n-1 and H**3<n
    prime=[p for p in sig if k[p]==1 and H*p>n]
    semi=[m for m in sig if k[m]==-1 and H*m>n]
    pools={'A':[(sig[m],1) for m in prime],
           'G':[(sig[m],log(m)) for m in prime],
           'B':[(sig[m],1) for m in semi]}
    @cache
    def expand(word):
        if not word:return {0:1}
        prev=expand(word[:-1]); out=defaultdict(int)
        for a,w in prev.items():
            for b,z in pools[word[-1]]:out[a^b]+=w*z
        return out
    @cache
    def moment(word):
        if not word:return 1.
        i=len(word)//2
        a,b=expand(word[:i]),expand(word[i:])
        if len(a)>len(b):a,b=b,a
        return fsum(w*b.get(x,0) for x,w in a.items())
    # Standard moment-cumulant recursion with a distinguished final label.
    @cache
    def cum(word):
        value=moment(word)
        rest=word[:-1]
        for mask in range((1<<len(rest))-1):
            first=''.join(a for j,a in enumerate(rest) if mask>>j&1)+word[-1]
            other=''.join(a for j,a in enumerate(rest) if not(mask>>j&1))
            value-=cum(''.join(sorted(first)))*moment(''.join(sorted(other)))
        return value
    g0=fsum(log(p) for p in prime)
    pp=fsum(log(p) for p in prime if n-p in prime)
    sp=fsum(log(p) for p in prime if n-p in semi)
    rad={2:1,4:-2,6:16}[order]
    ag=cum('A'*(order-1)+'G')/rad
    bg=cum('A'*(order-2)+'BG')/rad
    assert abs(ag-(g0+(2**(order-1)-1)*pp))<1e-5 and abs(bg-sp)<1e-5
    print('cumulants',n,H,order,'G0,P,S',*[round(z,6) for z in (g0,pp,sp)],
          'prime,mixed normalized',round(ag,6),round(bg,6))


if __name__=='__main__':
    for n in (260,430,1006,1012,4096,65536):collision(n)
    for n,H,r in [(430,4,4),(1006,3,4),(1006,3,6),(4096,5,4)]:
        cumulants(n,H,r)
```
