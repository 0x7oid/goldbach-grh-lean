# Issue 9. Prime denominator rows grouped by their large prime factors

Use the balanced prime probe of the preceding handoff. Write M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, r∈[X/2,3X/5], a≍M, 9M/5≤t<2M, ar+tz=n, (t,n)=1. Keep each prime t with its log M normalization and the genuine μ(a). In the notation below V_r includes these factors. Take the actual fixed interval on a and a bounded fixed Lipschitz mark in the scaled coordinates. Finite sums and products with the prime probe's density ρ(a(n−ra)) are allowed. The smooth log kernel is divided by log M if that factor has already been placed on t. Bounds below are paper calculations. [Rows, endpoint marks and square](B012_COMPACT_DIVISOR_COMPARISON.md#the-dense-prime-denominator-probe)

For y≥2 let r_{>y} retain the full powers of primes above y in r. There exists a fixed sufficiently large A such that, with y=exp((log log M)^A), uniformly as n increases,

    Σ_u |Σ_{r : r_{>y}=u} V_r| = o(MX).                              (1)

Thus arbitrary bounded weights on these rough parts are allowed, including a sign chosen after seeing all the rows. Fixed interval restrictions on r can be applied before forming these sums. The ungrouped row norm required for the full prime probe is still open. The arithmetic input is the splitting of the actual left Möbius value, and the simultaneous sieve on the remaining rough left factor and the genuine right prime. The issue's controls on the physical support still give B=±U termwise.

## Switching while keeping the denominator prime

Write L=log log M and h for the complete part of a on primes ≤y, w=a/h. At squarefree inputs μ(a)=μ(h)μ(w). Discard h>y^K at unsigned cost O(MX/K)+o(MX), for fixed large K. Indeed log h≤Σ_{p|a,p≤y}log p on these inputs. For each t prime count r,a with p|a using the complete modular hyperbola estimate (3) in the previous work. Its principal term is ≤O(X/p) per t and its error O(M^(1/2+o(1))). After summing primes t with their log marks and p≤y the error saves a power compared with MX. The log moment is O(MX log y). The same rectangle estimate at p=1 bounds the cost of a relative η strip at either a endpoint by O(ηMX)+o(MX). For r endpoint strips each r has O(1) lifts per t, hence O(M) log-weighted hits. We may smooth both cuts to fixed accuracy and let η decrease at the end. [Complete rectangle count](B012_DILATED_DENOMINATOR_ROWS.md#removing-the-left-möbius-factor)

Discard z with g=(z,n)>G=exp(L³). At fixed z≍X an upper bound for all log-weighted prime hits is O(M L τ(g)). For a fixed r, t lies in at most one class modulo r/(r,z), with (r,z)|n required. A nonunit class gives no hits since t>r. Brun–Titchmarsh gives O(M L (r,z)/r) after the prime mark, including modulus one. Sum by divisors of g. Also
Σ_{z≍X, (z,n)>G} τ((z,n)) ≪ X exp(−log G/L)L^C.
This follows by summing d|n with weight τ(d)/d^(1−1/L) and using the floor upper bound for multiples. The Euler product is O(L^C) by splitting its primes at (log M)^4 and using log n≪log M for the larger ones. Choose A>4 so G<y. Every retained hit has (w,z)=1, as a common prime would divide n and exceed y.

Set rh=g j, R=z/g. Then (j,R)=1, (n/g,R)=1 and

    w≡(n/g)j⁻¹ (mod R),       t=(n/g−jw)/R,       r_{>y}=(gj)_{>y}.

The prime and its unit condition require (j,n/g)=1. Split h=h₀h₁ with h₀ supported on primes dividing g. Then h₀|rad(g), h₁|j, (h₁,g)=1. For h∼D dyadic, j≪XD/g. At fixed z,j,w,h₀ the left rough sign, prime, outer row weight on the rough part and right cuts are all fixed. The remaining signs are those of the h₁ divisors of j in a fixed dyadic interval, restricted to primes ≤y. The density, when present, supplies an independent factor from wtz and multiplies each prime of h by p/(p+1) if p∤z. Primes of h divide neither w nor t. The smooth physical factor has bounded total variation over each relative h interval, with derivative O(1/D) after the cuts were smoothed. Abel summation thus uses the signed initial intervals up to x, integrated against dx/D, and the full interval. It requires no supremum of a divisor sum with a cutoff selected separately at each j. Normalized logarithms with uniformly bounded variation and finitely many piecewise Lipschitz segments have the same estimate if continuous. For an extra sharp cut on z the value is already fixed.

For fixed z,j count the eligible w≍M/D in its progression. Its interval length in the progression parameter is ≍M/(DR)≫M^.3 for fixed K and large M. The two affine forms w=w₀+Ri and t=t₀−ji have determinant n/g. Sieve w through y and t through a small fixed power of M, keeping each excluded class at its actual prime. The two roots are distinct outside the primes dividing Rj(n/g); the local losses there cost O(L^C) uniformly. The usual upper sieve on the disjoint ranges, first in dimension two and then in dimension one, bounds the count by

    O( M L^C/(DR log y log M) ).

The levels may be fixed small powers, leaving a power for progression errors. This count is used only after the short divisors have been summed with their signs. [Upper sieve](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

For completeness the needed form of the earlier signed-divisor bound (6), for h₁∼D₁≥1, Y≍XD/g≥4D₁², is

    Σ_{j≤Y} |Σ_{h₁|j, h₁∈I} μ(h₁)c_z(h₁)| ≪ Y L^C/(log(2D₁))^(δ/2).

Here I is any fixed subinterval, the smoothness and coprimality above are imposed, c_z is the optional density correction, and δ=1−(1+log log 2)/log 2. To verify uniformity for this smaller y, in the gcd expansion of the signed second moment use the unrestricted dyadic Möbius reciprocal bound b(H) of the preceding note. Its sum over dyadic scales is O(L^C). The Euler correction at primes of c_z differs from one by O(1/p²) at reciprocal weight, uniformly also at exponent 1−1/L. For the smooth restriction convolve with the rough indicator in that proof (with the modified local factors, its nonnegative geometric coefficients are ≤1). The reciprocal error per inner interval is O(L^C/log y), apart from b(H). There are O(K log y) outer dyadic scales, since D≤y^K. The sum of squared errors is O_K(L^C), independent of A; no factor log M/(log y)² is incurred. Points D₁ bounded use the ordinary second moment directly. Ford's support estimate and Cauchy give the displayed bound. [Signed quadratic form](B012_LEFT_DIVISOR_DISPERSION.md#cancellation-on-the-full-möbius-denominator-interval) · [Ford, equation (1.1)](https://arxiv.org/pdf/math/0607473)

Multiply by log M and sum z. The cost per D before Ford's saving is O_K(MX L^C/log y) since Σ_{z≍X} τ((z,n))≪XL^C and X/(gR)≍1. For D≤exp(3L³) this suffices, even if h₀>D. Only h₀≤2D can occur, with D₁≍max(1,D/h₀). For larger D one has log(2D₁)≫log D. Summing dyadically up to y^K costs O_K((log y)^(1−δ/2)). Choose A large compared with the absolute exponent C and 1/δ. The estimate tends to zero at fixed K and endpoint tolerances; the preceding positive tail permits K→∞. This proves (1). Constants in L^C come from fixed local Euler products or the unrestricted dyadic estimate, independently of A and K. Fixed cutoff and smoothing constants can multiply the bound.

## Where the grouping stops

For n=15908 the exact scales are M=331 and X=12. At y=7, w=13, t=599, z=22, the same product rh=210 occurs with (r,h)=(7,30) and (6,35). The left integers are 390 and 455. Both lie in [M,2M); the two Möbius signs are opposite. The rough parts of these two r are both 1. A row multiplier depending on the small factors can reverse one of the signs. More generally μ(h)μ(r)=μ(rh) when rh is squarefree. The grouped saving does not give a bound for this correlation inside the fibers.

At n=1000038, y=7, 2≤h≤64 and (w,z)=1, two independent enumerations gave 115 signed prime hits, total +11. The sum of absolute rough-part totals was 19, against 25 after taking an absolute value on each row. There were 91 hits with h₀>1 and 10 omitted hits with (w,z)>1 before the gcd deletion. This uses unit denominators and the basic integer mark, with the common prime normalization suppressed. The original two controls were separately tested on the physical rough-unit support. These are finite diagnostics.

The grouping gives an exact description of the missing row energy. Let N_u be the number of rows in a rough-part fiber. Since |V_r|≪M, the energy of the fiber means, Σ_u |Σ_{r in u}V_r|²/N_u, is o(M²X) by (1). The remaining energy equals Σ_u (2N_u)⁻¹ Σ_{r,r′ in u}|V_r−V_{r′}|². At arbitrarily small fixed normalized cost the rows being compared may both be restricted to r/r_{>y}≤y^K, with the fiber means and N_u recomputed after that restriction. Indeed the ordinary log moment on r costs O(X/K) rows, using all prime powers in r, and each discarded row costs O(M²) or O(M) in the two estimates. Thus the residual compares actual prime-endpoint rows r=s u, r′=s′ u with s,s′ smooth and at most exp(K(log log M)^A). A good-row restriction discarding gcd(r,n)>exp((log log M)^3) also costs o(M²X) by the same reciprocal divisor estimate used for z.

For a finite test take the indicator of prime denominators and the basic uniform a interval. With y=13, split each fiber once more by λ(r/r_{>y}); exact rational means give orthogonal projections. At n=4294967296 the total row square was 503464. The fraction in the rough-part means was .65551, the extra parity bit accounted for .05908, and .28542 remained inside those refined cells. At n=1048576 the corresponding fractions were .08547, .02564 and .88889. The unconditional bound (1) is asymptotic at its specified y; the fixed-y data illustrate the distinction between a grouped mean and the full row square.

## Finite replays

Run each block from the repository root with Python 3.

### prime_rows.py

```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt
import sys
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n, y=7):
    M=int(n**.6)
    while (M+1)**5<=n**3: M+=1
    while M**5>n**3: M-=1
    X=n//(4*M)
    lo=(X+1)//2
    hi=3*X//5
    sp=least_factors(2*M+1)

    @lru_cache(None)
    def decompose(a):
        h, w, mu = 1, 1, 1
        while a>1:
            p=sp[a]
            a//=p
            mu=-mu if a%p else 0
            if p<=y: h*=p
            else: w*=p
        return h,w,mu

    ps=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and gcd(t,n)==1]
    pset=set(ps)
    byrow=Counter()
    rough=Counter()
    forward=Counter()
    backward=Counter()
    exc=Counter()
    lst=defaultdict(list)
    for a in range(M,2*M):
        h,w,m=decompose(a)
        if 2<=h<=64 and m: lst[w].append(h)
    for r in range(lo,hi+1):
        for t in ps:
            a=M+(n*pow(r,-1,t)-M)%t
            if a>=2*M:continue
            h,w,m=decompose(a)
            if not m or not 2<=h<=64:continue
            z=(n-r*a)//t
            if gcd(w,z)>1:
                exc['nonunit w']+=1
                continue
            l=r*h
            g=gcd(n,z)
            j=l//g
            assert l%g==0 and gcd(j,z//g)==1 and gcd(j,n//g)==1
            # Only primes of g are used on the first short divisor.
            h1=h
            while (v:=gcd(h1,g))>1: h1//=v
            assert g%(h//h1)==0 and j%h1==0 and gcd(h1,g)==1
            byrow[r]+=m
            rough[decompose(r)[1]]+=m
            forward[z,l,w,t,r]+=m
            if h!=h1: exc['extracted common factor']+=1
    # Independent direction: fix the complement and rough factor, then all short divisors.
    for t in ps:
        for z in range(max(1,(n-hi*2*M)//t),n//t+1):
            D=n-z*t
            if D<=0: continue
            ws=[]
            for b in range(1,isqrt(D)+1):
                if D%b==0:
                    ws.append(b)
                    if b*b!=D:ws.append(D//b)
            for w in ws:
                if w not in lst or gcd(z,w)>1:continue
                l=D//w
                for h in lst[w]:
                    if l%h:continue
                    r=l//h
                    if not lo<=r<=hi:continue
                    assert decompose(r)[1]==decompose(l)[1]
                    backward[z,l,w,t,r]+=decompose(h)[2]*decompose(w)[2]
    assert forward==backward
    assert sum(byrow.values())==sum(rough.values())
    groups=defaultdict(list)
    for (z,l,w,t,r),s in forward.items():groups[z,l,w,t].append(s)
    opposite=sum(1 for signs in groups.values() if min(signs)<max(signs))
    assert arrays(n)[2]==[1.,-1.]
    print(n,len(forward),sum(byrow.values()),sum(map(abs,rough.values())),sum(map(abs,byrow.values())),opposite,sorted(exc.items()))


for target in (15908,30030,65536,1000038,1048576,1441440):
    run(target)
```

### row_parity.py

```python
from array import array
from collections import defaultdict
from fractions import Fraction
from math import gcd,isqrt

def run(n,y):
    M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M)
    end=2*M
    sp=array('I',range(end+1))
    for p in range(2,isqrt(end)+1):
        if sp[p]==p:
            for j in range(p*p,end+1,p):
                if sp[j]==j:sp[j]=p
    mu=array('b',[1])*(end+1)
    for j in range(2,end+1):
        p=sp[j];d=j//p
        mu[j]=-mu[d] if d%p else 0
    ts=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and n%t]
    grouped=defaultdict(list);bybit=defaultdict(list)
    for r in range((X+1)//2,3*X//5+1):
        V=0
        for t in ts:
            a=M+(n*pow(r,-1,t)-M)%t
            if a<2*M:V+=mu[a]
        u=r;sign=1
        while u>1 and sp[u]<=y:
            sign=-sign;u//=sp[u]
        grouped[u].append(V);bybit[u,sign].append(V)
    total=sum(x*x for cell in grouped.values() for x in cell)
    def proj(d):return sum(Fraction(sum(cell)**2,len(cell)) for cell in d.values())
    coarse=proj(grouped);fine=proj(bybit)
    assert 0<=coarse<=fine<=total
    assert total-fine==sum((x-Fraction(sum(c),len(c)))**2 for c in bybit.values() for x in c)
    print(n,M,X,y,total,*[round(float(v/total),5) for v in (coarse,fine-coarse,total-fine)])
for n in (1000038,1048576,16777216,223092870,1073741824,4294967296):
    run(n,13)
```
