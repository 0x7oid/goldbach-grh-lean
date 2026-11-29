# Issue 9. Distinct prime dilations in a dense denominator interval

This is a paper reduction for the common-row dispersion in Waves 53–64. At its balanced corner write M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋ and r∈[X/2,3X/5]. Write I for a fixed interval of length comparable to M inside [M/2,5M/2]. For the full unit-denominator box t≍M, (t,n)=1, and ar+tz=n with a∈I, put

    F_r(a) = Σ_{t|n−ar} γ(r,a,t),          V_r = Σ_a μ(a) F_r(a).       (1)

The summand includes the actual t interval, allowed z, any row restriction, and the signed coefficient on the t side. Extend by zero outside I. Two cases below are (i) any bounded mark, for instance μ(t) on the whole primitive interval, or (ii) the prime endpoint mark of the preceding handoff including its log, of size O(log M), supported on primes t∈[9M/5,2M). The factor μ(a) has been removed from γ and appears once in (1). The estimates apply to the integral remainder of that mark by the same size bound. They control a common-row square, not arbitrary weights coupling two different solutions after squaring. The argument permits all actual signs and divisibility cutoffs inside a single mark. [Physical and Fourier ranges](B012_W64_DENOMINATOR_PAIRS.md) · [Endpoint weights](B012_OFFSET_PAIRS_AND_LARGEST_PRIME.md)

For either case Σ_a |F_r(a)|≪M at every r. For each eligible t, r must be a unit mod t and there are O(1) lifts a. In the prime case the number of t's is O(M/log M). Also Σ_{r,a}|F_r(a)|²≪MX log^C M for an absolute C depending on the fixed bound. In the full box majorize by τ(n−ar)² and group by k=ar. Cauchy on Σ_{k<n}τ(k)τ(n−k)² and the ordinary divisor moments suffice, since n≍MX. In the prime case there is at most one t at a fixed r,a, as n−ar<M². The estimates are valid without a distribution hypothesis.

## Removing the left Möbius factor

Choose complete dyadic shells of primes between Y₀=exp(√log M) and Y₁=M^σ for any fixed 0<σ<1/12. Write L_Y=Σ_{Y≤ℓ<2Y}1/ℓ, L₀=Σ_Y L_Y and ω(a)=#{ℓ in these shells : ℓ|a}. Then L_Y≍1/log Y and L₀→∞. In particular the smallest primes here are larger than any fixed power of log M.

One may center F_r inside short intervals and fixed residue classes of a. For each r partition I into comparable intervals of length M^(1−α), split by residue mod W=2^j≍M^β, and let H_r(a) be the empirical mean of the full signed F_r in that cell, including all zeros. Put f_r(a)=F_r(a)−H_r(a) on I and zero outside. Take α+β<1/2 by a fixed margin. Under Dirichlet ERH the row sum of μH is O(M^(1/2+α+β+o(1))) uniformly. Indeed |H|≤M^o(1), and the maximal Möbius sum in any class mod W and any interval in I is O(M^(1/2+o(1))). For nonunit classes remove the gcd with W first; a square factor makes the sum zero. On the remaining units use the reciprocal Dirichlet L estimate to the right of 1/2, as for (8) of the previous handoff. For fixed W and finitely many fixed relative intervals the same removal is unconditional by the prime number theorem for Möbius in progressions and the uniform bound Σ_a|H_r(a)|≪M. Taking H=0 is also unconditional. [Möbius estimate and masks](B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md)

For each of these choices, Σ_a|f_r(a)|≪M and Σ_{r,a}|f_r(a)|²≪MX log^C M by contraction of cell means. The genuine multiplicativity gives, in row ℓ² norm,

    Σ_a μ(a)f_r(a) = −(1/L₀) Σ_Y Σ_{u≍M/Y} μ(u) Σ_{ℓ∼Y prime} f_r(ℓu)
                      + O(M√X / √L₀).                                  (2)

Here and below ℓ ranges over the actual chosen shells. The proof of (2) must handle the concentration of large values of F at prime hits. An unweighted variance bound for ω alone would lose a logarithm on that probe.

For each fixed unit t and positive d coprime to t, count r,a in their full intervals with ar≡n mod t and d|a. On writing a=dh this is the rectangle rh≡n/d mod t. Its count is

    C_t/d + O(M^(1/2+o(1))),       C_t=|I| · |[X/2,3X/5]| · φ(t)/t².    (3)

Use interval lengths in integers, with changes of O(1) absorbed in the error. For (d,t)>1 the count is zero. To verify (3), Fourier-expand both intervals modulo t. The zero frequencies give φ(t) times their lengths divided by t². At nonzero frequencies apply the complete Kloosterman bound τ(t)√(t·gcd(h,k,t)) on the modular hyperbola with unit product. The normalized interval coefficients away from zero are O(1/min(j,t−j)); summing by common divisors costs τ(t)log²t. For a zero coordinate the nontrivial sum is a Ramanujan sum; its normalized contribution costs t^o(1) using the other coefficients. The h interval wraps O(1) periods. The error is uniform in d and in the position of both intervals. [Rectangle estimates for modular inverses](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2012/56.pdf)

For (ω−L₀)² expand d=1, ℓ, ℓℓ′, using ℓ rather than ℓ² for the repeated indicator. In the principal term the unrestricted mean at t is L(t)=Σ_{ℓ∤t}1/ℓ, with |L₀−L(t)|≤log t/(Y₀ log Y₀). The variance about L₀ is O(L₀+1). Summing (3) over all t, or over primes with the extra O(log M) mark bound, proves

    Σ_{r,a}|F_r(a)|(ω(a)−L₀)² ≪ MX L₀.

The total remainder is M^(3/2+o(1))Y₁²=o(MX). Dropping other hit restrictions is valid before expanding the nonnegative square. For empirical H, each full a-cell has ω variance O(L₀) per integer by direct progression counts with total error O(Y₁²) per cell. This holds in all residues mod W since the primes ℓ are odd and each cell contains ≫M^(1−α−β) positions. Weight by |H| and use its row ℓ¹ bound. These estimates and Cauchy in a bound the row norm of replacing μf by μfω/L₀ in (2). Finally μ(ℓu)=−μ(u) when ℓ∤u; repeated ℓ²|a must be repaired. The same count (3) with ℓ² and ℓ²ℓ′² shows Σ|f|(Σ_{ℓ²|a}1)²≪MX (in fact o(MX)). There are still only O(Y₁²) error terms. The corresponding direct cell count also holds. This gives the stated repair after division by L₀. The replacement uses the genuine Möbius sign; a nonnegative model for the coefficients need not satisfy (2).

## The signed correlation left by this argument

By Cauchy in u, then over shells with weights L_Y, (2) gives the sufficient criterion

    (1/L₀) Σ_Y [1/(M X Y L_Y)] Σ_{r,u} Σ_{ℓ≠ℓ′∼Y}
                      f_r(ℓu) conjugate(f_r(ℓ′u)) = o(1).               (4)

It would imply ‖V‖₂=o(M√X) under the centering conditions above. A limsup ≤0 likewise suffices. The implied constant in the upper bound is absolute for the fixed range of I. To justify removing the square's diagonal, its sum at each shell is ≤log(3M)Σ_{r,a}|f_r(a)|². After the normalization in (4) the sum over shells tends to zero, since Y₀≫log^A M for every fixed A. The same estimate discards any symmetric set with ≤Y^(1−η) partners per ℓ, for any fixed η>0, by 2|fg|≤|f|²+|g|². Thus one can discard near rational ratios |iℓ−jℓ′|≤Y^(1−η) for 1≤i,j≤Y^(η/4), at a power saving in Y up to log factors. The remaining test only concerns separated prime dilations of the same u. The arithmetic that let us isolate them was the sign reversal under prime multiplication and the complete reciprocal progression for actual t, neither an estimate for their final signed sum.

For the raw F·F term in (4) one can recover every contribution from denominator pairs and one divisor count. For fixed distinct ℓ,ℓ′ in a shell, let t|n−rℓu, v|n−rℓ′u be their actual unit denominators and k=ru. Then

    k ≡ n/ℓ mod t,       k ≡ n/ℓ′ mod v,
    gcd(t,v) | ℓ′−ℓ,    ℓ′ t z−ℓ v z′=(ℓ′−ℓ)n.                        (5)

The denominators are necessarily different. Even without primality their least common multiple is ≫M²/Y, whereas k≪MX/Y. Thus for large M there is at most one possible integer k per ordered tuple (ℓ,ℓ′,t,v). If the Chinese remainders are consistent, take their least positive representative and retain it only in the true interval. Sum the two actual marks over precisely those divisors r|k in the required range for which both a=ℓk/r and a′=ℓ′k/r satisfy the cuts. This counts different r's separately. The number of *occupied* ordered tuples at one shell is O(MXY M^o(1)): enumerate r,u,ℓ,ℓ′ and divisors of the two bounded positive numbers n−rℓu and n−rℓ′u. Since Y≤M^σ this is a power-saving subset of all M² denominator pairs even if one takes the union over the allowed dilations. Its trivial bound still has the size needed in (4) up to subpowers. Sparsity at the original M²X normalization does not estimate the smaller normalized off-diagonal in (4). The mixed H terms and H·H are part of the centered test and have to be retained.

At n=4448734 the two endpoints with dilation primes in [32,64) gave four ordered raw pairs, two of negative sign. With cells mod 4 and three intervals, the raw off-diagonal was +0.04339 and the centered off-diagonal was −0.04335. The centered diagonal was 53.39263 at those finite parameters. These shell sizes illustrate (5) and the signed expansion. They are not an evaluation of (4). The full-denominator replay reconstructs the actual divisor multiplicities independently. At 1000038 it found 638 occupied ordered tuples, including eight with noncoprime denominators and 36 with more than one eligible r. The genuine dilated signed sum was +32 on absolute mass 588. At 65536 the corresponding values were −12 and 48.

The remaining question in this approach is a signed bound for the solutions of (5) with the empirical marginal corrections in (4). For genuine μ(t) the two divisor sums have opposite or equal signs depending on their actual denominators. For the prime endpoint the two smooth endpoints also have both signs. In the original physical issue the plus and minus control weights retain B=+U and B=−U term by term. The dense probe here has no implication for their strict domination. The separate all-target comparison (4) in the companion note requires a lower bound on the exact-target covariance of two signed genuine composite profiles. Neither that bound nor the issue theorem has passed the strict checker. [Exact-target comparison](B012_LEAST_PRIME_LINES.md)

## Finite replays

Run the named blocks from the repository root after saving each in a temporary directory. The first uses the endpoint part of the probe, with floating-point log weights. The second uses integers for all signed sums and independently reconstructs the same ordered hits by (5).

### dilates.py

```python
"""Two-prime dilation test on the actual endpoint weights, with each occurrence retained."""
from collections import defaultdict
from math import comb, gcd, log, pi, prod
import sys
sys.path.insert(0, 'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n, W, bins, first, stop):
    M=iroot(n**3,5); X=n//(4*M); sp=least_factors(n)
    def facts(v):
        while v>1:
            p=sp[v];yield p;v//=p
    def mu(v):
        f=list(facts(v))
        return (-1)**len(f) if len(set(f))==len(f) else 0
    def cdf(t):
        t*=64
        if t<=-2:return 0.
        if t>=2:return 1.
        return sum((-1)**j*comb(4,j)*max(0.,t+2-j)**4 for j in range(5))/24
    def ker(t):return (cdf(t)-(cdf(t-.05)+cdf(t+.05))/2)/2
    base=range(M//2,5*M//2+1)
    primes=[p for p in range(first,stop) if sp[p]==p]
    L=sum(1/p for p in primes)
    stats=[0.]*8; paired=[0,0]
    for r in range((X+1)//2,3*X//5+1):
        F={}; which={}
        for t in range((9*M+4)//5,2*M):
            if sp[t]!=t or n%t==0:continue
            a0=(n*pow(r,-1,t))%t
            for A,sgn in ((M,-1),(2*M,1)):
                a=a0+round((A-a0)/t)*t
                if a==A or abs(A-a)>=(2/64+.05)*t:continue
                D=n-r*a
                assert D>0 and D%t==0 and a not in which and a in base
                rho=6/pi**2*prod(p/(p+1) for p in set(facts(a))|set(facts(D)))
                F[a]=sgn*ker((A-a)/t)*log(a)*(1-1/t)*(M*log(t)/(t*log(M))-(.5+(1-log(2))/(2*log(M)))*rho)
                which[a]=t
        def cell(a):return ((a-base.start)*bins//len(base),a%W)
        count=defaultdict(int); mass=defaultdict(float)
        for a in base:count[cell(a)]+=1;mass[cell(a)]+=F.get(a,0.)
        H={a:mass[cell(a)]/count[cell(a)] for a in base}
        V={a:F.get(a,0.)-H[a] for a in base}
        assert max(abs(sum(V[a] for a in base if cell(a)==C)) for C in count)<1e-9
        plain=sum(mu(a)*f for a,f in F.items());center=sum(mu(a)*V[a] for a in base)
        low=sum(mu(a)*H[a] for a in base); assert abs(plain-center-low)<1e-9
        marked=sum(mu(a)*V[a]*sum(a%p==0 for p in primes) for a in base)
        by_shell=defaultdict(lambda:defaultdict(list))
        for p in primes:
            for u in range((base.start+p-1)//p,(base.stop-1)//p+1):
                by_shell[p.bit_length()][u].append((p,V[p*u]))
        restored=diag=off=sq=raw_diag=raw_off=0.
        for shell in by_shell.values():
            for u,vals in shell.items():
                restored-=mu(u)*sum(f for p,f in vals if u%p)
                diag+=sum(f*f for p,f in vals);sq+=sum(f for p,f in vals)**2
                raw_diag+=sum(F.get(p*u,0.)**2 for p,f in vals)
                for p,f in vals:
                    for q,g in vals:
                        if p==q:continue
                        off+=f*g
                        if p*u in which and q*u in which:
                            t,v=which[p*u],which[q*u]
                            z=(n-r*p*u)//t;Z=(n-r*q*u)//v
                            assert t!=v and q*t*z-p*v*Z==(q-p)*n
                            assert (n*(q-p))%gcd(t*z,v*Z)==0
                            raw_off+=F[p*u]*F[q*u]
                            paired[0]+=1; paired[1]+=int((F[p*u]*F[q*u])<0)
        assert abs(marked-restored)<1e-9 and abs(sq-diag-off)<1e-8
        for i,t in enumerate([plain**2,center**2,low**2,(marked/L-center)**2,diag,off,raw_diag,raw_off]):stats[i]+=t
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,W,bins,'p',first,stop,'square: raw,center,low,mark error and centered/raw dilation diag/off',
          [round(t,5) for t in stats], 'distinct raw pairs,negative',paired,'controls',controls)
if __name__=='__main__':
    for n in (96096,262144,1000038,4194304):run(n,4,3,5,32)
    run(4448734,4,3,32,64)
```

### unit_dilates.py

```python
"""Full primitive common-row box with a genuine Mobius factor on each column."""
from collections import defaultdict
from math import gcd, lcm
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n):
    M=iroot(n**3,5); X=n//(4*M); sp=least_factors(2*M+100)
    def model(t):
        f=[];b=t
        while b>1:f.append(sp[b]);b//=sp[b]
        lam=(-1)**len(f);return (lam if len(f)==len(set(f)) else 0,1+lam,1-lam)
    weights={t:model(t) for t in range(M,2*M) if gcd(t,n)==1}
    R=range((X+1)//2,3*X//5+1); eligible=[p for p in range(5,32) if sp[p]==p]
    traces=defaultdict(list);stat=[[0]*4 for _ in range(3)];same=multi=0
    for r in R:
        hit=defaultdict(list)
        for t in weights:
            if gcd(r,t)>1:continue
            a0=n*pow(r,-1,t)%t
            for a in range(M+(a0-M)%t,2*M,t):
                assert n-r*a>0 and (n-r*a)%t==0
                hit[a].append(t)
        for j in range(3):
            row=sum(model(a)[j]*sum(weights[t][j] for t in ts) for a,ts in hit.items())
            stat[j][0]+=row*row
        for u in range(1,(2*M-1)//min(eligible)+1):
            for p in eligible:
                a=p*u
                if not hit.get(a):continue
                for P in eligible:
                    if p==P or p.bit_length()!=P.bit_length():continue
                    for t in hit[a]:
                        for v in hit.get(P*u,()):
                            g=gcd(t,v);assert (P-p)%g==0 and t!=v
                            k=r*u;key=(p,P,t,v);traces[key].append((r,k))
                            z=(n-a*r)//t;Z=(n-P*u*r)//v
                            assert P*t*z-p*v*Z==(P-p)*n
                            for j in range(3):
                                w=weights[t][j]*weights[v][j]
                                stat[j][1]+=w;stat[j][2]+=abs(w)
    for (p,P,t,v),hits in traces.items():
        g=gcd(t,v);a=n*pow(p,-1,t)%t;b=n*pow(P,-1,v)%v
        stride=lcm(t,v);k=a+t*(((b-a)//g)*pow(t//g,-1,v//g)%(v//g))
        assert 0<k<stride and all(x==k for r,x in hits)
        expected=[r for r in R if k%r==0 and M<=p*(k//r)<2*M and M<=P*(k//r)<2*M]
        assert sorted(r for r,x in hits)==expected
        same+=g>1;multi+=len(hits)>1
        for j in range(3):stat[j][3]+=len(expected)*weights[t][j]*weights[v][j]
    assert all(s[1]==s[3] for s in stat)
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'occupied ordered tuples,noncoprime,multiple r',len(traces),same,multi,
          'mu/plus/minus: row square,dilated signed,absolute', [a[:3] for a in stat],controls)
if __name__=='__main__':
    for n in (65536,96096,262144,1000038):run(n)
```
