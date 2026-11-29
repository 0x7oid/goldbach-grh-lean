# Issue 9. Covariance along the exact target after marking prime factors

The required inequality is still open. For every required even target n, one constant c>0 must give B≤(1−c)U. On 1<m<n, (m,n)=1, P⁻(m)³>n, let P and S be the prime and semiprime masses with the genuine weight Λ(n−m). Count each m once, including a square, and include proper powers in Λ. Then B=S−P and U=S+P. The two model weights w(m)(1±λ(m))/K have B=±U on this very support. All arguments below are paper calculations. The two-composite replacement uses the value of the genuine filter on primes and distribution of actual prime products. Applying that replacement to arbitrary parity weights has no justification.

Write Z=log n and J=𝔖(n)n/Z. Given a fixed small tolerance, the preceding reduction replaces P/J by Z²/(𝔖(n)n) times Σ A(m)G(n−m) to within that tolerance. Here A=Cₑ/Z and G=C_f/Z on the respective retained sets in (2). They are bounded signed functions of the ordered log-proportions of the prime factors, with the harmless factor log m/Z. Each argument is squarefree, has ≥3 prime factors and every factor exceeds n^λ for some fixed λ>0. All parameter choices below come after these successive cutoffs unless otherwise stated. The two ordinary masses have respective densities (a+o(1))/Z and (g+o(1))/Z with a and g arbitrarily close to −1 under the ordered choices in that note. [Definitions, successive choices and ordinary masses](B012_ASYMMETRIC_PRIME_FILTERS.md)

## Repeated and adjacent cofactor pairs

At a candidate total t consider actual marked solutions bp+dq=t, with p and q prime, (bp,t)=1, and both arguments <n. If the profiles were cut using n, costs for nonunits at any given t≤2n are ≤n^(1−λ+o(1)), since each excluded input has a prime divisor of t above n^λ. Only unit pairs are used in the count below. Suppose two distinct hits at t,T have cofactors b,d and b+u,d+v. Prime marks at the second hit are P′,Q′. Then

    d(P′q−pQ′) = P′t−pT + u pP′ + v pQ′.                       (1)

For u=v=0 the right side is nonzero. Indeed p∤t, so P′t=pT forces P′=p, T=t and the second hit equals the first. Swap the two sides of both hits together if necessary so b≤d. For fixed p,P′,t,T, enumerate the divisors d of the right side. For each, b is the unique positive representative ≤d of t/p mod d. This recovers q and Q′. For tags ≤n^x there are therefore O(n^(2x+o(1))) ordered repeated hits at each ordered pair of totals, including equal totals. The multiplicity bound uses real prime tags. Merely counting possible unoccupied cofactor pairs would not give it. Across H candidate totals the cost per target is O(Hn^(2x+o(1))). In the interior .10–.49 box one can mark the largest prime on each side. Across *all* profiles marking the least prime gives x=1/3.

For offsets |u|,|v|≤K and tags ≤n^x the nonzero determinants in (1) cost O(K² n^(3x+o(1))) per pair of totals. Enumerate p,P′,Q′,u,v and reconstruct d and b as above. A zero determinant requires p=P′, q=Q′ since p≠q and all are primes. Then T−t=up+vq. On the grid of the preceding note, distinct totals are separated by Q₀≫n/log^C n. If K n^x=o(Q₀), these cannot yield zero. For T=t and K<n^λ, the zero determinant forces u=v=0 and the hits coincide.

For a fixed δ>0, least tags >n^(1/3−δ) only occur on triples if δ<1/12. All three exponents then lie between 1/3−δ and 1/3+2δ. Their ordinary angular mass is O(δ²). To bound their actual convolution with the other compact leg, use restricted prime-product distribution to a small fixed-power level and an upper sieve on the rough opposite argument, just as for discarding the semiprimes in the preceding note. With both profiles fixed the cost is O(δ²)𝔖(n)n/Z²+o(𝔖(n)n/Z²). Thus on the retained profiles x=1/3−δ, and even the K-neighborhood of all repeat pairs costs a power saving for K=n^κ, 2κ<3δ, κ<λ and H polylogarithmic. The estimates do not supply a sign on the remaining, different, cofactor pairs.

For the one-coordinate variant v=0 do not swap. On dyadic tag ranges p,P′≍n^x and q,Q′≍n^y in the bulk, b≪n^(1−x) and d≫n^(1−y)/log^C n. The right side of (1) no longer contains Q′. For each recovered d, at most n^o(1)(1+n^(y−x)) representatives of b are possible. The resulting bound is K n^(x+max(x,y)+o(1)) per pair of totals. With x,y≤1/3−δ, one may even take K=n^((1−x)/2+δ/2). This exceeds the square root of the b range and still saves a power. Here both hits must belong to the indicated tag ranges. This does not justify transferring a weight between arbitrary neighboring cofactors.

## A comparison that keeps the target fixed

Remove the near-balanced triples above at any prescribed tolerance. Restrict m to a fixed bulk interval ωn≤m≤(1−ω)n. The lost ends cost O(ω)𝔖(n)n/Z² for fixed compact cuts. Bound the two rough indicators on each end interval by the two-dimensional upper sieve at a sufficiently small fixed power, with the ordinary integer progression remainders. Choose ω small after fixing the cuts. Partition the bulk into comparable intervals I of length Δ≍n^(1−κ). Fix a wheel L consisting of 2 and all odd primes ≤w. One may also replace its factor 2 by a power of two, so L≍n^β; the set of odd primes stays fixed. Here w is chosen first and κ,β can be arbitrarily small positive constants. Write n₀ for the product of the distinct primes dividing n but not L.

First use the unique least primes p,q as tags. An occupied pair has p≠q, pq coprime to nL. In cell I,r with m≡r mod L and (r(n−r),L)=1, take the integers m=pb with n−m=qd, (m,n)=1. Denote their number by N. Chinese remaindering and inclusion-exclusion give

    N = Δ φ(n₀)/(pqL n₀) + O(τ(n)).

Index these positions by j in increasing order. Let A_j=A(m) if the left tag is p, zero otherwise. Use G_j=G(n−m) with tag q in the same way. Let bars denote their empirical means on the N live positions. The identities, including the signed covariance E, are exact:

    Σ_{m+v=n} A(m)G(v) = Σ_cells N Ā Ḡ + E,
    E = Σ_cells Σ_j (A_j−Ā)(G_j−Ḡ)
      = Σ_cells (1/(2N)) Σ_{i,j}(A_i−A_j)(G_i−G_j).                 (2)

The left sum here uses the retained bulk and tags. A cell is indexed by I,r,p,q. The physical product includes every surviving pair exactly once. Arithmetic parameters on the full line obey b=b₀+qLh, d=d₀−pLh before the n₀-unit mask. Missing positions are skipped. Using the length before the unit cut for the empirical means changes the first term. At 96096 the two baselines are 34.5943 and 24.7663 respectively in the finite filter test below.

More generally split the ordered angular profiles into fixed boxes and choose on each leg a specified nonempty product of tagged primes. Leave at least two prime factors in each cofactor. For left and right tag sizes n^x and n^y the following evaluation of the product of means works whenever x+2y and 2x+y are below 1 by a fixed margin. In this extension the sums in (2) also run over the two profile boxes, with the same masks for each physical product and product of means. Cells with noncoprime tags are omitted. These conditions permit passing to a composite tag on an adverse family. For example the left triple (.12,.43,.45) has weight −2 and the right quintuple (.07,.115,.19,.275,.35) has weight +2 in the limiting normalized profiles at sufficiently small cuts. The latter has eight of its ten pair sums below one half, and two of its triple sums below one half. Tag .12 on the left and .115+.275=.39 on the right. The two margins are .10 and .37. Open neighborhoods of these shapes retain these properties.

## Evaluation of the product of the two empirical means

The following derivation concerns only the first term of (2). For any prescribed ε the ordered cuts, w, κ and (if used) β can be chosen so that at every sufficiently large even n,

    | Z² Σ_cells N Ā Ḡ /(𝔖(n)n) − 1 | < ε.                          (3)

For ordinary least tags the margin needed in this calculation comes from removing the near-balanced triples. For any finite box subdivision and admissible composite tagging the same calculation applies to that family's own signed angular coefficient. All density estimates use the actual arithmetic factorization of the input. Neither fixing n nor taking small positive κ requires Dirichlet ERH here.

1. Fix a left tag u, a cell I,r, and put B₀=n/u. A right tag v≍R imposes one reduced class on the cofactor b mod v and one class mod L. Write M_u(I,r;v) for the left count in the L-class with (b,v)=1, retaining the left weight and all its masks. The predicted sum of the left entries in the cell is M_u(I,r;v)/φ(v). The sum over the right tags of the absolute errors saves a fixed power compared with B₀. To see this, on each rectangular prime box split the remaining ≥2 factors of b into two nonempty groups of dyadic lengths D,F, DF≍B₀ in the bulk and min(D,F)≫n^(λ−o(1)). Their coefficients are divisor-bounded. Include the n-unit test on each prime. A dyadic refinement costs powers of log n. Product-interval endpoints separate by truncated Perron at half-integers with an L¹ cost O(log n) and negligible error at sufficiently large polynomial height. The twist has modulus one.
2. For prime tags v the bound is B₀ n^o(1)(R⁻¹+D⁻¹ᐟ²+F⁻¹ᐟ²+R/√B₀). Expand the L-residue with characters and take the mean of the absolute values over those characters. With v prime the nonprincipal characters modulo v are primitive. Cauchy and the multiplicative large sieve on the two polynomials give R⁻¹[(D+R²)D(F+R²)F]^(1/2)n^o(1), as claimed. This is uniform over the chosen residue modulo v. For squarefree composite v, write v=kd where d>1 is a conductor of a nonprincipal character, d≥n^λ. Keep the factors imposing (b,k)=1 inside the two coefficient sequences. For each fixed k apply the same bound to primitive characters of d≍R/k, with prefactor O(n^o(1)/k). Summing 1/k costs O(log n). In particular the first term is now bounded by n^(−λ), while the last is still bounded by R/√B₀. The class mod L is independent since (v,L)=1. This proves a power saving if x+2y<1 by a fixed margin. The other list of errors uses 2x+y<1. [Multiplicative large sieve, Theorem 25.15](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)
3. For completeness, factor-order and squarefree masks can be implemented on finitely many disjoint exponent intervals. Tag the unique designated primes in those intervals; for least-tag counts also restrict each remaining prime to exceed the fixed p. Equal exponent bins can be counted by labeling within a bin then dividing by its factorial, or removed in a thin fixed angular strip. The latter costs arbitrarily little by the same prime-product distribution and upper sieve. For the arithmetic counts, repeated primes h>n^λ in b cost O(n^o(1)(B₀ n^(−λ)+R√B₀)) summed over v: for each h≤√B₀ and eligible v, a reduced class contains at most 1+B₀/(v h²) multiples of h² if (h,v)=1 and none otherwise. Overlap of a cofactor with its own fixed tag can be excluded prime by prime in the coefficient sequences. Signed continuous shapes can be approximated uniformly by step weights on the retained compact domain. For the physical sum multiply the mesh error by the two-dimensional rough upper sieve. For products of means use the positive box bounds in these same steps. In particular a fixed angular mesh error does not get multiplied by the total number of cells.
4. Average the marginal errors just proved over u (Σ1/u≪log n), and all intervals and residues (≪n^(κ+β)). Choose κ+β smaller than one third of the smaller power saving. Thus the aggregate absolute error in either list is O(n^(1−c₁)) for some c₁>0. True means are bounded. Predicted sums divided by N are n^o(1) by interval counting mod L and n₀/φ(n₀)=n^o(1). Substitution into their product over N preserves a power saving. The sum of O(τ(n)) errors from replacing N by its leading term likewise saves a power since the minimum cell length is polynomially large. Dropping (b,v)=1 from M_u after its 1/φ(v) costs a power: for each h|v use at most 1+B₀/h multiples of h before the division, and sum 1/v over v divisible by h to get O(n^o(1)/h). Also u/φ(u) and v/φ(v) are 1+O(n^(−λ)) up to the bounded number of factors. Restoring shared tags when expanding the product of totals costs O(n^(1−λ+o(1))) before the harmless cell losses, using Σ_{h|u,h|v}1/(uv)≪n^o(1)/h² for each h≥n^λ. For ordinary least tagging the evaluated term is consequently

       L n₀/φ(n₀) Σ_I (1/|I|) Σ_{(r(n−r),L)=1} A_I(r) G_{n−I}(n−r) + O(n^(1−c₂)),

   with A_I(r) and G the actual one-variable totals in the indicated intervals and L-classes. For the boxwise rule the expressions sum over the boxes.
5. In each reduced L-class on each I the compact one-leg totals are (a+O(η))|I|/(φ(L)Z) and (g+O(η))|I|/(φ(L)Z), respectively, for arbitrary prescribed η at sufficiently small β,κ. Here use the angular coefficients of the retained individual profiles, including tag cuts. To see uniformity, fix all but the last prime in a rectangular box with product h. Count the last prime near T≍n/h≥n^λ in a single reduced L-class and an interval of length ≤Δ/h. Insert the prime number theorem in that interval, then sum reciprocals of the other primes and use the ordinary angular integral. In the fixed bulk, log(m)/Z=1+O_ω(1/Z), so the limiting coefficient is independent of I. The clipping at a last-prime boundary leaves an interval; if its length is <(Δ/h)n^(−κ), trivial counting by length/L+1 is enough. Summing these errors uses Σ1/h≪log^C n and at most n^(1−λ+o(1)) prefixes. Excluded primes dividing n and collisions with the fixed prefix cost O(log n) per prefix. Choose κ,β sufficiently small compared to λ. For longer intervals Thorner–Zaman Corollary 3.1 gives a relative o(1) even at fixed positive β. The radical of L is fixed after w is chosen. Their equation (3.2) applies for growing L when H/φ(L)≥T^(7/12+ε), which holds here since it is ≥T^.9 at sufficiently small 2κ+β. The log of the radical is bounded and both terms in the exponential denominator of (3.2) are o(log T), uniformly over these intervals. With fixed L their Theorem 1.1 suffices, with any fixed exceptional zero absorbed asymptotically. [Thorner and Zaman, Corollary 3.1 and (3.2)](https://arxiv.org/pdf/2108.10878)
6. After substitution the multiplier is (n₀/φ(n₀)) L·#{r mod L:(r(n−r),L)=1}/φ(L)². At every prime dividing n it gives exactly ℓ/(ℓ−1). At primes of L not dividing n it gives 1−1/(ℓ−1)², including full multiplicities of residue lifts. Only the factors at primes ℓ>w not dividing n are missing. Their product is 1+O(1/w), uniformly in n. Thus after division by 𝔖(n) the coefficient is ag(1−2ω)(1+O(1/w)), with arbitrarily small absolute angular and class errors. This proves (3) with the ordered choices.

Combining (2), (3) and the preceding comparison, at fixed tolerances with adjustable total error,

    P/J = 1 + E Z²/(𝔖(n)n) + O(ε).                                   (4)

The remaining estimate is one-sided at each even target. For example E Z²/(𝔖(n)n)≥−.99 with total absolute error <.001 would give P/J≥.009. Since limsup S/J≤4 log 2, this would give c=1/200 for sufficiently large targets. A finite bridge would still be needed. No such bound on E is established. Equation (3) can hold for both a coarse and a refined partition. Their difference controls the signed covariance of the intermediate class averages; it leaves the final covariance in (4).

## What the crossed counts measure

For fixed tags u,v, actual cross-products A_i G_j for i≠j occur at m_i+(n−m_j)=n+uvLh, where h is the signed difference of the full progression indices. For m_i=ub_i, n−m_i=vd_i the exact determinant is b_i d_j−b_j d_i=nLh, with h=(m_i−m_j)/(uvL). The product of means in (3) is the sum of these crossed terms divided by N, including the diagonal at the same 1/N. One can discard the diagonal, all |h|≤n^s and crossings where the two untagged cofactors b_i and d_j share a prime, at power-saving cost if s is smaller by a fixed margin than the minimum exponent of Δ/(uvL). Indeed for each i there are O(1+n^s) such nearby j; after division by N this saves a power. If A_i≠0, b_i has at most 1/λ prime divisors, all ≥n^λ and coprime to uvL (squarefreeness, reduced class and tag coprimality). For each such prime ℓ, counting eligible j with ℓ|d_j costs at most 1+Δ/(uvLℓ). Since n₀/φ(n₀)=n^o(1), the same power saving holds. The sum of full line lengths over boxes and tags is n^(1+o(1)) by the reciprocal sums. Thus the natural-size comparison in (3) actually comes from well-separated genuine cofactors with no shared prime. A gain localized to shared primes or the diagonal would miss it.

There is a separate obstruction from permutations. In a cell let N_A and N_G be the numbers of nonzero entries. When N_A+N_G≤N, permuting the second list can make every product zero, preserving both marginal lists. Asymptotically the bad cells with N_A+N_G>N have total N bounded by O(n^(1−c₃)): apply steps 1–4 above to the two indicators. Each predicted density is o(1) uniformly, since the unconditioned cofactor in its class mod L must be n^λ-rough. An ordinary one-dimensional upper sieve on b in an interval of length Δ/u in that class bounds its count by O(Δ/(uφ(L)Z)); sieve to a sufficiently small fixed power of n, since Δ/(uL) is polynomially large. Dividing the prediction by N gives O((L/φ(L))(n₀/φ(n₀))/Z)=o(1) with the fixed odd wheel. On every bad cell one of the two indicator errors must therefore be ≥N/3. The aggregate discrepancy estimate gives the claim. These permutations need not be compatible between cells sharing an input. They demonstrate exactly which missing information is needed beyond the marginal calculation. Finite tests with L=6 permit zero overlap in every occupied cell at the four displayed targets, though the genuine signed dots have both positive and negative covariance.

## Removing a fixed list of small even factor counts

This further reduction changes an actual class of negative terms in (4). Use smooth flat cutoffs in the preceding comparison, with bounded derivatives of every fixed order (the choice there allows this). For any *prescribed fixed* K, the compact profiles on both sides can exclude inputs with 4,6,…,2⌊K/2⌋ prime factors at arbitrarily small total error under the same successive parameter policy. For one leg fix the opposite bounded rough profile, or use the normalized prime indicator at the first replacement. If v has k even distinct prime factors, μ(v)=1. The two complementary divisors d,v/d have equal Möbius signs. Whenever no divisor has exponent within 3e+O_ω(1/Z) of 1/2, the long cutoff selects exactly one in every complementary pair. Hence its Möbius sum is zero. On the exceptional strip a simple uniform bound is |K₁|≤2^k. Put x_i=log p_i/Z. Pair divisors in the short cutoff successively in every coordinate with x_i<e. The resulting finite difference gives

    |K₂| ≤ C_k ∏_{i=1}^k min(1,x_i/e).

Here C_k depends on k and the rescaled smooth cutoff, independently of e or the later least-prime threshold. Thus the ordinary absolute angular mass of this k-factor family is O_k(e(1+log(1/e))^(k−2)). To integrate, choose a subset whose sum is in the central strip. Both it and its complement contain one exponent ≥1/(3k) in the bulk. Integrate one of those coordinates over an interval of length O(e), use the total-sum constraint for the other, and bound each remaining integral by ∫₀¹ min(1,x/e)dx/x. There are finitely many subset choices. On the physical convolution use the upper sieve on the fixed rough opposite argument and restricted k-prime distribution on positive angular boxes just as for the semiprime removal. The upper sieve's main bound depends on the roughness of the opposite side, not on the subsequently chosen lower exponent for this leg. Distribution and mesh remainders may depend on every fixed parameter; take n large last. The same bound holds on the ordinary marginals. Choose the first e and second f successively for this fixed K, retaining the small-prime repairs in their original order. In particular all adverse four-factor rows can be removed, even when a factor is far smaller than e. This argument has no uniform tail bound in k. Odd five-factor rows can still have the opposite sign from triples, as the open box above shows.

## Finite replays

Run each named Python block from the repository root after saving it in a temporary directory. The determinant and support assertions use exact integers. Comparisons involving real weights use the tolerances in the code. These finite profiles illustrate the identities, not their required asymptotic sign.

### recover.py

```python
"""Recover close cofactor rows from the divided determinant, including affine coincidences."""
from collections import defaultdict
from itertools import product
from math import gcd,isqrt,prod
import sys
sys.path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,step,tag,near):
    sp=least_factors(n)
    def profile(x):
        if x<2 or gcd(n,x)>1:return None
        f=[];z=x
        while z>1:f.append(sp[z]);z//=sp[z]
        if len(f)<3 or len(set(f))!=len(f) or f[0]**25<n or f[-1]**100>n**61:return None
        p=f[tag];return x//p,p
    inp={m:v for m in range(3,n,2) if (v:=profile(m))}
    rows=defaultdict(list);hits=[]
    for t in range(n%step,2*n,step):
        for m,(b,p) in inp.items():
            if t-m not in inp or gcd(m,t)>1:continue
            d,q=inp[t-m];idx=len(hits)
            hits.append((t,b,d,p,q))
            rows[b,d].append(idx)
    def pair(i,j):
        t,b,d,p,q=hits[i];T,B,D,P,Q=hits[j]
        if b>d:
            b,d,p,q=d,b,q,p
            B,D,P,Q=D,B,Q,P
        u,v=B-b,D-d;det=P*t-p*T+u*p*P+v*p*Q
        assert det==d*(P*q-p*Q)
        if det:
            assert det%d==0 and gcd(p,d)==1 and 1<=b<=d
            got=(t*pow(p,-1,d))%d or d
            assert got==b and (t-b*p)//d==q
        else:
            assert p==P and q==Q and T-t==u*p+v*q
        return det
    collisions=0;nonzero=0;zero=0;oneaxis=0;zero_example=None
    for i,(t,b,d,p,q) in enumerate(hits):
        for u,v in product(range(-near,near+1),repeat=2):
            for j in rows[b+u,d+v]:
                if i==j:continue
                de=pair(i,j)
                collisions+=int(u==v==0);oneaxis+=int(v==0)
                if de:nonzero+=1
                else:
                    zero+=1
                    if zero_example is None:zero_example=(hits[i],hits[j])
    assert collisions==sum(len(v)*(len(v)-1) for v in rows.values())
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'Q',step,'tag',tag,'neighborhood',near,'hits,repeated ordered,one axis,nonzero,zero',
          len(hits),collisions,oneaxis,nonzero,zero,'parallel example',zero_example,'controls',controls)

if __name__=='__main__':
    for n,Q in ((65536,8192),(135134,16384),(262144,32768),(1000038,250008)):
        for tag in (0,-1):run(n,Q,tag,2)
    run(65536,8192,0,7)
```

### lines.py

```python
"""Exact-target cells, their live denominators, permutations and signed covariances."""
from collections import defaultdict
from math import gcd, log, prod
from random import Random
import sys
sys.path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def profile(n,sp):
    cuts=((29,53,2,5),(31,59,2,5)) if n<100000 else ((71,137,2,6),(79,149,2,7))
    def L(d,a,b):
        if d<=a:return 1.
        if d>=b:return 0.
        t=log(d/a)/log(b/a)
        return 1-t**3*(10+t*(-15+6*t))
    f={};g={};pools=[set(),set()]
    for m in range(3,n,2):
        if gcd(m,n)>1:continue
        v=m;pr=[]
        while v>1:pr.append(sp[v]);v//=pr[-1]
        if len(pr)!=len(set(pr)) or len(pr)<3:continue
        p=pr[0];ds=[(1,1)]
        for h in pr:ds += [(j*h,-s) for j,s in ds]
        for i,(a,b,c,d) in enumerate(cuts):
            w=prod(sum(s*L(j,l,r) for j,s in ds) for l,r in ((a,b),(c,d)))*log(m)/log(n)
            if abs(w)>1e-13:
                (f if i==0 else g)[m]=(p,w);pools[i].add(p)
    return f,g,pools

def run(n,W,cells):
    sp=least_factors(n);f,g,pools=profile(n,sp);lo=n//8;hi=n-lo
    nr=n;other=[]
    while nr>1:
        ell=sp[nr]
        if W%ell:other.append(ell)
        while nr%ell==0:nr//=ell
    inv=[(1,1)]
    for ell in other:inv += [(d*ell,-s) for d,s in inv]
    width=(hi-lo+cells-1)//cells;out=[0.]*8;bad=0;live=0;hits=0
    for p in sorted(pools[0]):
        if gcd(p,W)>1:continue
        for q in sorted(pools[1]):
            if p==q or gcd(q,W)>1:continue
            pq=p*q;m0=p*((n*pow(p,-1,q))%q)
            bins=defaultdict(list)
            for m in range(lo+(m0-lo)%pq,hi,pq):
                v=n-m
                if gcd(m*v,W)>1:continue
                c=(m-lo)//width;r=m%W
                bins[c,r].append((m,f.get(m),g.get(v)))
            for (c,r),rows in bins.items():
                amin=max(lo,lo+c*width);amax=min(hi,amin+width)
                a0=m0+pq*((r-m0)*pow(pq,-1,W)%W)
                step=pq*W
                count=0
                for d,s in inv:
                    j=0 if d==1 else (-a0*pow(step,-1,d))%d
                    z=a0+step*j;stride=d*step
                    count+=s*((amax-1-z)//stride-(amin-1-z)//stride)
                vals=[(u[1] if u and u[0]==p else 0.,v[1] if v and v[0]==q else 0.) for m,u,v in rows if gcd(m,n)==1]
                assert len(vals)==count
                if not vals:continue
                live+=1;N=len(vals);sa=sum(a for a,b in vals);sb=sum(b for a,b in vals)
                dot=sum(a*b for a,b in vals);base=sa*sb/N
                cov=sum((a-sa/N)*(b-sb/N) for a,b in vals)
                assert abs(dot-base-cov)<1e-8
                ap=sum(a!=0 for a,b in vals);bp=sum(b!=0 for a,b in vals);hits+=sum(a*b!=0 for a,b in vals)
                # Put the occupied elements of the second column first at zero entries of the first.
                left=sorted((a for a,b in vals),key=lambda a:a!=0)
                right=sorted((b for a,b in vals),key=lambda b:b==0)
                avoid=sum(a*b for a,b in zip(left,right))
                assert sum(a*b!=0 for a,b in zip(left,right))==max(0,ap+bp-N)
                if ap+bp>N:bad+=1
                out[0]+=dot;out[1]+=base;out[2]+=cov;out[3]+=sa*sb/len(rows);out[4]+=avoid
                if N<=30:
                    diff=sum((a-u)*(b-v) for a,b in vals for u,v in vals)/(2*N)
                    assert abs(diff-cov)<1e-9
                out[5]+=sa;out[6]+=sb;out[7]+=N
    direct=sum(f[m][1]*g[n-m][1] for m in f if lo<=m<hi and n-m in g and gcd(m*(n-m),W)==1)
    assert abs(out[0]-direct)<1e-7 and abs(out[0]-out[1]-out[2])<1e-7
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'wheel',W,'cells',cells,'active rows, hits, forced overlap',live,hits,bad,
          'dot, live baseline, covariance, baseline before removing nonunits, permuted dot',
          [round(x,4) for x in out[:5]],'controls',controls)
if __name__=='__main__':
    for n in (65536,96096,135134,262144):
        run(n,6,3)
    run(135134,30,6)
```

### shapes_lines.py

```python
"""Complement witness and admissible two-prime tags on the signed five-prime sector."""
from itertools import combinations, combinations_with_replacement
from math import isclose
def ramp(x,a,b):
    if x<=a:return 1.
    if x>=b:return 0.
    y=(x-a)/(b-a)
    return 1-y**3*(10+y*(-15+6*y))
def calc(xs,e):
    subs=[(sum(s),(-1)**len(s)) for j in range(len(xs)+1) for s in combinations(xs,j)]
    K=[sum(w*ramp(x,a,b) for x,w in subs) for a,b in ((.5-3*e,.5-2*e),(e/2,e))]
    central=any(abs(x-.5)<=3*e+1e-10 for x,w in subs)
    if len(xs)%2==0 and not central:assert abs(K[0])<1e-8
    return K[0]*K[1],central
xs=[.12,.43,.45];ys=[.07,.115,.19,.275,.35]
w=calc(xs,.002)[0];v=calc(ys,.002)[0]
assert w==-2 and v==2
x=xs[0];y=ys[1]+ys[3]
assert max(x+2*y,2*x+y)<1
print('triple,quintuple weights',w,v,'tag exponents',x,y,'two margins',1-x-2*y,1-2*x-y)
for k in (4,6):
    rows=[]
    def rec(lo,total,parts,prefix):
        if parts==1:
            if lo<=total:yield prefix+[total]
            return
        for a in range(lo,total//parts+1):
            yield from rec(a,total-a,parts-1,prefix+[a])
    for e in (.02,.01,.004):
        active=central=total=0
        for nums in rec(1,60,k,[]):
            xs=[a/60 for a in nums]
            if max(xs)>.5+3*e:continue
            val,c=calc(xs,e);central+=c;active+=abs(val)>1e-9;total+=1
        rows.append((total,central,active))
    print(k,'total,central,nonzero for three cuts',rows)
```
