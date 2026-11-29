# Issue 9. A tail estimate for the signed even-composite comparison

Write Z=log n, H=𝔖(n)n/Z² and J=ZH. On squarefree v with k≥2 even distinct prime factors let C(v) be the linear half-divisor coefficient in (5) of the preceding note. It is zero elsewhere. A paper estimate for fixed ν>0 and ρ₀=1.01 is

    Σ_{1<v<n, P⁻(n−v)>n^ν} ρ₀^ω(v) |C(v)| ≪_ν H.                   (1)

Take P⁻(1)=∞. The estimate is uniform in the even target as n→∞. In particular the absolute cost above k=K on a leg opposite a fixed rough input is O_ν(ρ₀^(−K)H). The signs inside each C(v) must first be combined. Taking absolute values of its divisor orientations individually loses the estimate proved below. [Definition and exact sine integral (6)](B012_OPPOSITE_MIDPOINTS.md#exact-signed-mass-at-every-even-factor-count)

## Freeing one prime on a rough shift

Remove v<n/Z^B and k>A log Z first. The unsigned upper bound |C(v)|≤2^k and the elementary mean Σ_{j≤x} b^ω(j)≪_b x log(2x)^(b−1) for b≥1 suffice. For the high counts insert 2^(k−A log Z). Choose the fixed A and B large enough for arbitrary prescribed logarithmic accuracy. Write v=dp with p its largest prime, and order the k−1 remaining primes q_i in all ways using weight 1/(k−1)!. Set x_i=log q_i/Z, Y=n/d, and s=log(ny)/Z for y=v/n. On the bulk 1/2≤s≤1. Up to its sign and the bounded scalar 1/s, C(v) equals

    F_k(s;x) = (2^k/π) ∫₀^∞ sin(t(s−Σx_i)) ∏ᵢsin(t x_i) dt/t².      (2)

This follows by homogeneity from the exact formula. As a function of the last coordinate s−Σx_i its Lipschitz constant is ≤2^k, by the finite-difference expression in absolute values.

For all actual d, Y≥(n/Z^B)^(1/k). Divide y∈[Z^(−B),1] into bins of comparable lengths η=exp(−Z/(A log Z)²). At fixed d the interval for p has length comparable to ηY≥Y^.9 for large n, and p≥Y/Z^B. For an upper bound sieve p and n−dp in that interval through min(Y^c,n^ν) with a sufficiently small fixed c. The count per bin of length η′ in y is

    ≪_ν η′ Y k² 𝔖(n) ∏_{q|d}(1+c₁/q) / Z².

Indeed the level can be a small fixed power of Y. There are two excluded residues at each prime outside nd. Coincident residues at primes of n cost the corresponding factors of the binary singular series, up to a bounded product. Missing residues at primes of d cost the displayed local factors for an absolute c₁. An impossible local class can be omitted. The sieve errors are absorbed by the displayed bound since the interval retains a fixed power margin over the level. The prime-size cutoff excludes no actual prime p in the bulk. [Elementary upper sieve and prime number theorem, chapters 8 and 19](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Apply this bound to the supremum of |F_k| in the cell. Replacing that supremum by the integral mean costs O(2^k η Z^B) per unit of mass by the Lipschitz bound. Even after summing unrestricted prime tuples and k with their factorials, Σ_{q≤n}(1+c₁/q)/q≤log Z+O(1) gives only a fixed power of Z. Thus the error is o(H). Keep the factor 1/d from Y. Drop all ordering, product and distinctness restrictions on the k−1 primes in the remaining nonnegative integral. In particular s−Σx_i may now be negative. Formula (2) is defined there and the upper bound retains its absolute value.

For each s it suffices to bound, uniformly, the resulting sums of |F_k(s;x)| with product measure on k−1 prime labels of mass b_q=(1+c₁/q)/q at x_q=log q/Z. Increase the factor-count tilt to ρ=1.02 to absorb k²ρ₀^k at a fixed constant cost. The factors 1/(k−1)! remain essential.

## Keeping the phase of the free prime

Use a smooth dyadic partition in t≥1, with t comparable to T and derivatives of order j bounded by O_j(T^(−j)). For 0<t<2 with a fixed cutoff, the bound |sin(t(s−Σx_i))|≤t(1+k), |sin(tx_i)|≤t x_i, and Σ b_q x_q≪1 gives a summable bound in k after integrating and dividing by (k−1)!. The overlap at t near 1 costs only an absolute constant.

Put m_q=min(1,T x_q)^(1/2), L=min(T,Z). Cauchy over tuples and k bounds the tilted first absolute moment of a shell by the square root of the product of two sums. In the first use tilt b=1.445 and multiply each b_q by m_q; in the second use a=.72 and divide by m_q before taking the squared shell integral. Here ab=ρ². The first sum is O((1+L)^b) by its exponential series. Indeed Σ b_q m_q≤log(1+L)+O(1), splitting at x_q=1/T by Mertens' estimates. The small-prime bound follows by partial summation with log weights.

To evaluate the second sum, expand the real square. The product of the two sines from the free prime gives the difference of cosines with arguments (t±u)(s−Σx_i). Thus each of the two terms contains

    Re{exp(i(t±u)s) K_±(t,u)^(k−1)},
    K_± = Σ_q (b_q/m_q) ·4 sin(t x_q)sin(u x_q)exp(−i(t±u)x_q).

The remaining factor from 4^k and the free-prime product is an absolute constant independent of k. The entire sum over the ordered q_i factors at this stage. In particular the oscillation exp(i(t±u)s) survives squaring. With q now denoting a prime index, the four terms in its kernel, up to an overall sign, are precisely

    1 + exp(−2i(t±u)x_q) − exp(−2it x_q) − exp(∓2iu x_q).            (3)

This sign identity uses the same additive coordinate in the two copies of the free prime.

Here are bounds uniform on t,u≍T, initially T≤Z^D for a fixed large D. Write h=|t±u| and x₀=(log Z)^3/Z. Then

    |K_±| ≤ log((1+L)²/(1+min(h,L))) + O_D(1)
               + O_D(log log Z)·1_{T≥√Z},
    |∂_t K_±| ≪_D (1+h)⁻¹ + T⁻¹ + x₀.                              (4)

For the first bound remove the multiplier 1/m_q−1 at x_q<1/T. Since both sines there are O(T x_q), its total cost is O(1). The derivative cost of this change is O(1/T), using Σ_{x_q<1/T} b_q x_q/(T x_q)^(1/2)≪1/T. The O(1/q²) correction in b_q costs O(1) in value and O(1/Z) in derivative after this removal. The contribution of the unmodified primes x_q<x₀ costs O(log log Z) in value and O(x₀) in derivative. If T<√Z their sine factors improve the value bound to O(1). For x_q≥x₀ replace the prime reciprocal sum by dx/x on [x₀,1], also after differentiation. Partial summation with the classical prime number theorem error x exp(−c√log x) gives O_D(Z^(−D−2)) errors, since the primes start at exp((log Z)^3) and the frequencies are ≤O(Z^D). For derivative estimates the x factor cancels the denominator and the two remaining exponential integrals have frequencies 2t and 2(t±u).

In (3) the integrated imaginary parts are bounded. The real part uses ∫(1−cos(vx))dx/x=log(1+min(|v|,1/x₀))+O(1) on this interval. The signed combination therefore has absolute value bounded by the first line of (4): the underlying ratio with both numerator frequencies clipped at 1/x₀ is bounded below by a positive absolute constant, and increasing that clipping scale to Z can raise the upper bound. Comparability of t,u to T changes only the absolute constant.

Integrate by parts once in t using exp(i(t±u)s), with s≥1/2, before estimating the terms of the second sum. After summing their factorials the bound for the integrand, apart from O(T^(−4)) and fixed constants, is

    exp(a |K_±|) · (T⁻¹ + |∂_t K_±|).

The T⁻¹ includes differentiating the two inverse powers and the smooth cutoff. This integration by parts is valid at every k; summing absolute values afterwards costs at most the exponential and its derivative in the real majorant. The resulting squared shell bound is

    ≪ T^(−3)(1+L)^(2a) + T^(−2)(1+L)^(a−1),                        (5)

times at most a fixed power of log Z when T≥√Z. To see this, for fixed u the integral in h of (1+min(h,L))^(−a)/(1+h) through O(T) is bounded, allowing a logarithmic factor when T>Z. The integral without 1/(1+h) is O(T(1+L)^(−a)) since 0<a<1. Finally T⁻¹+x₀≪1/L up to the stated logarithms, with no such loss for T<√Z.

Multiply (5) by the first Cauchy factor and take square roots. For T≤Z the squared exponents are 2a+b−3=−.115 and a+b−3=−.835. The dyadic bounds are summable and the tail T≥√Z absorbs fixed powers of log Z. For Z<T≤Z^D the numerator powers saturate at L=Z and the dyadic tail stays negligible. Beyond Z^D, bound all sines by one directly in the first absolute moment. The prime factorial sum costs a fixed power of Z and the t integral contributes O(Z^(−D)). Choose D large enough before applying (4). This proves (1) on paper.

A separate ordinary angular check illustrates why pairing the two frequencies matters. On the simplex Σx_i=1 with measure dx₁⋯dx_{k−1}/(k!∏x_i), the integral of C² for fixed even k equals

    (1/(π² k!)) ∫∫ log((1+(t+u)²)/(1+(t−u)²))^k dt du/(t²u²).

For the derivation extend homogeneously, integrate the radial variable against exp(−r), and use ∫₀^∞exp(−x)sin(tx)sin(ux)dx/x=(1/4)log((1+(t+u)²)/(1+(t−u)²)). The radial integral for degree two is one. The ordinary identity alone does not estimate the shifted prime sum.

## What remains at the actual target

At each fixed k, small prime factors can be removed at arbitrarily small absolute cost on a leg opposite a fixed rough input. On the bulk, pairing one finite difference at the smallest prime gives |C|≪_k min_i x_i. If some x_i≤η, bound this by η^(1/2)∏_{q|d} x_q^(1/(2(k−1))) after removing the largest prime. The reciprocal sum of each positive log power is bounded independently of n. The same upper sieve, or its unweighted version on p, now gives O_{k,ν}(√η H)+o(H). Combining with (1), C can be trimmed against any fixed bounded rough opposite to squarefree even counts 2≤k≤K and prime factors ≥n^η, at any prescribed fixed absolute tolerance.

Concretely take T(v)=C(v)+π(v), with π the indicator of a prime. The earlier mixed calibration gives (T*π)(n)/H=2+o(1), where * denotes additive convolution. First trim C against π to A with the stated absolute bound, removing tiny opposite primes at power-saving cost. For each fixed retained angular profile the same mixed calibration gives (A*T)(n)/H=2 M(A)+o(1), with M(A) the ordinary coefficient of n/Z. For clarity the short moduli use the earlier restricted-prime-product Bombieri–Vinogradov estimate on boxes with the squarefree mask expanded. The principal density and first logarithmic derivative are those of the genuine prime calibration. Near √n the proof for a single midpoint zero requires only the upper bound for a rough shifted argument in a progression and the signed short-divisor estimate. For fixed A its unit mask can first be imposed: inputs of A divisible by a prime of n have multiplicity O(n^(1−η+o(1))) since all factors exceed n^η. At a divisor in a reduced class the upper sieve for this fixed roughness replaces Brun–Titchmarsh. The two-form upper sieve in the remaining free rough factor uses the fixed rough opposite cutoff instead of primality, changing only the constant. At the lower moduli, bounded continuous weights follow by box approximation: for an approximation tolerance the error against |T| on the fixed compact input is O(tolerance · H) by (1) and the upper bound for the prime input. This permits taking n large before reducing the mesh. [Mixed calibration and reciprocal tail](B012_OPPOSITE_MIDPOINTS.md#a-single-midpoint-zero-against-genuine-primes) · [Calibration on fixed prime products](B012_POLYNOMIAL_HALF_DIVISORS.md#removing-small-prime-factors-from-the-o-comparison)

The mass M(A) can be made arbitrarily close to 1. At fixed k its unrestricted signed angular mass is (7) of the preceding note, and truncation at a small prime exponent costs o_k(1) by the same single-difference bound. Sum the absolutely convergent series of those signed coefficients. Its value is (2/π)∫₀^(π/2)sin(2u)cot u du=1. Choose K large for both tolerances, then choose η small. Finally trim the opposite C against this fixed A to a possibly different profile D, using its actual bound and roughness. Combining the two mixed calibrations shows that for any ε>0 these successive cutoffs can be chosen so that

    | P/J − (A*D)(n)/H | < ε                                         (6)

for all sufficiently large even n, where P is the original prime mass. Both retained arguments now have only finitely many even factor counts and all their primes exceed fixed powers of n. The two cutoffs need not coincide. Equation (6) uses the actual reflected prime weight and the earlier P/J=(π*π)(n)/H+o(1). The even-even comparison table with opposite parity on its two sides still has zero mass on this retained support. The original two controls have B=±U on their prescribed common support.

What is missing is a pointwise positive lower bound on (A*D)(n), including all its mixed signs. For example, with ε=.001, a bound (A*D)(n)≥.01H at every sufficiently large even n would give P/J>.009 and, using S/J≤4 log 2+o(1), the original strict domination with c=1/200 there. A finite bridge remains. No positive inequality in (6) has been checked.

The paired-divisor replay at n=1048576 gave C*C=8471.37675. The semiprime-by-semiprime block was +11706.179, each of the two semiprime-by-four blocks −1720.934, and the four-by-four block +172.962. The six-or-higher blocks also entered the total. At n=30030 the two mixed four-prime blocks were each about −0.125. Another replay expanded both sides of the two-frequency factorization directly over prime labels (with repeats) at k=2,4 and obtained absolute discrepancies below 2·10^(−13). These observations test finite formulas; they do not bound the retained signed sum uniformly.

## The remaining covariance on the prime-tag lines

In (6) use the least prime p of m and the least prime q of v=n−m as the two tags. One may require both tags ≤n^(1/2−γ) for sufficiently small fixed γ at any chosen tolerance, after the other compact cuts. Only semiprimes can violate this bound for γ<1/6. At fixed least p in the narrow interval [n^(1/2−γ),√n] use the upper sieve on the remaining prime and its fixed rough opposite. Its reciprocal p sum is O(γ)+o(1), and both compact profiles are bounded at these fixed parameters. Endpoints m or v below a fixed relative bulk threshold can also be omitted at arbitrary fixed cost: sum over the tags of all but one prime on one compact leg, upper-sieve its remaining large prime and the opposite rough input in the short fixed relative interval. The fixed angular cutoffs give bounded reciprocal products. Summing dyadic bulk scales down to n/Z^B gives a bound proportional to the bulk threshold with constants depending on the compact cuts; beyond that use divisor moments. Alternatively keep finitely many small relative bulk intervals before taking their endpoint limit.

On every p a+q b=n line use the actual unit slots, a fixed small wheel W containing the primes through w, and the original signed cofactor lists. A cell fixes the physical residue m mod W and the bulk interval. Let F and G be the two signed marginal sums, N the number of admissible slots, and J₀ the sum of simultaneous weights. Put FG/N=0 at an empty cell. The preceding large-sieve estimate (4) applies to both entire compact profiles. On each fixed angular box the cofactor list is common as its tag varies. Ordering the cofactor primes and imposing the least-prime boundary can use maximal prefixes, or fixed angle boxes followed by a mesh limit. Boundary costs for fixed compact profiles are controlled by the same positive two-form sieve, also when a tag and cofactor prime have nearly equal log exponents: fix one of these primes in the harmonic sum, sieve the other as the free variable or sum it on the constrained log interval, choosing an unconstrained free prime when available. For semiprimes at the equal split the preceding endpoint deletion applies. One can also impose the least-prime inequality exactly as a second maximal prefix in the cofactor array.

The signed slot means thus have normalized product arbitrarily near M(A)M(D), and hence near one. Choose both truncations for their scalar mass as well as their physical tolerances. Use the local factor for the unit cells and first take n large at the fixed wheel; its normalized discrepancy is O(1/w). The exact residual is

    E = Σ_cells (J₀−FG/N).

Cutoffs can consequently be fixed so that |P/J−1−E/H|<.002 for all sufficiently large n. A lower bound E≥−.99H there would be sufficient for c=1/200, using the earlier semiprime upper bound. This is a one-sided inequality on the full signed residual. Estimates for one sign of the cofactor weights on its own do not establish it. [Actual slot count, local factor and maximal intervals](B012_OPPOSITE_MIDPOINTS.md#marginal-counts-with-the-largest-prime-fixed-on-each-side)

There is a restriction on where a deficit can occur after refining these cells. Suppose that a positive slot from the first list has input m_i=p a_i and a different slot from the second has input v_j=q b_j. For tags p≠q coprime to W, m_i+v_j−n=hWpq for a nonzero signed integer h. If |h|<min(p,q), then the two largest prime factors, counted with multiplicity, of |m_i+v_j−n|/W are exactly p and q. For a prescribed off-center target and W there are at most two tag orders in this range. This applies equally to nonzero signed entries of either sign. The number of actual cofactor choices on each tag line is still needed. Under the Dirichlet ERH refinement W≍n/(max(P,Q)² Z^B) from the cited work, tags of scales P,Q have |h|≪Z^B max(P,Q)/min(P,Q). The two-largest-prime conclusion holds throughout exponent boxes with max(P,Q)≤min(P,Q)² n^(−δ) for fixed δ>0. Singleton cells have zero covariance exactly. Neither uniqueness of tag labels nor the singleton identity bounds the other cells.

A replay used the bulk [n/8,7n/8], left k≤4 and P⁻(m)≥n^.11, right k≤6 and P⁻(v)≥n^.06, both tags ≤n^.49. At n=1048576 the wheel-2 signed covariance was −3198.0819. At n=30030 it was +0.3190 with the same definitions. In a second comparison both tags exceeded 7. At n=1048576 the unrefined covariance on that support was −2557.6719. With unit slots at W=210 and the full residue kept, the actual target sum was 5105.1522 and the product of slot means 5146.9901. Of the 12122 cells with both lists present, 980 had no simultaneous hit. The next estimate would have to control the signed occupancy on these nonsingleton cells after fixed local corrections, including the negative four-factor orientations. These numbers use illustrative finite cuts and do not certify the tolerances in (6).

With B₀ fixed bulk intervals, this also gives a finite bound for arbitrary exceptional nonzero shifts in the range |h|<min(p,q). For a set of offsets Δ=Wk with k in a prescribed set S, their entire contribution to the off-center part of FG/N in absolute value is ≤2B₀W |S| ‖A‖∞‖D‖∞. Indeed k fixes the unordered tags. At each tag order and physical residue there are at most N ordered pairs of slots at the required displacement. This is uniform over the angular ranges when tags and W satisfy the coprimality above. It gives a negligible normalized error if W|S|=o(n/Z²) for bounded profiles and a fixed number of bulk intervals.

At W=210 an independent shifted-pair enumeration gave a diagonal contribution Σ(1−1/N)J₀=804.27376 at n=1048576 on the same retained finite inputs. The off-center sum Σ F_i G_j/N was 828.45383 on 0<|h|<min(p,q) and 17.65778 on the other offsets. Their signed difference gives −41.83785. The smaller-offset part occupied 1221 distinct signed shifts. The test checked the two largest prime factors for each occurrence. The uniqueness condition provides no saving for a dense set of such shifts.

## Local factors at the off-center targets

For the same compact A,D (all their primes >n^η), take prime tags p,q≤n^(1/2−γ) in fixed relative bulk intervals. For H_i and G_j below use the actual signed entries of their two cofactor lists. Let W contain every prime through w, have no other prime divisor, and be coprime to the tags; n is taken large after the fixed cutoffs. Define R_w(v)=∏_{ℓ|v, ℓ prime>w}(1+1/ℓ). For each fixed b>0 there is an unconditional upper estimate

    Σ_{p,q,cells} (1/N) Σ_{i≠j} |H_i G_j| [R_w(m_i+v_j)^b−1]
          ≪_{profiles,γ,b} H/w + o_w(H).                              (7)

This allows fixed W, and also W chosen separately in tag dyadic boxes as a power of two times the fixed odd wheel, with W≍n/(max(P,Q)² Z^K) and sufficiently large fixed K. Including the finite list of bulk intervals changes the constant. The leading constant is independent of w. This is a bound on the effect of the remaining local coincidences for the real, occupied entries. The one-sided lower bound for E is still missing.

Here are the counts. Put Y=n/(pqW), and n₀ equal to the product of the primes of n outside W. Except at cells of negligible cost there are ≥cY φ(n₀)/n₀ slots. For fixed W this follows by counting the unit classes on the line, with O(τ(n₀)) error. For the growing wheels apply the previous large-sieve bound (4) also to the unit-slot list: after excluding the scalar endpoint error the sum of slot errors is ≪n Z^(C−K/2)+n^(1−c′) per tag box, with c′>0 since the tags exceed n^η. The coefficient C absorbs the fixed maximal cuts. The computed scalar slot error per cell from the cofactor totals is O(τ(n)/q) on the p leg. Its aggregate is ≪P W n^o(1)≪n^(1−η+o(1)) in these boxes. On cells below half their predicted size the actual N is at most a constant times this absolute discrepancy. Their whole unweighted product of absolute means is ≤‖A‖∞‖D‖∞ N, including an empty cell. R_w^b≤(log Z)^O_b(1) at arguments ≤2n, so increasing K pays also for this weight and all dyadic boxes.

For fixed nonzero h on the good cells, first sum over the raw line positions across all residues, before dividing by the common lower slot bound. Their raw interval length is O(n/(pq)), at least a fixed power of n. The actual cofactor arguments are two affine forms of slopes q and −p with sum relation p a+q b=n+hWpq. Sieve both for n^η-roughness at a sufficiently small fixed power of n. Outside pq the two roots coincide precisely at primes dividing n+hWpq. The exceptional integer never vanishes since p∤n. For primes of W the coincident roots are exactly at primes of n. After division by the slot lower bound the absolute count at this h is bounded by

    O( W 𝔖(n) /Z² · R_w(|n+hWpq|)^C₁ ).

Indeed the local factors at p,q are bounded (and these primes do not divide the shifted target). The factor n₀/φ(n₀) times the singular factors at the primes of n in W is O(𝔖(n)) with an absolute comparison constant. The two-form upper sieve has constants independent of the fixed wheel because its progression parameter here has not been restricted modulo W. The two compact weights can be bounded in absolute value by their fixed suprema after the true arithmetic restrictions have been kept for this sieve.

Finally sum over |h|≪Y. For ℓ>w dividing n+hWpq one has ℓ∤Wpq. Expand R_w^(C₁+b)−1 in its nonnegative squarefree divisor coefficients, bounded by C₂^ω(d)/d with all prime factors >w. This difference dominates R_w^C₁(R_w^b−1). Each d imposes exactly one residue class of h and d≤O(n). The sum over these h is ≪Y/w+Z^C₃: the principal nontrivial Euler product is bounded by ∏_{ℓ>w}(1+C₂/ℓ²)−1≪_b 1/w, and the floor errors sum to at most a power of Z. For a growing wheel Y≫Z^K, so choose K>C₃+5. For fixed W the error also has a power margin. The product W Y is n/(pq). Summing over all the actual prime tags costs only O_η(1) in the reciprocal weights. This proves (7).

Consequently replacing any bounded local multiplier on the off-center sum that differs from one by O(R_w^b−1) changes its normalized value by O(1/w)+o_w(1). This includes the variable part of the binary singular factors beyond w, with the absolutely convergent product of constant factors handled separately. Finite local coincidences may be incorporated in the wheel. The remaining issue is the signed occupation at the required simultaneous slot.

At n=1048576 and W=210 the sum of absolute off-center products divided by their true N, multiplied by Σ_{ℓ|n+Δ, ℓ>7}1/ℓ, was 27.938867. Restricting that last diagnostic weight to ℓ>31 and ℓ>127 on the same occupied inputs gave 6.064744 and 1.254089. The wheel was kept at 210 in all three finite diagnostics.

## Finite replays

Run each block from the repository root with Python 3.

### physical.py

```python
"""Compare the paired least-prime intervals and both genuine cofactor lists on the same target."""
from collections import Counter,defaultdict
from math import gcd, log, prod, pi
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(n);Z=log(n);weights={}; byk=Counter();pairs=Counter();seen=Counter()
    for v in range(2,n):
        f=[];j=v
        while j>1:
            p=sp[j];f.append(p);j//=p
        if len(set(f))!=len(f) or len(f)%2:continue
        def divs(ls):
            S=[(1,1)]
            for p in ls:S += [(d*p,-s) for d,s in S]
            return S
        L=log(v)
        direct=sum(s*max(1-2*log(d)/L,0) for d,s in divs(f))
        p,q,*tail=f; a,b=2*log(p)/L,2*log(q)/L
        if not tail:
            value=a;positive=a;negative=0.
        else:
            value=positive=negative=0.
            R=prod(tail)
            for d,s in divs(tail):
                e=R//d
                if d>=e:continue
                t=1-2*log(d)/L
                w=2*max(0.,min(a,t)-max(0.,t-b))
                t2=1-2*log(e)/L
                assert abs(w-2*max(0.,min(a,t2)-max(0.,t2-b)))<1e-10
                if s==1:positive+=w
                else:negative+=w
                value+=s*w
        assert abs(value-direct)<1e-9
        weights[v]=(len(f),value,positive,negative)
    L2=0; per=defaultdict(lambda:[0.,0.,0.])
    for m,(i,a,pp,mm) in weights.items():
        if n-m not in weights:continue
        j,b,qq,nn=weights[n-m]
        g=(min(i,6),min(j,6));orient=per[g]
        orient[0]+=a*b;orient[1]+=pp*qq+mm*nn;orient[2]+=pp*nn+mm*qq
        if a*b:seen[g]+=1
    for c,ps,ns in per.values():assert abs(c-ps+ns)<1e-6
    primes=sum(sp[p]==p and sp[n-p]==n-p for p in range(2,n-1))
    full=sum(v[0] for v in per.values())
    print(n,'primes, C*C',primes,round(full,5),'orientation totals',(round(sum(v[1] for v in per.values()),3),round(sum(v[2] for v in per.values()),3)),'blocks',[(k,round(v[0],3)) for k,v in sorted(per.items()) if abs(v[0])>1e-7])
    _,_,controls=arrays(n);assert controls==[1.,-1.]
if __name__=='__main__':
    for n in (30030,65536,135134,1048576):run(n)
```

### phase_kernel.py

```python
from cmath import exp
from itertools import product
from math import cos, sin, log, factorial
from random import Random
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
rng=Random(314159)
primes=(2,3,5,11,13,23)
x=[log(p)/log(20000) for p in primes]
maxerr=0.
for k in (2,4):
    for _ in range(4):
        q=rng.uniform(.8,1.)
        t,s=[rng.uniform(2.,45.) for _ in range(2)]
        W=[rng.uniform(.1,1.) for p in primes]
        def single(u,idx):
            last=q-sum(x[i] for i in idx)
            v=2*sin(u*last)
            for i in idx:v*=2*sin(u*x[i])
            return v
        direct=0.
        for idx in product(range(len(x)),repeat=k-1):
            prob=1.
            for i in idx:prob*=W[i]
            direct+=prob*single(t,idx)*single(s,idx)
        def kernel(sign):
            a=t+sign*s
            return sum(w*4*exp(-1j*a*v)*sin(t*v)*sin(s*v) for w,v in zip(W,x))
        sep=2*((exp(1j*(t-s)*q)*kernel(-1)**(k-1)).real-
               (exp(1j*(t+s)*q)*kernel(1)**(k-1)).real)
        maxerr=max(maxerr,abs(direct-sep))
        assert abs(direct-sep)<1.e-9
        for sign in (-1,1):
            a=t+sign*s
            coef=-sign
            alt=coef*sum(w*(1+exp(-2j*a*v)-exp(-2j*t*v)-exp(-2j*sign*s*v)) for w,v in zip(W,x))
            assert abs(kernel(sign)-alt)<1.e-10
rho=1.02
a=.72
b=rho*rho/a
assert 2*a+b<3 and a+b<3
print("max error",maxerr,"tilts",a,b,"exponents",2*a+b-3,a+b-3)
```

### covariance.py

```python
from collections import Counter,defaultdict
from math import gcd,log
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n, tag_floor):
    lo=n//8;hi=n-lo;Z=log(n);sp=least_factors(2*n)
    def profile(K,cut):
        ans={}
        for v in range(lo,hi+1):
            if gcd(v,n)!=1:continue
            p=sp[v]
            if p<=tag_floor or log(p)<cut*Z or log(p)>.49*Z:continue
            j=v;fs=[]
            while j>1:
                f=sp[j];j//=f
                if j%f==0 or len(fs)>=K:break
                fs.append(f)
            else:
                if len(fs)%2 or len(fs)<2:continue
                ls=[(1,1)]
                for f in fs:ls += [(d*f,-s) for d,s in ls]
                w=sum(s*(1-2*log(d)/log(v)) for d,s in ls if d*d<v)
                if abs(w)>1.e-12:ans[v]=p,len(fs),w
        return ans
    A=profile(4,.11); D=profile(6,.06)
    target=sum(a[2]*D[n-m][2] for m,a in A.items() if n-m in D)
    tags=[set(a[0] for a in f.values()) for f in (A,D)]
    def rows(W,wheel):
        terms=[0.,0.,0.]
        predicted=0.;shift_tags=defaultdict(set);nos=live=disjoint=0;parts=Counter();tail=Counter();cache={}
        for p in tags[0]:
            for q in tags[1]:
                if p==q:continue
                base=p*(n*pow(p,-1,q)%q);step=p*q
                cells=defaultdict(lambda:[0,[],[]])
                for m in range(lo+(base-lo)%step,hi+1,step):
                    if gcd(m,n)>1 or gcd(m*(n-m),wheel)>1:continue
                    C=cells[m%W];C[0]+=1
                    a=A.get(m);b=D.get(n-m)
                    if a and a[0]==p:C[1].append((m,a[2],a[1]))
                    if b and b[0]==q:C[2].append((m,b[2],b[1]))
                for N,F,G in cells.values():
                    predicted+=sum(v for _,v,_ in F)*sum(v for _,v,_ in G)/N
                    if F and G:
                        live+=1; disjoint+=not(set(i for i,_,_ in F)&set(j for j,_,_ in G))
                    if W!=210: continue
                    for m,x,ki in F:
                        for j,b,kj in G:
                            parts[ki,kj]+=(int(m==j)-1/N)*x*b
                            diff=m-j
                            if not diff:
                                terms[0]+=(1-1/N)*x*b
                            else:
                                nos+=1
                                if diff not in cache:
                                    v=n+diff; fs=set()
                                    while v>1:
                                        f=sp[v]; fs.add(f); v//=f
                                    cache[diff]=[sum(1/f for f in fs if f>w) for w in (7,31,127)]
                                for w,mark in zip((7,31,127),cache[diff]):
                                    tail[w]+=abs(x*b)*mark/N
                                assert diff%(W*p*q)==0
                                h=diff//(W*p*q)
                                if W>2 and abs(h)<min(p,q):
                                    d=abs(diff)//W
                                    fs=[]
                                    while d>1:fs.append(sp[d]);d//=sp[d]
                                    assert sorted(fs)[-2:]==sorted((p,q))
                                    shift_tags[diff].add((p,q))
                                    terms[1]+=x*b/N
                                else:terms[2]+=x*b/N
        assert all(len(v)<=2 for v in shift_tags.values())
        if W==210: assert abs(terms[0]-terms[1]-terms[2]-target+predicted)<1.e-7
        return predicted,live,disjoint,len(shift_tags),nos,terms,parts,tail

    Q0,*_=rows(2,1)
    if tag_floor:
        Q,live,disjoint,nshift,nos,terms,parts,tail=rows(210,210)
    else:
        Q,live,disjoint,nshift,nos,terms,parts,tail=rows(8,1)
    print(n,tag_floor,round(target,5),round(target-Q0,5),round(target-Q,5),live,disjoint,nshift,nos,
          [round(x,5) for x in terms],[round(tail[w],6) for w in (7,31,127)])
    assert arrays(n)[2]==[1.,-1.]
for target in (15908,30030,65536,135134,199982,1048576):
    for floor in (0,7):run(target,floor)
```
