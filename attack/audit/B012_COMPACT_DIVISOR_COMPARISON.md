# Issue 9. A bounded comparison for the signed divisor sum

The required inequality is B ≤ (1−c)U for one fixed c>0 on the required even targets n. On 1<m<n, (m,n)=1, P⁻(m)³>n, write P and S for the masses of primes and semiprimes with weight Λ(n−m) once per m. A square counts once and Λ includes proper powers. Then B=S−P, U=S+P. At every m the model with weight w(m)(1±λ(m))/K has λ(m) times its weight equal to ± its weight. All finite replays use the same support for the two signs. The comparisons below use the genuine prime value of Λ and arithmetic of its distribution. Applying them to a parity model would require a false identification of its reflected prime part. These are paper deductions and finite calculations. No strict checker has accepted the issue theorem.

## Largest primes of two matched divisors

Use the sharp low sum from (6) in the previous handoff, with D=⌊n^(1/2−δ)⌋. On squarefree m>D² in that sum, p=P⁻(m), d|m/p, D/p<d≤D, and e=m/(pd). The coefficient is μ(d) for each ordered occurrence with the same reflected weight. In the bulk both d,e>1. Fix the two distinct largest primes s<t of these sides without choosing an orientation. Necessarily t=P⁺(m/p). Set A=m/(pst)=FL with F the product of primes of A below s and L the product above s. The two sides with largest primes s,t have sizes sz and tA/z for z|F. All multiplicities for these two fixed primes give exactly

    −Σ_{z|F} μ(z) [1_{D/(ps)<z≤D/s} + μ(A) 1_{tA/D≤z<ptA/D}].      (1)

If both sides are at most D they both exceed D/p. Their joint weight is therefore −(1+μ(A)) times the signed divisor sum on [tA/D,D/s]. Each individual orientation interval has ratio p between its endpoints. All free primes exceed p. Two of its admissible divisors cannot divide one another. Thus moving one free prime across the factorization takes it out of that interval. At fixed anchors, opposite signs in the matched sum require two incomparable divisors whose symmetric difference contains at least three primes. Nonzero matched contributions require even Ω(A), hence at least seven left primes to see both signs there.

This possibility occurs with p=3, F=5·7·11·37, L=1, s=41, t=439, D=17003, v=17·65537, n=m+v=770301394. The divisors z=385 and 407 give (d,e)=(15785,16243) and (16687,15365), with opposite signs. The reflected v is a unit, squarefree and satisfies the finite cuts y=5,Y=30000 of the previous right weight. There are also asymptotic configurations with both choices away from endpoints. Take primes of sizes near the log proportions .04 for p, (.05,.06,.07,.11) for the free factors, .30 for s, .37 for t. Choose these in fixed dyadic intervals about the stated powers of a common scale x and take v a product of distinct primes of orders x^.4 and x^.6. The choices place the displayed paired sides at log proportion .48 of n and fit D for fixed 0<δ<.015. Small open perturbations on the factor simplex preserve the inequalities. On the three-prime shapes A=1 there is only one allocation and its matched sign is negative. Formula (1) supplies no pointwise favorable pairing there. [Previous signed sum and orientations](B012_OFFSET_PAIRS_AND_LARGEST_PRIME.md)

The ordered enumeration at n=4194304 had 26130 opposite-sign matched occurrences, which canceled exactly. The negative matched prime pairs contributed −246151.073 and positive matched cofactors +66418.968. The separate seven-prime example above is required to see both signs with fixed anchors. The companion replay also exhibits high five-prime rows with H=6 and H=−2 at the stated 19/125 cut.

## The dense prime-denominator probe

Use the prime endpoint rows of (7) and the two signed ends in the last handoff. Write M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, X/2≤r≤3X/5, (r,n)≤M^o(1), 9M/5≤t<2M, (t,n)=1, ar+tz=n. The extended interval of a has length <t. Each eligible t contributes at most one lift per row. A composite t shares this property, since (r,t)=1 on a hit. The same mark μ(a)(1−1/t)[M log(t)/(t log M)−g₀ρ(a(n−ra))], log kernel and endpoint signs are used on every extension. Include the integrated log remainder if using the whole probe. The bound for a mark including the integral is O(log M). Let P_r be this marked prime sum. Here the subscript distinguishes it from the physical mass P.

Take 0<α<θ<1/12. Choose a real cutoff L that equals 1 through α and 0 from θ onwards. One choice interpolates by 1−10u³+15u⁴−6u⁵ in the rescaled interval. Set

    K(t) = (Σ_{d|t} μ(d)L(log d/log M))².

It is 1 on every prime in the probe. On t=ℓb with ℓ prime >M^θ and 1<b≤M^α, it vanishes exactly because Σ_{d|b}μ(d)=0. For all sufficiently large M this kills composites with P⁺(t)>2M^(1−α). The inequality α<θ<1/12 ensures that such a prime cannot repeat in t. More generally one may use the radical of the cofactor when the large prime has been removed to its full multiplicity.

Under Dirichlet ERH let C_r be the same signed sum over composite denominators with weight K(t). Then, for some η>0 at fixed θ,

    ‖P_r+C_r‖_{ℓ²(r)} ≪ M^(1−η)√X.                                 (2)

Expand the square by j=[d,e]≤M^(2θ) with coefficient bounded by τ(j)². Apply the complete-residue Möbius estimate (8) after switching to jz|n−ra. It costs M^(1/2+o(1))X per j in row norm, as in the short-divisor proof for the previous prime probe. Its proof applies separately to the interval ends, smooth marks, and fixed unit mask on t. Because X≍M^(2/3) and 2θ<1/6, summing over j saves a power compared with M√X. An added divisibility test on the endpoint offset by q≤M^κ costs q^O(1), leaving a saving for sufficiently small fixed κ. This uses genuine μ on the a leg. The synthetic nonnegative replacements of μ need not satisfy (2). [Complete-residue estimate](B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md) · [Offset congruences](B012_OFFSET_PAIRS_AND_LARGEST_PRIME.md)

The small factors of t can be removed at an absolute cost tending to zero on this scale. Fix small ν>0. For a prime ℓ≤M^ν dividing t, put x=log ℓ/log M and J_x(u)=L(u)−L(u+x). Pair the divisors with and without ℓ. The sum before squaring becomes Σ_{d|t,(d,ℓ)=1}μ(d)J_x(log d/log M), even when ℓ²|t. Over ℓ|t≤2M its squared sum is

    ≪_L (M/ℓ) x²/log M + O(M^(2θ+o(1))).

For a proof use integer counting after lcm expansion. The main quadratic form has density 1/j at j=[d,e]. For g(d)=1/d, h(d)=1/φ(d) on squarefree d it diagonalizes to Σ_r y_r²/h(r), with y_r=Σ_{r|d}g(d)μ(d)J_x(log d/log M). The function J_x is a superposition of ramps (a−u)₊ with coefficient J_x''(a)da and ∫|J_x''|≪_L x. For one ramp, |y_r|≪h(r)/log M uniformly in the endpoint. Indeed Σ_{j≤t}μ(j)log(t/j)/j=O(1), even without the prime number theorem: expand the harmonic number H_{⌊t/j⌋} and use Σ_{j≤t} μ(j)H_{⌊t/j⌋}/j=1 and Σ_{j≤t}μ(j)/j=O(1) from the floor divisor identity. Excluding primes of rℓ costs at most ∏_{p|rℓ}(1−1/p)⁻¹. Now Σ_{r≤M^θ}h(r)≪log M. The unit mask on actual t may be dropped for this nonnegative upper bound. Summing over ℓ uses Σ_{ℓ≤M^ν}(log ℓ)²/ℓ≪(ν log M)², and the remainders save a power when ν+2θ<1. Multiplying by the pointwise mark bound and using the one-lift count gives O_L(ν² M)+o(M) on each row. The same ramp estimate for L itself bounds the whole composite absolute mass before the log mark by O_L(M/log M). After removing small factors, squareful t cost O(M^(1−ν+o(1))) per row.

In (2) one may therefore keep only squarefree composites with

    M^ν < P⁻(t) ≤ P⁺(t) ≤ 2M^(1−α).                                (3)

The new error in row norm is O_L(ν² M√X)+o(M√X). Cauchy in r transfers this estimate to either or both legs of the full ordered endpoint square at cost O_L(ν² M²X)+o(M²X). Here ‖P_r‖≪M√X by the one-lift count and the elementary upper bound for primes in T. This is an arbitrarily small fixed allowance after choosing ν, as distinct from the power saving before the restriction. An arbitrary coupled weight on a pair of offsets cannot be inserted into this final Cauchy step. In particular (3) by itself proves no saving for the unrestricted dense frequency band. The finite replay at 2²⁰ gave P_r² summed over rows equal to 42.66065 while −ΣP_r C_r restricted to the displayed finite compact cut was −16.12898. It was +6.10078 at 2²². The short-side correction is significant for those finite parameters.

## A comparison with a fixed main coefficient at each physical target

Write Z=log n, J=𝔖(n)n/Z with the binary singular series of the previous handoff. Choose 0<θ<1/4, R=n^θ, w=Z/(log Z)², W=∏_{p≤w}p. Use only squarefree d≤R with (d,nW)=1 in the next divisor sum. On their primes put g(p)=1/(p−1), h(p)=g(p)/(1−g(p))=1/(p−2), and extend multiplicatively. Put G=Σ_{d≤R}h(d), restricted in the same way. Define

    λ_d = μ(d) ∏_{p|d}(1−g(p))⁻¹ Σ_{j≤R/d,(j,d)=1} h(j)/G,
    T(v) = log v · 1_{(v,nW)=1} (Σ_{d|v}λ_d)²,    C(v)=T(v)1_{v composite}.

Use T=C=0 at v≤1. The sum on j uses the same allowed primes. One has λ₁=1 and |λ_d|≤1: the numerator without sign includes j times every divisor of d among the terms of G. For Q_g=Σ_{d,e}λ_dλ_e g([d,e]), the identity g([d,e])=g(d)g(e)Σ_{r|(d,e)}1/h(r) gives Q_g=Σ_r y_r²/h(r) with y_r=Σ_{r|d}g(d)λ_d. The normalization is Σ_r μ(r)y_r=1. Cauchy's inequality is an equality at y_r=μ(r)h(r)/G, which inverts to the above λ. Thus Q_g=1/G.

For a nonnegative fixed left profile A of squarefree products of a fixed number of primes all >n^a for some fixed a>0, write f for its natural angular mass: ΣA(m)=(f+o(1))n/Z. Here the profile is a bounded Riemann-integrable function of the log proportions, with boundaries of measure zero. Primes, unordered rough semiprimes and all later positive or negative parts meet these conditions up to negligible boundary terms. Distinct primes are in unordered tuples with the factorial weight; prime squares in the original detector can be restored with power-saving cost. For every fixed profile, uniformly at even n→∞,

    (A*T)(n)/J = k f + o(1),
    (A*C)(n)/J = k f − (A*Λ)(n)/J + o(1),       k=1/θ.              (4)

The convolution is additive with 1<m<n. On a unit prime v>R, T(v)=Λ(v). Unit primes ≤R and proper powers contribute O(n^(1/2+o(1))) against divisor-bounded left coefficients. Primes of n are excluded by the physical unit mask, and cost at most a logarithmic power for the original reflected Λ. To evaluate A*T, first use boxes of prime exponents and an integer endpoint. Expand the square and the condition (v,W)=1. The modulus divides W[d,e]≤n^(2θ+o(1)); each congruence m≡n mod q is reduced after omitting small primes of n from the inclusion and exclusion and imposing (m,n)=1. Removing m that shares a prime with n from the unmasked sum costs O(n^(1−a+o(1))) against this right weight: such a prime exceeds n^a. The admissible d,e already exclude n. Progression estimates for primes and products of primes in prescribed intervals apply below the square root with any fixed log saving. Squarefree moduli have at most a fixed divisor power of multiplicities. Cauchy absorbs those powers using the individual discrepancy bound O(n log^C(n)/q) for box profiles. Replacing reduced left mass by ordinary mass in a main term omits primes of q exceeding n^a, at a power-saving total cost after summing reciprocals of moduli. Replacing log v by Z introduces o(J) after the main unlogged positive sum has been bounded. For v<n/Z^B use a fixed divisor moment on v, bounding A pointwise and taking B sufficiently large. Else log v=Z+O_B(log Z). Finally approximate angular profiles above and below by finite meshes, using positivity of T. [Liu, Park and Song, Theorem 3.2](https://people.math.harvard.edu/~pspark/boundedgaps.pdf)

The resulting coefficient before taking the limit is Z(ΣA)V_n(w)/G, where V_n(w)=∏_{p≤w,p∤n}(1−1/(p−1)). To see its uniform asymptotic put

    E = V_n(w)/𝔖(n)
      = ∏_{p|nW}(1−1/p) ∏_{p∤nW}(1+1/[p(p−2)]).

Factoring the Dirichlet series of h by ζ(1+s) gives an absolutely summable regular factor with value E at 0. Its only nonconstant local coefficients are −1/p at excluded primes, and 2/[p(p−2)], −1/[p(p−2)] at the first two powers of allowed primes. Its weighted absolute coefficient sum at weight j^(1/log Z) is O((log Z)^C), uniformly here. For excluded primes split at Z². The smaller ones use the reciprocal prime sum and the larger divisors of nW cost O(1) by their number and ∑_{p|nW}log p=O(Z). Convolving with the harmonic sum gives G=E log R+O((log Z)^C); the same additive error holds with any 1≤R'≤R. Also E≫1/log Z. This gives (4) and controls the errors when k is fixed independently of the desired margin.

The ordinary total satisfies Σ_{v≤n} C(v)=(k−1+o(1))n. To check it, let Q₁ be the same lcm form with density 1/[d,e]. Its optimizer with λ₁=1 has denominator G₁ with h₁(p)=1/(p−1) and therefore Q₁≥1/G₁≥1/G. For the opposite bound realize each form as the expectation of a square under independent local divisibility indicators, with probabilities 1/p or 1/(p−1). The ordinary likelihood for a non-hit divided by the other likelihood is 1+1/[p(p−2)], and for a hit it is <1. Hence Q₁≤(1+O(1/w))/G. Counting integers in the resulting lcm multiples with (v,nW)=1 introduces O(τ(nW)R² log^C n)=n^(2θ+o(1)) error by partial summation, including the factor log v. The ordinary density φ(rad(nW))/rad(nW) is (1+O(1/w))E. Subtract the primes by the prime number theorem.

C has ordinary Bombieri–Vinogradov distribution to n^(1/2−δ) for every fixed δ>0, with its actual coprime mass in the main term. For T in a reduced class mod q, expand the lcm test and the mask (v,nW)=1. Counting intervals costs n^o(1)R² per q, uniformly over the class and endpoints. Repeating the count with a reduced-class average produces the same principal term and error. Thus the T discrepancies save a power up to n^(1−2θ−ε). The difference T−C agrees with Λ except for the small primes, excluded prime divisors of n and proper powers. For small prime corrections an interval progression costs O((1+R/q)log^C n) per class. For proper powers in BV one may equivalently use the usual BV theorem for the prime-only log weight. This avoids the crude sum of a square-root error at every modulus. For the ordinary mass calculation and for a single physical convolution the elementary proper-power count suffices.

## The high left factors and the remaining signed sum

Fix ξ=19/125. Use squarefree left m with P⁻(m)>n^σ and impose (m,n)=1. Put H_D(m)=Σ_{d|m,d≤D}μ(d) there and zero outside. For fixed δ and arbitrarily small fixed σ>0 the signed sum H_D*C is small on the scale J. The principal terms deserve care because the new right comparison allows prime factors just above w. Apply the fundamental lemma of the one-dimensional sieve in m after expanding a squarefree n^σ-rough d≤D with its sign, at auxiliary level n^(δ/2). Distribution of C applies to the combined moduli below n^(1/2−δ/2); the multiplicities are divisor-bounded, and the total discrepancies still save arbitrary logarithms. For the latter assertion on C split into T, with its individual power-level remainder, and the prime-only BV term with the trivial individual count. Drop nonsquarefree m from the rough result at cost n^(1−σ+o(1)) using |C|≤n^o(1).

Interchange the reduced-mass principal sums with each nonnegative C(v) before evaluating them. For fixed v the density is 1/(ℓ−1) at ℓ∤nv and zero on ℓ|nv. The main factor for small sieve primes is V_{nv}(n^σ), common to every admissible d. It is O(𝔖(n)/(σ Z)) uniformly: for (v,W)=1 the missing factors of v satisfy Σ_{ℓ|v,ℓ>w}1/ℓ=o(1) uniformly, by Mertens between w and Z and the count of larger prime divisors. The same argument gives V_{nv}(z)/V_n(z)=1+o(1) uniformly in z. The signed d-sum of μ(d)/φ(d) tends to Dickman's ρ((1/2−δ)/σ), uniformly after imposing (d,nv)=1. Removing prime divisors of nv above n^σ costs o_σ(1) in this reciprocal sum. Replacing φ(d) by d has the same accuracy. Integrate the alternating prime-exponent simplices with minimum exponent σ to obtain the Dickman delay equation, as in the prior handoff. The absolute d-sum is O(1/σ). Thus

    |(H_D*C)(n)|/J ≪ k [ρ((1/2−δ)/σ)/σ + exp(−c₀δ/σ)/σ²] + o(1).    (5)

The positive upper and lower sieve estimates are applied before restoring the sign of each d. Their constants are uniform in the omitted primes, by the ordinary dimension-one product upper bound. The same proof works when the exponent of D varies over a fixed closed subinterval below 1/2. [Previous derivation of the rough signed sum](B012_OFFSET_PAIRS_AND_LARGEST_PRIME.md)

In the bulk m>D² with P⁻(m)>n^ξ replace H_D by H at √m. The error in absolute value is O_ξ(kδ)J+o(J) by (4) applied to the positive angular profile counting divisors crossing the cut. At most six primes occur, and each crossing is a strip of width O(δ) in log proportions around 1/2. Rows m≤D² cost n^(1−2δ+o(1)). On prime inputs in the bulk H=1. For even numbers of distinct prime factors H=0 by complementary divisors. On three primes H=−2 when all three factors are below √m, and zero otherwise. On five primes every single factor is below √m since 4ξ>1/2. If b is the number of two-prime products above √m, then H=6−2b. Such heavy pairs meet pairwise, so b≤4. Define T₊ and T₋ to be the positive and negative parts of H−1_prime on this high support, with natural angular masses t₊,t₋. Put a=1+t₊−t₋. All three high-factor profiles have fixed cuts and the exact angular masses in (4).

Define R_ξ on m=pde>D², 1<m<n, (m,n)=1, squarefree, by

    R_ξ = Σ_{n^σ<p=P⁻(m)≤n^ξ, d|m/p, D/p<d≤D} μ(d) C(n−m).         (6)

From the prime case of (4), add and subtract H_D*C and use (5) and the high profiles. For any positive tolerance first fix θ, then take δ sufficiently small, then σ sufficiently small and finally n sufficiently large. One obtains

    P/J = a k + R_ξ/J + ((T₋*Λ)(n)−(T₊*Λ)(n))/J + O(tolerance).     (7)

More explicitly the errors in (4) tend to zero at fixed parameters and the total comparison error in (7) can be made smaller than any prescribed number. A second application of (4) to a fixed nonnegative profile A with independently chosen θ' approaching 1/4 gives limsup (A*Λ)/J ≤4 f since C≥0. In particular limsup S/J ≤4 log 2. This coefficient 4 need not be attained at finite n. Hence (7) gives a sufficient lower estimate using the exact centering constant (k−1)a and geometric margin a−4t₊.

For the marked triples let t₃ be the integral of 1/(6xyz) over x+y+z=1, ξ≤x,y,z≤1/2 in dx dy. Let t₅ be the corresponding five-prime mass with all components ≥ξ and no further cut. On each such five-prime row the cost in t₋+3t₊ is at most 18. Thus

    a−4t₊ = 1−t₋−3t₊ ≥ 1−2t₃−18t₅ > 0.00215043.                      (8)

The rational computation below bounds t₃ by 0.46344586699440 on a square grid, allowing all cells touching the domain. For t₅ write x_i=ξ+(1−5ξ)u_i on the simplex Σu_i=1. The function 1/∏x_i is convex, by convexity of its logarithm. For given u it is bounded by its expectation at the empirical frequencies of 300 independent draws with probabilities u. Integrating u uniformly makes all weak compositions of 300 into five parts equiprobable by the elementary Dirichlet integral. The fivefold polynomial product in the replay evaluates this upper sum with upward rounding of each reciprocal. Multiply by (1−5ξ)^4/(4!5!). The resulting t₅ upper bound is below 0.003942102. All comparisons in the replay use exact integers or rationals.

For example, with θ=6/25 and k=25/6, the pointwise estimate

    R_ξ/J + (19/6)a ≥ −0.001                                           (9)

for all sufficiently large even targets with the chosen cuts would suffice. Taking the combined analytic and asymptotic allowances below 0.0002 would give P/J>0.0009 and S/J<2.78, hence B≤(1−1/2000)U for those targets. The estimate (9) is unproved. A result quantified down to small targets would also require its finite bridge, including targets with U=0 where the issue inequality holds directly. The threshold 19/125 improves on the earlier fifth-power split at a fixed finite comparison coefficient.

## Smoothing both divisor cutoffs

There is an absolute tail estimate independent of the initial roughness σ. Replace H_D on the left by H_F(m)=Σ_{d|m}μ(d)F(log d/Z) with the same masks. Let F be a smooth average of the sharp cut over exponents between 1/2−2δ and 1/2−δ: it equals 1 below the interval and 0 above. Extend F smoothly with compact support on the whole real line, retaining these values for u≥0. Equation (5) integrates over the cut, and (7) holds with the correspondingly averaged low sum R_F. Replacing the bulk threshold by n^(1−2δ) throughout costs n^(1−2δ+o(1)). On low bulk rows the left indicators of primality vanish, so the signed sum here is H_F itself. Two-factor rows with least factor ≤n^ξ have H_F=0 there for small δ since their other factor exceeds n^(1/2). For each fixed F, B₀>1 and arbitrary λ∈(0,ξ), r₀≥1, the contribution in absolute value of the low sum on P⁻(m)≤n^λ or Ω(m)>r₀ is

    ≪_{F,B₀} k J (λ + B₀^(−r₀)) + o_{F,σ,λ,r₀}(J).                 (10)

Use positivity C≤T. At fixed σ the finitely many squarefree profiles with prime factors >n^σ can be treated by (4). Bound their limiting angular mass first, which avoids any claim of a distribution theorem uniform in the number of factors or a Fourier frequency. Fourier inversion on a squarefree product gives exactly

    H_F(m)=∫ F̂(t) ∏_{p|m}(1−exp(2πit log p/Z)) dt.

For proportions x on the limiting simplex, the absolute value in each factor is at most g_t(x)=min(2,2π|t|x). Write l_t(x)=g_t(x)/x on 0<x≤1 and zero elsewhere. Then ‖l_t‖∞≤2π|t| and ‖l_t‖₁≤2log(2+|t|)+O(1). For r unordered prime factors the natural weighted mass is bounded by l_t^{*r}(1)/r!. For every u the density Σ_{r≥1}B₀^r l_t^{*r}(u)/r! is O_{B₀}((1+|t|)^(1+2B₀)), by bounding one factor in sup norm and the rest in L¹. This proves the second tail after integration against the rapidly decaying |F̂|. For the first tail, mark one factor with 0<x≤λ. Its integral is O(|t|λ), and the remaining density at 1−x is bounded by the same estimate. There is no empty-convolution atom there. The constants are independent of σ. One can choose λ small and r₀ large before choosing σ in (5). A very narrow smoothing interval can make the constants in (10) large. In particular a numerical ν or λ with a stated small error needs their values or a separate explicit bound.

A different choice on the right allows an upper and lower cut on its prime factors as well. Replace λ_d by μ(d)L(log d/Z), with (d,nW)=1 and the smooth plateau L from the dense probe, now at 0<α<θ<1/4. Call the resulting functions T_L,C_L. The agreement on large genuine primes and the discrepancies below n^(1−2θ−ε) still hold. In (4) and (7) use

    k_L=∫₀^θ |L'(u)|² du.

Here is a verification of that coefficient and of the cost of small factors. For a ramp (b−u)₊ and allowed squarefree r, the diagonal coordinate y_r equals μ(r)g(r)M(n^b/r;r)/(Z), with M(t;r)=Σ_{j≤t,(j,nWr)=1}μ(j)g(j)log(t/j). It vanishes when t≤1. To compare with Σ μ(j)log(t/j)/j, divide the Dirichlet series for μg restricted away from nWr by that of μ(j)/j. At excluded primes the local quotient has coefficients 1/p^i for i≥1. At allowed primes its coefficients are −1/[p^i(p−1)] for i≥1. Its value at zero is E⁻¹∏_{p|r}(1−g(p))⁻¹. The absolute coefficient sum is ≪E⁻¹∏_{p|r}(1−g(p))⁻¹ and the sum with weight j^(1/log Z) is O((log Z)^C), uniformly in r≤R. These follow from the same split at Z² as for G. The prime number theorem with its classical error term gives Σ_{j≤t}μ(j)log(t/j)/j=1+O_A(log^(−A)(2t)) as t grows, via partial summation at the simple zero of 1/ζ at 1. For t≥exp(√Z), convolve this estimate with the quotient, splitting at √t. Thus y_r equals μ(r)h(r)/(ZE) up to O_A(g(r)Z^(−A)) there. For all t the elementary bounded ramp estimate gives |y_r|≪ h(r)/(ZE).

The boundary n^b exp(−√Z)<r<n^b has h-mass O(E√Z+(log Z)^C) uniformly in 0≤b≤θ by the earlier harmonic convolution. Therefore the covariance Q_g of two ramps with endpoints b,c is min(b,c)/(ZE)+o(1/(ZE)), with absolute error uniform over the endpoints. For L a linear combination, or an integral of ramps against its integrable L'', this covariance gives Q_g=(∫|L'|²+o(1))/(ZE). Indeed the mixed derivative of min(b,c) gives the usual L² inner product of ramp slopes. The ordinary calculation uses g₁(p)=1/p, h₁(p)=1/(p−1), E₁=∏_{p|nW}(1−1/p); its regular factor on allowed primes has value one at zero. Since E₁/E→1, it gives the ordinary composite mass (k_L−1+o(1))n. The quintic profile with α=1/25 and θ=6/25 has k_L=50/7. Its centering in the analogue of (9) is (43/7)a. [Classical prime number theorem and Dirichlet series](https://terrytao.wordpress.com/2021/02/12/246b-notes-4-the-riemann-zeta-function-and-the-prime-number-theorem/)

For a positive fixed left profile A of angular mass f, the physical convolution A*C_L restricted to P⁻(v)≤n^ν is bounded by

    O_L(f ν² J)+o_{A,ν}(J),       0<ν<1/2−2θ.                      (11)

Only allowed ℓ>w occur. On ℓ|v, pair divisors with and without ℓ exactly as for (3). The added congruence costs ℓ≤n^ν; the modulus still lies below the distribution level of A. Summing the lcm expansion over ℓ and [d,e] costs at most a fixed divisor power per modulus, including the choices of the distinguished ℓ. The mean at ℓ contributes g(ℓ)=1/(ℓ−1). The remaining diagonal uses the primes allowed earlier with ℓ also excluded. The all-endpoint bound |y_r|≪h(r)/(ZE) holds after this omission with an extra factor (1−g(ℓ))⁻¹≪1. Apply it to the ramp mixture for L(u)−L(u+log ℓ/Z), whose total absolute ramp coefficient is O_L(log ℓ/Z). This bounds the quadratic form by O_L((log ℓ/Z)²/(ZE)). Summing g(ℓ)(log ℓ/Z)² costs O(ν²); the same positive small-prime mask supplies V_n(w). The box approximation to A sandwiches the entire nonnegative sum over ℓ. Thus no equidistribution of a prime profile weighted by an uncontrolled sign is needed. At fixed λ,r₀ this applies to |H_F| on each of the compact left factor boxes from (10). For squareful right v with P⁻(v)>n^ν the trivial total is n^(1−ν+o(1)). If v has a prime above n^(1−α), its cofactor lies below n^α and the flat part of L makes C_L(v)=0. We may thus seek the signed residual on finite ranges of factor counts, with fixed positive minimum log proportions on both sides and the stated upper cut on the reflected largest factor. The additive reflection v=n−m and the signs of H_F still couple all these choices.

## Moduli above the square root in the low sum

With θ=6/25 the comparison T, or T_L, has power-saving discrepancy summed over all q≤n^.509 by the integer count. With C=T−(prime part), at the particular residue n the same holds with arbitrary log savings on the subfamily of squarefree n^.004-fourfold densely divisible q coprime to n. Use the prime-distribution theorem MPZ⁽⁴⁾[1/200,1/200]. It covers n^.509 with slack on dyadic scales x≥n/log^B n, and n^.004≤x^.005. The allowed prime set can omit the primes dividing n, so the common residue n is permitted. The shorter initial segment can be treated by integer counts (including the ordinary prime-only bound ≤log n in the small segment) with B arbitrarily large; T has its own discrepancy on every interval. Removing excluded small primes and proper powers from the Λ sum here is harmless even beyond the square root: for the single class n, each exceptional v≠n hits at most τ(|n−v|) moduli. The possible endpoint v=n costs O(n^.509 log n). [Polymath, Definitions 2.1–2.3 and Theorem 2.4(i)](https://msp.org/ant/2014/8-9/ant-v8-n9-p03-p.pdf)

Here is one application retaining both actual signs. Take fixed 0<τ<.003 with σ<τ/2 and select in (6) the terms with n^(τ/2)<p≤n^τ and q=pd fourfold n^.004-densely divisible. The remaining constraints on q are (q,n)=1, p=P⁻(q), squarefree q, and D<q≤pD. The least prime determines the orientation uniquely. With M_C=Σ_{v≤n}C(v) and V_n(p⁻)=∏_{ℓ<p,ℓ∤n}(1−1/(ℓ−1)), the selected contribution is

    M_C Σ_{selected q} μ(q/p) V_n(p⁻)/φ(q)
      + O((k/τ) exp(−c₁·.003/τ) J) + o(J).                         (12)

This also holds for any subset selected by q alone. To prove it sieve the condition that m has no smaller prime, with upper and lower auxiliary weights supported on l≤n^.003, all primes of l below p. Then ql is squarefree, below n^.506 and still fourfold n^.004-densely divisible. Products of two i-tuply y-densely divisible numbers are again such: induct on i. For desired divisor bound T≤y n₁ split n₁ and join n₂ to the complementary part using the lower-order induction. For T>y n₁ split n₂ at T/n₁ and join n₁ to the selected divisor. The definitions also give monotonicity in the order. Smooth l qualify at every order. Apply the discrepancy theorem before restoring the signs, with divisor multiplicities absorbed by Cauchy for the prime part and the explicit integer remainder for T. Pass each reduced principal mass through the nonnegative individual v exactly as in (5). Since p≥n^(τ/2), imposing (q,v)=1 in the total mass changes it by at most n^(1−τ/2+o(1)) per q, before its factor 1/φ(q), and V_{nv}(p⁻)=(1+o(1))V_n(p⁻) uniformly. The squarefree and bulk repairs cost n^(1−min(τ/2,2δ)+o(1)). For each p the rough reciprocal sum over D/p<d≤D is O(1) by the ordinary upper sieve and partial summation; V_n(p⁻)≪𝔖(n)/(τZ) and Σ1/p=O(1) on this p interval. These give the absolute error in (12). It can be made small at small fixed τ. The statement leaves all other ranges of q in (6).

Fourfold dense divisibility allows some q with prime factors above n^.004. For example, start with a prime L of order n^.02 and successively adjoin four disjoint smooth products S_i with yS_i≥L∏_{j<i}S_j, y=n^.004. If the previous core is (i−1)-tuply dense, split a divisor bound T≤yS_i using S_i alone and attach the core to its complement. If T>yS_i, use the whole core and a divisor of S_i at T/core. This proves the i-tuple property by induction and the product closure above. Smooth pool sizes near exponents .025,.05,.10,.20 satisfy the recursion. Additional smooth factors retain the property and can place q in the required shell. The preceding estimates say nothing comparable for a balanced pair of large prime factors with no such factors available to split.

## Finite replays

Save the named Python blocks from both notes in one temporary directory and run them from the repository root. Some import the shared divisor and cutoff functions from shapes.py in the companion material. All checks are finite. Floating-point comparisons are used for logarithmic weights, and the angular enclosures and local jump identities use integer or rational arithmetic.

### shapes.py

```python
"""Check smooth divisor differences, the compact transfer and the original physical controls."""
from itertools import combinations
from math import gcd, isqrt, log, prod
import sys
sys.path.insert(0, 'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def divisors(primes):
    terms = [(1, 1)]
    for p in primes:
        terms += [(d*p, -s) for d, s in terms]
    return terms

def ramp(x, a, b):
    if x <= a: return 1.
    if x >= b: return 0.
    t = (x-a)/(b-a)
    return 1-t**3*(10+t*(-15+6*t))

def run(n, small, right, rough, left, top):
    sp = least_factors(n)
    lam, kinds, controls = arrays(n)
    def factors(v):
        f = []
        while v > 1:
            f.append(sp[v])
            v //= f[-1]
        return f
    sums = [0.]*9
    giant = small_divisor = fives = 0
    for m in range(2,n-1):
        v = n-m
        if gcd(n,m)>1: continue
        rf = factors(v); rad = sorted(set(rf))
        rr = divisors(rad)
        def L(d): return ramp(log(d),log(small),log(right))
        t = sum(s*L(d) for d,s in rr)
        for p in rad:
            split = sum(s*(L(d)-L(d*p)) for d,s in rr if d%p)
            assert abs(split-t)<1e-12
            small_divisor += int(p<=small)
        if v!=sp[v] and rad[-1]>right and 1<v//(rad[-1]**rf.count(rad[-1]))<=small:
            assert abs(t)<1e-10
            giant+=1
        T=t*t*log(v)
        C=T if sp[v]!=v else 0.
        lf=factors(m); ds=divisors(sorted(set(lf)))
        mask=len(lf)==len(set(lf)) and lf[0]>rough
        H=sum(s*ramp(log(d), log(left), log(top)) for d,s in ds) if mask else 0.
        # Alternate evaluation as the weighted mean of all constant sharp partial sums.
        if mask:
            sharp=0; averaged=0.
            for i,(d,s) in enumerate(sorted(ds)):
                sharp+=s
                tail=ramp(log(d),log(left),log(top))
                nexttail=ramp(log(sorted(ds)[i+1][0]),log(left),log(top)) if i+1<len(ds) else 0.
                averaged+=sharp*(tail-nexttail)
            assert abs(H-averaged)<1e-12
        ip=int(kinds[m]==1); sums[0]+=ip*lam[v]
        sums[1]+=ip*T; sums[2]+=ip*(lam[v]+C-T); sums[3]+=H*C
        bulk=mask and m>top*top
        high=bulk and lf[0]**125>n**19
        if high:
            exact=sum(s for d,s in ds if d<=isqrt(m))
            if len(lf)==5:
                b=sum((p*q)**2>m for p,q in combinations(lf,2)); fives+=1
                assert exact==6-2*b
            if len(lf)%2==0: assert exact==0
            if len(lf)==3: assert exact==(-2 if lf[-1]**2<m else 0)
            sums[4]+=(exact-ip)*C
            sums[5]+=(H-exact)*C
        elif bulk: sums[6]+=(H-ip)*C
        else: sums[7]+=(H-ip)*C
        sums[8]+=ip*C
    # Physical P, all endpoint repairs, positive/negative profiles, and the signed low sum.
    assert abs(sums[0]-(sums[1]+sums[2]-sums[3]+sum(sums[4:8])))<2e-6
    assert abs(sums[8]-(sums[3]-sum(sums[4:8])))<2e-6
    assert controls==[1.,-1.] and giant and small_divisor
    print(n, 'P,Tprime,repairs,H*C,high,band,low,excluded', [round(x,3) for x in sums[:8]],
          'giant zeros',giant,'small-prime differences',small_divisor,'five-factor rows',fives,controls)

def witness():
    p,s,t = 3,41,439
    F=[5,7,11,37]; A=prod(F); D=17003
    m=p*s*t*A; v=17*65537; n=m+v
    assert gcd(m,n)==1 and m>D*D and n%2==0
    assert all(all(i%d for d in range(2,isqrt(i)+1)) for i in [p,s,t,*F,17,65537])
    matches=[(z,sgn,s*z,t*(A//z)) for z,sgn in divisors(F) if s*z<=D and t*(A//z)<=D]
    assert {sgn for _,sgn,_,_ in matches}=={1,-1}
    assert all(D<p*d and D<p*e for _,_,d,e in matches)
    print('mixed anchor witness',n,m,v,matches)
    primes=[101,103,107,109]
    for last,expected in ((113,6),(20011,-2)):
        five=primes+[last];m=prod(five);n=m+65537
        assert all(all(q%j for j in range(2,isqrt(q)+1)) for q in five)
        assert five[0]**125>n**19 and gcd(m,n)==1
        b=sum((q*t)**2>m for q,t in combinations(five,2))
        H=sum(mu for d,mu in divisors(five) if d*d<=m)
        assert H==6-2*b==expected
        print('five-factor high row',n,m,b,H)

if __name__=='__main__':
    witness()
    run(65536,4,23,2,60,139)
    run(262144,5,37,2,127,277)
```

### anchors.py

```python
"""Enumerate actual ordered divisor hits and reconstruct them from the largest primes."""
from collections import defaultdict
from itertools import combinations
from math import gcd,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n,D,w,y,Y):
    sp=least_factors(n)
    def fac(m):
        res=[]
        while m>1: res.append(sp[m]);m//=res[-1]
        return res
    def divisors(f):
        div=[(1,1)]
        for q in f: div += [(d*q,-a) for d,a in div]
        return div
    _,_,controls=arrays(n)
    cats=defaultdict(int);mass=defaultdict(float);stats=defaultdict(int)
    smallrows=[]
    for m in range(D*D+1,n):
        p=sp[m];v=n-m
        if p<=w or p**5>n or gcd(m,n)>1 or v<=1 or sp[v]<=y or sp[v]==v:continue
        f=fac(m);rf=fac(v)
        if len(set(f))!=len(f) or len(set(rf))!=len(rf) or rf[-1]<=Y:continue
        g=m//p;rest=f[1:];actual=defaultdict(dict)
        for d,sgn in divisors(rest):
            if not D<p*d or d>D:continue
            e=g//d
            assert d>1 and e>1
            st=tuple(sorted((max(fac(d)),max(fac(e)))))
            actual[st][d]=sgn
        got=0
        for i,s in enumerate(rest[:-1]):
            t=rest[-1];A=g//(s*t);F=rest[:i];L=prod(rest[i+1:-1])
            assert A==prod(F)*L
            col={}; signs=set();match=[]
            for z,mu in divisors(F):
                d=s*z;e=t*(A//z)
                a=-mu;b=-mu*(-1)**(len(rest)-2)
                hit=D<p*d and d<=D;rev=D<p*e and e<=D
                assert hit==(D<p*s*z and s*z<=D)
                assert rev==(t*A<=D*z and D*z<p*t*A)
                if hit:col[d]=a
                if rev:col[e]=b
                if hit and rev:
                    match.append((z,mu))
                    k='opposite' if a+b==0 else ('positive' if a>0 else 'negative')+(' prime pair' if A==1 else ' with cofactors')
                    cats[k]+=2;mass[k]+=(a+b)*log(rf[-1])
                    if a+b: signs.add(a)
            assert col==actual[s,t];got+=sum(col.values())
            for (z,a),(zz,b) in combinations(match,2):
                assert z%zz and zz%z
                if a!=b:assert len(F)>=3
            if len(signs)>1:
                stats['mixed same-orientation signs']+=1
                if len(smallrows)<3:smallrows.append((m,s,t,match))
            if len(match)>0 and len(rest)%2==0 and not F:
                if D*D>n**.5 and (D//p)**4>n:
                    assert A==1
        assert got==sum(sum(c.values()) for c in actual.values())
    assert controls==[1.,-1.]
    print(n,'hits',dict(cats),'signed', {k:round(v,3) for k,v in mass.items()},'mixed anchors',stats['mixed same-orientation signs'],'witnesses',smallrows,'controls',controls)
if __name__=='__main__':
    run(262144,343,2,3,53);run(1000038,641,2,5,113);run(4194304,1259,2,3,241)
```

### selberg.py

```python
"""Compare the optimized divisor form, its ordinary mean and the entire physical margin."""
from fractions import Fraction as F
from math import gcd,lcm,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors
def run(n,R,w,D):
    sp=least_factors(n);lam,kinds,controls=arrays(n)
    def factors(x):
        ts=[]
        while x>1:ts.append(sp[x]);x//=ts[-1]
        return ts
    def divisors(f):
        dv=[(1,1)]
        for t in f:dv += [(k*t,-s) for k,s in dv]
        return dv
    def mult(x,fun):return prod((fun(p) for p in factors(x)),start=F(1))
    ok=[1]+[d for d in range(2,R+1) if gcd(n,d)==1 and sp[d]>w and len(factors(d))==len(set(factors(d)))]
    h={r:mult(r,lambda p:F(1,p-2)) for r in ok};norm=sum(h.values())
    wt={d:(-1)**len(factors(d))*mult(d,lambda p:F(p-1,p-2))*sum(h[j] for j in ok if j*d<=R and gcd(j,d)==1)/norm for d in ok}
    qu=sum(a*b*mult(lcm(r,s),lambda p:F(1,p-1)) for r,a in wt.items() for s,b in wt.items())
    base=sum(a*b/F(lcm(r,s)) for r,a in wt.items() for s,b in wt.items())
    upper=prod(1+F(1,p*(p-2)) for p in ok if p>1 and sp[p]==p)
    assert qu==1/norm and 1<=base/qu<=upper and wt[1]==1 and max(map(abs,wt.values()))<=1
    # Direct indicator square and an independent lcm expansion.
    divisor=[0.]*(n+1);expanded=[0.]*(n+1)
    for r,a in wt.items():
        b=float(a)
        for t in range(r,n+1,r):divisor[t]+=b
    coeff={}
    for r,a in wt.items():
        for s,b in wt.items():
            v=lcm(r,s);coeff[v]=coeff.get(v,F(0))+a*b
    for r,a in coeff.items():
        b=float(a)
        for t in range(r,n+1,r):expanded[t]+=b
    cols=[0.]*7
    for m in range(2,n-1):
        v=n-m
        if gcd(m,n)>1:continue
        assert abs(expanded[v]-divisor[v]**2)<1e-9
        T=divisor[v]**2*log(v) if sp[v]>w else 0.
        C=T if sp[v]!=v else 0.
        ip=int(kinds[m]==1);left=7*ip-int(kinds[m]==-1)
        if v>R and sp[v]==v:assert abs(T-lam[v])<1e-10
        H=sum(s for d,s in divisors(sorted(set(factors(m)))) if d<=D)
        cols[0]+=left*lam[v];cols[1]+=left*T;cols[2]+=left*C;cols[3]+=left*(lam[v]+C-T)
        cols[4]+=H*C;cols[5]+=(H-ip)*C;cols[6]+=ip*C
    assert abs(cols[0]-(cols[1]-cols[2]+cols[3]))<1e-6
    assert abs(cols[4]-cols[5]-cols[6])<1e-6 and controls==[1.,-1.]
    print(n,'R,w,D',R,w,D,'Qordinary/Qclass',float(base/qu),'physical, majorant, composite, corrections',*[round(x,3) for x in cols[:4]],'H*C',(round(cols[4],3)),'controls',controls)
if __name__=='__main__':
    run(32768,37,3,61);run(96096,53,5,127);run(135134,67,5,173)
```

### angular.py

```python
"""Integer upper sums for the adverse three- and five-factor angular mass."""
from fractions import Fraction as F
from math import comb

def bound(c,L,K):
    # Split by x (cell i), then cover the allowed y strip in grid squares.
    assert (L*c).denominator==1 and L%2==0
    low=int(L*c);high=L//2;unit=10**14
    up=0
    for i in range(low,high):
        for j in range(max(low,high-i-2),min(high,L-low-i+1)):
            den=6*i*j*max(low,L-i-j-2)
            up+=(L*unit+den-1)//den
    t3=F(up,unit)
    # Dirichlet-multinomial Bernstein upper sum on the four-simplex.
    gap=1-5*c;unit5=10**8; vals=[]
    for j in range(K+1):
        a=unit5/(c+gap*F(j,K))
        vals.append(-(-a.numerator//a.denominator))
    poly=[1]+[0]*K
    for _ in range(5):
        poly=[sum(poly[i-j]*vals[j] for j in range(i+1)) for i in range(K+1)]
    t5=gap**4*poly[K]/(2880*unit5**5*comb(K+4,4))
    rem=1-2*t3-18*t5
    print(c,L,K,'t3 upper numerator at 1e14',up,'t5 upper',float(t5),'margin lower',float(rem))
    return rem
if __name__=='__main__':
    assert bound(F(19,125),8000,300)>F(215,100000)
```

### denominators.py

```python
"""Test both orientations of the common-row prime endpoint probe with a compact divisor square."""
from collections import defaultdict
from functools import lru_cache
from math import comb, gcd, lcm, log, pi, prod
from shapes import divisors, ramp
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n, plateau, R, small):
    M=iroot(n**3,5); X=n//(4*M); lo=(9*M+4)//5
    sp=least_factors(n); width=2/64+1/20
    @lru_cache(None)
    def factors(t):
        return () if t==1 else (sp[t],)+factors(t//sp[t])
    def mu(v):
        f=factors(v)
        return (-1)**len(f) if len(f)==len(set(f)) else 0
    def cdf(x):
        x*=64
        if x<=-2:return 0.
        if x>=2:return 1.
        return sum((-1)**i*comb(4,i)*max(0.,x+2-i)**4 for i in range(5))/24
    def kernel(x):
        return (cdf(x)-(cdf(x-1/20)+cdf(x+1/20))/2)/2
    def mark(r,a,t,A,sign):
        v=n-r*a
        rho=6/pi**2*prod(p/(p+1) for p in set(factors(a)+factors(v)))
        return sign*kernel((A-a)/t)*mu(a)*log(a)*(1-1/t)*(M*log(t)/(t*log(M))-(.5+(1-log(2))/(2*log(M)))*rho)
    weights={d:mu(d)*ramp(log(d),log(plateau),log(R)) for d in range(1,R+1)}
    coeff=defaultdict(float)
    for d,b in weights.items():
        for e,c in weights.items():coeff[lcm(d,e)]+=b*c
    stats=[0.]*6;counts=[0]*5
    for r in range((X+1)//2,3*X//5+1):
        rows=[defaultdict(float) for _ in range(5)];indep=defaultdict(float)
        for t in range(lo,2*M):
            if gcd(n,t)>1 or gcd(r,t)>1:continue
            rt=factors(t); uniq=sorted(set(rt)); sq=sum(weights.get(d,0.) for d,_ in divisors(uniq))**2
            Q=0 if sp[t]==t else 1 if sp[t]<=small else 2 if len(rt)!=len(uniq) else 3
            if Q==0:assert sq==1.
            if len(rt)>1 and rt[-1]>R and 1<t//rt[-1]<=plateau:
                assert sq<1e-20
            a0=n*pow(r,-1,t)%t
            for A,sgn in ((M,-1),(2*M,1)):
                a=a0+round((A-a0)/t)*t
                if a==A or abs(a-A)>=width*t or not mu(a):continue
                x=a-A;w=mark(r,a,t,A,sgn)
                rows[Q][x]+=w*sq;rows[4][x]+=w*sq
                counts[Q]+=1;counts[4]+=int(sq<1e-20)
        for a in range(int(M-2*M*width)-1,int(2*M+2*M*width)+2):
            if not mu(a):continue
            V=n-r*a
            for z in range(V//(2*M)+1,V//lo+1):
                if V%z:continue
                t=V//z
                if gcd(t,n)>1:continue
                lcm_sum=sum(c for j,c in coeff.items() if V%(z*j)==0)
                for A,sgn in ((M,-1),(2*M,1)):
                    if a!=A and abs(a-A)<width*t:
                        indep[a-A]+=mark(r,a,t,A,sgn)*lcm_sum
        for x in set(indep)|set(rows[4]):
            assert abs(rows[4][x]-indep[x])<1e-8 and abs(sum(col[x] for col in rows[:4])-indep[x])<1e-8
        p,smallc,sqf,compact,short=[sum(c.values()) for c in rows]
        for i,t in enumerate((p*p,-p*compact,-p*(smallc+sqf),p*short,compact**2,short**2)):
            stats[i]+=t
    assert abs(stats[0]-sum(stats[1:4]))<1e-7
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,plateau,R,small,'hits P,small,squareful,compact,zeros',counts,
          'P²,-Pcompact,-Prest,Pshort,compact²,short²',[round(x,5) for x in stats],controls)
if __name__=='__main__':
    for n in (65536,960960,1048576,4194304):run(n,4,19,5)
```
