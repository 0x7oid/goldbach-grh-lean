# Issue 9. The small prime counts on the genuine prime-denominator rows

Consider the same balanced V_r with log-weighted unit prime denominator t, left coefficient μ(a), and ar+tz=n. Put M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, L=log log M, D₀=√L, and choose y by log log y=D₀. The bounded smooth endpoint marks, their fixed interval cuts and the density correction are as in the previous row estimate. The following estimates are paper deductions. [Exact row and previous switching argument](B012_PRIME_ROWS_BY_ROUGH_PART.md)

Fix an integer Q≥1. Keep the full powers in r of the primes above y and of the primes dividing Q, and call their product u. For each reduced class c mod Q, let k_c count with multiplicity the other prime factors of r in that class. Write A_u(k) for the sum of V_r with these exact labels and extend it by zero to all integer count vectors. For every coordinate c,

    Σ_{u,k} |A_u(k)+A_u(k+e_c)| = o(MX).                              (1)

Thus the signed sums, after multiplication by (−1)^Σk, have negligible total variation under one step of any individual small-prime count. For any fixed vector of moduli m_c, let B_u(v) be the corresponding signed sums of rows with k≡v. For a character χ of this finite product, Σ_u |Σ_v χ(v)B_u(v)| is o(MX) unless χ sends **every** coordinate generator to −1. Indeed (1) bounds this quantity multiplied by |1+χ(e_c)|. There is no exceptional character if at least one modulus is odd. If every modulus is even, Fourier inversion leaves only the total Liouville sign, with o(MX) aggregate error over u and all cells. This statement concerns signed masses in the count cells, without assuming independence or equal cell populations. The unrestricted row norm and the exceptional twisted sum are still open.

## Locating the unavailable frequency

Test the rows by any outside multiplier of absolute value ≤1 and by exp(iΣ θ_c k_c). All estimates below are uniform in those multipliers and angles. Write Z=log M and V=log y, so log V=D₀. Use the previous switching proof: h is the complete small-prime part of a, w=a/h, g=(z,n), rh=gj, and t=(n/g−jw)/(z/g). At any required fixed tolerance discard h>y^K and g>exp(L³), and smooth the fixed physical cuts. These deletions have total absolute cost at most the tolerance times MX (after choosing K and taking n large). They hold before grouping by any row label. At retained true hits (w,z)=1. Split h=h₀h₁ with h₀ supported on primes of gQ and h₁ a squarefree divisor of j prime to gQ. At fixed g,j,h₀ the outside row information is fixed when h₁ varies. The fixed divisibility h₀|gj can be kept before taking absolute values. There are at most O_Q(τ(g)) choices of h₀ and h₀≤g rad(Q). The true μ(h₁) and the row phase give the factor ∏_{p|h₁}ξ_p with ξ_p=−exp(−iθ_{p mod Q}). The optional density multiplies this at each p by c_p∈[0,1], with 1−c_p=O(1/p), depending on z but independent of h₁.

For clarity, use a smooth partition of unity in log h with mesh Δ>0 fixed small and a translated compactly supported bump ψ. Freeze h at the mesh center only in the smooth physical mark, keeping r=gj/h in the row multiplier, its count phase and its outside label exactly. The changes cost O(ΔMX) for fixed smooth marks since each original pair has a unique small part and prime t has O(1) lifts per r on the enlarged support. A smooth upper truncation equal to one through y^K and zero above y^(2K) avoids a clipped last bump. One may use the smooth extensions of the row interval and the a cut in this step, keeping the actual row index of each hit. The resulting row measure differs in total variation, over u and k, by at most an arbitrarily small fixed multiple of MX from the original one. The approximating measure has total absolute mass O(MX). Taking Δ small after the physical smoothing suffices.

At h close to H=e^(mΔ) the w count for fixed j,z is O(M L^C/(H (z/g) V Z)) by the two-form upper sieve of the previous note. It keeps the genuine prime condition on t and the y-roughness of w. Bound j by Y=C₀XH/g for a fixed C₀. The H in Y cancels the H in the sieve denominator. What remains per z,h₀ is a sum over O_K,Δ(V) scales of uniform *means* in j of absolute signed bump sums. The bump centers x=mΔ−log h₀ are spaced by Δ. All Y exceed M^.5 at large n, and H≤O(y^(2K)). The factor from summing h₀ and z is at most XL^C, by the divisor average in the previous proof; X/z stays bounded. It suffices to save a power relative to V in the sum of these means, with the fixed L^C losses allowed.

## The integer mean and its tilted divisor measure

Let b be the complete part of j on primes ≤y. For b≤M^.1 the count of j≤Y with that part is ≪Y/(bV) by the ordinary upper sieve on j/b. The complementary count, weighted even by 2^ω(b), divided by Y is ≪exp(−.1 Z/V)V^C. Indeed average the positive multiplicative majorant 2^ω(b)b^(1/V). Its divisor expansion against the constant function has nonnegative coefficients and its mean is bounded by ∏_{p≤y}(1−1/p)Σ_{a≥0}2^(1_{a>0})p^(a/V−a)≪V^C. Consequently all scales can use a single majorizing probability law, independently of the various Y. It gives b probability ∏_{p≤y}(1−1/p)/b on y-smooth integers. Its radical contains the primes independently with probabilities 1/p. The implied upper comparison is absolute. [Mertens estimates and the upper sieve](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Use only the allowed primes p∤gQ in this radical, write S for their random set and k₀=|S|. Tilt its probability by 2^k₀ divided by its mean ∏(1+1/p)≪V. The new independent inclusion probabilities are 2/(p+1). Introduce the complex measure on log-divisors

    ν_S = 2^(−k₀) Σ_{h|∏_{p∈S}p} (∏_{p|h} c_p ξ_p) δ_{log h}.

It has total variation at most one and Fourier transform ∏_{p∈S}(1+c_p ξ_p exp(it log p))/2, using the positive Fourier sign. The desired sum of normalized integer means is bounded by O(V) times the tilted expectation of Σ_x |(ψ*ν_S)(x)| up to negligible errors, with ψ reflected if needed. The lattice sum is always O_ψ,Δ(1) by bounded overlap.

Put x₁=max(0,Re mean(ξ_c)), the average over reduced classes, δ=1−x₁. For fixed smooth cutoffs, the tilted expectation of that lattice sum is

    ≪ min(1, L^C exp(−c δ D₀)).                                      (2)

Here C,c>0 may depend on Q and the fixed mesh; the trivial part of the minimum has an absolute multiplicative cutoff constant. To prove this, take ε=c₀√δ for a sufficiently small absolute c₀ (δ=0 uses the trivial bound). The tilted mean of k₀ is 2D₀+O_Q(log L), including the omitted primes of g since g≤exp(L³). The independent Bernoulli exponential moment, or its elementary Chernoff bound, gives probability ≪L^C exp(−c ε²D₀) that k₀<(2−ε)D₀. On the rest, for any 1≤b₁≤2 insert b₁^(k₀−(2−ε)D₀) in the squared Fourier transform. Independence and 1+t≤exp(t) bound it in expectation by

    exp((b₁−2−(2−ε)log b₁) D₀
           + b₁ Σ_{p≤y, (p,gQ)=1} Re(ξ_p exp(it log p))/p + O_Q(log L)).

This uses |1+c_p ξ_p exp(it log p)|²=2+2Re(ξ_p exp(it log p))+O(1/p). For |t|≤V^D, D fixed, the prime sum is at most

    x₁ log(1+min(V,1/|t|)) + O_{D,Q}(log L).

For |t|≤1 use the fixed-modulus prime number theorem and partial summation, integrating exp(itv)dv/v in v=log p. Its imaginary part is bounded and its real part has the stated clipped logarithm up to O(1). For larger t remove primes below exp(D₀³), at harmonic cost O(log D₀); the exponential error in the fixed-modulus prime number theorem absorbs the polynomial frequencies on the rest. The primes of g cost O(log L). [Koukoulopoulos, Theorem 12.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Cauchy on the O(V) lattice positions and the one-dimensional Sobolev sampling inequality bound the square of the remaining expected lattice sum by O(V) times the integral of (1+t²)|ψ̂(t)|² times the preceding typical-set moment. The sampling bound follows by estimating each point by the integral of |f|²+|f′|² on its own Δ-neighborhood, then using Plancherel. For |t|>V^D use smooth Fourier decay and |ν̂_S|≤1. At |t|≍V^(−α), 0≤α≤1, the integration width contributes V^(−α); include |t|≤1/V at α=1 and the integrable region |t|≥1 at α=0. Ordinary dyadic bins cost O(D₀) in total. With b₁=2/(1+α), the combined exponent of V is at most

    1−α+2log((1+α)/2) − b₁αδ + ε log b₁.

The first two terms are at most −(1−α)²/4 and log b₁≤1−α. For α≥1/2 absorb ε(1−α) by the square and a small multiple of δ. For α≤1/2 the square is bounded below in magnitude. Thus the exponent is ≤−cδ throughout. This and the exceptional probability give (2). For ξ_p≡1 the transform at zero has no sign cancellation, and the positive divisor sum with c_p=1 attains its full mass.

## Returning to the actual count cells

After the sieve and z sum, (2) bounds Σ_u |Â′_u(θ)|/(MX) for the approximating row table by min(C₀,C₁ L^C exp(−cδD₀)) plus the smooth-part exceptional error. That error is O(exp(−cZ/V)V^C L^C), which beats every power of L; no power saving in M is required. All approximations of fixed size were made to the measure before Fourier inversion. The trivial constant C₀ comes from its total absolute mass. The only possible peak is θ_c=π for every c. In a fixed torus chart δ is bounded below by a constant times the squared distance to that point.

Put m=φ(Q). Fourier inversion for A′_u(k)+A′_u(k+e_c) supplies the factor |1+exp(iθ_c)|. The summed absolute value over u for each k, divided by MX, is O((log L/D₀)^((m+1)/2)): integrate the trivial bound on a ball of radius C√(log L/D₀) around the peak and use the Gaussian tail outside, with C large enough. At the true rows all but o(X) row indices have each k_c within O(√D₀ log D₀) of D₀/m. For the distinct-prime counts this follows by expanding the first two moments of divisibility by p≤y in r; the total floor error is O(y²/X), and the variance is O(D₀). The mean number of repeated small-prime factors is bounded by Σ_p Σ_{a≥2}p^(−a)=O(1), using the integer floor bound for the containing prefix of the row interval. Chebyshev and Markov give the claimed deletion. Each original row has absolute mass O(M). There are only O((√D₀ log D₀)^m) remaining count vectors. Multiplying by the inversion bound gives o(1). The two copies of the fixed total-variation approximation cost arbitrarily little, also outside the central count range. This proves (1).

At the exceptional direction the true multiplier λ(r/u) gives μ(a)λ(r/u)=λ(n−zt)λ(u) on squarefree a. Consequently the exceptional coefficient is exactly a shifted Liouville sum with the original log-weighted prime t and the positive count of the actual divisors r in each outside fiber (signed endpoint marks, if present, stay inside that count). The calculation above neither bounds that coefficient nor resolves unrestricted variation among r with the same counts. The issue's two physical controls retain B=±U on the original rough-unit support.

## Arbitrary multiplicative signs and residue classes that vary by fiber

The following strengthening uses the genuine switched coefficients above. It allows a separate unit complex number f(p) at every prime p≤y, extended completely multiplicatively. Put u=r_{>y}. Write

    D(f,t) = Σ_{p≤y} [1+Re(conj(f(p)) p^(it))]/p.

If min_{|t|≤L} D(f,t)/√(D₀ log L) tends to infinity, then

    Σ_u |Σ_{r:r_{>y}=u} V_r f(r/u)| = o(MX).                         (3)

The estimate is uniform over such families with a common lower bound tending to infinity for the displayed ratio. In particular it applies to prime phases that change with n. On a subsequence with normalized correlation bounded below, some |t|≤L has D(f,t)≪√(D₀ log L). For real multiplicative signs this implies Σ_{p≤y:f(p)=1}1/p≪√(D₀ log L) on that subsequence. Real signs capable of detecting the rows must agree with Liouville on most of the harmonic prime mass.

Here are the details of the integral bound needed for (3). Put ξ_p=−conj(f(p)), S(t)=Σ_{p≤y}ξ_p p^(it)/p and w(t)=(1+t²)^(−2). Its Fourier transform is nonnegative (a positive constant times (1+|x|)exp(−|x|)). Expand exp(Re S) as the square of the modulus of exp(S/2). The prime-monomial series is absolutely convergent for finite y. After integration, replacing each coefficient by its modulus only increases the result, since each Gram entry is the Fourier transform of w at a difference of logarithms. Consequently

    ∫ w(t) exp(Re S(t)) dt ≤ ∫ w(t) exp(Re Σ_{p≤y}p^(it)/p) dt ≪ L^C.

For the last bound the untwisted prime estimate above gives O(L^C(1+min(V,1/|t|))) for the exponential on |t|≤V⁴. Outside, use O(V) and integrability of w there. Thus in the measure w(t)dt the set Re S(t)≥a has mass O(L^C exp(−a)) for a≥0. Omitting primes dividing g, or any prescribed set of small primes with total reciprocal mass O(log L), changes Re S by O(log L).

Slice max(0,Re S) into bins of width 1; write βD₀ for a lower bin endpoint, 0≤β≤1+O(1/D₀), clipped at 1 for the choice b₁. In the previous tilted typical-set moment use b₁=2/(1+β), and multiply by the measure bound for the bin. After the Sobolev loss V the logarithmic exponent divided by D₀ is at most

    1−β+2 log((1+β)/2)+ε log(2/(1+β))+O(log L/D₀)
    ≤ −(1−β)²/4+ε(1−β)+O(log L/D₀).

Choose ε=A√(log L/D₀) with A large enough to cover the fixed L-powers from the sieve. The atypical probability is then smaller than those inverse powers. At |t|≤L the assumed distance makes the negative square dominate them. At |t|>L use the same bin bounds without a distance restriction. Completing the square gives only a fixed power of L, and (1+t²)|ψ̂(t)|²/w(t) there is O_N(L^(−N)) for any fixed N. After the fixed physical approximations tend to zero this proves (3). The same argument gives O(L^C exp(−cD₀)) on the approximating table when Re S≤D₀/4 throughout |t|≤V⁴: take a sufficiently small constant ε, and above V⁴ use smooth decay directly. The left side of the typical-set moment bound always means the expectation with the typical-set indicator inserted.

If two parameters give D(f,t),D(f,t′)≤A√(D₀ log L), the triangle inequality in the weighted Euclidean space on primes gives Σ(1−cos((t−t′)log p))/p≤2(D(f,t)+D(f,t′)). The untwisted prime estimate above then implies |t−t′|≤V^(−1)exp(O_A(√(D₀ log L))) for |t|,|t′|≤L. For real f, t′=−t is admissible. The bound Σ(1−cos(t log p))/p=O_A(√(D₀ log L)) also follows by splitting at log p=1/|t| and using Mertens' estimates. The triangle inequality with t=0 gives the stated restriction on the real signs. The exact twist f(p)=−1 has D(f,0)=0.

A separate consequence is an unconditional cancellation estimate on actual row progressions, even if their moduli are chosen after inspecting the rough-part fibers. For some absolute κ>0 put Q*=V^κ. Then

    Σ_u max_{1≤q≤Q*} Σ_{b mod q} |Σ_{r:r_{>y}=u, r≡b mod q} V_r| = o(MX).  (4)

One may also keep the exact prime powers of r at primes dividing the chosen q in the inner table. To see this, designate the primes of q as extra outside labels. Their reciprocal mass is O(log L) (even q≤n^O(1) suffices for this by splitting at log² n). In the switched divisor sum, first fix h₀ and the part h₂ of h₁ on these exceptional primes. The outside labels are fixed as the remaining divisor varies. The sum over exceptional divisors costs at most 2^ω(b_bad) under the common small-part law. Its mean is at most a power of L, and the other prime indicators remain independent. The bump lattice may be translated by −log h₂ after conditioning on b_bad. Its sampling bound is uniform under this translation. This justifies the preceding estimates with the extra labels. No assignment of phases depending arbitrarily on the random small part of j is made.

For the remaining unit part of r/u use the characters modulo q. For a nonprincipal character the reciprocal prime sum twisted by that character and p^(it) is at most D₀/8+O(1) in modulus uniformly for |t|≤V⁴. Discard primes with log p≤exp(D₀/8) at that harmonic cost. On the rest q≤(log p) for κ≤1/8, so partial summation of Siegel–Walfisz in reduced classes gives o(1), even after the number of classes and the frequency factor. For the principal character the sign ξ=−1 gives an upper bound O(log L) for the real part by the untwisted estimate. Omitting exceptional primes costs O(log L). The exponentially small estimate above thus holds uniformly for every character at these moduli, on the approximating row table. Fourier inversion on the units and triangle inequality lose at most φ(q) for the sum of absolute cell masses. The outside factors are fixed there, even if they are nonunits modulo q. Summing this estimate over all q≤Q* costs at most (Q*)². Choose κ small enough that this is absorbed by exp(−cD₀). The original-to-approximating total-variation error is charged just once: fix one maximizing q in each disjoint u fiber, then apply the error bound to that table. The exceptional tails in the common integer majorant decay faster than (Q*)^(−A) for every fixed A. This proves (4). [Uniform prime number theorem in reduced classes, Theorem 12.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Thus even an adaptive residue split at these moduli cannot recover a macroscopic row sign. Typical small parts can be much larger than Q*. Arbitrary functions of the remaining small part, and the Liouville twist itself, are still outside this conclusion.

## Long periods on the actual rows under Dirichlet ERH

Let q be any integer with 1≤q≤X/y^(4L²). Let F be an arbitrary complex function modulo q of supremum norm ≤1. Under Dirichlet ERH,

    sup_{q,F} Σ_u |Σ_{r:r_{>y}=u} V_r F(r mod q)| = o(MX).           (5)

In particular the sum of the absolute signed totals in all individual residue classes is o(MX), by choosing F from their signs without any u-dependent weight. Estimate (5) also allows one arbitrary multiplier on u together with the one F common to all u. The quotient range is X^(1−o(1)). For q≤V^A with any fixed A the argument is unconditional by Siegel–Walfisz.

For the proof, discard actual rows divisible by any p|q with p>y. Their number is O(X log(2q)/y+log(2q)), hence o(X); use the O(M) absolute row bound. In the switched integer majorant retain the complete small part b of j only through b≤y^(L²). The Rankin estimate in the first part of this note bounds the remaining 2^ω(b)-weighted mean by O(exp(−L²)V^C). Write j=bv. All contributing v are units mod q; v is y-rough and its prime factors exceed any factor of g. For fixed b and each unit residue v₀ mod q their number at j≤Y is at most

    C Y/(b φ(q) V).

Indeed Y/(bq)≫y^(2L²) even at the smallest scale, and the upper sieve in the progression for v omits only the primes of q. Their Euler factor is at most q/φ(q). This justifies domination by the *product* of the earlier common small-part probability measure and the uniform measure on the units mod q. A residue upper bound on v after fixing b is essential here. All other restrictions and the multiplier depending on the large part can be discarded after taking the absolute value of the short signed divisor sum.

Condition on b_bad, the part of b supported on gq, and first choose the divisor h₂ supported on q but prime to g as in (4). Write b_good=b/b_bad. As the remaining signed divisor h₃ varies, its argument in F equals c b_good v/h₃ mod q, where c=(g/h₀)b_bad/h₂ is fixed. The function F_c(x)=F(cx mod q) on the units has squared Fourier coefficients summing to at most one; this includes nonunit c. For a fixed bump center apply Cauchy over the uniform v, then multiplicative Parseval. The squared divisor sum becomes the average of squared convolutions of ν_S with the bump, weighted by |F̂_c(χ)|² and using ξ_p=−conj(χ(p)) on the good primes. The unit factor b_good disappears in every absolute square. Crucially these Fourier weights are independent of b_good, the allowed prime indicators and the bump center. The translation by log(h₀h₂) is fixed after conditioning. Summing lattice positions and applying the preceding tilted typical-set estimate now costs no factor φ(q). The exceptional divisors cost at most a power of L as in (4).

Under Dirichlet ERH every nonprincipal character of these moduli has |Σ_{p≤y}χ(p)p^(it)/p|=O(log L) for |t|≤V⁴. Remove p≤exp(L²) at that harmonic cost; on the rest partial summation of the ERH prime sum O(√x log²(2qx)) absorbs the frequency factor. Imprimitive characters only remove primes of q. The principal character with the preceding negative sign satisfies the required upper bound on the real part by the untwisted estimate. Removing the other bad primes costs O(log L). The conditional tilted estimate is therefore exponentially small uniformly in χ; it may be averaged inside the squared norm just described. For q≤V^A use the same fixed-exponent Siegel–Walfisz argument as in (4), increasing its fixed log exponent to 8A. This proves (5) after the physical approximations are removed. [Prime character estimate and hypotheses](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md)

Even when q is larger than most small parts of r, a residual inside one class is invisible to its signed total. The maximization in (5) is over separable weights F(r mod q) times an arbitrary function of u. It does not give an arbitrary function of the pair (r mod q,u).

## Unconditional additive frequencies

One can avoid any distribution hypothesis for general ordinary additive characters. With e(x)=exp(2πix),

    sup_{α∈ℝ} Σ_u |Σ_{r:r_{>y}=u} e(αr)V_r| = o(MX).                (6)

This includes rational frequencies of any order. The proof uses the switched integer second moment, retaining the true μ sign on divisors when there is an exact resonance.

Use the dyadic version of the switching argument with its bounded-variation physical mark, and fix z,g,h₀. Write c=g/h₀, D for the dyadic scale of h₁, and Y comparable to X h₀D/g. The outside label is fixed in the signed sum at each j. After Abel summation use any fixed subinterval I of [D,2D] and bound the integer second moment of

    Σ_{h|j, h∈I} μ(h)c_z(h) e(α c j/h)

with h y-smooth and prime to g. Dirichlet approximation gives coprime a,q with q≤X^(1/4) and |β|=|α−a/q|≤2/(q X^(1/4)). For a pair h,h′ in the square, put l=[h,h′], m=c(h′−h)/(h,h′). In the sum j=li, nonresonant pairs q∤m each cost O(q) by the geometric series; |βm|≤1/(2q) eventually. The total normalized error is O(qD²/Y)=o(1) with a power saving because D,g=X^o(1). On the other pairs the mean is

    (1/l) ∫₀¹ e(β c Y t(1/h−1/h′))dt + O((1+|β|X)/Y).

The summed error again saves a power. The diagonal main terms have bounded sum. If |β|X≥V³, the absolute off-diagonal integral also suffices. Set h=e₀x,h′=e₀x′ with x,x′ comparable to A=D/e₀. The integral is at most O(min(1,A/(|β|X |x−x′|))). For each x sum over its nonzero differences, with the two reciprocal factors 1/(xx′); the total over both x,x′ is O(log(2+|β|X)/(|β|X)). Summing 1/e₀ costs O(log(2D))=O_K(V). This treats the entire large residual-frequency range.

For |β|X≤V³ let Q′=q/(q,c). Resonance means Q′|(h′−h)/(h,h′). Since h,h′ are squarefree this is equivalent to their having the same t₀=(h,rad(Q′))=(h′,rad(Q′)) and to h/t₀≡h′/t₀ mod Q′. The residual indices are units mod Q′. At each integration parameter t insert this congruence by character orthogonality and expand the gcd of the two residual indices by Σ_{d|gcd}φ(d). Up to outer factors bounded by 1/t₀ and φ(d)/d², the quadratic form becomes the *mean over χ modulo Q′* of absolute squares of dyadic sums

    Σ_{v≍A} μ(v)c_z(v)χ(v)e(C_A A/v)/v,

with clips, a squarefree-compatible coprimality mask, and y-smoothness. Here A≍D/(t₀d), |C_A|≪V³, and the same ample fixed constants work through this proof. The outer sum of 1/t₀ over squarefree divisors of Q′ is O(L^C).

For clarity fix 0<ε<δ_F/4, with the Ford divisor-interval exponent δ_F=1−(1+log log 2)/log 2. First omit smoothness. On dyadic scales K in this last sum the root-mean-square over χ is always O(K^(−1/2)+(Q′)^(−1/2)), by counting pairs congruent mod Q′ with weights at most 1/K. This estimate holds with the phase, all exclusions and either endpoint clipped. For log K≥C(V^ε (Q′)^(1/4)+L³) there is also the individual bound O(L^C/(log K)^3). Here Q′≪(log K)^4 and V³≪(log K)^(3/ε), so the Siegel–Walfisz estimate for μ twisted by a character, with a sufficiently large fixed log saving, followed by partial summation handles the phase. One can remove the forbidden primes by convolution with their positive local geometric majorant, just as in the previous signed quadratic form. Their product divides an integer of size n^O(1); the reciprocal tail above √K costs exp(−log K/(2L))L^C, and the c_z correction has absolutely summable reciprocal prime errors. At the split the harmless absolute constant in the allowed power of log K can be increased. The same argument works after fixing a removed convolution index and rescaling the clipped phase.

Take B(K) to be the first bound on the smaller scales and the second on the larger ones (also bounded by an absolute constant). Summing these dyadic B(K) costs O(L^C V^ε): on the smaller scales the factor (Q′)^(−1/2) pays for their number up to (Q′)^(1/4)V^ε. To restore smoothness, convolve the unrestricted Euler factors with the inverse correction at p>y. Its coefficients are bounded by the indicator of y-rough numbers. On each nontrivial dyadic scale their reciprocal sum is O(1/V) by the one-form upper sieve. Minkowski in the normalized character norm gives the bound B(A)+O(L^C V^(ε−1)) for the smooth sum. A constant number of adjacent scales covers the endpoints after each convolution. Sum the squares over the O_K(V) dyadic d scales, using Σ_{d≍D′}φ(d)/d²=O(1). Since Σ B(A)²≤O(L^C V^ε), the full normalized second moment is O(L^C V^ε). This is uniform in the approximating denominator and in the fixed interval I. [Previous gcd expansion and Euler corrections](B012_LEFT_DIVISOR_DISPERSION.md#cancellation-on-the-full-möbius-denominator-interval) · [Möbius Siegel–Walfisz, Exercise 12.2](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Ford's support bound and Cauchy now give the integer first absolute mean O(L^C V^(ε/2)/(log(2D))^(δ_F/2)). Multiply by the original two-form sieve on w and t and sum over z,h₀. Writing H₁ for the physical h scale, the O(L³) dyadic scales with log H₁≤3L³ are harmless even with this V^(ε/2) loss. Beyond these, log(2D) is comparable to log H₁ because h₀≤g≤exp(L³). Summing all scales up to y^K and dividing by V gives O_K(L^C V^((ε−δ_F)/2))=o(1) at fixed physical cutoffs. This proves (6). [Ford's divisor-interval estimate, equation (1.1)](https://arxiv.org/pdf/math/0607473)

One ordinary additive phase therefore cannot account for macroscopic signed row mass. The calculation uses a common frequency, not a separately selected frequency at every row. A nonlinear modular inverse in place of r changes both the inner finite period and its off-resonant mean.

## The positive prime measure within one row and the actual row square

Here V_r still carries the genuine Möbius sign and the prescribed bounded marks. To describe the restriction on those signs, use the underlying positive measure W_r that gives log M to each true unit prime t with a in the physical a interval, before applying μ or optional density marks. The following estimates also hold on subintervals. For all but O(X^(9/10+o(1))) rows one has (r,n)≤X^(1/10), by summing X/d over divisors d|n above this cutoff. The absolute mass of every row is O(M). On the retained rows, for any d≤M^(1/10) and every class c mod d,

    W_r(a≡c mod d) ≪ M/d.                                             (7)

Indeed (t,rd)=1 since t>rd. Therefore g=(z,rd) is exactly (n−rc,rd) on a hit, and g≤d(n,r). For each unit z/g mod Q=rd/g there is only one possible class of t mod Q. The number of possible z/g in its containing interval is O((X/g)φ(Q)/Q), by inclusion-exclusion with O(τ(Q)) endpoint error, since X/g exceeds a fixed power of n. Brun–Titchmarsh across the prime interval gives O(M/φ(Q)) per class after the log mark; Q≤rd≤M^(2/3+1/10+o(1)). Multiplying cancels φ(Q) and gives (7). This estimate is independent of the prime divisors of n.

Under Dirichlet ERH one has an asymptotic on each retained row. Let I be a subinterval of the a range, and T the interval of allowed unit primes. For d≤M^(1/6−ν) and any fixed ν>0, the positive measure in I and a≡c mod d is

    |I|/d · Σ_{t∈T} (log M)/t
      + O(√(MX/g) Z₁^C + M τ(Q)/φ(Q)),               Z₁=log M.        (8)

In the count of t(z/g)≡(n−rc)/g mod Q separate the condition (n−tg(z/g))/r∈I by a difference of product cutoffs. For a nonprincipal character the prime polynomial under a Mellin twist of polynomial height is O(√M Z₁^C) by ERH. The normalized mean square over characters of the twisted z/g interval is O(X/g) by orthogonality, since that interval meets each class at most O(1) times (X/r is bounded). Perron integration costs a further logarithm; place integer product cutoffs at half-integers and take a sufficiently large polynomial height to bound the truncation error. Cauchy on characters gives the first error term in (8). For the principal character, count unit z/g at each t in its exact interval; the interval length is r|I|/(tg), and inclusion-exclusion costs O(τ(Q)). This gives the stated main term and second error. Primes of n excluded from T cost O(log n) terms or less in the nonprincipal polynomial. The main term keeps their exclusion exactly. In particular the total variation on all d residues in (8) is o(M) for d in this range: in the second error d/φ(Q)≪(g/r)log log n and g≤dX^(1/10).

For any y₁=M^o(1) with y₁→∞ this gives, on each retained row, the entire distribution of the part h of a supported on p≤y₁. In units of the total predicted row mass, this is the ordinary distribution assigning probability ∏_{p≤y₁}(1−1/p)/h to each y₁-smooth h, with total-variation error o(1) on the full fixed physical interval. To verify it, first retain h≤M^.01. For a=hk use the upper and lower dimension-one fundamental lemma on k, at level M^.02 through p≤y₁. Its main local density is 1/p even if p|h, because (8) counts multiples of he on the true row for every squarefree e≤M^.02. The principal mass at h is the displayed model value, with relative error tending to zero. All absolute progression errors across h and e sum to o(M), by (8) and he≤M^.03. The probability mass above this h cutoff is o(1): the model moment E[h^(1/log y₁)] is O(1) by its geometric Euler product and Σ_{p≤y₁}log p/p=O(log y₁). Positivity and (8) at d=1 handle the discarded actual mass. The statement is for the positive prime measure; physical signed marks that themselves depend on the unfactored part of a require a further correlation estimate. For any fixed large K one obtains the same comparison through y₁=M^(1/K) with an error O(exp(−cK)) as n→∞, from the fundamental lemma remainder and this tail bound. On squarefree h the model signed expectation of μ(h) tends to zero (its Euler product is ∏_{p≤y₁}(1−1/p)^2). For μ(a) the remaining prime factors above y₁ still supply their own sign.

There is a direct restriction on the ungrouped signed row energy that does not assume ERH. In its two copies write a_i r=n−t_i z_i, a_i≍M, and retain the real bounded marks on both legs. Equal a_i give equal t_i,z_i: a positive integer of size O(n) cannot have two distinct prime divisors exceeding 9M/5. Thus the diagonal contribution is O(MX log M). For d₀=(a₁,a₂)>D₁ one can discard all corresponding pairs at absolute cost

    O(M²X/D₁)+o(M²X)                                                    (9)

for fixed D₁. For d≤M^.1 sum the squares of (7) at residue zero over d>D₁. For larger d, even counting all integer pairs and paying (log M)² for their two unique primes costs O(M²X(log M)²/M^.1), by Σ_{d>M^.1}⌊2M/d⌋². Discard the exceptional rows by their O(M) bound. Neither estimate assumes independence of the two prime hits.

On the remaining off-diagonal squarefree pairs, let x=a₁/d₀, y=a₂/d₀. Their contribution has sign from μ(a₁)μ(a₂)=λ(x)λ(y), in addition to the true endpoint marks. They are coprime, gcd(n−t₁z₁,n−t₂z₂)=r d₀, and y−x=(t₁z₁−t₂z₂)/(rd₀) is a nonzero signed integer. Any common small divisor moved from both a_i into r preserves this sign, which explains why independently switching both copies on the same physical row does not yield cancellation. Equations (8) and (9) distinguish two facts: every row can have ordinary small-prime marginals, and the off-diagonal energy still depends on the joint sign of these two shifted quotients. An estimate on that latter signed sum with true prime products and the actual common divisor r is missing. The square is a probe of the dense band, not a substitute statement for #9.

### Removing short divisors of the remaining part on each individual row

Under the same Dirichlet ERH hypothesis there is a signed use of (8) on the balanced prime probe with the bounded marks specified here, including its density mark. Fix 0<ν<1/6, D=M^(1/6−ν), y₁=M^(1/L), h=a_{≤y₁} with full powers, k=a/h. Put c₂=μ*μ for Dirichlet convolution. For each retained row, uniformly in that row and in coefficients |b_r(d)|≤2^ω(d) supported on y₁-rough d≤D,

    Σ_{true hits} (log M) mark · μ(h) Σ_{d|k} b_r(d) = o_ν(M).        (10)

The mark can contain the true bounded smooth endpoint terms and the factor ρ(a(n−ra))=ζ(2)^(−1)∏_{p|a(n−ra)}p/(p+1). Physical interval cuts are allowed. In particular choose b_r(d)=c₂(d)1_{d≤D}; its prime coefficients are −2, 1, 0 at exponents 1, 2, ≥3. The identity Σ_{d|k}c₂(d)=μ(k) gives on each retained row

    V_r = Σ_{true hits} (log M) mark · μ(h) Σ_{d|k, d>D} c₂(d)
          + o_ν(M).                                                    (11)

This is a per-row saving before any choice of row signs. The discarded exceptional rows have negligible energy in the original probe. Formula (11) is asserted on the retained rows. The size of the new signed divisor expression on the other rows is unnecessary.

First take mark one and a physical interval. Count he d|a with h y₁-smooth, using the sieve to specify h as the complete small part as in (8). Use h,e≤M^(ν/8), with e the squarefree sieve index. Against any individual d, the independent small-part law has total mass 1/d in the normalized model, since (d,h)=1. Across all d,h,e the errors in (8), even with |b_r(d)| inserted, save a power: the number of triples with their weights is at most M^(1/6−3ν/4+o(1)). For the second error use M τ(Q)/φ(Q)≪M(gcd(r,n)/r)M^o(1). The model and actual mass above the h cutoff, summed with 2^ω(d), cost o(M) since the small-part Rankin tail is O(exp(−ν L/8)), the fundamental lemma error decays faster than any inverse power of L, and Σ_{d≤D, P⁻(d)>y₁}2^ω(d)/d≪L^C by the Euler product. For the actual tail subtract the estimated positive small-h counts from (8) at each d; this keeps the multiplicities of d. The signed principal mass is bounded by O(M L^C/ log² y₁) from the model expectation of μ(h).

Here are details for the density. Restrict its primes to p≤Z₁^6. The discarded product differs from one by O(log n/Z₁^6) on every hit. Since k has ≤L+O(1) prime factors with multiplicity, Σ_{d|k}2^ω(d)≤3^(L+O(1)); the pointwise error is harmless. Remove primes dividing (r,n) from this finite product as fixed scalar factors. Expand the rest in squarefree b with coefficient ∏_{p|b}(−1/(p+1)), requiring b|a(n−ra). The contribution of b>M^(ν/8) on each integer is M^(−ν/8+o(1)) by the divisor bound. At each remaining b there are ≤2^ω(b) allowed residues c mod b, since no remaining prime divides both r and n. Their primes are all below y₁. In the preceding count impose a≡c mod b by CRT with he d|a. Each compatible condition is one progression of modulus at most M^(1/6−5ν/8). The sum over b,d,h,e and their root choices still saves a power in (8). At primes p|b, a nonzero c forces h to be a unit there, and a zero c forces p|h. For a compatible h the sieve for a/h omits the primes already forced to be units; at p|h it keeps its ordinary density 1/p. Thus the fundamental lemma approximates the usual integer density conditioned on the congruence c. The total absolute model mass before applying μ(h) is O(M L^C) even after summing b and d, by the reciprocal Euler factors. For the large-h tail just use the unconditioned positive tail with the extra factor ∏_{p≤Z₁^6}(1+1/p)≪L on both the actual and model measures. The portion of the small-part signed expectation from Z₁^6<p≤y₁ is independent of every b and of d and gives ∏(1−1/p)^2≪(log Z₁/log y₁)^2. This proves (10) with the density. Ordinary partial summation handles the fixed smooth physical marks, including a bounded mixed-variation function of a/M and t/M. Equivalently separate the smooth kernel by its derivatives and apply the interval estimates, which are uniform at all endpoints. This argument uses the joint prime sample in (8); it does not apply a one-leg linear divisor estimate to the physical parity controls.

Except for o(M) per row the large part k is squarefree even with the short divisor weights used here. A repeated prime >y₁ among integers a costs O(M/y₁+√M) choices, each with at most one prime t and O(Z₁ 3^(L+O(1))) weight for this estimate. For squarefree k the last sum in (11) can be regrouped exactly as

    Σ_{ep|k, P⁺(e)<p, e≤D<ep} (−2)^(ω(e)+1) λ(∏_{q|k,q>p} q).       (12)

Use P⁺(1)=1. For each divisor above D mark the first prime at which its increasing prefix product exceeds D. Summing the free larger primes gives the displayed Liouville sign. This keeps every divisor multiplicity and supplies a testable restriction for the next estimate. At cutoff D=M^(1/6−2ν), ν<1/12, the absolute part of (12) with p≤M^(1/(A log L)) can also be deleted for sufficiently large fixed A. Indeed ep≤M^(1/6−ν) for large n, so (8) bounds its total by its ordinary reciprocal sum times O(M), plus a power saving. In the reciprocal sum all primes are in (y₁,M^(1/(A log L))]. Tilt ep by exponent A log L/log M before imposing ep>D. The cost in ∏(1+2/p) is bounded by an absolute factor, since Σ_{p≤v}(p^(1/log v)−1)/p=O(1); the extra tagged p costs at most O(log L). The cutoff then saves L^(−A(1/6−2ν)) against O(L^C). This deletion is made in absolute value, so is also valid with the bounded true marks. The large-p terms in (12) still contain the sign of the genuine remaining factors; their cancellation against μ(h) at the actual prime t is unknown. Direct small-prime tests alone cannot determine it.

In the square of the retained expression (12), even sharing any prime between k₁ and k₂ has negligible absolute cost. After the first-crossing sum is combined on each row, its signed value is V_r+o(M), so replacing both row factors costs o(M²X). Bound the absolute expansion per remaining hit by O(3^(L+O(1))). A shared p>y₁ up to M^.1 costs O(M²/p²) per retained row before this divisor weight, by (7). For p>M^.1 use the elementary tail in (9). Both estimates save more than the two divisor weights. Off-diagonal repeated true t's are impossible. A t on one side dividing a on the other fixes that a to equal t in the original [M,2M) interval; on a fixed row each such t has only O(1) possible partner hits, since the products n−ra have at most one admissible prime t′ and each true t gives at most one a. This also has negligible absolute cost. Thus the two crossing primes and all their untagged larger primes may be required to be disjoint across the two sides, with both actual prime denominators distinct from them. The remaining signed square has terms with two empty larger-prime lists, just one empty list, and neither list empty. These signs must be summed on the same row. Disjointness leaves the cross term undetermined.

## Finite diagnostics

The first replay compares the tilted Euler factors with direct sums over squarefree divisors and reconstructs the two count parities modulo 3 on the true prime rows. The second checks a positive Fourier kernel and inverts every unit character for four candidate row moduli before choosing a separate modulus in each rough-part fiber. Both replays use finite examples and suppress the common prime factor log M. Run each from the repository root with Python 3.

At n=1048576 the unweighted row square is 117. Its diagonal is 167 and the primitive off-diagonal signed sum is −50. With illustrative y₁=5 and D=17, the density-weighted large-divisor total is 2.288779. In the square of that finite tail the two empty larger-prime lists contribute 59.414803, and the two orders with just one empty list contribute −61.928402. Nonempty lists on both sides contribute 30.970824; squareful rough parts are retained separately in this finite test. The three-way expansion, including those squareful terms, reconstructs the total row energy 25.170935. The cutoff values do not test the uniform asymptotic bound. The complete-period replay uses both prime and composite moduli and tests the exact resonant-pair split.

### modes.py

```python
from collections import Counter,defaultdict
from cmath import exp
from fractions import Fraction
from itertools import product
from math import gcd,isqrt,log,prod,pi
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def model():
    ps=(2,3,5,7,11,13,17,19)
    for z in (1,-1,exp(2j*pi/3)):
        for tau in (0,.2,2.5):
            A=B=0.
            for bits in product((0,1),repeat=len(ps)):
                chosen=[p for p,b in zip(ps,bits) if b]
                qA=prod((1/p if b else (p-1)/p) for p,b in zip(ps,bits))
                qB=prod((2/(p+1) if b else (p-1)/(p+1)) for p,b in zip(ps,bits))
                poly=prod((1+z*exp(1j*tau*log(p)))/2 for p in chosen)
                divisors=[(1,1.)]
                for p in chosen:divisors += [(j*p,v*z) for j,v in divisors]
                assert abs(poly-sum(v*exp(1j*tau*log(j)) for j,v in divisors)/2**len(chosen))<1.e-12
                A+=qA*(2**len(chosen))*abs(poly)**2
                B+=qB*abs(poly)**2
            formula=prod(1+2/(p+1)*(abs((1+z*exp(1j*tau*log(p)))/2)**2-1) for p in ps)
            assert abs(B-formula)<1.e-12 and abs(A-B*prod(1+1/p for p in ps))<1.e-12
    print("tilted divisor moments verified")

def run(n,y=13):
    M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M);sp=least_factors(2*M)
    mu=[1]*(2*M+1)
    for a in range(2,2*M+1):
        p=sp[a];mu[a]=-mu[a//p] if (a//p)%p else 0
    ts=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and n%t]
    by=defaultdict(Counter);raw=Counter()
    for r in range((X+1)//2,3*X//5+1):
        u=r;i=j=0
        for p in (2,3,5,7,11,13):
            if p==3:continue
            while u%p==0:
                u//=p
                if p%3==1:i^=1
                else:j^=1
        for t in ts:
            a=M+(n*pow(r,-1,t)-M)%t
            if a<2*M:
                by[u][i,j]+=mu[a];raw[r]+=mu[a]
    symbols=list(product((0,1),repeat=2))
    norms=Counter();residual=0
    for u,tab in by.items():
        coeff={(I,J):sum((-1)**(I*i+J*j)*v for (i,j),v in tab.items()) for I,J in symbols}
        for k,c in coeff.items():norms[k]+=abs(c)
        for i,j in symbols:
            assert 4*tab[i,j]==sum((-1)**(i*I+j*J)*coeff[I,J] for I,J in symbols)
            residual+=abs(4*tab[i,j]-(-1)**(i+j)*coeff[1,1])
    assert residual<=4*sum(norms[k] for k in symbols if k!=(1,1))
    if n<=2000000:assert arrays(n)[2]==[1.,-1.]
    print(n,"row norm, four coefficient norms, four times remainder",sum(map(abs,raw.values())),
          [norms[k] for k in symbols],residual)
model()
for n in (1048576,16777216,223092870,1073741824):run(n)
```

### twists.py

```python
"""Finite checks for twists, zero primes, and fiber-dependent row moduli."""
from collections import defaultdict
from cmath import exp
from itertools import product
from math import gcd, log, prod
from sys import path
path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def prime_phases():
    ps=[2,3,5,7]
    phases={p:exp(1j*p*p/7) for p in ps}
    # Embedded finite polynomial for exp(sum xi_p p^(it)/(2p)).
    # Gaussian averaging supplies a nonnegative Gram matrix of log frequencies.
    from math import factorial
    terms=[]
    for exps in product(range(3),repeat=len(ps)):
        v=prod((phases[p]/(2*p))**e/factorial(e) for p,e in zip(ps,exps))
        h=sum(e*log(p) for p,e in zip(ps,exps))
        terms.append((h,v))
    twisted=plain=0.
    for a,v in terms:
        for b,w in terms:
            kernel=exp(-.5*(a-b)**2).real
            twisted+=kernel*(v*w.conjugate()).real
            plain+=kernel*abs(v*w)
    assert 0<twisted<plain
    print("positive Fourier kernel",round(twisted,8),round(plain,8))


def reassemble(n):
    y=13; M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M);sp=least_factors(2*M)
    def evaluate(v,func):
        res=1
        while v>1:
            p=sp[v];res*=func(p);v//=p
        return res
    def small(v):
        return prod_part(v,lambda p:p<=y)
    def prod_part(v,test):
        ans=1
        while v>1:
            p=sp[v]
            if test(p):ans*=p
            v//=p
        return ans
    mu=[1]*(2*M+1)
    for a in range(2,2*M+1):
        p=sp[a];mu[a]=-mu[a//p] if (a//p)%p else 0
    rows=defaultdict(int)
    for t in range((9*M+4)//5,2*M):
        if sp[t]!=t or n%t==0:continue
        for r in range((X+1)//2,3*X//5+1):
            a=M+(n*pow(r,-1,t)-M)%t
            if a<2*M:rows[r]+=mu[a]
    by=defaultdict(dict)
    for r,V in rows.items():by[r//small(r)][r]=V
    bases={3:2,5:2,7:3,11:2}
    cost=baseline=0
    for u,rs in by.items():
        options=[]
        for q,g in bases.items():
            logs={pow(g,h,q):h for h in range(q-1)}
            table=defaultdict(lambda:defaultdict(int))
            direct=defaultdict(lambda:defaultdict(int))
            for r,V in rs.items():
                ex=prod_part(r,lambda p:p==q or p>y)
                table[ex][(r//ex)%q]+=V
                direct[ex][r%q]+=V
            val=0
            for ex,cells in table.items():
                hats=[sum(v*exp(2j*3.141592653589793*j*logs[a]/(q-1)) for a,v in cells.items()) for j in range(q-1)]
                back=defaultdict(float)
                for a,h in logs.items():
                    v=sum(x*exp(-2j*3.141592653589793*j*h/(q-1)) for j,x in enumerate(hats))/(q-1)
                    assert abs(v-cells[a])<1.e-8
                    back[(ex*a)%q]+=v.real
                assert all(abs(back[a]-direct[ex][a])<1.e-8 for a in set(back)|set(direct[ex]))
                val+=sum(abs(v) for v in cells.values())
            options.append(val)
        cost+=max(options);baseline+=abs(sum(rs.values()))
    print(n,"rough, adaptive residue, row norms",baseline,cost,sum(abs(v) for v in rows.values()))
    assert baseline<=cost<=sum(abs(v) for v in rows.values())
    if n<2000000:assert arrays(n)[2]==[1.,-1.]


prime_phases()
for n in (1048576,16777216,223092870,1073741824):reassemble(n)
```

### period.py

```python
"""Complete-period character averaging with nonunits on the external factor."""
from cmath import exp
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, pi
from sys import path
path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def characters(q):
    # Construct on the particular test groups by explicit product coordinates.
    units=[a for a in range(q) if gcd(a,q)==1]
    gens,orders={31:((3,),(30,)),35:((22,31),(4,6)),40:((31,17,21),(2,4,2))}[q]
    coords={prod_mod(gens,ix,q):ix for ix in product(*(range(o) for o in orders))}
    assert set(coords)==set(units) and len(coords)==len(units)
    return units,[[exp(2j*pi*sum(k*j/o for k,j,o in zip(ks,coords[a],orders))) for a in units]
                  for ks in product(*(range(o) for o in orders))]


def prod_mod(gens,ix,q):
    v=1
    for g,j in zip(gens,ix):v=v*pow(g,j,q)%q
    return v


def compare(q):
    units,chars=characters(q)
    phase={a:exp(.1361j*a*a) for a in range(q)}
    ps=[p for p in (2,3,5,7,11) if q%p]
    b=1;ds=[(1,1)]
    for p in ps:
        b*=p;ds += [(h*p,-v) for h,v in ds]
    for c in (1,2,5,7,35):
        for H in (3,7,15):
            chosen=[(h,v) for h,v in ds if H<=h<=5*H]
            direct=sum(abs(sum(v*phase[c*a*(b//h)%q] for h,v in chosen))**2 for a in units)/len(units)
            spectral=0.
            for char in chars:
                chi=dict(zip(units,char))
                coeff=sum(phase[c*a%q]*chi[a].conjugate() for a in units)/len(units)
                spectral+=abs(coeff)**2*abs(sum(v*chi[h%q].conjugate() for h,v in chosen))**2
            assert abs(direct-spectral)<1.e-8
    print("period reconstruction",q,len(units))


def resonance():
    # Exact full additive-period means and their unit-class gcd decomposition.
    for q,c in ((12,8),(15,2),(35,7),(40,3),(53,6)):
        Q=q//gcd(q,c)
        hs={h:(-1)**len(pp) for k in range(1,5) for pp in combinations((2,3,5,7,11),k)
            for h in [prod_mod(pp,(1,)*k,10**8)] if 6<=h<=150}
        lhs=Fraction(0)
        for h,x in hs.items():
            for v,y in hs.items():
                ell=lcm(h,v); freq=c*(ell//h-ell//v)
                value=sum(exp(2j*pi*(j*freq%q)/q) for j in range(q))/q
                matched=(freq%q==0)
                assert abs(value-matched)<1.e-10
                if matched:lhs+=Fraction(x*y,ell)
        rhs=Fraction(0)
        for h,x in hs.items():
            for v,y in hs.items():
                t=gcd(h,Q);t1=gcd(v,Q)
                if t==t1 and ((h//t-v//t)%Q)==0:rhs+=Fraction(x*y,lcm(h,v))
        assert lhs==rhs and rhs>=0
        print("resonant square",q,c,str(rhs))


for q in (31,35,40):compare(q)
resonance()
assert arrays(16010)[2]==[1.,-1.]
```

### rowpairs.py

```python
"""Recover the row square from primitive differences of two prime hits."""
from collections import Counter,defaultdict
from fractions import Fraction
from math import gcd
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,y=7,D=5):
    M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M);sp=least_factors(2*M)
    def facts(a):
        while a>1:
            p=sp[a];yield p;a//=p
    def mu(a):
        ps=list(facts(a))
        return (-1)**len(ps) if len(ps)==len(set(ps)) else 0
    ts=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and n%t]
    total=diagonal=primitive=far=rough=joint=0
    for r in range((X+1)//2,3*X//5+1):
        hits=[]
        by=Counter()
        for t in ts:
            a=M+(n*pow(r,-1,t)-M)%t
            if a>=2*M:continue
            z=(n-r*a)//t
            h=1
            for p in facts(a):
                if p<=y:h*=p
            by[h]+=1
            hits.append((a,t,z,mu(a)))
            for d in (1,2,5,15):
                c=a%d;g=gcd(n-r*c,r*d);Q=r*d//g
                assert z%g==0 and gcd(z//g,Q)==1 and ((t*(z//g)-(n-r*c)//g)%Q)==0
        assert sum(by.values())==len(hits)
        total+=sum(v for a,t,z,v in hits)**2
        for a,t,z,v in hits:
            if not v:continue
            for A,T,Z,V in hits:
                if not V:continue
                if a==A:
                    assert (t,z)==(T,Z);diagonal+=1;continue
                d=gcd(a,A);g=gcd(n-t*z,n-T*Z)
                assert g==r*d and gcd(a//d,A//d)==1
                sign=(-1)**(len(list(facts(a//d)))+len(list(facts(A//d))))
                assert sign==v*V
                primitive+=sign
                if d>D:far+=1
                rough+=1
        for h,count in by.items():joint+=count*mu(h)
    assert total==diagonal+primitive
    assert arrays(n)[2]==[1.,-1.]
    print(n,"row square, diagonal, primitive signed sum, large gcd/all off, small-part signed total",
          total,diagonal,primitive,(far,rough),joint)
for n in (65536,1048576,1051058):run(n)
```

### cross.py

```python
"""Replay the large-divisor split with the actual row density coefficient."""
from collections import Counter
from math import gcd,pi,prod
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,y=5,D=17):
    M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M);least=least_factors(max(2*M,5*X))
    def fs(a):
        pws=Counter()
        while a>1:p=least[a];pws[p]+=1;a//=p
        return pws
    true=short=tail=0.;sq=crossed=0
    byrow={}
    for t in range((9*M+4)//5,2*M):
        if least[t]!=t or n%t==0:continue
        for r in range((X+1)//2,3*X//5+1):
            a=M+(n*pow(r,-1,t)-M)%t
            if a>=2*M:continue
            z=(n-r*a)//t
            pws=fs(a)
            sg=0 if any(e>1 for p,e in pws.items() if p<=y) else (-1)**sum(e for p,e in pws.items() if p<=y)
            ks=sorted(p for p in pws if p>y)
            ds=[(1,1)]
            for p in ks:
                add=[(d*p,-2*c) for d,c in ds]
                if pws[p]>=2:add += [(d*p*p,c) for d,c in ds]
                ds+=add
            mu=0 if any(e>1 for e in pws.values()) else (-1)**len(pws)
            assert sg*sum(c for d,c in ds)==mu
            sm=sum(c for d,c in ds if d<=D);lg=sum(c for d,c in ds if d>D)
            empty=live=proper=0
            if all(pws[p]==1 for p in ks):
                pres=[(1,1)];cnt=0
                for i,p in enumerate(ks):
                    piece=sum(-2*c*(-1)**(len(ks)-1-i) for d,c in pres if d*p>D)
                    cnt+=piece
                    if i==len(ks)-1:empty+=piece
                    else:live+=piece
                    pres += [(d*p,-2*c) for d,c in pres if d*p<=D]
                assert cnt==lg
                crossed+=bool(cnt)
            else:sq+=1;proper=lg
            rho=6/pi**2*prod(p/(p+1) for p in set(pws)|set(fs(z))|{t})
            true+=mu*rho;short+=sm*sg*rho;tail+=lg*sg*rho
            parts=byrow.setdefault(r,[0.]*4)
            for i,v in enumerate((empty,live,proper,lg)):parts[i]+=sg*rho*v
    assert abs(true-short-tail)<1.e-7 and arrays(n)[2]==[1.,-1.]
    print(n,"density-weighted true, short, long, crossings, squareful rough part",round(true,6),
          round(short,6),round(tail,6),crossed,sq)
    gram=[[sum(v[i]*v[j] for v in byrow.values()) for j in range(3)] for i in range(3)]
    energy=sum(v[3]**2 for v in byrow.values())
    assert abs(sum(map(sum,gram))-energy)<1.e-7
    print("empty/empty, empty/nonempty ordered, nonempty/nonempty, all tail energy",
          *[round(v,6) for v in (gram[0][0],2*gram[0][1],gram[1][1],energy)])
for n in (65536,1048576,1051058):run(n)
```
