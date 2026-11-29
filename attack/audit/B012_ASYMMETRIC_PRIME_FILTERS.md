# Issue 9. Replacing both prime arguments by products of at least three primes

For each prescribed tolerance the following paper reduction gives a signed sum on two explicit classes of squarefree composites at the same even target. Every retained argument has at least three prime factors, all above a fixed power and none above n^(1/2+ε) with ε arbitrarily small. The two least-prime cutoffs may be very small. The contribution from two triples is nonnegative term by term. The required uniform lower bound for the whole sum is open.

On the original support 1<m<n, (m,n)=1, P⁻(m)³>n, P and S give each prime and each semiprime respectively the weight Λ(n−m) once. Thus B=S−P and U=S+P. Write Z=log n and J=𝔖(n)n/Z. The comparison in the companion note gives limsup S/J≤4 log 2, so a uniform positive lower bound for P/J would suffice for large n. It also gives the distinct signed least-prime estimate (9). Both reductions use the genuine value on primes together with distribution of prime products. The two original models on the identical support still attain B=±U termwise. [Companion calculation and definitions](B012_COMPACT_DIVISOR_COMPARISON.md)

## Disjoint derivative supports

Fix a small e>0, say e<1/40. On the positive log-proportion axis take two nonincreasing smooth cutoffs L₁,L₂ with values in [0,1]. Each is 1 up to its first endpoint and 0 from its second. For L₁ the endpoints are α₁=1/2−3e, θ₁=1/2−2e. For L₂ use α₂=e/2, θ₂=e. A quintic interpolation as in the companion note suffices. On v≥2 with (v,nW)=1, W=∏_{p≤log n/(log log n)²}p, put

    Kᵢ(v)=Σ_{d|v}μ(d)Lᵢ(log d/Z),
    Tₑ(v)=log v · K₁(v)K₂(v),             Cₑ(v)=Tₑ(v)1_{v composite}.

Set both weights to zero elsewhere. These auxiliary products are signed. They enter identities for the original nonnegative prime and semiprime counts. For a unit prime v>n^θ₁ both Kᵢ equal 1. The prime-only part of Tₑ agrees with Λ up to small primes, prime divisors of n, and proper powers. The combined lcm has size at most n^(θ₁+θ₂)=n^(1/2−e). Each factor individually has square degree below 1, which will be used for ordinary integer counts. The two facts give the following estimates with different proofs.

1. For every bounded fixed angular profile A of a fixed number of prime factors each >n^a, the genuine comparison is (A*Tₑ)(n)=o(J). For a positive box expand the lcm test and the presieve as in (4) of the companion paper. Its class density quadratic form is the polarization of the two ramp profiles and the leading coefficient is ∫L₁'L₂'=0. Equivalently, for r≤n^θ₂ each endpoint b of L₁'' has n^b/r≥n^(α₁−θ₂). The uniform ramp approximation there has an endpoint-independent leading term; multiplying by L₁''(b) and integrating gives zero. Consequently y_r(L₁)≪_A g(r)Z^(−A) for every fixed A on these r, while y_r(L₂)=0 for larger r. This gives arbitrary log savings in the principal form. Distribution errors with lcm below n^(1/2−e) have the same savings for fixed prime boxes. Signed profiles follow by linearity. For arbitrary continuous shape weights, bound the angular mesh error as specified below. The prime-only version for Λ*Tₑ uses ordinary Bombieri–Vinogradov and the same form, with summation by parts for the log weight.
2. For fixed a>0, on m=n−v with P⁻(m)>n^a and subject to any further bounded multiplier, the absolute contribution of Cₑ is O_{a,e}(J). Its restriction to v having a prime ≤n^ν is O_{a,e}(ν² J)+o(J) for all sufficiently small fixed ν. In this bound e and a are fixed before ν. To show it apply Cauchy to |K₁K₂| with the common weight log v. For each square Kᵢ² use the ordinary integer distribution to level n^(1−2θᵢ−η). Choose β>0 and ν small with 2θᵢ+ν+β<1 for both i. Sieve the left integers m at primes below n^b, b<min(a,β/4), with an ordinary upper sieve of level n^β. For the small-prime part, first sum over an allowed ℓ≤n^ν dividing v. Replace each Kᵢ before squaring by the exact divisor difference with cutoff Lᵢ(u)−Lᵢ(u+log ℓ/Z), excluding ℓ from its other divisors. The discrepancy of this nonnegative square times the right mask in each auxiliary progression is O(n^(2θᵢ+o(1))), from integer lcm counting, including the test ℓ|v. The sum over both ℓ and sieve moduli therefore saves a power. The same bound applies to the reduced-class average by the identical count. In the principal part for fixed v the left sieve has density 1/(p−1) at p∤nv and zero otherwise, hence upper factor O(𝔖(n)/(bZ)) uniformly because (v,W)=1. The ordinary mass of the squared difference times log v on ℓ-multiples is O_e(n(log ℓ/Z)²/ℓ)+O(n^(2θᵢ+o(1))). This follows from the ordinary ramp-coordinate estimate and the density φ(rad(nW))/rad(nW); excluding ℓ changes the bound by an absolute factor. Sum over ℓ. Without the small-prime restriction one uses the ordinary bounded quadratic mass O_e(n) instead. No Bombieri–Vinogradov assertion for the long square against a prime input is used.

For uniform approximation of continuous shape weights in item 1, item 2 on the fixed left roughness range bounds the cost of a uniform error. Fixed endpoint cuts or finitely many hyperplanes can first be imposed with small boundary boxes. For that step use Cauchy jointly with a short sieve on the left if needed, or use the following direct alternative for our applications. All coordinates of a compact left profile lie in a finite union of boxes obtained by arranging each prime in intervals, including the desired single-prime endpoints. On these boxes the functions below are continuous bounded functions of the individual coordinates, and admit uniform step approximations. Ordering factors can be imposed by symmetrizing over all ordered choices and dividing by the factorial. For an angular cube with repeated prime intervals, repeated *primes* cost n^(1−a+o(1)) on the physical sum. Thus the profiles used in the reduction only require the fixed-box case and uniform approximation on boxes.

A related integer identity gives a check on the transfer before compact truncation. For two independently chosen parameters e,f and any fixed A,

    (Λ*Λ)(n) = (Cₑ*C_f)(n) + O_{A,e,f}(n/Z^A).                       (1)

All convolutions here are additive. In fact (Tₑ*T_f)(n) and each mixed T*Λ save arbitrary logarithms. For the first, expand the left tests including its small-prime unit mask. Large prime divisors of n need no extra left test since the right argument is already a unit. In each reduced progression mod q, the ordinary integer count for the right T_f has error n^(θ₁(f)+θ₂(f)+o(1)). The main quadratic form uses ordinary divisibility probabilities 1/p away from nqW. Its leading term vanishes with arbitrary log savings by the disjoint derivative supports, uniformly in q≤n^(1/2−e+o(1)); the extra excluded factors have the same uniform regular-factor bound as in the companion note. The main term per progression is O_A(n/(q Z^A)) times log powers. The two degrees sum to <1, giving a power saving after summing the integer remainders. Partial summation permits the two logarithms, with endpoint errors still power-saving. For T*Λ use the class-density version of the same calculation. Finally (Λ+Cₑ−Tₑ) is supported on primes ≤n^θ₁, the primes dividing n, and proper powers, with log-bounded weights. Pairing these against a divisor-bounded weight costs n^(1/2+o(1)). Expanding the products proves (1).

In the dense cofactor probe the same asymmetric construction works on the M scale with any θ₁+θ₂<1/6 and disjoint transitions. It leaves largest denominator prime at most 2M^(1−α₁), where α₁ can approach 1/6. The signed probe keeps its original ordered marks on both orientations. The short-lcm bound gives the row estimate (2) of the companion note. The small-factor estimates for the absolute product follow by Cauchy with the two ordinary squares on the one-lift rows. This improves the cutoff achievable with a single nonnegative square at that degree. There is an elementary obstruction to imposing the stronger giant-prime zero via a nonnegative linear divisor test of degree D=M^s, s<1/6, normalized to 1 on primes. Take two distinct primes p,q just above √D and below a putative cofactor cutoff M^α with α>s/2. Choose primes r₁,r₂,r₃>D with pr₁,qr₂,pqr₃ in [9M/5,2M), possible by the prime number theorem. Vanishing on the first two forces coefficients u_p=u_q=−1. The third input has only the divisors 1,p,q up to D, hence value −1. This obstruction concerns the auxiliary test only.

## Eliminating the two-factor rows on both sides

In the bulk a composite v with P⁺(v)>n^(1/2+3e) has Cₑ(v)=0: its cofactor b≤n^α₁, 1<b, contributes the full Möbius divisor sum to K₁, and the large prime contributes no divisor below n^θ₁. The remaining squarefree semiprimes in v≥n/log^B n have both prime proportions in [1/2−3e−o(1),1/2+3e]. Their natural angular mass is O(e) with an absolute constant. Also |K₁K₂|≤16 on semiprimes, independently of e. If the other side is bounded and n^a-rough, the physical contribution of these rows divided by J is O_a(e)+o_{a,e}(1). Indeed sieve the other side by a fixed small-power upper sieve at level <n^(1/2−δ) and apply restricted semiprime distribution to the right. Excluding the large factors of a modulus from the ordinary semiprime mass costs a power. The product of local densities gives O_a(𝔖(n)/Z) and the ordinary semiprime mass before multiplying by log v is O(e n/Z). Small v with 2 factors can be omitted by their trivial boundedness at sufficiently large B. This cost is uniform as e decreases *after* the other side is fixed.

For clarity, choose the two filters successively. Given any desired absolute tolerance ε do the following.

- Normalize the prime-prime convolution by Z. Removing prime powers, nonunit contributions and prime-left terms below n^(1/3) costs n^(1/2+o(1)) on the unnormalized log-weighted sum. For m≥n/log^B n the prime weight log m/Z=1+O_B(log Z/Z), and the upper bound P≪J suffices for this replacement. The smaller m cost o(J) by taking B large. Thus (Λ*Λ)/(ZJ)=P/J+o(1).
- Replace the first prime leg by −Cₑ, using item 1 with the other prime leg. Trim it to v≥n/log^B n, squarefree, P⁻(v)>n^ν, and at least three prime factors. Use the semiprime cost with the other prime indicator normalized by Z and any fixed lower roughness, then item 2 for the small-factor cost. Choose e first so the semiprime cost is small and ν afterwards. For right squareful v after the rough cut use n^(1−ν+o(1)). Endpoints with no initial rough cut can instead be removed by Cauchy and ordinary lcm square counts on [1,n/log^B n]; their remainders are n^(2θᵢ+o(1)) and at fixed B the normalized masses tend to zero. The remaining left factor profile, with its signed K₁K₂, is bounded and has at most 1/ν primes. It is a continuous weight on each of finitely many fixed prime boxes.
- Replace the other prime leg by −C_f using item 1 with that fixed compact profile. Divide each retained logarithm by Z when using a dimensionless profile; log v/Z tends uniformly to one off the discarded small endpoints. Choose f small enough *after* e,ν to discard the new semiprime rows at the required tolerance. Then choose the second least-prime threshold ν' to use item 2. All squareful and unit repairs are as above. Single-prime divisors of n above the fixed least-prime thresholds cost power savings. These steps justify compact truncation of (1) without any assertion that both long squares have combined level below 1.

For i=1,2 let M_i be the retained squarefree composite inputs with at least three primes, the fixed lower thresholds and the respective upper cut n^(1/2+3e_i) on the largest factor. Each has the unit and bulk masks above. One obtains at every sufficiently large even target, with the parameters in that order,

    | P/J − (1/(𝔖(n)n)) Σ_{m+v=n, m∈M₁, v∈M₂} Cₑ(m) C_f(v) | < ε.   (2)

For example a lower bound 0.01 for the normalized signed sum, with ε<0.001, would suffice for a fixed positive issue margin at large n. Such a bound is missing. Each pair is counted once, with all signed divisor occurrences inside its two weights. Both supports and all constants for an application must be fixed independently of n.

## The signs on three factors

For a squarefree triple in the bulk, order the three exponents x≤y≤z. We have x≤1/3<α₁. If every pair lies beyond the outer cutoff θ₁ then K₁=1−L₁(x)−L₁(y)−L₁(z)≤0. If a pair is within θ₁, it must be the two smaller primes and the third exceeds the outer cutoff, since v>n^(2θ₁) in the bulk. Then K₁=L₁(x+y)−L₁(y)≤0. If two factors lie within the short cutoff θ₂, their product lies below n^α₁ and the third exceeds n^θ₁, so K₁=0. Otherwise K₂ is either 1 or 1−L₂(x), both nonnegative. Thus Cₑ≤0 on every retained triple. Mixed signs in the two-sided sum (2) require at least four primes in at least one input.

There is a quantitative check on the idea that all negative terms with four or more factors might be small. Fix the interior triple box .10≤x,y,z≤.49 in each leg. At small enough e,f all singles are in the flat part of the long filter, all pairs are beyond it, and none is in the short filter. Both K₁K₂ equal −2. Let t be the integral of 1/(6xyz) over x+y+z=1 in this box. The rational lower grid sum below gives t≥0.541464460784 and 4t²>1.17. In the even-target average over [N,2N], this single positive family contributes (4t²+o(1)) times Σ_{n even}𝔖(n)n. Count each pair of prime products in the triangle N≤m+v≤2N, using the prime number theorem on fixed interior boxes and refining the mesh. Common prime divisors cost O(N^(2−.10+o(1))) before normalization; boundary changes from using the actual target's log proportions tend to zero. The ordinary prime-prime average in the same normalization is 1+o(1), by the same triangle count and the Euler-product mean of 𝔖. All counts include the two orders as they occur in the original convolution. Consequently for arbitrarily large actual targets the total magnitude of negative retained contributions in (2) is at least (0.17−2ε)𝔖(n)n, at sufficiently small ordered parameters. Dropping all negative terms, or treating all four-and-higher negative pairs as a vanishing error, cannot give the pointwise conclusion. The three-by-three term itself still needs a lower bound at each target. [Earlier target-average argument](B012_CUBE_COMPOSITE_CORRELATION.md)

## A parity comparison with a large modulus

Consider n=2^j and Q=2^h dividing n. Let η∈{−1,0,1}, and give pairs of odd arguments 1<u,v<n with u+v≡n (mod Q) the nonnegative weight

    [φ(Q)/(n𝔖(n))] b_n(u)b_n(v)(1+η λ(u)λ(v)),
    b_n(u)=𝔖(n)∏_{p|u}(p−1)/(p−2).

Here λ is Liouville and b_n is zero on nonunits. On the genuinely prime v leg, η=−1 induces the original plus parity factor on u, and η=+1 the minus factor. In particular the first table has exactly zero prime-prime entries for every Q. These auxiliary tables have two independent integer arguments constrained by the displayed congruence. For Q=n the range forces their actual sum to equal n. For Q<n the extra sums are the potential source of a bias. They must be retained when interpreting the table. [Earlier independent angular comparison](B012_CUBE_COMPOSITE_CORRELATION.md)

Here are two levels at which the scope of that obstruction can be quantified under Dirichlet ERH.

**Short divisor tests.** With the positive comparison T of the companion note at θ=6/25, its calibration (4) against a fixed rough prime-product box persists in either weighted table for Q≤n^(1−θ−κ), any fixed κ>0. The smallness assertion (5) for the signed rough cutoff paired with C persists for Q≤√n. To see the modulus cost, write the table through multiplicative characters modulo Q. The product of two character sums is multiplied by χ(−1) and the normalizing denominator n𝔖(n). An angle box and its λ twist have nonprincipal character sums O(n^(1/2)log^C n) on fixed factor ranges. Separate the product cutoff on dyadic boxes by truncated Perron, and use the Dirichlet ERH hybrid prime bound on each factor. Repeated-prime diagonal blocks of multiplicity j≥2 may be estimated trivially at cost ≤(p^j scale)^(1/2) per repeated variable. The elementary factor (p−1)/(p−2) has bounded variation on each prime interval. The prime-only log weight has the same character bound. [Hybrid character calculation](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md)

A squarefree divisor test of level n^s with coefficients bounded by a fixed divisor power costs O(n^((1+s)/2+o(1))) per nonprincipal character, also after twisting by λ. Expand the test over q. On q|u the resulting character sum over u/q has size (n/q)^(1/2)n^o(1) by Dirichlet ERH and Perron for L(s,χ) or L(2s,χ²)/L(s,χ); imprimitive factors are included. The Euler corrections from b_n(qt) have bounded absolute series at 1/2+ε up to n^o(1), by expanding the factors 1+1/(p−2) at hit primes outside q, with the fixed unit condition at 2. Including W costs n^o(1). The same bound holds at the principal character twisted by λ, where the Dirichlet series has no pole above 1/2. For the ordinary principal character, b_n has mean one and local probability g(p)=1/(p−1) on odd p. Expansion of its multiplicative factors on q|u gives this density with power-saving error at every level bounded away from 1. Thus E(b_n T)=(k+o(1))𝔖(n), E(b_n λT)=o(1); here E denotes the average over 1≤u≤n. Prime-only E(b_n Λ)=(1+o(1))𝔖(n). For the primes of a fixed left angular box b_n=(1+o(1))𝔖(n) on the entire rough support.

Multiplying the nonprincipal bounds and counting the φ(Q) characters gives the first modulus range. For (5) use auxiliary upper and lower rough-sieve weights separately for each sign of μ(d). The left tests have level ≤n^(1/2−δ/2) and the right square has level n^.48. The nonprincipal contribution, even after summing the absolute divisor coefficients inside the two bounds, saves a power at Q≤√n. At the principal character the λ-twisted left tests also save a power. The untwisted density calculation and the two fundamental-lemma errors are those in (5), now with the one-coordinate density g. Positivity of the pair measure justifies the upper and lower sandwiches. Squareful rough left inputs of cardinality n^(1−σ+o(1)) still cost this order after pairing, since the right class has at most n/Q+1 entries of individual size n^o(1). This proves smallness to the original prescribed tolerance.

All high profiles T₊,T₋ in (7) live on an odd number of primes. Their genuine-prime partner in these tables therefore has limiting multiplier 1+η, as does the prime-prime mass. Substituting into (7) puts the centered low residual R_ξ/J+(k−1)a at ηa up to the prescribed tolerance. At η=−1 it fails (9), since a≥a−4t₊>0.00215. In this family the coarse congruence, calibration and short divisor tests together do not force (9).

**Compact prime-factor profiles.** Once both legs in (2) have been restricted to finitely many fixed log-proportion boxes, the character estimates on *both* sides are O(n^(1/2)log^C n) under Dirichlet ERH. For any fixed finite collection and desired additive tolerance, choose B sufficiently large in terms of the number of factors and log weights. Take Q to be the largest power of two ≤n/log^B n. The total nonprincipal error in the table is O(Q log^C n), which is o(n/log^A n) for the chosen normalization A by increasing B. Approximate the fixed continuous angular weights uniformly in each box. The positive table's mass on the box is bounded by the principal estimate for its unsigned indicator. This order of choices needs no hybrid bound uniform over unbounded factor counts. Consequently the expectation of the normalized compact sum is its independent prediction plus η times the product of the one-leg λ-twisted predictions, up to the mesh and asymptotic errors. There are only O(log^B n) extra possible sums n+kQ on this power-of-two family.

For a single compact Cₑ leg the ordinary prediction E(b_n Cₑ)/𝔖(n) is −1 up to the ordered trimming errors, and E(b_n λCₑ)/𝔖(n) is +1 to the same accuracy. Before trimming these follow from the zero principal covariance of the two disjoint ramps, the small λ-twisted divisor test and the prime number theorem. The semiprime cost for one-coordinate b_n is O(e) by the same angular interval count. On (v,W)=1 one has b_n(v)/𝔖(n)=1+o(1) uniformly by Σ_{p|v,p>w}1/p=o(1). The ordinary square bounds and Cauchy control the small-prime and endpoint tails; the squareful repair saves a power. Thus the normalized compact composite-pair statistics in the three tables lie within arbitrarily small prescribed error of 0, 1 and 2 respectively, in order η=−1,0,+1. The table with 0 also removes the entire interior three-by-three family exactly. Restricting m+v to the single target and proving the required **signed** lower bound there remains the difference a proof must resolve.

The finite replay groups actual integer weights by residue and parity, including prime powers separately. At n=65536 and Q=256 the coupled tables gave B/U=0.984231, −0.328938, −0.996095 with proper powers. The prime-prime entry vanished identically in the first table. The two original physical controls, evaluated directly on their issue support, gave +1 and −1 exactly. A second replay at 2²⁰ expands the physical two-filter identity with all finite repairs. It found 7414 bulk triple-pair hits, contributing +673072.673. The bulk negative rows with at least four factors in one leg contributed −119266.311. The prime-prime log count was 1387861.571. These finite parameters are chosen to populate the strata, and the large finite mixed terms are included.

## A locally corrected sum at the last dyadic levels, for every even target

A raw comparison across powers of two includes extra even totals with different singular series. This effect is present even at n=2^j and its final refinement: the three totals n/2, n, 3n/2 have respective singular series ratios 1, 1, 2 relative to n. Triangular interval lengths alone would predict the wrong jump.

Write u(t)=∏_{p|t,p odd}(p−2)/(p−1), so 𝔖(n)/𝔖(t)=u(t)/u(n) for even t. For two fixed compact factor profiles A,B, put

    D(t)=Σ_{m+v=t, 1<m,v<n} A(m)B(v),
    V(t)=min(t,2n−t),   V_Q=Σ_{0<t<2n,t≡n mod Q} V(t),
    G_Q=(n/V_Q) Σ_{0<t<2n,t≡n mod Q} [u(t)/u(n)]D(t).

Here A and B use n's own masks, fixed throughout the levels; they may be signed and include a logarithm. For a power of two Q≥n the only possible total is n, so G_Q=D(n). No assumption that Q divides n is needed. With ζ_Q=2V_{2Q}/V_Q−1 we have exactly

    G_{2Q}−G_Q = n/(2V_{2Q}) Σ_{t≡n mod Q} [u(t)/u(n)]
                   [ (−1)^((t−n)/Q) − ζ_Q ] D(t).                     (3)

Inserting D(t)=𝔖(t)V(t) times any constant gives zero in (3), by the definition of ζ_Q. This removes the local model and the nonconstant lengths, including truncated last intervals. It leaves the actual weighted prime-products untouched at the terminal level.

Under Dirichlet ERH, fix a desired tolerance and a finite set of bounded compact box profiles with least-prime proportions bounded below. At Q the largest power of two ≤n/Z^B₀, for sufficiently large fixed B₀, their genuine normalized G_Q agree with 𝔖(n)(ΣA)(ΣB)/n to that tolerance on the 𝔖(n)n/Z² scale. Two log weights multiply the scale by Z². This holds uniformly for all even n, including n coprime to the odd factors of a modulus and n with many small prime factors.

To verify the local correction, uniformly on t≤2n drop p>Z² from u(t) at relative cost o(1), using the number of such prime divisors. For any sufficiently large fixed s, the one-dimensional fundamental lemma brackets the remaining u(t), to relative error O(exp(−cs)), by divisor polynomials Σ_{d|t}λ_d^±/φ(d) on odd squarefree d≤Z^(2s). Indeed take independent local events at odd p≤Z² with probability 1/(p−1) for p|t and zero otherwise. Apply the ordinary upper and lower sieve inequalities, then expectation. The dimension-one product upper bound is uniform in t. This argument gives a **relative** bound even when many small primes divide t. It avoids estimating the absolute error of a truncated Möbius expansion on those targets. The unsieved right and left profiles may first be taken nonnegative to sandwich the full counts.

For such d the combined tests are m+v≡a mod Qd with a≡n mod Q and a≡0 mod d. The primes of Qd are below the minimum prime of either input. Translation r↦a−r permutes units mod Qd: at 2, a is even, and at each odd prime of d it is zero. The principal pair count is (ΣA)(ΣB)/φ(Qd). For each side character Parseval bounds the sum of squared errors from the constant reduced-class mean by O(n log^C n), using the hybrid bound for fixed prime boxes above. Cauchy in the residues gives the same O(n log^C n) error for their product. Extra masks on prime factors dividing n may be imposed directly in the one-variable prime sums, subtracting at most log n primes per factor. Sum over d, normalize by n/(V_Q u(n)) and increase B₀ to absorb all log losses. Since V_Q=n²/Q+O(Q), the normalized principal is obtained by inserting the sum Σ_d λ_d^±/φ(d)². At small primes its value is within the same sieve tolerance of ∏_{p>2}(1−1/(p−1)²), by the fundamental lemma applied at probabilities 1/(p−1)². Also Q/φ(Q)=2. These give exactly the required 𝔖(n), including the factor 1/u(n). Continuous signed weights on the compact boxes follow by uniform approximation and the positive box estimate. The same proof works with an extra completely multiplicative factor λ on a fixed prime-count box, where its value is constant.

In particular for the two compact C legs of (2), ΣA/n and ΣB/n can each be made as close to −1 as desired. The conditional coarse G_Q/(𝔖(n)n) is therefore as close to 1 as desired. It would suffice to bound the **sum** of the last O(log log n) jumps (3) below by (−1+b)𝔖(n)n for a fixed b>0 exceeding the combined tolerances. This is an explicit pointwise parity-sensitive estimate under Dirichlet ERH. The coarse evaluation supplies no such bound.

For an exact test of the layers expand u(t)=Σ_{d|t, d odd squarefree}μ(d)/φ(d). At d fix the combined residue a'≡n mod 2Q, a'≡0 mod d, put D₀=Qd, and write A_r,B_r for the two class sums mod 2D₀. Before the volume correction, the contribution to the alternating sum is

    Σ_{r mod 2D₀} A_r (B_{a'−r}−B_{a'−r+D₀}).

At powers-of-two n, for d=1 this is the negative dot product of the two lift differences of opposite odd residues mod Q when 2Q|n. For Q>2n^(1−λ), distinct arguments with minimum prime >n^λ in the combined pair of residue classes ±r have disjoint prime sets at n=2^j: any common odd prime would divide a nonzero sum or difference kQ with 0<|k|<n^λ. This is one constraint on the prime factorizations behind the differences.

On the genuinely reflected interior triple box at 2²⁰ the last unweighted jump was −443 ordered pairs on the Q/n scale. The exact local correction made it −45. At 65536 the corresponding values were −20 and +1. At the non-power-of-two target 1000038 the final corrected jump was +200.051 and the true terminal count was 3452. All finite corrections in the replays include every alias and the nonzero ζ_Q at moving targets; the four selected odd moduli are independently checked against their residue sums. These samples disallow a fixed favorable sign on each corrected jump.

One next estimate is the signed correlation of these two lift differences after extracting the two smallest prime factors of each triple. For m=b p with b the product of the two smaller primes, each surviving class sum is a difference of prime counts in paired classes modulo 2D₀ when (b,2D₀)=1. The two complementary arguments obey the same interval and ordering cuts. The carry from reducing b⁻¹r modulo 2D₀ determines the orientation of the difference. Keep that sign, the factor μ(d)/φ(d), the volume term, and both remaining prime sums before averaging b on the two legs. The off-diagonal correlation is unknown. Even controlling this positive triple-pair family would still leave the signed terms involving four or more factors in (2).

## Repeated last-prime cofactors in the actual rows

The conditional coarse evaluation and the exact refinements (3) also permit an arbitrary even starting modulus Q₀≍n/log^B₀ n, then moduli 2^iQ₀. For p|Q₀ the status p|t is fixed across all the totals t≡n, so omit these primes from numerator and denominator of the local correction. For the remaining odd d in the polynomial comparison, (d,Q₀)=1. The compact inputs that share any prime of Q₀ can be removed at power-saving cost: such primes are ≥n^λ for some fixed λ>0, there are O(log n) of them, and each removed input has O(1+n/Q₀) partners with divisor-bounded weights. In the remaining reduced-class calculation translation may map a unit to a nonunit. The principal-pair multiplier from Q₀ is now

    Q₀/φ(Q₀)² · #{r mod Q₀ : (r,Q₀)=(n−r,Q₀)=1}.

At p|Q₀ its local factor is p/(p−1) if p|n and p(p−2)/(p−1)² otherwise. Together with the outside-Q₀ correction and its denominator, the result is precisely 𝔖(n). The mixed principal–error terms are bounded by (n log^C n/φ(Q₀d))√(Q₀d)√n log^C n each, before multiplying by n/V_Q₀ and summing the divisor coefficients. This follows from Cauchy on the subset of units and the same character variance bound. Taking B₀ sufficiently large after the sieve cut and desired precision absorbs the logs. The product-of-errors estimate is unchanged. In particular one may take a prescribed integer H≍log^B₀ n and Q₀=2⌊n/(2H)⌋, so that n=HQ₀+r₀ with 0≤r₀<2H.

Across the entire final tree one may require that all primes in both inputs avoid **every** nonzero candidate total t≡n mod Q₀ in (0,2n). There are O(1+n/Q₀) such totals, each with O(log n) prime factors. Deleting a compact argument divisible by one of their primes ≥n^λ costs n^(1−λ+o(1)) even after enumerating all its partners and levels. In each combined pair of congruence classes all remaining distinct inputs have mutually disjoint prime sets: on a single side a common prime divides a small multiple of Q₀, and across sides it divides a candidate total. This is valid at every even target.

Consider specifically the interior triple box in (2). Write m=b p, v=d q, where b,d are the products of the two smaller primes, and p,q the unique largest primes on their respective sides. Keep (b,d)=1. On the bulk use of the box, b,d≥n^.51/log^C n. For all sufficiently large n,

    bd > 4 n²/Q₀.

Under this inequality, for fixed ordered b,d there is at most one pair (p,q) at each alias n+kQ₀. Indeed two solutions give a difference in p divisible by d with |Δp|<n/b. Moreover, if a fixed b,d has solutions at three or more aliases, **all** triples (k,p,q) lie on a single rational affine line. Subtract the equations b p_i + d q_i=n+k_iQ₀ from one another at two different k, and eliminate Q₀. Coprimality then puts

    d | (k_j−k₀)(p_i−p₀) − (k_i−k₀)(p_j−p₀).

The right side has magnitude <4n²/(bQ₀)<d, since |k_i−k₀|<2n/Q₀. It vanishes, and the same holds on the q side. Actual hits are prime points on that affine line, with their true marks and endpoints. They can skip points. On the tailored grid write each total lQ₀+r₀ with 1≤l≤2n/Q₀ in the bulk. Two hits obey b(l₂p₁−l₁p₂)+d(l₂q₁−l₁q₂)=(l₂−l₁)r₀. This last determinant constraint has right side O(H²).

When Q₀ divides n, r₀ can be taken equal to 0. Now already two solutions give d|l₂p₁−l₁p₂ with absolute value <4n²/(bQ₀)<d. Since the large primes exceed 2n/Q₀ for large n, l₂p₁=l₁p₂ forces p₁=p₂ and l₁=l₂. Hence in this case each interior ordered cofactor pair has **at most one** hit in the entire final tree. There is no cancellation over alias k for that fixed pair. The argument works immediately on the power-of-two family with the dyadic starting modulus. At a general even target the affine-line alternative is necessary. For n=2317082, Q=652410, b=79·83, d=89·97 the three prime pairs (113,107), (173,137), (233,167) hit n−Q,n,n+Q respectively and satisfy the stated inequality and unit cuts. At 1000038 with Q=524288 there were two repeated large cofactor pairs among 152 in the finite box; at 2²⁰ with Q=524288 all 218 were singletons.

The unresolved test in this family is the signed bias of the **occupied cofactor pairs** between the two lifts, including the local factors and volume correction in (3). At r₀=0 the last primes solve p≡lQ₀ b⁻¹ mod d in their true interval, with q=(lQ₀−bp)/d also prime. Varying b,d across their two-prime product ranges matters even when every individual row is a singleton. The signed contributions from the other factor counts still require control to prove the full inequality.

## Finite replays

Save the named Python blocks from both notes in one temporary directory and run them from the repository root. Some import the shared divisor and cutoff functions from shapes.py in the companion material. All checks are finite. Floating-point comparisons are used for logarithmic weights, and the angular enclosures and local jump identities use integer or rational arithmetic.

### cross.py

```python
"""Signed asymmetric divisor filters for the two genuine prime legs."""
from collections import defaultdict
from math import gcd,log
from shapes import divisors,ramp
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,L,R):
    sp=least_factors(n);lam,kind,controls=arrays(n)
    assert all(a**3>=n and d*d<=a<b for a,b,c,d in (L,R))
    table=defaultdict(float); rows=defaultdict(int)
    def weight(m,cuts):
        factors=[];u=m
        while u>1:factors.append(sp[u]);u//=sp[u]
        rad=tuple(dict.fromkeys(factors));ds=divisors(rad)
        a,b,c,d=cuts
        x=sum(s*ramp(log(j),log(a),log(b)) for j,s in ds)
        y=sum(s*ramp(log(j),log(c),log(d)) for j,s in ds)
        T=x*y*log(m)
        P=log(m) if sp[m]==m else 0.
        C=0. if P else T
        # Include all small-prime endpoints in the independent repair.
        E=P+C-T
        cls='small' if m<max(b*b,8*d**3) else 'squareful' if len(rad)!=len(factors) else str(len(rad))
        if cls=='3':
            assert T<1e-8
        return P,T,C,E,cls
    for m in range(2,n-1):
        v=n-m
        if gcd(m,n)>1:continue
        p,t,c,e,i=weight(m,L);q,u,h,f,j=weight(v,R)
        rows[i,j]+=int(c*h!=0)
        table['theta*theta']+=p*q;table['Lambda*Lambda']+=lam[m]*lam[v]
        table['mixed1']+=p*u;table['mixed2']+=q*t;table['test*test']+=t*u
        table['C*C']+=c*h
        table['repair']+=e*(q-u)+f*(p-t)-e*f
        if i=='3' and j=='3': table['three*three']+=c*h
        if i.isdigit() and j.isdigit() and min(int(i),int(j))>=3 and c*h<0:
            assert max(int(i),int(j))>=4
            table['negative with 4+']+=c*h
        if c*h and (min(m,v)>max(L[1],R[1])**2) and i in ('1','2') and j in ('1','2'):
            table['bulk two*two']+=c*h
    assert abs(table['theta*theta']-(table['mixed1']+table['mixed2']-table['test*test']+table['C*C']+table['repair']))<3e-5
    assert controls==[1.,-1.]
    print(n,L,R,{k:round(x,3) for k,x in table.items()},'3*3 hits',rows['3','3'],controls)

def angle():
    L=2000;lo=200;hi=980;U=10**12;total=0
    for i in range(lo,hi):
        for j in range(max(lo,L-i-hi),min(hi,L-i-lo-1)):
            z=L-i-j
            assert z<=hi and z-2>=lo
            total+=(L*U)//(6*(i+1)*(j+1)*z)
    assert total==541464460784 and 4*total**2*100>117*U**2
    print('interior lower sum',total,'units',U)
if __name__=='__main__':
    angle()
    run(65536,(43,71,2,5),(47,79,2,4))
    run(262144,(67,109,2,5),(71,113,2,6))
    run(1048576,(107,211,3,7),(113,223,2,6))
```

### residue_models.py

```python
"""Compare both parity couplings on actual congruence fibers and recover the exact terminal fiber."""
from collections import defaultdict
from math import gcd, log, prod
from shapes import ramp, divisors
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def run(n,Q,lo,R,brute=False):
    least=least_factors(n)
    lam,kinds,controls=arrays(n)
    left=defaultdict(lambda:[[0.,0.],[0.,0.]])
    right=defaultdict(lambda:[[0.,0.] for _ in range(4)])
    entries=[]
    for u in range(3,n,2):
        f=[];v=u
        while v>1:
            f.append(least[v]);v//=f[-1]
        sign=(-1)**len(f); rad=sorted(set(f));w=prod((p-1)/(p-2) for p in rad)
        K=sum(mu*ramp(log(d),log(lo),log(R)) for d,mu in divisors(rad))**2
        T=log(u)*K;C=T if least[u]!=u else 0.
        rt=(T,C,log(u) if least[u]==u else 0.,lam[u])
        if kinds[u]:
            left[u%Q][int(kinds[u]!=1)][int(sign>0)]+=w
        for j,b in enumerate(rt):
            right[u%Q][j][int(sign>0)]+=w*b
        entries.append((u,sign,w,kinds[u],rt))
    def empty():return [[[0.]*4 for _ in range(2)] for _ in range(3)]
    grouped=empty();direct=empty()
    for r,lc in left.items():
        rc=right[-r%Q]
        for i,lp in enumerate(lc):
            for j,rp in enumerate(rc):
                for a,wa in enumerate(lp):
                    for b,wb in enumerate(rp):
                        for k,s in enumerate((-1,0,1)):
                            grouped[k][i][j]+=wa*wb*(1+s*(1 if a==b else -1))
    if brute or Q==n:
        byvalue={r[0]:r for r in entries}
        for u,su,wu,kind,_ in entries:
            if not kind:continue
            for v in range((-u)%Q,n,Q):
                if v not in byvalue:continue
                _,sv,wv,_,rt=byvalue[v]
                if Q==n:assert u+v==n
                for k,s in enumerate((-1,0,1)):
                    for j,b in enumerate(rt):
                        direct[k][int(kind!=1)][j]+=wu*wv*b*(1+s*su*sv)
        assert all(abs(x-y)<1e-8*max(1,abs(x)) for L,D in zip(grouped,direct) for a,b in zip(L,D) for x,y in zip(a,b))
    assert grouped[0][0][2]==0 and grouped[2][1][2]==0
    for models in grouped:
        for T,C,prime,_ in models:
            # At small primes the plateau changes the prime mass. Recover it as a separate correction.
            assert T>=C-1e-8 and prime>=0
    assert controls==[1.,-1.]
    print(n,Q,'prime/prime (-,0,+)',[round(g[0][2]*Q/(2*n),3) for g in grouped],
          'B/U with proper powers',[round((g[1][3]-g[0][3])/(g[1][3]+g[0][3]),6) for g in grouped],
          'B/U original controls',controls)
if __name__=='__main__':
    run(1024,16,3,11,True)
    for q in (64,256,1024,65536):run(65536,q,4,23)
```

### triple_lifts.py

```python
"""Last dyadic congruence levels for the genuinely reflected positive triple stratum."""
from collections import defaultdict
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(n);trip=[]
    for m in range(3,n,2):
        p=sp[m];q=sp[m//p]
        if q<2:continue
        t=m//(p*q)
        if t>1 and sp[t]==t and p<q<t and p**10>=n and t**100<=n**49:
            trip.append((m,(p,q,t)))
    data=[];qd=n//8
    while qd<n:
        a=[0]*(2*qd);factors=defaultdict(set)
        for m,f in trip:
            a[m%(2*qd)]+=1
            if 2*n//qd<=min(f): # all members must meet the same cutoff, tested below
                key=min(m%qd,(-m)%qd)
                assert not factors[key].intersection(f)
                factors[key].update(f)
        coarse=fine=bias=0
        for r in range(1,qd,2):
            s=(-r)%qd;x=a[r];y=a[r+qd];u=a[s];v=a[s+qd]
            coarse+=(x+y)*(u+v);fine+=x*v+y*u;bias-=(x-y)*(u-v)
        assert 2*fine-coarse==bias
        if 2*qd==n:
            test={m for m,_ in trip}
            assert fine==sum(n-m in test for m in test)
        data.append((qd,coarse,fine,round(qd*bias/n,3)))
        qd*=2
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'triples',len(trip),'Q,old pairs,new pairs,normalized jump',data,controls)
if __name__=='__main__':
    for n in (65536,262144,1048576,4194304):run(n)
```

### local_jumps.py

```python
"""Isolate the exact odd-prime correction in the last target lifts of the triple box."""
from shapes import divisors
from fractions import Fraction as F
from math import prod
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(n)
    triple=set()
    for m in range(3,n,2):
        p=sp[m];q=sp[m//p]
        if q<2:continue
        t=m//(p*q)
        if t>1 and sp[t]==t and p<q<t and p**10>=n and t**100<=n**49:
            triple.add(m)
    def mult(k):
        ps=set()
        while k>1:ps.add(sp[k]);k//=sp[k]
        return sorted(ps-{2})
    def weight(k):return prod((F(p-2,p-1) for p in mult(k)),start=F(1))
    def divisor_weight(d):return prod((F(-1,p-1) for p in mult(d)),start=F(1))
    H=8;counts={k:sum(k*(n//H)-m in triple for m in triple) for k in range(1,2*H)}; data=[]
    while H>=2:
        Q=n//H
        coarse=sum(counts.values());fine=sum(v for k,v in counts.items() if k%2==0)
        plain=(2*fine-coarse)/H
        weighted=sum((-1)**k*weight(k)*v for k,v in counts.items())/H
        assert all(weight(k)==sum(divisor_weight(d) for d,_ in divisors(mult(k))) for k in counts)
        summation=F(0)
        for d in range(1,2*H,2):
            if prod(mult(d))!=d:continue
            mod=Q*d;bins=[0]*(2*mod)
            for m in triple:bins[m%(2*mod)]+=1
            # K even or odd when the sum is a multiple of dQ.
            corr=0
            for r in range(1,min(mod,n),2):
                s=(-r)%mod
                corr-=(bins[r]-bins[r+mod])*(bins[s]-bins[s+mod])
            # If mod>n, both second-lift bins vanish, outside residues have no entries.
            summation+=divisor_weight(d)*corr
        assert weighted==summation/H
        local=sum(F(min(k,2*H-k),H**2)/weight(k) for k in counts)
        nextlocal=sum(F(min(k,2*H-k)*2,H**2)/weight(k) for k in counts if k%2==0)
        assert sum((-1)**k*min(k,2*H-k) for k in counts)==0
        data.append((Q,round(plain,3),round(float(weighted),3),round(float(nextlocal-local),5)))
        counts={k//2:v for k,v in counts.items() if k%2==0};H//=2
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'Q, unweighted jump, corrected jump, predicted unweighted local jump',data,controls)
if __name__=='__main__':
    for n in (65536,262144,1048576):run(n)
```

### moving_levels.py

```python
"""Local correction at even targets that are not multiples of the dyadic moduli."""
from fractions import Fraction as F
from math import gcd,prod
from shapes import divisors
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(2*n)
    def oddf(k):
        f=set()
        while k>1:
            p=sp[k];k//=p
            if p>2:f.add(p)
        return sorted(f)
    def local(t):return prod((F(p-2,p-1) for p in oddf(t)),start=F(1))
    def b(d):return prod((F(-1,p-1) for p in oddf(d)),start=F(1))
    triple=set()
    for m in range(3,n,2):
        if gcd(m,n)>1:continue
        p=sp[m];q=sp[m//p]
        if q<2:continue
        z=m//(p*q)
        if z>1 and sp[z]==z and p<q<z and p**10>=n and z**100<=n**49:triple.add(m)
    Q=1<<(n.bit_length()-4);aliases={t:sum(t-m in triple for m in triple) for t in range(n%Q,2*n,Q) if t>0}
    def area(t):return min(t,2*n-t)
    seen=[]
    while Q<n:
        nxt={t:v for t,v in aliases.items() if (n-t)%(2*Q)==0}
        V=sum(map(area,aliases));V2=sum(map(area,nxt));g=F(2*V2,V)-1
        W={t:local(t)/local(n) for t in aliases}
        whole=sum(W[t]*v for t,v in aliases.items())
        D=sum((-1 if (t-n)//Q%2 else 1)*W[t]*v for t,v in aliases.items())
        jump=F(n,2*V2)*(D-g*whole)
        assert jump==F(n,V2)*sum(W[t]*v for t,v in nxt.items())-F(n,V)*whole
        assert sum(((-1 if (t-n)//Q%2 else 1)-g)*area(t) for t in aliases)==0
        # At each d in the exact finite expansion, check the positive and negative layers separately.
        for t in aliases: assert local(t)==sum(b(d) for d,_ in divisors(oddf(t)))
        for d in (1,3,5,15):
            D0=Q*d
            cp=d*((n*pow(d,-1,2*Q))%(2*Q))
            modsum={}
            for m in triple:modsum[m%(2*D0)]=modsum.get(m%(2*D0),0)+1
            steps=sum(x*(modsum.get((cp-r)%(2*D0),0)-modsum.get((cp-r+D0)%(2*D0),0)) for r,x in modsum.items())
            assert steps==sum(((-1 if (t-n)//Q%2 else 1)*v) for t,v in aliases.items() if t%d==0)
        seen.append((Q,round(float(jump),3),round(float(g),5)))
        Q*=2;aliases=nxt
    assert aliases=={n:sum(n-m in triple for m in triple)}
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'ordered triples at target',aliases[n],'Q, corrected jump, volume correction',seen,controls)
if __name__=='__main__':
    for n in (65536,96096,135134,262144,1000038):run(n)
```

### alias_cofactors.py

```python
"""Distinct and collinear prime labels for large two-prime cofactors across target shifts."""
from collections import defaultdict
from itertools import combinations
from math import gcd,isqrt
from shapes import divisors
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def example():
    b=79*83;d=89*97
    pp=[113,173,233];qq=[107,137,167]
    n=b*pp[1]+d*qq[1];Q=60*b+30*d
    assert n%2==Q%2==0 and n%Q!=0 and b*d*Q>4*n*n
    assert all(all(p%j for j in range(2,isqrt(p)+1)) for p in pp+qq+[79,83,89,97])
    for k,(p,q) in enumerate(zip(pp,qq),-1):
        m=b*p;v=d*q
        assert m+v==n+k*Q and max(m,v)<n and gcd(n,m*v)==1
        assert min(79,89)**10>=n and max(p,q)**100<=n**49
    print('three collinear true triples per side',n,Q,b,d,pp,qq)

def run(n,Q):
    sp=least_factors(n);trip={}
    for m in range(3,n,2):
        if gcd(n,m)>1:continue
        p=sp[m];q=sp[m//p]
        if q<2:continue
        t=m//(p*q)
        if t>q>p and sp[t]==t and p**10>=n and t**100<=n**49:
            trip[m]=(p*q,t)
    rows=defaultdict(list)
    for target in range(n%Q,2*n,Q):
        if target<=0:continue
        for m,(b,p) in trip.items():
            if target-m not in trip:continue
            d,q=trip[target-m]
            if gcd(b,d)==1 and b*d*Q>4*n*n:
                rows[b,d].append(((target-n)//Q,p,q))
    repeated=0
    for (b,d),hits in rows.items():
        assert len(set(k for k,_,_ in hits))==len(hits)
        if n%Q==0 and all(min(p,q)>2*n/Q for _,p,q in hits):
            assert len(hits)==1
        repeated+=int(len(hits)>1)
        for a,u,v in combinations(hits,3):
            assert (u[0]-a[0])*(v[1]-a[1])==(v[0]-a[0])*(u[1]-a[1])
            assert (u[0]-a[0])*(v[2]-a[2])==(v[0]-a[0])*(u[2]-a[2])
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,Q,'distinct large cofactor pairs',len(rows),'repeated',repeated,'maximum hits',max(map(len,rows.values()),default=0),controls)
if __name__=='__main__':
    example()
    for n,Q in ((262144,131072),(1048576,524288),(1000038,524288),(1000038,250008)):
        run(n,Q)
```
