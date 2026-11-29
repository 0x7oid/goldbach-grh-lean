# Where the signed upper cofactor shell can contribute

Issue 9 asks for a fixed positive saving in the rough Liouville sum with the reflected Mangoldt weight. The following paper deductions concern the balanced corner of its cofactor dispersion. They localize the sharp upper shell for all coprime denominator pairs, including pairs of primes. The estimates use the common interval in the signed-frequency handoff. The pointwise domination in the issue has no strict verdict. [Previous construction and support](B012_SIGNED_FREQUENCY_LIFTS.md) · [Wave 57](B012_W57_COFACTOR_CRT_PARSEVAL_BAND.md) · [Wave 64](B012_W64_DENOMINATOR_PAIRS.md)

## The two bounds

Let M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, H=⌊n^(4/5)⌋ and I=[M,2M) on the integers. Write w(j)=μ(j)log j. Sum over a,b,c,d in I with (a,b)=(c,d)=(b,d)=1. In the complete upper shell H/2<|h|≤H the summand is

    w(a)w(b)w(c)w(d) e(hr/Q) Q⁻¹ Σ_{j=1}^X e(−hj/Q),
    Q=bd,   ar≡n mod b,   cr≡n mod d.

All ordered tuples enter with their actual multiplicities. The comparison scale is M²X. Use the integer representative of r nearest zero when specifying a central portion. For each fixed η>0 sufficiently small, the signed contribution from |r|>X n^η is o(M²X), uniformly in n, unconditionally. This bound also holds for either of the cofactor controls whose four weights are (1±λ(j))log j. It uses the oscillation of the sharp endpoints as the product bd varies.

Assume Dirichlet ERH. For every fixed δ>0, the complete signed upper-shell contribution from harmonics satisfying

    min(b/gcd(b,h), d/gcd(d,h)) ≤ n^(1/2−δ)

is o(M²X) on the genuine coefficients. This statement is for the separated sum before the cuts coupling a and c. For the cut sum, the transfer below approximates its **total** by the high-conductor remainder of the separated sum. It does not assign a separate error to every harmonic after imposing the cuts. The arithmetic input is square-root cancellation of the twisted Möbius sums, including the principal character. Both cofactor controls fail that input. Neither localization implies a saving on the remaining large conductors at |r| comparable to X.

## Moving the sharp kernel across denominator pairs

Use e(t)=exp(2πit) and set

    f_b(r) = Σ_{a∈I, (a,b)=1, ar≡n (b)} w(a).
    K_Q(r) = Q⁻¹ Σ_{H/2<|h|≤H} Σ_{j=1}^X e(h(r−j)/Q).

For (b,d)=1 the uncoupled sum is exactly Σ w(b)w(d) Σ_{r mod Q} K_Q(r) f_b(r) f_d(r). Use a smooth nonnegative partition of unity ρ with support in (−3/4,3/4), equal to one on [−1/4,1/4], and Σ_k ρ(v+k)=1. For example, normalize a smooth bump positive on [−1/2,1/2] by the sum of its integer translates. Sum over all integer r with weight ρ(r/Q). This gives the same total and the same central residues for |r|=o(M²).

On a dyadic interval R≤|r|<2R, R≥2X, put T=R/X. Multiply ρ(r/Q)K_Q(r) by a fixed smooth cutoff in s=log(Q/M²), equal to one for Q in [M²,4M²]. Denote its Fourier transform in s by V_r(ξ), with inverse convention exp(iξs). Uniformly in the interval,

    |V_r(ξ)| ≪ (X/R) T^(−1/2)        for |ξ|≤C T,
    |V_r(ξ)| ≪_k (X/R) |ξ|^(−k)     for |ξ|>C T.

Indeed, summing the geometric progression in h gives four endpoint exponentials per j, with phases ±π(2H+1)(r−j)/Q and ±π(2⌊H/2⌋+1)(r−j)/Q. The amplitude is a constant times 1/[Q sin(π(r−j)/Q)] with the two smooth cutoffs. It and each fixed s derivative are O(1/R) on their support for large n. The phase has second derivative of magnitude comparable to T, including for negative r. The second derivative estimate gives the first bound. Repeated integration by parts gives the second since |ξ| dominates every first derivative. Summing over j costs X. For all |r|≤Y, Y≥X, the original double sum instead gives integral sup_{|r|≤Y}|V_r(ξ)| dξ ≪ (1+Y/X)² by bounding its first two derivatives. All implied constants are independent of n. [Montgomery and Vaughan, second derivative estimate and mean values of exponential polynomials](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Insert Σ_{v|(b,d)}μ(v) to retain exactly the coprime pairs. Fourier inversion gives an integral of Σ_v μ(v) F_v(r,ξ)², with

    F_v(r,ξ)=Σ_{v|b, b∈I} w(b)(b/M)^(iξ) f_b(r).

The square here has the original signs. Use its absolute value only in the discarded regions. The frequencies log(b/M) on multiples of v have separation ≫v/M. On a ξ interval of length T the mean-square bound is O((T+M/v)Σ_{v|b}|w(b) f_b(r)|²). This also follows by expanding the square and applying the separated-frequency Hilbert inequality. Summing over v costs at most a divisor factor n^o(1).

Set g_b=(n,b). Each admissible a is in one class modulo b/g_b when r is occupied, hence |f_b(r)|≤n^o(1)g_b and g_b|r. In R≤|r|<2R the number of such r is O(R/g_b), including the case g_b>R. Also Σ_{b∈I} g_b≪Mτ(n). Thus Σ_{r,b}|f_b(r)|²≪RM n^o(1). This calculation permits n to share factors with either denominator. The Mellin bound times the mean-square integral on |ξ|≤CT, followed by dyadic summation for larger |ξ|, bounds the absolute value of this radial block divided by M²X by

    n^o(1) [ T^(−1/2) + T^(1/2)/M ].

Here R≪M², so the second term is O(1/√X). Summing R≥X n^η saves a power. At the other end, |K_Q(r)|≪1. Fixing a and r gives b|n−ar, hence n^o(1) choices for b when n−ar≠0. For r≠0 with n=ar there is only one exceptional a and O(M) possible b. At r=0 one instead has b|n. Thus Σ_b |w(b) f_b(r)|≪ M n^o(1) at every fixed r. The whole interval |r|≤X n^(−η) costs o(M²X). Both arguments also apply to the cofactor controls. Passing those estimates provides no test of parity.

## Restoring the determinant, gcd and diagonal cuts

For |r|≤3Q/4, geometric summation as above gives |K_Q(r)|≪min(1,X/|r|), with the first bound at zero. Exclude tuples with a=c, |ad−bc|≤D, or gcd(ad,bc)>G. On our coprime support gcd(ad,bc)=gcd(a,c). At each r, whenever n−ar and n−cr are nonzero, b and d are divisors of these integers in absolute value. The diagonal costs M n^o(1) and the large gcd costs O(M² n^o(1)/G) by counting pairs of multiples. For the small determinant fix a, b|n−ar and Δ=ad−bc. Now d|bn+Δr, and d determines c. For D≤n^(2/5−ε), bn≫D M² uniformly at large n. Thus the cost is O(M(D+1)n^o(1)). There are at most τ(n) integer r for which either residual vanishes. At any such r the tuples with a zero residual cost O(M² n^o(1)): the exceptional first input is fixed, its denominator is free, and the other input has a divisor choice unless it is also the exceptional input. Summing over the common integer r costs O(X log n) for the ordinary rows. The normalized cut error is

    ≪ n^o(1) [ G⁻¹ + (D+1)/M + X⁻¹ ].

In particular this transfers the cuts D=⌊n^(3/10)⌋, G=⌊n^(1/10)⌋ over the entire shell, including negative residues and those outside [1,X]. This proof keeps the coprime cuts (a,b)=(c,d)=(b,d)=1 throughout. [Wave 53 determinant identity](B012_W53_COFACTOR_SLOPE_DET_GCD.md)

## Which harmonic conductors remain under Dirichlet ERH

Expand each f_b in additive characters e(kr/b) with coefficients normalized by 1/b. Let P_{b,ℓ} select the frequencies with reduced denominator exactly ℓ, for ℓ|b. In the complete r sum CRT orthogonality forces k≡−h d⁻¹ (mod b) on this leg, and analogously on the other. Thus projecting onto ℓ≤L selects exactly b/(b,h)≤L after the complete residue sum. The projection is in the r variable.

Under Dirichlet ERH the following genuine arithmetic estimate holds uniformly for t∈[M,2M], b∈I, and any character χ modulo a divisor of b:

    |Σ_{M≤a≤t,(a,b)=1} μ(a) log(a) χ(a)| ≪_ε M^(1/2+ε).

Lift χ to modulus b, absorbing the coprimality condition. For clarity, the needed weak exponent follows directly from the zero-free half-plane. On a disk about 2+it′ with radius 3/2−ε/4, the real part of log L is O(log(b(2+|t′|))) by the polynomial growth bound. For the principal character first regularize the pole by (s−1)/(s+1). Borel–Carathéodory on a slightly smaller disk bounds the analytic log by the same order. It is O(1) on the disk of radius 1/2 by the Euler product. Hadamard's three-circles theorem bounds the log on radius 3/2−ε by O_ε(log(b(2+|t′|))^θ), θ<1. Hence the reciprocal on Re(s)≥1/2+ε has subpolynomial growth (the pole gives a zero of the reciprocal). Apply truncated Perron at half-integer endpoints with height M³ and shift to this line. The horizontal and truncation errors are negligible with the bounded coefficients. Partial summation inserts log a, and ε can be rescaled. This argument uses no zero-free assertion outside the stated hypothesis. [Mertens sums and the Perron representation](https://arxiv.org/pdf/1111.3305)

For any ℓ|b, the reduced additive Fourier coefficients of f_b with denominator ℓ have total squared modulus at most n^o(1)ℓ/M. To see this, first sum over all additive numerators modulo ℓ. Parseval gives ℓ/b² times the sum of squares of the masses of the fibers n a⁻¹ modulo ℓ. These are exactly the unit classes a modulo ℓ/(n,ℓ), up to relabelling. Character orthogonality expresses the fiber energy as the **average** of the squared twisted sums above. It is O(M n^o(1)). The estimate includes ℓ=1. At b prime both control sequences have untwisted mass asymptotic to M log M before division by b, by the vanishing mean of λ. Each fails the genuine square-root bound on the identical interval and unit restriction.

Write P_b=Σ_{ℓ|b,ℓ≤L}P_{b,ℓ}. In a dyadic range L₀≤ℓ<2L₀ each reduced fraction occurs in at most O(1+M/L₀) denominators b. For each v, combine equal fractions among v|b by Cauchy. Summing the resulting coefficient energies over v charges at most τ(b) times the preceding bound for each b, times the multiplicity O(1+M/L₀). Each b has at most τ(b) divisors ℓ. The combined energy is at most M n^o(1). Distinct reduced fractions in this range have separation ≫1/L₀². The additive large sieve on any r interval of length Y therefore gives, uniformly in ξ,

    Σ_v Σ_{|r|≤Y}|Σ_{v|b} w(b) (b/M)^(iξ) P_b f_b(r)|²
        ≪ (Y+L²) M n^o(1).

A logarithmic Cauchy factor absorbs the conductor ranges. For the full row the bound on this expression is O(M²Y n^o(1)) by the fixed-r divisor count and Σ_v |F_v(r,ξ)|²≤n^o(1)(Σ_b|w(b)f_b(r)|)². These bounds retain nonunit targets. [Montgomery and Vaughan, chapter 19, large sieve for separated fractions](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Take L=n^(1/2−δ), Y=X n^η with η sufficiently small in terms of δ. Cauchy over v,r gives a power saving on mixed projected and full rows at |r|≤Y, even after the Mellin cost O((1+Y/X)²). Algebraically L²/(MX) is O(n^(−2δ)), while Y/(MX)≪n^η/M. The same estimate applies to two projected legs. In the tail R≥Y the earlier Dirichlet-polynomial bound still applies: each P_{b,ℓ} f_b has period ℓ, and its square sum in length R is at most (R+ℓ)ℓ n^o(1)/M. Summing over ℓ|b by Cauchy gives O(R n^o(1)) per b, since L≤M and L²≤MX≤MR. Apply the tail bound to each squared leg and Cauchy to the mixed product. Inclusion-exclusion now proves the asserted saving when either harmonic has small reduced denominator. In particular, after the radial localization the main problem still contains two large reduced denominators at the same target. The case b,d distinct primes and (h,bd)=1 survives.

## Independent finite tests and the unresolved term

Run the following commands from the repository root.

```sh
python3 attack/src/check_cofactor_residue_localization.py
python3 attack/src/check_cofactor_character_shell.py
```

At n=72,120,256,510,1000 the first program reconstructs the signed totals in three distance bands separately by ordered CRT tuples and by periodic row products. Divisor averaging and Möbius inversion recover the additive conductor projection. For the first three targets, direct summation over h independently checks all three global conductor sectors for every coprime pair and each weight. At n=1000 the totals on |r|≤4X, 4X<|r|≤16X and |r|>16X, divided by M²X, are −0.06060, +0.15934, +0.05732 for μ. The same three bins for the plus cofactor mask give +6.98009, −7.56325, +0.45706. For the minus mask they give +41.25217, −35.29788, +1.92186. The cut genuine total is +0.13070. Small fixed multiples of X can have substantial tails at finite size.

The second program compares direct sharp CRT row products and complete multiplicative-character expansions for seven targets with two distinct prime denominators in [1.8M,2M), coprime to n. It holds the prime denominators genuine while varying the inner rows. At n=12000 the full genuine shell is +0.000833, split into −0.000437 on 1≤r≤X and +0.001270 outside. Its nonreal-character pair contributes +0.000668. The same character pair contributes +0.007807 and +0.026279 for the two inner masks. It changes sign on other targets. These are floating-point identities tested against independent sums. The genuine, plus and minus **issue** ratios at 12000 are −0.381890, +1, −1 on the same cube-root-rough support.

## The intermediate upper shells

The same reduction applies simultaneously to the O(log n) dyadic frequency shells H₁/2<|h|≤H₁ with M≤H₁≤H. Put Z=M²/H₁. The natural residue radius is now Z. In the proof above the near-kernel bound is O(X/Z) and the endpoint curvature on |r|≈R≥2Z is T=R/Z. The geometric tail amplitude remains O(X/R), so its normalized estimate is still n^o(1)(1/√T+√T/M). On |r|≤Y=Z n^η the integral of the supremum of the Mellin transform is O((X/Z)(1+Y/Z)²). The mixed low-conductor argument consequently requires L²≪MZ n^(−2δ), with L≤M. The projected-row segment bound in the tail uses L²≤MZ≤MR. These substitutions prove power savings with constants independent of the shell. The full-shell cut transfer holds because the envelope is O(min(X/Z,X/|r|)) and its sum over integer representatives is O(X log n).

Thus each remaining dyadic shell can be restricted on paper to simultaneous conditions

    Z n^(−η) < |r| < Z n^η,
    b/(b,h), d/(d,h) > √(MZ) n^(−δ)    under Dirichlet ERH.

The first restriction is unconditional. The simultaneous restrictions mean high-conductor projections evaluated in the localized r sum, since sharp truncation in r does not commute with selection in h. For H₁=n^t the residue scale is n^(6/5−t) and the conductor threshold before the arbitrarily small power loss is n^(9/10−t/2). At the bottom endpoint the surviving harmonics have (h,b),(h,d)≤n^(δ+o(1)); at the top they can have gcd as large as n^(1/10+δ+o(1)). Run the first program with `--band middle 72 120 256 510` and `--band bottom 72 120 256 510` for separate checks on these smaller shells.

## Unsigned mass inside the remaining physical interval

Even on X/2≤r≤X, absolute values of the individual four genuine weights cost ≫M²X log² M. Here take b,d distinct primes in J=[1.8M,2M) coprime to n. In this box all cosines in the upper-shell kernel are bounded below by an absolute positive constant, since H X/(bd)<1/8 for large n. Thus K is bounded below by a positive constant.

Let D(r) count pairs (a,p) with p∈J prime, p∤n, a squarefree in I, ar≡n modulo p. Then Σ_r D(r) ≫ MX/log M uniformly for even n. To prove it, expand μ²(a)=Σ_{s²|a}μ(s) up to s≤log³ M. For each s and p the number of t with s²t∈I and r∈[X/2,X] satisfying tr≡n/s² modulo p is the rectangle area divided by p, up to O(√p log² p) and bounded rounding errors. This is the completed Kloosterman estimate for a unit residue, valid for a translated rectangle. Since X has order M^(2/3), summing the errors over these s still costs o(X) per p. The main coefficient Σ_s μ(s)/s² tends to 6/π². For the omitted s, **sum over p before bounding**: for a fixed a,r the positive n−ar<n<M² has at most one prime divisor in J. Thus the total tail is O(X(M/log³ M+√M)), negligible against MX/log M. The prime number theorem gives ≫M/log M eligible primes. [Chan and Shparlinski, modular hyperbola count](https://www.impan.pl/shop/en/publication/transaction/download/product/83339)

Cauchy now gives Σ_r D(r)²≫X M²/log² M. The equal-prime diagonal costs O(XM/log M) because at most one a fits each (p,r). On this physical interval the cut estimate above loses o(X M²/log² M) for the stated power thresholds. Each surviving product of the four logarithms is ≫log⁴ M. This proves the absolute lower bound. It neither determines the sign of the corresponding Möbius sum nor forces its high-conductor projection to have a given sign.

The remaining term is the signed sum of K_Q f_b f_d with both projected conductors >n^(1/2−δ) at X n^(−η)<|r|<X n^η (with η taken small), plus the contributions needed outside this dispersion box for the original inequality. For the lower radial truncation of the projected sum use the small-radius estimate for the full sum and the preceding mixed low-conductor bound restricted to that interval. The target phase and both reflected Möbius factors persist. At |r|≈X a direct square estimate admits M²X n^o(1), exactly the comparison scale. No bound with a fixed saving on that remainder is established here.

## A sign switch with two prime denominators on a common row

For X/2≤r≤X suppose k is squarefree, (k,30)=1, both 5k and 6k belong to I, and for primes p,q∈J coprime to n one has

    p | n−5kr,   q | n−6kr.

Each of the two reflected integers is positive and <M². A divisor of n−5kr in I must either be divisible by p or divide (n−5kr)/p<M. Thus p is the unique denominator in the *whole* interval I for this entry, including composite candidates. The same holds for q; they are distinct since a common prime would have to divide kr and n. Keep both legs at the same r. The two inner signs μ(5k)μ(p) and μ(6k)μ(q) are opposite, while their positive weights log(5k)log p and log(6k)log q differ by O(log M). The two physical row entries therefore retain O(1/log M) of their combined absolute weight. No two switches reuse a first-leg entry since 5k and 6k have distinct divisibility patterns modulo 30.

In the shell fix an opposite denominator d∈I coprime to both primes, a second input c with cr≡n modulo d, and the same h on the two tuples. At this r the CRT representatives agree as integers. The complex window b⁻¹d⁻¹ Σ_j e(h(r−j)/(bd)) has size comparable to X/M², and its derivative with respect to log b is O(X/M²) for b∈J and |h|≤H. This follows term by term since |h(r−j)/(bd)| is bounded; the lower bound follows from the positive real parts on this box. For each such opposite leg the paired residual fraction is O(1/log M+|p−q|/M). The inner plus mask leaves exactly one member active and the inner minus mask leaves exactly the other. This is a switch for prime-anchored controls (the outer prime weight is held genuine). With the plus mask applied to all four coordinates, every prime-denominator tuple instead has zero weight. The original issue controls remain the separate measures on m.

The program `python3 attack/src/check_cofactor_prime_switch.py` counted every eligible (k,r) on six targets. At n=2²⁸ it found 72 disjoint pairs, including 46 with |p−q|≤M/log M. The pairs retained 0.007593 of their physical absolute weight. The program reconstructed the identical CRT residue with 144 genuine opposite legs surviving the determinant and gcd cuts. The largest retained complex fraction among 432 harmonic comparisons was 0.049737. Both nonempty inner mask totals retained exactly one. The pairs covered 0.000819 of the absolute prime-denominator row weight and there were no pairs at n=2²⁰. The harmonic comparisons sample three frequencies per admissible opposite leg. The full-shell programs above independently sum complete smaller boxes.

The switch leaves all a coprime to 30. There are ≫MX/log M squarefree hits even with a≡1 (mod 30): use the same square-divisor argument, with (s,30)=1, and restrict t to the class s⁻² mod 30. Writing t=30v+t₀ gives a translated rectangle modulo p after dividing by 30. Completion uses the usual O(log p) normalized ℓ¹ bounds for both interval transforms and O(√p) for the nontrivial complete Kloosterman terms. The resulting squarefree density (1/30)Σ_{(s,30)=1}μ(s)/s² is positive, and the same aggregate tail bound applies. Consequently uniform coverage needs more than the fixed 5,6 switch. A necessary new input for a family of such switches is control of simultaneous large prime divisors of n−ukr and n−vkr, with v(n−ukr)−u(n−vkr)=(v−u)n and the actual number of factorizations kr preserved.
