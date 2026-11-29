# Factor carries and a square test for the genuine signed margin

Issue #9 remains open. The product test below recovers all the genuine prime-left mass. Its only additional semiprime mass has an explicit finite correction. Under Dirichlet ERH it also gives a sufficient signed estimate involving just one multiplicative character at a time on both inputs. The coefficient of the two twists can be taken nonnegative. The sign of their weighted product remains unproved. These are paper deductions and finite identity checks. [Previous handoff and dyadic comparison](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md)

## What the smaller factor determines

Take the last grid in the previous handoff, with modulus h=D/H, H polylogarithmic, and m=r+ih a rough semiprime pq with p≤q. Both factors are units mod h. For large n, H<p≤q<h. Then q is the least positive residue of r/p mod h, and i is the least nonnegative residue of −r/h mod p. Distinct nonzero lifts in the same class cannot share a prime factor exceeding H that is coprime to h, since it would divide the difference of the lift indices. These are exact divisibility restrictions. The reflected lift v=s+jh with s=(n−r) mod h has to satisfy i+j=(n−r−s)/h. Knowing i still leaves the genuine weight at the required j undetermined.

At n=65536, D=69120 the prime and semiprime contributions to the singleton correction (physical mass minus average coarse mass) were −227.084138 and −127.933194 at H=2. They were +9.560635 and +16.284606 at H=4. In the semiprime sum at H=2, the p=41 and p=71 rows gave +23.175612 and −23.319323. The replay checks both formulas for every semiprime, including squares, and compares the weighted target column to a separate enumeration from the reflected side.

A separate test used distinct prime moduli in (√n,2⌈√n⌉]. In each compatible pair of residue classes keep the edge (m,v) only if each side has exactly one retained input. Use the same left and right samples for all moduli. An edge occurring at two different moduli must have m+v=n, since their product exceeds |m+v−n|. For each physical edge occurring at e moduli, the number of repeated pairs of lists is exactly e(e−1)/2. With 18 fixed random masks at n=1006 the weighted repeated edges gave B/U=+0.2804542 for the genuine input, and exactly +1 and −1 on the two controls. At 2048 the genuine finite ratio was −0.6135784. These are auxiliary sample ratios. At n=1006, for the seven tested prime moduli q and the lift v=3+6q, the genuine input had zero occupied entries and the controls occupied two and one respectively.

The repeated-edge test can preserve relative masses even when the true prime mass is small. Put Z=log n and pick q uniformly among primes in (√n,2√n]. For an occupied integer x on either genuine side, the mean number of *other* occupied entries x+kq in its fiber is O(√n/Z), uniformly in x. For the left support use roughness above n^(1/3). For the reflected support set aside primes ≤n^e and proper powers for a small fixed e>0. Each such value unequal to x occurs for at most one q because two moduli have product >n. Their mean count is O((√n Z+n^e)/(√n/Z)). For each other nonzero k with |k|<√n, the two forms q and x+kq avoid primes below n^e. The dimension-two upper sieve on an interval of length √n bounds their count by O(√n/Z²) times (|k|/φ(|k|))(x/φ(x)). Primes dividing kx account for the local factor. If a prime divides both x and k, it either precludes the sifted pair or exceeds the sifting limit and imposes no small-prime condition. In the latter case divide out this common content when forming the local counts, equivalently use the two forbidden residues only at primes below the sifting limit. Every occupied x is a prime power or has at most two distinct prime factors, so x/φ(x)≤3. Sum using Σ_{k≤K} k/φ(k)≪K and divide by the number of primes q. [Selberg upper sieve](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Thin both sides independently with probability θ=c Z/√n, using globally shared masks across moduli. Conditional on keeping a particular physical pair, the expected number of other selected entries in both fibers at two distinct random moduli is O(c). Thus, for either unsigned mass A=P,S, the expected weighted intersection of the two lists lies between (1−O(c))θ²A and θ²A. Off-target edges never recur. Taking c small gives a relative comparison without a lower bound on U. Bounding the total edge count of individual lists gives no lower bound for their intersections on prime-left entries.

## The product discriminant and the sign of its error

For even n≥4 let N=n/2. Define F(m)=7 on primes and −1 on semiprimes (squares included) on the exact support 1<m<n, gcd(m,n)=1, P⁻(m)³>n, and zero elsewhere. Put G(v)=Λ(v) for 1<v<n, gcd(v,n)=1, and zero elsewhere. The unit restriction on G loses nothing at m+v=n. Use each m once throughout. Write M=Σ_m F(m)G(n−m)=7P−S. Then M≥0 would give B≤(1−1/4)U with B=S−P and U=S+P. Any fixed positive saving remains the issue target.

For w=mv define I(w) to be 1 if N²−w is a nonnegative integer square, and 0 otherwise. When w=n−1 set its contribution aside. There is an exact finite lower bound

    Q(n) = Σ_{m,v: mv≠n−1} F(m)G(v) I(mv) = M(n)−E(n),    E(n)≥0.               (1)

Indeed every physical pair passes the square test, since N²−m(n−m)=(N−m)². None has product n−1, since (m−1)(v−1)>0. Conversely a square gives w=a(n−a) with a=N−√(N²−w). Both factors are positive, and both exceed 1 after the exclusion. They are coprime because w is a unit modulo n. If m is prime and v a prime power, w has at most two distinct prime bases. The only nontrivial coprime factorization is {m,v} when the bases are different. If they coincide there is no such factorization. Thus the prime-left part of (1) is exactly 7P.

Every additional hit comes from semiprime m. If its two prime factors p,q are distinct, each is <n^(2/3) since the other exceeds n^(1/3). If v has a third base, a coprime split different from {m,v} must put p or q alone on one side. If v shares a base, the other prime must stand alone. If m is a square there is no extra coprime split. Hence E can be computed by enumerating the distinct products a(n−a) with a prime <n^(2/3), then all eligible ordered (m,v) of that product with m+v≠n. Count each ordered pair exactly once. The divisor bound gives E≪_ε n^(2/3+ε), including its logarithmic weight. No assumption about primes in progressions was used. A zero discriminant cannot arise on these unit inputs, since w=N² would share a divisor with n for N≥2.

At n=1006 the square test added two semiprime pairs of combined weight 6.896694. Its lower bound was 1332.779518 and the actual margin was 1339.676212. At 8192 the five extra semiprime hits weighed 27.427420. There were no false prime hits at any tested target. The controls fail the arithmetic premise. At n=1006 the plus control supports v=819 and the minus control supports v=855. Prime-left inputs m=127 and 167 then give false square hits 127·819=117·889 and 167·855=171·835, with both right-hand factorizations summing to 1006. All four central factors are composite. The actual Mangoldt coefficients at 819 and 855 vanish. These products test the auxiliary arrays; the signed control ratios on the original support are +1 and −1.

The corresponding ternary equation is d²+mv=N². For modulus p^a, normalized by the two unit inputs, its density is

    #{(d,m,v) mod p^a : m,v units, d²+mv=N²}/φ(p^a)²
      = (1−1/p) s_p(n),                                                        (2)

where s_p=p/(p−1) for p|n and s_p=1−1/(p−1)² otherwise. For each d with N²−d² a unit there are φ(p^a) choices for m and then one for v. At odd p there are either two forbidden residues d mod p or one if p|N. At 2 precisely one parity survives. Thus the product up to y has an extra Mertens factor ∏_{p≤y}(1−1/p) relative to the ordinary binary singular series. Treating the ternary equation as if it had the binary local density would miss that factor.

## A concentrated family of multiplicative characters

The following reduction assumes Dirichlet ERH. It uses a single character ψ on both inputs, including on both factors of a semiprime. All averages over primes here are normalized by the actual number of sampled primes. Set L=n⁴, δ=L^(−1/16), and B₀ equal to the smallest power of two ≥4n². B₀ here is a dilation, unrelated to the B in the issue inequality. For primes L<ℓ≤2L put

    K_ℓ(u) = ( (N²−u)/ℓ ) + 1/(ℓ−1)  for u a unit mod ℓ;  K_ℓ(0)=0,             (3)

where the parentheses denote a Legendre symbol. Every physical argument used below is a unit at these primes. On the units the mean is zero, since the full translated Legendre sum vanishes and the omitted term at u=0 is +1. Write c_ℓ(ψ)=Σ_u K_ℓ(u)conjugate(ψ(u))/(ℓ−1). It is zero at the principal character. The numerator at a nonprincipal ψ is conjugate(ψ(N²)) J(conjugate ψ,χ_ℓ), where χ_ℓ is quadratic. Its magnitude is √ℓ except at ψ=χ_ℓ where it is 1, by the elementary Jacobi and Gauss sum identities. Finite character inversion gives K_ℓ(u)=Σ_ψ c_ℓ(ψ)ψ(u). [Gauss and Jacobi sums](https://arxiv.org/abs/1410.6179)

Take a smooth, real, even, nonnegative period-one function Φ_δ of integral 1, supported where δ≤distance(s,ℤ)≤2δ. It can be obtained from two rescaled copies of a fixed smooth bump in (1,2). Write Φ_δ(s)=Σ_t a_t exp(2πits). Then a₀=1 and |a_t|≪_j(1+δ|t|)^(−j). Evaluate Φ_δ at the argument in turns of ψ(B₀²); abbreviate this by Φ_ψ. Only an O(δ) fraction of characters at each prime survives. Indeed the values form a uniformly sampled finite cyclic group, and a nontrivial grid point in the window has order ≥1/(2δ). In particular all surviving characters have order at least this large.

For a reduced positive rational u=A/D with 1≤A,D≤n² define I_rat(u)=1 when N²−u is a square of a rational, including zero, and 0 otherwise. We use the next formula only when N²−u≠0; it applies in particular to mv, 1/(mv), m/v, and v/m on the original unit support. Uniformly on this domain,

    average_ℓ Σ_ψ c_ℓ(ψ) Φ_ψ ψ(u)
       = I_rat(u) + O(L^(−1/2) δ^(−3) (log n)^C).                              (4)

To see this expand Φ_ψ. The t-th physical term is K_ℓ(B₀^(2t)u). For t>0, N²−B₀^(2t)u<0. For t=−s<0, clearing the square denominator gives (NB₀^s D)²−AD strictly between consecutive squares, since A≤n²<2NB₀^s−1. Thus only t=0 can give a rational square. At every nonsquare the Legendre symbol is a nonprincipal quadratic Dirichlet character in the tested prime, up to omitted prime factors of the discriminant. The log of its discriminant or of the cleared numerator is O((1+|t|)log n). Under Dirichlet ERH the prime average is O(L^(−1/2)(1+|t|)²(log n)^C), by the explicit formula and partial summation. Removing primes dividing square factors satisfies the same bound by counting such prime divisors. A nonzero square gives average 1 up to its omitted prime divisors. The correction in (3) is O(1/L). Summing the Fourier coefficients with the square loss in 1+|t| gives (4). The constants in this deduction come from the fixed smooth bump and the explicit formula. [Montgomery and Vaughan, conditional estimates for Dirichlet characters](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf)

Set Fψ=Σ_m F(m)ψ(m), Gψ=Σ_v G(v)ψ(v), and γ_ℓ(ψ)=(ℓ−1)c_ℓ(ψ)/√ℓ. All the retained γ have modulus one. Define a nonnegative weight and a signed mean by

    dμ(ℓ,ψ) = (1/#primes) [√ℓ/(ℓ−1)] Φ_ψ [2+2 Re γ_ℓ(ψ)],
    T(n) = Re Σ_{ℓ,ψ} dμ(ℓ,ψ) Fψ Gψ.                                           (5)

The sum in (5) is not normalized to be a probability. The lack of a complex conjugate between Fψ and Gψ matters. For every ε>0, under Dirichlet ERH the original signed margin satisfies

    7P(n)−S(n) = T(n) + O_ε(n^(3/4+ε)).                                        (6)

In fact the part of (5) with multiplier γ instead of 2+2 Re γ gives the sum with I(mv) by (4). The pointwise error in (4) is n^(−5/4) times a polylogarithm; the total absolute weight is O(n² log n) even by a trivial bound. Product n−1 costs n^o(1) from its divisors. Equation (1) controls the remaining exceptional factorization error. The conjugate γ term gives the symbol at 1/(mv), since c_ℓ(conjugate ψ)=conjugate(c_ℓ(ψ)) and the bump is even. This rational cannot pass the square test: if its denominator is nonsquare, it stays nonsquare after subtracting from N² in lowest terms; if it is b², (Nb)²−1 is strictly between consecutive squares. This accounts for the conjugate term to the same accuracy.

For the constant multiplier use character orthogonality first. After expanding Φ_ψ, only primes dividing B₀^(2t) mv−1 after clearing denominators contribute. This integer is nonzero for all t since 1<mv<n²<B₀². There are O((1+|t|)log n/log L) prime divisors ≥L. Including the factor √ℓ, the mean is O(L^(−1/2)δ^(−2)(log n)^C) per pair. This is O(n^(−3/2)(log n)^C), smaller than the error in (4). It proves (6). A positive lower bound for T(n) of order n/log n on every sufficiently large even n would suffice for that range. The phase filter, matching estimates, and finite identities do not supply this lower bound.

There is an additional zero comparison for the next estimate. Restrict the left and right inputs to disjoint integer intervals. Then the same measure gives

    Re Σ dμ(ℓ,ψ) Fψ conjugate(Gψ) = O_ε(n^(3/4+ε)).                             (7)

Here Fψ,Gψ refer to the restricted arrays. In fact N²−m/v cannot be a rational square. If the reduced denominator is a nontrivial square b², the reduced numerator is <n and the result follows from the gap below (Nb)². A nonsquare denominator precludes a rational square. If the quotient is an integer it is at most (n−1)/2, below the gap n−1. The same proof applies to v/m. The constant multiplier has no exact equality m=v on disjoint intervals, and its divisor argument is as above. Splitting at N into opposite open half-intervals covers all true pairs; N itself is excluded by the unit condition. Equation (7) permits replacing the real part in (5) on such rectangles by twice the product of real parts, or by minus twice the product of imaginary parts, at the stated error. The signs of these cross moments remain to be estimated. On a single rectangle the error bounds remain valid for arbitrary restrictions of the two input supports.

## Relative signs at the actual prime factors

The same square argument gives a sharper reduction on the bulk of the *original* sum. It removes the artificial dilation B₀ entirely. Keep m,v>n^(5/6), keep v prime, and omit square m. Split at N into the two opposite open half-intervals for m and v. Physical pairs outside these rectangles have total absolute weight O(n^(5/6)log n+√n log² n), including proper reflected powers. These operations are only for the following analytic comparison. The exact finite test remains (1).

For any remaining tuple let x₁,…,x_k be its distinct prime factors, with k=2 for prime m and k=3 for m=pq, p<q. The reflected prime is one of the factors. It exceeds n^(5/6) whereas the factors of a semiprime m are <n^(2/3). In the prime-left case the disjoint half-intervals make m and v distinct. Every factor exceeds n^(1/3) for large n. For an integer vector of **odd** exponents j put u=∏ x_i^{j_i}. Then

    I_rat(u) = 1_{all j_i=1} 1_{m+v=n},
    I_rat(1/u) = 1_{all j_i=−1} 1_{m+v=n},       u≠1.                          (8)

If any exponent is negative, the reduced denominator of u has a prime to an odd power. Subtracting from N² preserves the reduced denominator. If all exponents are positive and one is ≥3, then u≥mv min_i(x_i)²>n². In the remaining all-positive case (1) applies. A false semiprime split would place v and one of p,q in a factor of n's putative additive representation. Their product exceeds n, so it cannot occur. Applying the argument to −j gives the inverse formula. Distinct prime bases and the genuine support of the reflected weight are essential to (8).

Work under Dirichlet ERH. Now use L=n⁸ and δ=L^(−1/32)=n^(−1/4). On the unit circle form a real even function h with h(−z)=−h(z). In detail, start with sign(Re z) Φ_δ(arg(z²)/(2π)), where arg here is in radians. Divide by its Fourier coefficient at exponent 1. That coefficient is the integral of |cos(2πs)| Φ_δ(2s) in turns and tends to 1. Thus h has coefficients b_1=b_{−1}=1, every even coefficient is zero, and |b_j|≪_r(1+δ|j|)^(−r) for each fixed r. The last bound follows by rescaling on the two neighborhoods of +1 and −1, where the sign is constant. For a prime x write hψ(x)=h(ψ(x)). It is a weighted difference of counts in two opposite short phase windows. An input with hψ(x)≠0 requires the order of ψ(x)² to be ≥1/(2δ).

Use the common nonnegative measure ν with weights sqrt(ℓ)/(ℓ−1) times (1+Re γ_ℓ(ψ)), divided by the number of primes in (L,2L]. It has no bump in the character variable independent of the inputs. Uniformly for each genuine bulk tuple,

    Σ_{ℓ,ψ} ν(ℓ,ψ) ∏_i hψ(x_i) = 1_{m+v=n}+O(n^(−11/4)(log n)^C).               (9)

Expand the odd Fourier series. In the forward Jacobi term apply the prime average of (3) to u, and in the conjugate term to 1/u. The logs of the cleared numerator and denominator for u, and of the cleared discriminant, are O((1+Σ|j_i|)log n). All inputs are units modulo ℓ, and none of the discriminants is zero: a negative odd valuation rules out zero, and in the all-positive case u is a unit at every prime dividing N. The ERH error per exponent vector is O(L^(−1/2)(1+Σ|j_i|)²(log n)^C). The sum of the absolute coefficients with this loss is O(δ^(−k−2)) for k≤3. By (8) the two surviving coefficients are both 1. Their average gives the displayed indicator. The constant multiplier in ν has no exact equality u=1. Its average is O(L^(−1/2)(1+Σ|j_i|)(log n)^C) by prime divisor counting, including the factor √ℓ. These bounds give (9) with no conjecture on the sign of a Jacobi phase.

For each half-interval pair let R_P=Σ_m hψ(m) on the eligible prime-left entries, R_S=Σ_{p<q} hψ(p)hψ(q) on the eligible semiprime-left entries, and R_G=Σ_v (log v)hψ(v) on the opposite reflected interval. The cutoffs and unit restrictions above apply to each sum. The actual margin now satisfies

    7P−S = Σ_{two rectangles} Σ_{ℓ,ψ} ν(ℓ,ψ) (7R_P−R_S) R_G
              + O(n^(5/6)log n+√n log² n+1).                                  (10)

The summed error from (9) alone is o(1), since there are at most n² ordered pairs and every weight is ≤log n. The larger displayed error comes from restoring the physical boundary and powers. Equation (10) preserves the one-sided comparison: the unresolved term is a signed correlation of genuine prime counts in the two windows, with each unordered semiprime occurring once.

Retaining just the positive window would introduce a large spurious term. For h⁺=max(h,0), its constant coefficient b₀⁺ is bounded below by an absolute positive constant. The constant multiplier of ν then contributes (b₀⁺)^k average_ℓ √ℓ per tuple, up to the prime-divisor error: unique factorization makes the all-zero exponent vector the only integer equality u=1. Each of the two Jacobi parts for h⁺ is O(δ^(−k)) per tuple even before cancellation, by summing the absolute Fourier coefficients against the bounded physical kernel. With the parameters of (9), this cannot offset the term of order √L. Taking absolute values of the real signs therefore destroys (10).

A degree-three diagnostic with h(z)=z+z⁻¹+(z³+z⁻³)/4 checked the forward, inverse and constant transforms against direct multiplicative residue sums. At n=1006 the Jacobi part of the prime-left integral was +1449.023347 at ℓ=101 and −466.739761 at ℓ=107. The corresponding semiprime parts were −455.486906 and −40.569030. At each prime the program also tested both rational-square identities on 2352 exponent choices in the sampled tuples. These are finite identities at diagnostic primes. The positive measure does not make the integrand nonnegative.

## Character orders and a zero comparison from powering

In (10) characters of order at most n² contribute O_ε(n^(3/4+ε)) in total even with absolute values. There are at most n²τ(ℓ−1) such characters at each prime, the weight before the prime average is O(1/√L), and the two input sums have product ≪n²(log n)δ^(−3). On every remaining cyclic image, projecting h onto image characters of order ≤n^(3/2) costs O_A(n^(−A)) in supremum norm for any fixed A. Indeed the coefficient at exponent zero vanishes, and for an image of order d>n² every nonzero integer exponent j whose character has order ≤n^(3/2) satisfies |j|≥d/n^(3/2)>√n. Sum the absolute Fourier coefficients over that tail, with δ=n^(−1/4). Aliasing on the finite image preserves the tail bound. In particular the quadratic character of that image cannot predict the two signs at leading accuracy through this projection.

There is also a comparison with the *same* actual prime factors and a different Jacobi weight. Replace ψ by ψ^r inside each hψ(x), leaving ν at ψ, for odd 3≤r≤n^(1/4). Every exponent in (8) is now an odd multiple of r. Neither the forward nor the inverse square can occur, and the multiplicative product cannot be 1. The per-tuple error in the proof of (9) gains at most a factor O(r²) in the logs of discriminants. Summing all the tuples still gives O(n^(−1/4)(log n)^C)=o(1) in total absolute *error*, uniformly over this range of r. This bounds the resulting signed integral on each rectangle separately for prime and semiprime left inputs. It does not bound the integral with r=1.

For the r=3 comparison one may push the measure forward by λ↦λ³. At each ℓ the comparison weight at ψ sums over the actual zero, one or three preimages. Subtracting this comparison from (10) costs o(1). The phase-free part of each integral costs o(1) by the same prime-divisor argument. The remaining normalized Jacobi difference has the exact formula

    γ_ℓ(ψ)−Σ_{λ³=ψ} γ_ℓ(λ)
       = (1/√ℓ) Σ_{u≠0 mod ℓ} [( (N²−u)/ℓ ) − ( (N²−u³)/ℓ )] conjugate(ψ(u)).     (11)

Multiplicative inversion gives the pullback kernel K_ℓ(u³) and the centering constants cancel. At ℓ≡2 mod 3 the cube map permutes the units. At ℓ≡1 mod 3 the sum over all preimages matters. The finite test compares the pushforward to direct cubing of every residue term in both cases.

If N is even or has a prime factor s≡3 mod 4, the same zero comparison holds for every even 2≤r≤n^(1/4). Here u is the square of a rational A/B with A,B odd and units at N. For even N, (NB)²−A²≡3 mod 4. For s|N, its residue is −A², a nonsquare modulo s. This applies also to the reciprocal. The prime-average bound and the uniform exponent range follow as above. This paragraph makes no claim about even powers on the other targets.

For the unlocalized first harmonic h(z)=z+conjugate(z), one can cover r=2 at the remaining even targets as well, up to O_ε(n^ε) weighted exceptions per rectangle. Here the numerator and denominator of the rational being squared are complementary squarefree products A,B of the distinct input primes. If A²+C²=(NB)² then (NB−C)(NB+C)=A² is a coprime factorization since the two factors are odd and gcd(A,NB)=1. The cases A=1 or B=1 give no square on the bulk inputs. A split with an endpoint 1 gives A²+1=nB, hence A<n whenever B is a single input <n. The same bound A<n holds if B has two factors, since then A is one input. This accounts for all possible endpoint cases. Each such A is a root of −1 modulo n, of which there are at most 2^{ω(n)+1}=n^o(1) by prime-power lifting. It fixes B and the product AB, with only boundedly many assignments to the tuple. A split with both factors >1 requires A to contain two primes. With B=v it gives p²+q²=nv, impossible since q<n^(2/3) and v>n^(5/6). With B a left factor it gives v² plus the square of the other left factor equal to nB, impossible since v²>n^(5/3)>nB. This proves the exception bound also for the reciprocal. These exceptions really occur: at n=370, m=253=11·23 and v=173 satisfy m²+1=nv; at n=634 the analogous prime-left pair is (431,293). Both are off target and give N²−(m/v)² a rational square. This extension concerns the first harmonic, whose Fourier support is exactly ±1.

## The cubic character comparison at split primes

Write e=v₃(ℓ−1). Projecting (11) to characters with v₃(ord ψ)≤h, 0≤h≤e, convolves its physical kernel with the uniform measure on ζ^(3^(e−h))=1. This follows by character orthogonality. In the cubic term the cube of this group has size 3^max(e−h−1,0); the normalized group average already includes every preimage. In particular the highest stratum for e>0 has zero cubic comparison, since ψ is then outside the image of cubing. At ℓ=103, n=1006 the two height strata in the degree-three diagnostic gave ordinary-minus-cubic contributions −23078.129369 and +2113.493954 on prime-left entries; the semiprime values were −23597.002196 and −328.101165. The physical root averages and the character-order projections were computed independently.

A different cubic comparison gives a rational test on the two other members of each three-element orbit. Scale the argument as z=u/N². For every positive rational z≠1, both 1−z³ and −3(1−z³) are nonsquares in the rationals. For the first assertion a square supplies a rational point with x=−z<0 on y²=x³+1; its only such point is (−1,0). For the second assertion, if y²=−3(1−z³), then (3z,3y) is a rational point on Y²=X³−27, whose only affine rational point is (3,0). Here the two rational-point enumerations are external inputs. LMFDB records their Mordell–Weil groups as cyclic of orders six and two. No Lean verdict is asserted for them. [Curve 36.a4](https://www.lmfdb.org/EllipticCurve/Q/36/a/4) and [curve 36.a3](https://www.lmfdb.org/EllipticCurve/Q/36/a/3)

Consequently the Legendre symbol of 1−z³ has mean O(L^(−1/2)(1+Σ|j_i|)²(log n)^C) separately on each of ℓ≡1,2 mod 3 for the arguments in (8). Expand the progression restriction using the character of discriminant −3 and apply the same Dirichlet ERH estimate to the two nonprincipal characters. On these inputs z≠1 since the rational u is a unit at N. One may therefore replace the physical linear kernel χ_ℓ(1−z) by

    χ_ℓ(1−z)−χ_ℓ(1−z³) = χ_ℓ(1−z)[1−χ_ℓ(1+z+z²)].                              (12)

This replacement costs o(1) after summing the bulk tuples and the odd Fourier coefficients in (9). The additive 1/(ℓ−1) centering also costs o(1) there. Equation (12) does not identify the separate means of the *linear* kernel in the two progression classes; these can differ when −3(1−z) is a rational square.

At ℓ≡1 mod 3, denote by a,b,c the three signs χ_ℓ(1−zζ), ζ³=1. Their product equals χ_ℓ(1−z³). If no factor vanishes, the three differences vanish on a constant-sign orbit. On a mixed orbit they are twice the majority sign at its two majority positions and zero at its minority position. The replay checks every nonzero residue at its test primes, including the zeros via the polynomial identity. At ℓ≡2 mod 3 use the displayed rational formula directly. This leaves a signed estimate on the actual prime tuples weighted by the majority positions. The two signs of that majority still occur.

## Finite diagnostics and remaining estimate

A separate even-character test folds K_ℓ(w) with K_ℓ(−w). On a product of two test primes its direct value at n=1006 was −350.359649 for (5,7) and +2029.088608 for (5,11), retaining both genuine inputs. The full primitive-character reconstruction, including the local quadratic entries, agrees with direct residue enumeration. The even test at the square level also counts (N²+w) squares. After excluding w=n±1 these contribute no false prime-left pairs: the prospective coprime factors differ by n and m,v<n. The semiprime exceptions are again confined to a split with a small left prime. These small-modulus examples diagnose individual signs; (4)–(7) concern averages at the stated large moduli.

The finite dilation test uses a degree-two Fejér polynomial so that its physical shifts can be checked exactly. It compares the separated twists with direct forward, inverse and constant-multiplier computations; the nonnegative-weight reconstruction agrees with their linear combination. It does not measure the asymptotic error in (6).

**Open estimate.** For example, with c=1/4 it would suffice to show T(n)≥η n/log n for some η>0 and every sufficiently large even n, and bridge the remaining finite targets. The exact objective allows any fixed c>0 and retains the original weights in both B and U. Equation (10) restricts that comparison to the two real sign windows on the actual prime factors. The order projection above eliminates the quadratic component on every surviving cyclic image. The next untested estimate is the contribution of the two majority positions in (12) on the true prime-count products of (10). Keep ζ and ζ² paired on each split prime. Measure the split and inert contributions separately for the two half-interval rectangles, and isolate the explicit rational alias −3(1−z) before applying any single-progression mean. The required bound is for the signed total at the specified even n. A one-input variance or a bound on the Hermitian comparator alone cannot give their one-sided difference. The accepted theorem, its hypotheses and a strict-checker run ID are still absent.

## Reproduction

From the repository root, extract the five listings into a fresh temporary directory and run the diagnostics.

```bash
replay_dir=$(mktemp -d)
python3 - "$replay_dir" <<'PY'
from pathlib import Path
import re,sys
note=Path('attack/audit/B012_PRODUCT_SQUARE_TEST.md').read_text()
files=re.findall(r'^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^```$',note,re.M|re.S)
assert len(files)==5
for name,body in files:
    (Path(sys.argv[1])/name).write_text(body)
PY
python3 "$replay_dir/b012_singleton_factors.py"
python3 "$replay_dir/b012_repeated_matchings.py"
python3 "$replay_dir/b012_square_product.py"
python3 "$replay_dir/b012_localized_probe.py"
python3 "$replay_dir/b012_prime_signs.py"
```

#### b012_singleton_factors.py

```python
"""Compare the smaller-prime lift with the genuine reflected lift on singleton classes."""
import sys
from collections import defaultdict
from math import fsum, gcd
sys.path.insert(0, "attack/src")
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors


def test(n, D, H):
    weights, kinds, controls = arrays(n)
    assert controls == [1., -1.] and D >= n and D % H == 0
    h = D // H
    least = least_factors(n)
    left, right = defaultdict(list), defaultdict(list)
    for u in range(1, n):
        if kinds[u]:
            assert gcd(u, D) == 1
            left[u % h].append(u)
        if weights[u] and gcd(u, D) == 1:
            right[u % h].append(u)
    prime, semi = (defaultdict(list) for _ in range(2))
    factor_cells = defaultdict(list)
    for r, entries in left.items():
        factors = set()
        for m in entries:
            if kinds[m] != -1:
                continue
            p = least[m]
            q = m // p
            assert H < p <= q < h and least[q] == q and p*q == m
            assert (r * pow(p, -1, h)) % h == q
            assert (-r * pow(h, -1, p)) % p == m // h
            assert factors.isdisjoint({p,q})
            factors.update({p,q})
        s = (n-r) % h
        reflected = right.get(s, [])
        if len(entries) != 1 or len(reflected) != 1:
            continue
        m, v = entries[0], reflected[0]
        i, j = m // h, v // h
        carry = (n-r-s)//h
        assert (m+v==n) == (i+j==carry)
        target = prime if kinds[m]==1 else semi
        target[(i+j-carry)%H].append(weights[v])
        if kinds[m]==-1:
            p = least[m]
            predicted = ((-r * pow(h, -1, p)) % p + j - carry) % H
            assert predicted == (i+j-carry)%H
            factor_cells[(p,predicted)].append(weights[v])
    def metrics(values):
        return tuple(fsum(values[k]) for k in range(H))
    pp, ss = metrics(prime), metrics(semi)
    independent = [[], []]
    for v in range(1,n):
        if not weights[v] or gcd(v,D)>1:
            continue
        m = n-v
        if kinds[m] and len(left[m%h])==len(right[v%h])==1:
            independent[int(kinds[m]==-1)].append(weights[v])
    assert abs(pp[0]-fsum(independent[0])) < 1e-8
    assert abs(ss[0]-fsum(independent[1])) < 1e-8
    gaps = [a[0]-fsum(a)/H for a in (pp,ss)]
    subset = sorted({p for p,k in factor_cells})
    by_p = {p:fsum(factor_cells[p,0])-fsum(fsum(factor_cells[p,j]) for j in range(H))/H for p in subset}
    assert abs(sum(by_p.values())-gaps[1]) < 1e-8
    print(n,D,H,'counts',sum(map(len,prime.values())),sum(map(len,semi.values())),
          'corrections P,S,7P-S',*(round(x,6) for x in [*gaps,7*gaps[0]-gaps[1]]),
          'p min/max',min(by_p.items(),key=lambda a:a[1],default=None),max(by_p.items(),key=lambda a:a[1],default=None))
    return gaps


if __name__ == '__main__':
    for n,D in [(1006,1152),(30030,30720),(65536,69120),(131074,138240)]:
        for H in (2,4,8):
            test(n,D,H)
```

#### b012_repeated_matchings.py

```python
"""Replay two-modulus matching counts with deterministic masks and all three inputs."""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, log
from random import Random
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def data(n):
    least = least_factors(n)
    lam, kind, control = arrays(n)
    assert control == [1.0,-1.0]
    # Give equal base weights identical integer labels throughout. Multiplying
    # by log(base) is done only after the exact multiplicity checks.
    genuine = {v:least[v] for v,val in enumerate(lam) if val}
    assert all(abs(log(label)-lam[v]) < 1e-14 for v,label in genuine.items())
    models = [dict(),dict()]
    for m,sgn in enumerate(kind):
        if not sgn:
            continue
        p = least[m]
        q = m//p
        w = 2*Fraction(p-1,p-2)
        if q>1 and q!=p:
            w *= Fraction(q-1,q-2)
        models[int(sgn==1)][n-m] = w
    return kind,genuine,models


def validate(n,tries=18):
    kind,genuine,models = data(n)
    qs = [q for q in range(isqrt(n)+1,2*(isqrt(n)+1)+1) if all(q%d for d in range(2,isqrt(q)+1))]
    assert len(qs)>1 and min(a*b for a,b in combinations(qs,2))>n
    if n==1006:
        # At x=3 and k=6 the reflected genuine entries all have base 3.
        vs=[3+6*q for q in qs if 3+6*q<n]
        assert all(v%3==0 for v in vs)
        print('row x=3 k=6 nonzero hits genuine plus minus',*[sum(v in g for v in vs) for g in [genuine,*models]])
    left={m for m,sgn in enumerate(kind) if sgn}
    pairs=comb(len(qs),2)
    for family,weights in zip(('genuine','plus','minus'),[genuine,*models]):
        weighted=[0.0,0.0]
        retained=[0,0]
        direct_counts=[0,0]
        multiplicity_checks=0
        for seed in range(tries):
            rng=Random(7381+seed)
            lset={m for m in sorted(left) if rng.random()<0.23}
            rset={v for v in sorted(weights) if rng.random()<0.23}
            lists=[]
            for q in qs:
                lm=defaultdict(list);rv=defaultdict(list)
                for m in lset: lm[m%q].append(m)
                for v in rset: rv[v%q].append(v)
                lists.append({(ms[0],vs[0]) for c,ms in lm.items()
                              if len(ms)==1 and len(vs:=rv[(n-c)%q])==1})
            counts=Counter(e for ls in lists for e in ls)
            assert all(m+v==n or t==1 for (m,v),t in counts.items())
            observed=Counter()
            for a,b in combinations(lists,2):
                observed.update(a & b)
            correction=Counter()
            for m in lset:
                v=n-m
                if v not in rset:
                    continue
                bucket=int(kind[m]==-1)
                direct_counts[bucket]+=1
                good=sum(not any(u!=m and u%q==m%q for u in lset)
                         and not any(y!=v and y%q==v%q for y in rset) for q in qs)
                if good>=2:
                    correction[m,v]=comb(good,2)
                    retained[bucket]+=1
            assert observed==correction
            for (m,v),t in observed.items():
                assert t==comb(counts[m,v],2)
                multiplicity_checks+=1
                weighted[int(kind[m]==-1)]+=t*(log(weights[v]) if family=='genuine' else float(weights[v]))
        p,s=weighted
        assert p+s>0
        if family=='plus': assert p==0
        if family=='minus': assert s==0
        print(n,family,'prime moduli',len(qs),'trials',tries,'retained/physical P,S',
              tuple(zip(retained,direct_counts)),'weighted B/U',round((s-p)/(s+p),7),
              'duplicate incidences / number of modulus pairs',round((s+p)/pairs,4),
              'checked repeated pairs',multiplicity_checks)


if __name__=='__main__':
    for n in (1006,2048,8192):
        validate(n)
```

#### b012_square_product.py

```python
"""Square criterion, sparse correction and separated primitive-character test."""
import sys
from cmath import exp
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import fsum, gcd, isqrt, log, pi, prod
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from b012_repeated_matchings import data


def sparse_factor(a,n,least):
    return a==1 or (a**3 < n*n and least[a]==a)


def test_squares(n):
    kind,g,model=data(n)
    least=least_factors(n)
    masses=Counter()
    counts=Counter()
    actual=Counter()
    wrong={}
    for m,k in enumerate(kind):
        if not k: continue
        if n-m in g: actual[k]+=log(g[n-m])
        for v,label in g.items():
            j=m*v
            z=(n//2)**2-j
            assert z!=0
            if j==n-1 or z<0 or isqrt(z)**2!=z: continue
            hit=m+v==n
            a=n//2-isqrt(z)
            assert a*(n-a)==j and gcd(a,n-a)==1
            if not hit:
                assert k==-1 and (sparse_factor(a,n,least) or sparse_factor(n-a,n,least))
            counts[k,hit]+=1
            masses[k,hit]+=log(label)
    # Enumerate actual nontrivial splits via the sparse central roots independently.
    folded=Counter()
    for m,k in enumerate(kind):
        if not k: continue
        for v,label in g.items():
            j=m*v
            if j in (n-1,n+1): continue
            zz=((n//2)**2-j,(n//2)**2+j)
            matches=[z>=0 and isqrt(z)**2==z for z in zz]
            if k==1: assert sum(matches)==int(m+v==n)
            if matches[1]:
                small=isqrt(zz[1])-n//2
                assert small*(n+small)==j
                if not sparse_factor(small,n,least):
                    hi=n+small
                    assert sparse_factor(hi,n,least_factors(hi))
            folded[k]+=sum(matches)**2*log(label)
    assert abs(folded[1]-actual[1])<1e-7 and folded[-1]+1e-7>=actual[-1]
    print('even local projection square comparison',n,round(7*folded[1]-folded[-1],6))
    sp_j={a*(n-a) for a in range(2,n-1) if sparse_factor(a,n,least)}
    extra=[]
    for j in sp_j:
        for m in range(2,isqrt(j)+1):
            if j%m: continue
            for u in {m,j//m}:
                v=j//u
                if u<n and kind[u]==-1 and v in g and u+v!=n:
                    extra.append(log(g[v]))
    assert len(extra)==counts[-1,False] and abs(fsum(extra)-masses[-1,False])<1e-7
    assert all(abs(actual[k]-masses[k,True])<1e-7 for k in (1,-1))
    if n==1006:
        for name,(m,v),d in zip(('plus','minus'),((127,819),(167,855)),model):
            z=(n//2)**2-m*v
            a=n//2-isqrt(z)
            assert v in d and v not in g and a*(n-a)==m*v and m+v!=n
            assert not sparse_factor(a,n,least) and not sparse_factor(n-a,n,least)
            wrong[name]=(m,v,a,n-a)
    print('squares',n,'actual P,S',round(actual[1],6),round(actual[-1],6),
          'extra P,S',counts[1,False],counts[-1,False],'extra weight',round(fsum(extra),6),
          'square lower bound,exact margin',round(7*actual[1]-actual[-1]-fsum(extra),6),
          round(7*actual[1]-actual[-1],6),'control false positives',wrong)


def local(n,p):
    N=n//2
    # For a nonsingular modulus this character transform is explicitly centered.
    assert p%2==1 and n%p
    gen=next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)
    index={pow(gen,i,p):i for i in range(p-1)}
    def leg(x):
        return 0 if x%p==0 else (1 if pow(x%p,(p-1)//2,p)==1 else -1)
    K=[0]+[leg(N*N-u)+1/(p-1) for u in range(1,p)]
    chars=[[0]+[exp(2j*pi*j*index[u]/(p-1)) for u in range(1,p)] for j in range(p-1)]
    coefficients=[sum(k*z.conjugate() for k,z in zip(K,c))/(p-1) for c in chars]
    assert abs(coefficients[0])<1e-12
    for j in range(1,p-1):
        norm=1 if j==(p-1)//2 else p**.5
        assert abs(abs(coefficients[j])*(p-1)-norm)<1e-10
    return K,chars,coefficients


def spectra(n):
    kind,g,_=data(n)
    F={m:(7 if v==1 else -1) for m,v in enumerate(kind) if v}
    G={v:log(p) for v,p in g.items()}
    ps=[p for p in (5,7,11,13) if n%p]
    locals_={p:local(n,p) for p in ps}
    for p in (2,3,5,7,11):
        for q in (p,p*p):
            units=[u for u in range(q) if gcd(u,q)==1]
            observed=sum(gcd((n//2)**2-d*d,q)==1 for d in range(q))*len(units)
            if q==p:
                assert observed==sum((d*d+m*v-(n//2)**2)%q==0 for m in units for v in units for d in range(q))
            rho=Fraction(observed,len(units)**2)
            factor=Fraction(p,p-1) if n%p==0 else 1-Fraction(1,(p-1)**2)
            assert rho==Fraction(p-1,p)*factor
    for primes in combinations(ps,2):
        kernels,chars,coefs=zip(*(locals_[p] for p in primes))
        direct=fsum(f*w*prod(K[m*v%p] for p,K in zip(primes,kernels)) for m,f in F.items() for v,w in G.items())
        q=prod(primes)
        fd=Counter();gd=Counter()
        for m,f in F.items(): fd[m%q]+=f
        for v,w in G.items(): gd[v%q]+=w
        ev_direct=fsum(f*w*prod(K[m*v%p]+K[-m*v%p] for p,K in zip(primes,kernels)) for m,f in F.items() for v,w in G.items())
        ev_sum=0j
        split=[0j,0j,0j]
        for jj in product(*(range(1,p-1) for p in primes)):
            def chi(a): return prod(C[j][a%p] for C,j,p in zip(chars,jj,primes))
            term=prod(c[j] for c,j in zip(coefs,jj))*sum(v*chi(a) for a,v in fd.items())*sum(v*chi(a) for a,v in gd.items())
            if all(j%2==0 for j in jj): ev_sum+=2**len(primes)*term
            split[sum(j==(p-1)//2 for p,j in zip(primes,jj))]+=term
        assert abs(sum(split)-direct)<1e-6 and max(abs(z.imag) for z in split)<1e-6
        assert abs(ev_sum-ev_direct)<1e-6
        print('even projection',n,primes,round(ev_direct,6))
        print('spectrum',n,primes,round(direct,6),'zero,one,two quadratic components',*[round(z.real,6) for z in split])


if __name__=='__main__':
    for n in [430,1006,2048,8192]:
        test_squares(n)
    for n in [430,1006]:
        spectra(n)
```

#### b012_localized_probe.py

```python
"""Check finite Fourier dilation, inverse Jacobi phase, and positive multiplier."""
from cmath import exp
from fractions import Fraction
from math import cos, fsum, gcd, isqrt, pi, sqrt
from b012_square_product import local
from b012_repeated_matchings import data


def rational_square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator


def run(n,ell):
    kind,g,_=data(n)
    from math import log
    F={m:(7 if sign==1 else -1) for m,sign in enumerate(kind) if sign}
    G={v:log(base) for v,base in g.items()}
    B=1<<(4*n*n-1).bit_length()
    N=n//2
    K,chars,cs=local(n,ell)
    # A degree-two nonnegative Fejer polynomial with mean 1 tests the
    # dilation identity exactly. The analytic note uses a compact bump.
    a={t:1-abs(t)/3 for t in range(-2,3)}
    def physical(t,inv=False,unit=False):
        ratio=pow(B,2*t,ell)
        total=[]
        for m,f in F.items():
            for v,w in G.items():
                u=m*v%ell
                if u==0: continue
                arg=ratio*(pow(u,-1,ell) if inv else u)%ell
                total.append(f*w*(int(arg==1) if unit else K[arg]))
        return fsum(total)
    direct=fsum(at*physical(t) for t,at in a.items())
    inverse=fsum(at*physical(t,inv=True) for t,at in a.items())
    plain=sqrt(ell)*fsum(at*physical(t,unit=True) for t,at in a.items())
    sums=[0j]*4
    for j,c in enumerate(chars):
        z=c[B*B%ell]
        bump=sum(at*z**t for t,at in a.items())
        assert abs(bump.imag)<1e-11 and bump.real>=-1e-11
        fg=sum(f*c[m%ell] for m,f in F.items())*sum(w*c[v%ell] for v,w in G.items())
        norm=sqrt(ell)/(ell-1)
        gamma=cs[j]/norm
        for k,h in enumerate((gamma,gamma.conjugate(),1.,2+2*gamma.real)):
            sums[k]+=norm*bump*h*fg
        assert 2+2*gamma.real>=-1e-11
    rhs=[direct,inverse,plain,2*plain+direct+inverse]
    assert max(abs(x-y) for x,y in zip(sums,rhs))<1e-5
    print('finite dilation',n,ell,'original,inverse,phase-free,nonnegative-weight form',
          *[round(x,6) for x in rhs])
    # All occupied inputs, using representatives from both left types and right powers.
    testm=sorted(F)[::max(1,len(F)//12)]
    testv=sorted(G)[::max(1,len(G)//12)]
    for m in testm:
        for v in testv:
            for u in (Fraction(m*v),Fraction(m,v),Fraction(v,m),Fraction(1,m*v)):
                if u!=m*v: assert not rational_square(N*N-u)
                for t in (-2,-1,1,2):
                    assert not rational_square(N*N-u*Fraction(B)**(2*t))


if __name__=='__main__':
    for ell in (37,47,59): run(430,ell)
```

#### b012_prime_signs.py

```python
"""Verify odd character harmonics on each distinct prime of the actual product."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import fsum, gcd, isqrt, log, prod, sqrt
from b012_localized_probe import rational_square
from b012_repeated_matchings import data
from b012_square_product import local
from check_cofactor_switch_matching import least_factors


def run(n,ell):
    kind,g,_ = data(n)
    least=least_factors(n)
    N=n//2
    labels={1:1.,-1:1.,3:0.25,-3:0.25}
    right=[v for v,b in g.items() if v==b and v**6>n**5 and v!=N]
    left={(a,b):[] for a in (0,1) for b in (1,-1)}
    for m,typ in enumerate(kind):
        if not typ or m==N or m**6<=n**5: continue
        p=least[m]
        factors=(m,) if typ==1 else (p,m//p)
        if len(set(factors))==len(factors):
            left[int(m>N),typ].append(factors)
    K,chars,cs=local(n,ell)
    norm=sqrt(ell)/(ell-1)
    def leg(a):
        return 0 if a%ell==0 else (1 if pow(a%ell,(ell-1)//2,ell)==1 else -1)
    orbit=sorted({a for a in range(1,ell) if pow(a,3,ell)==1})
    for z in range(1,ell):
        linear=leg(1-z)
        cubic=leg(1-z**3)
        assert linear-cubic==linear*(1-leg(1+z+z*z))
        if len(orbit)==3 and cubic:
            row=[leg(1-z*r) for r in orbit]
            if len(set(row))==1:
                assert all(a-cubic==0 for a in row)
            else:
                majority=1 if sum(row)>0 else -1
                assert all((a-cubic)==(2*a if a==majority else 0) for a in row)
    for typ in (1,-1):
        raw=Counter()
        physical=[]
        total_tuples=checks=0
        for side in (0,1):
            aa=Counter();bb=Counter()
            vs=[v for v in right if int(v>N)!=side and v%ell]
            for t in left[side,typ]:
                if any(p%ell==0 for p in t):continue
                for js in product(labels,repeat=len(t)):
                    arg=prod(pow(p,j,ell) for p,j in zip(t,js))%ell
                    aa[arg]+=prod(labels[j] for j in js)
                for v in vs:
                    xs=(*t,v); w=prod(xs)
                    assert len(set(xs))==len(xs)
                    total_tuples+=1
                    if sum((prod(t),v))==n:physical.append(log(v))
                    if total_tuples%83==1:
                        for js in product(labels,repeat=len(xs)):
                            u=prod(Fraction(p)**j for p,j in zip(xs,js))
                            assert u!=1
                            assert rational_square(N*N-u)==(all(j==1 for j in js) and prod(t)+v==n)
                            assert rational_square(N*N-1/u)==(all(j==-1 for j in js) and prod(t)+v==n)
                            checks+=1
            for v in vs:
                for j,c in labels.items():bb[pow(v,j,ell)]+=log(v)*c
            for a,x in aa.items():
                for b,y in bb.items():raw[a*b%ell]+=x*y
        spectral=power_direct=power_push=0.
        per_character=[]
        for idx,(ch,c) in enumerate(zip(chars,cs)):
            here=0.
            def value(p):
                z=ch[p%ell]
                return 2*(z.real+0.25*(z*z*z).real)
            for side in (0,1):
                f=fsum(prod(value(p) for p in t) for t in left[side,typ])
                r=fsum(log(v)*value(v) for v in right if int(v>N)!=side)
                here+=f*r
            spectral+=norm*(1+(c/norm).real)*here
            per_character.append(here)
        pushed=[0.]*(ell-1)
        for i,c in enumerate(cs):
            pushed[3*i%(ell-1)]+=norm*(1+(c/norm).real)
            power_direct+=norm*(1+(c/norm).real)*sum(w*chars[i][a]**3 for a,w in raw.items()).real
        power_push=fsum(v*x for v,x in zip(pushed,per_character))
        assert abs(power_direct-power_push)<1e-5
        for t in range(1,ell):
            assert abs(sum(w*chars[t-1][a]**3 for a,w in raw.items()).real-per_character[3*(t-1)%(ell-1)])<1e-5
        exp3=0
        unit_count=ell-1
        while unit_count%3==0:
            exp3+=1
            unit_count//=3
        prev=0.
        strata=[]
        for height in range(exp3+1):
            roots=[u for u in range(1,ell) if pow(u,3**(exp3-height),ell)==1]
            partial=fsum(w*fsum(K[t*z%ell]-K[pow(t*z,3,ell)] for z in roots)/len(roots) for t,w in raw.items())
            projected=fsum((cs[i].real-sum(cs[h].real for h in range(ell-1) if 3*h%(ell-1)==i))*val for i,val in enumerate(per_character) if ((ell-1)//gcd(i,ell-1))%(3**(height+1))!=0)
            assert abs(projected-partial)<1e-5
            strata.append(round(partial-prev,6))
            prev=partial
        print('signed phase differences by 3-adic height',n,ell,typ,strata)
        plain=sqrt(ell)*raw[1]
        true=fsum(w*K[t] for t,w in raw.items())
        inv=fsum(w*K[pow(t,-1,ell)] for t,w in raw.items())
        assert abs(spectral-(plain+(true+inv)/2))<1e-5 and abs(true-inv)<1e-6
        print('prime sign test',n,ell,typ,'physical',round(fsum(physical),6),'unsigned measure signed integral',
              round(spectral,6),'phase-free',round(plain,6),'signed Jacobi part',round(true,6),
              'cubed-character mean',round(power_push,6),'rational tests',checks)


if __name__=='__main__':
    for ell in (101,103,107):run(1006,ell)
    for n,m,v in ((370,253,173),(634,431,293)):
        kind,g,_=data(n)
        assert kind[m] and g[v]==v and (m-n//2)*(v-n//2)<0 and m+v!=n
        assert min(m,v)**6>n**5 and m*m+1==n*v
        assert rational_square((n//2)**2-Fraction(m*m,v*v))
        assert (m*m+1)%n==0
        print('even-power alias n,m,v,left sign',n,m,v,kind[m])
```
