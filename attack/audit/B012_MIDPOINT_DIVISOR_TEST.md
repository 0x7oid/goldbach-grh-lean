# A smooth divisor test at the exact square root

Issue 9 asks for B≤(1−c)U with a fixed c>0 at every required even n. Use the actual prime and semiprime masses P,S with weight Λ(n−m) counted once on 1<m<n, (m,n)=1 and P⁻(m)³>n. A square counts once. The choice c=1/4 is equivalent to 7P−S≥0. This note derives a sufficient estimate on paper under Dirichlet ERH. In this estimate the near-square-root subfamily which gave arbitrarily large positive and negative contributions in the previous reduction can be omitted at small total cost. The uniform sign on the complementary configurations is open. [Previous reduction and obstruction](B012_COFACTOR_DIVISOR_BUDGET.md)

## The midpoint weight and its reflected prime and semiprime terms

Write Z=log n and choose a fixed small 0<γ<1/10. Set

    P₀(x) = 1+x²/2−27x⁴+59x⁶−34x⁸,
    φ(x) = 1−(1−x²)P₀(x)²,
    f(t) = φ(1−2t) for 0≤t≤1/2, and 0 for t>1/2.

The even polynomial φ has degree 18, vanishes to order four at 0, and has φ(1)=1. Also −f′(0)=4P₀(1)²=1. All profiles below are on 1<v<n with (v,n)=1 and zero off that range. Define

    G(v) = (log v/Z) μ²(v) Σ_{d|v} μ(d) f(log d/log v).

The sum includes a divisor at √v if present; its endpoint weight is zero. The truncated von Mangoldt divisor sum is classical. The moving endpoint, polynomial, squarefree mask and application to this particular one-sided margin are specified here. [Goldston and Yıldırım, §1](https://arxiv.org/pdf/math/0111212)

Let L(v)=(log v/Z) on primes above n^γ and zero elsewhere. For distinct primes p,r>n^γ put x=log(r/p)/log(pr) and C(pr)=(log(pr)/Z)(1−x²)P₀(x)², once per integer pr. This is nonnegative and symmetric in p,r. On these primes and semiprimes G equals L+C exactly, by listing the divisors below √v. Let Aₛ indicate the original cube-root-rough semiprimes, including squares. Put A=7(L−C)−Aₛ and R=G−L−C. With additive convolutions evaluated at n, reflection gives the finite identity

    A*(L+C) = 7(L*L−C*C) − Aₛ*L − Aₛ*C.                                      (1)

Here the genuine reflected prime label and its logarithm agree with the left prime label under the interchange. Since L≤1 on primes, (7P−S)/Z ≥ A*(L+C)−O(√n log² n). The loss covers reflected proper powers and small primes and the left primes in L below the original cutoff. The factors of Z in this bound are intentional. The detector P,S itself uses the original Λ including powers. At n=64 the positive control assigns zero at reflected prime 3 since the left 61 is prime; the negative control assigns zero at reflected prime 29 since the left 35 is a semiprime. Thus the prime-label premise here fails for both synthetic inputs. Their signed ratios on the original support are +1 and −1.

The limiting coefficient of n/Z in ΣC is

    Iγ = ∫_{γ}^{1/2} [1−φ(1−2t)]dt/[t(1−t)]
       ≤ 2∫₀¹ P₀(x)²dx = 257/330 .

To obtain the integral, sum over the smaller prime first and use the prime number theorem on the larger one. Equivalently use the unordered reciprocal two-prime simplex. The normalized log of the product is 1+o(1) off an endpoint of negligible mass. Deleting primes dividing n and squares costs a power saving at fixed γ. The integral identity follows by substituting x=1−2t and expanding the indicated polynomial. Consequently ΣA∼[7(1−Iγ)−log 2] n/Z, using the original unordered cube-root-rough semiprime density log 2. This coefficient exceeds 0.85. [Original density and exact support](B012_ROUGH_MAJOR_ARCS.md)

## Evaluating the test at one even target

For this A, Dirichlet ERH gives, uniformly at sufficiently large even n,

    (A*G)(n) = 𝔖(n)ΣA/Z + o(𝔖(n)n/Z²),                                      (2)
    𝔖(n) = (n/φ_E(n)) ∏_{p∤n}(1−1/(p−1)²),

where φ_E is Euler's totient. The cutoff in G is exactly √v. The following details matter for moving that cutoff up to the square root.

For any reduced class modulo a polynomial-size modulus Q coprime to n, the cumulative A mass in the class differs from the mass of its unit part divided by φ_E(Q) by O_γ(√n log^C n). Under the Dirichlet hypothesis this follows from the twisted prime estimate. In the semiprime term the angular weight is a polynomial in (log r−log p)/log(pr). Separate its numerator, impose the upper product cutoff by the usual half-integer Mellin separation on dyadic boxes and restore inverse powers of log(pr) by partial summation. Every nonprincipal character occurs on both independent prime variables; the square correction costs O(√n log^C n). Include the (m,n)=1 mask by the principal character mod n. All left entries have no factor ≤n^γ. The omitted nonunits in the principal mass cost O_γ(n^(1−γ)log^C n) before division by φ_E(Q). The bound holds on every prefix. [Twisted estimates and separation of the two prime variables](B012_ROUGH_MAJOR_ARCS.md) · [Vaughan, prime character sums under GRH](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

Split the d sum at D=√n/log^B n. For D<d≤√n use absolute values while retaining the squarefree indicator as a bound of one. A hit has v≥d², so |f|≪_B(log log n/Z)^4. On m≡n mod d the rough support of |A| gives total O_γ(n/(φ_E(d)Z)) by the one-dimensional upper sieve on m=n−ds with s≤n/d. The local factors at primes dividing d cost at most O(d/φ_E(d)). Moduli sharing a prime with n give zero. Since Σ_{D<d≤√n}1/φ_E(d)≪_B 1+log log n, these large divisors cost o(n/Z²). This proof uses the order of vanishing at the endpoint. The principal sum restored over the same band obeys the same bound, since its squarefree density with d|v is at most 1/φ_E(d) and Σ|A|≪_γ n/Z.

For d≤D expand μ²(v)=Σ_{b²|v}μ(b); truncate at b≤log^J n. The tail costs o(n/Z²) for large fixed J. The set with any larger square divisor has size O(n/(log n)^J+√n), and the absolute multiplicity per argument in the two divisor sums is bounded by τ(v)². Apply Cauchy and the fixed fourth divisor moment upper bound O(n log^15 n). For each coprime-to-n modulus [d,b²] use the progression estimate above, with partial summation for the bounded-variation weight (log v/Z)f(log d/log v). Its variation is bounded uniformly in d because the polynomial has fixed degree and log d/log v is monotone up to the endpoint. Choose B after J and the character-estimate exponent. The aggregate progression error is O(D log^J n √n log^C n). The errors from replacing the principal unit mass by the full A mass are power saving after summing the reciprocal totients. In restoring the b tail in the principal sum use Σ_{d≤D}(d,b²)/d≤τ(b²)(1+log D) and 1/φ_E([d,b²])≪ log log(3nb²)/[d,b²]. This costs o(n/Z²) for large J as well.

It remains to evaluate an ordinary signed divisor series for the principal term. At p∤n, exact valuation one of v has model probability 1/p, and the squarefree allowance is 1−1/[p(p−1)]. These are obtained by subtracting the reduced progression probabilities at p² from those at p or at 1. At p|n, v is already a unit. Thus the Dirichlet series of the signed squarefree divisor densities, with d^(-s) attached, is

    F_n(s) = ∏_{p∤n} [1−1/(p(p−1))−p^(−1−s)] = H_n(s)/ζ(1+s).

In particular H_n(0)=𝔖(n), F_n(0)=0, F′_n(0)=𝔖(n). For each fixed j≥1 its derivatives at zero are O_j(𝔖(n)(1+log log n)^{C_j}). Off the primes dividing n the Euler ratio and its derivatives converge absolutely near zero; finitely many small primes are evaluated directly. The factors (1−p^(−1−s))⁻¹ at p|n have logarithmic derivatives bounded by splitting at a sufficiently large fixed power of log n. To extend each moment in d from √v to infinity, the RH bound for the tail of Σμ(d)/d gives O_η(X^(−1/2+η)) past X, with a logarithmic weight of fixed degree allowed by partial summation. The absolute coefficients of H_n have total with a d^(1/4) weight O_η(n^η), by the Euler product and the prime divisors of n. Convolving with 1/ζ(1+s) therefore gives a power-saving error for X=√v, v≥√n. This argument needs only ordinary RH at this scalar step. For v<√n the original kernel contributes O(n^(1/2+o(1))); the restored principal sum there has absolute cost O(√n log^C n).

Expand f in log d/log v on the retained side of its cutoff. Its constant term vanishes after summation and the linear term gives −f′(0)𝔖(n)/log v. Higher powers have an extra 1/log v with at most powers of log log n. Multiplication by log v/Z gives (2).

Combining (1) and (2), a sufficient one-sided estimate now concerns the finite sum

    Σ_{m+v=n} A(m)R(v)
       ≤ [7(1−Iγ)−log 2−δ] 𝔖(n)n/Z²                                          (3)

for some δ>0 and all large even n. The positive terms 7C*C and Aₛ*C were discarded in deriving sufficiency. A finite bridge would still be needed. This is a different auxiliary test of the same issue theorem.

## Exact zeros and the size of the previous obstruction

For squarefree v with distinct prime factors pᵢ, put xᵢ=log pᵢ/log v. Each subset of its factors gives one divisor d, with sign (−1) to the power of its size. Pair each subset with its complement. Since φ is even, when the number k of factors is even the divisor weight before multiplication by log v/Z is exactly

    2^(k−1) E[(∏ᵢ eᵢ) φ(Σᵢ eᵢ xᵢ)]

for independent uniform signs eᵢ. This is zero for every even k>18: each monomial of degree at most 18 misses at least one required odd occurrence. For k≤18 it is a polynomial divisible by ∏xᵢ. If the largest prime ℓ exceeds √v, write v=ℓT. Every divisor of T is below √v, and every divisor involving ℓ is above. The exact expression is then the full finite difference of the degree-18 polynomial on the factors of T. It vanishes whenever T has more than 18 factors, regardless of parity. Otherwise its magnitude is at most C∏_{p|T}(log p/log v), by successive applications of the fundamental theorem of calculus. These are algebraic identities for the genuine factorization.

In particular the whole prime-left near-square-root subfamily from the last handoff, including both signs after grouping at the same v, costs O(ε 𝔖(n)n/Z²)+o(𝔖(n)n/Z²) in this test. This bound applies more generally to |A(m)| on ℓ>√v and n^(1/2−ε)≤T≤n^(1/2+ε) with at least two primes in T. For v<n/log^C n one may either retain the exact log v≥(1−2ε)Z forced by v>T², or use the same multiplicative bound directly. For each fixed T the sum of |A(n−Tℓ)| over prime ℓ≤n/T is O(𝔖(n)h(T)n/(T Z²)) on this range, where h(T)=∏_{p|T}(p−1)/(p−2) for odd T. One proof uses the two-linear-form bound below with the local weights of bounded reciprocal mean; ℓ is above T and contributes weight one to a prime majorant. The negligible m<√n endpoint can be removed globally by the divisor bound. For at most 18 factors h(T) is bounded absolutely. The reciprocal sum of ∏_{p|T}(log p/Z) over the stated exponent interval is O(ε)+o(1), uniformly in the lower rough cutoff. Indeed the measures Σ_p (log p)/(pZ) at log p/Z converge on [0,1] to ordinary length by Mertens' estimate; every fixed product measure gives bounded density to their sum. This removes the earlier divergent unsigned contribution from this sufficient test. It does not estimate the old signed row separately.

## Controlling small factors and many factors at the same target

For v≥√n extend f smoothly to compact support on the negative axis, matching its polynomial near zero. At 1/2 it vanishes to order four on the left. Thus its Fourier transform is O((1+|t|)^(−5)), by piecewise integration by parts. Fourier inversion on the squarefree divisor sum bounds |G(v)| by a constant times

    ∫ (1+|t|)^(−5) ∏_{p|v} min(2,C|t| log p/Z) dt .

Here and below ignore m or v below √n at O(n^(1/2+o(1))) total cost. Then |A(m)| is majorized up to an absolute constant by the multiplicative weight with g₀(p)=min(1,4log p/Z) and g₀(pᵉ)=1 for e≥2. For a squarefree semiprime the larger factor has log at least Z/4 and C(pr)≪log(min(p,r))/Z. In the original Aₛ term both primes exceed n^(1/3). A mask sets all local weights at p|n to zero.

For clarity, apply Henriot's discriminant-uniform theorem to the forms u,n−u and the product of g₀ with the squarefree multiplicative function h_t having the displayed local factors. The product polynomial is admissible since n is even. At primes dividing its discriminant n² the unit masks give correction factor one. The root-density product is O(𝔖(n)/Z²). The Euler sum for g₀ is bounded, while that for b^{ω(v)}h_t(v) is O_b((2+|t|)^{2b}) for each fixed b≥1. Split at p=n^(1/(2+|t|)) and use Σ_{p≤x}log p/p≪log x and the reciprocal prime sum. If the split is below 2 use the full reciprocal prime sum. The growth hypotheses are uniform in t and n since the right weight is squarefree with bounded prime factors, and g₀≤1. Translate the interval to x=2n, length n, if needed for the polynomial-norm hypothesis; a fixed sufficiently small exponent there suffices. In particular b=3/2 is integrable against the Fourier decay. This yields

    Σ_{m+v=n, ω(v)>H} |A(m)G(v)| ≪ (3/2)^(−H) 𝔖(n)n/Z² + o(n/Z²).

For a prime p≤n^a dividing v, where 0<a<1/4, write v=pu and extract h_t(p); the squarefree bound permits dropping p∤u in the upper estimate. Apply the theorem to u,n−pu on an interval of length O(n/p), translated by O(n/p). Its discriminant is still n², p∤n and the extra local factor is bounded for odd p. The implicit constants remain uniform since n/p≥n^(3/4), the polynomial norm is polynomial in n, and log(n/p) is comparable to Z. Summing h_t(p)/p costs O(a|t|). At b=1 the extra |t| is integrable. Therefore all v with a factor ≤n^a cost O(a 𝔖(n)n/Z²)+o(n/Z²) in |A G|, independently of γ. The same theorem used above for fixed T works for u,n−Tu on length n/T when T is near √n. Its additional local factors are h(T), and the absolute Euler weight for the prime u is bounded by using g₀. [Henriot, Theorem 3](https://arxiv.org/pdf/1102.1643)

On v with a factor ≤n^γ, R=G. Above that cutoff all remaining v in R are squarefree and have at least three prime factors. For any prescribed fixed loss choose γ small and H large. The conditional sufficient inequality (3) can be confined to squarefree v with between 3 and H prime factors, all above n^γ, with the exact parity and large-prime zeros already described. The original signed B and unsigned U still use exactly the same nonnegative weights.

## Absorbing every positive three-prime term on a prime-left row

For three distinct prime factors use ordered log proportions a≤b≤c with a+b+c=1. Write k(t)=1−φ(1−2t). The signed divisor weight K₃ before multiplication by log v/Z equals k(a)+k(b)−k(a+b) when c>1/2 and k(a)+k(b)+k(c)−2 when c≤1/2. Enumerating the singletons and eligible pairs proves both formulas. The positive mass of this profile has the following rational upper bound, rounded up separately on the three regions:

    ∫_{a≤b≤c} max(K₃,0) da db/(abc) ≤ (98781+2561+0)/10⁶ = 0.101342.        (4)

For c>1/2 set a=sr, b=s(1−r), s=u/2 and r=y/2. The integrand in the unit square is the positive part of the polynomial K₃/(ab) times u/[4(2−u)]. Divisibility by ab follows by expanding k(a+b) and using k(0)=0. For c≤1/2 and a≤1/4 put a=u/4, b=1/2−a+ay/2. The multiplier of max(K₃,0) is 1/(8bc). For 1/4≤a≤1/3 put a=1/4+u/12, b=a+(1−3a)y/2. The multiplier is (1−3a)/(24abc). The latter two substitutions cover the region exactly up to null boundaries. On each of 64² equal squares in each region use the maximum numerator and the product of lower bounds for the positive denominator factors. Bilinear factors take their extrema at corners. For a polynomial in the Bernstein basis the integral of its positive part is at most its area times the arithmetic mean of the positive parts of its coefficients. This follows from the nonnegative basis, partition of unity and its exact integrals. The calculation below uses integer upward rounding at scale 2⁵⁶, including at every half-subdivision. It proves an upper bound on an angular integral by rational arithmetic. It is separate from the issue's Lean checker.

Let C₂ be the semiprime profile above. Add C₃=(log v/Z)max(K₃,0) on products of three distinct primes above n^γ. Use C=C₂+C₃ in A,R and in (1). The finite identity holds verbatim. On every retained three-prime v, R(v)≤0. If its partner m is prime, A(m)≥0, so the whole such row can be discarded in an upper bound on A*R. Composite partners still require their own signs. On the genuine row m=65537, v=5·7·2147483647, n=75161993182, K₃ is approximately +0.015230. Thus this change actually subtracts positive terms when the cutoff retains 5. All three primes and the prime partner can be verified by trial division. In the six smaller full enumerations reported below, the positive part on prime-left rows happened to vanish already.

Here is why (2) can still be used. The normalized K₃ is a signed third finite difference of f on three log coordinates. The compactly extended f has three continuous derivatives, so K₃/(abc) extends by continuity to the closed simplex using the integral representation of that difference. The positive part divided by abc also extends continuously. Approximate this symmetric continuous function uniformly by symmetric polynomials with error η. Multiplication by abc majorizes the pointwise error by O(η) times the product of the three g₀ weights when v≥√n. For each fixed polynomial, split its log powers, sum over ordered primes with divisor 3!, discard repeated-prime diagonals, and apply the same character estimates as above. In a double coincidence p²q, a nonprincipal twist on the single prime q gives a total O(Σ_{p≤√n} √(n/p²) log^C n)=O(√n log^{C+1} n), even if the squared character is principal. The triple coincidence costs O(n^(1/3)). Each cutoff p>n^γ is kept. The error of replacing the exact profile by the approximation in (2) is O(η𝔖(n)n/Z²) by the two-form bound with g₀ on the left and the Fourier product on the right. Its ordinary mass error is O(ηn/Z) by prime summation. First send n to infinity, then η to zero. This establishes the paper reduction without presuming a square-root character estimate for the nonsmooth positive part itself. The coefficient in (3) before subtracting δ is now 7(1−Iγ−I₃,+,γ)−log 2, which exceeds 0.1459 by (4). The coefficient refers to the auxiliary criterion only.

## A limit of absorption with this polynomial

Let Mⱼ be the signed ordinary prime-simplex integral of the normalized G for even j distinct prime factors, with the reciprocal density Πdxᵢ/xᵢ on the simplex, the last coordinate determined by the others, and divisor j! on the unordered integral. Write φ(x)=Σ c₂ₛ x²ˢ. The Rademacher identity above and the Dirichlet integral give

    Mⱼ = (2^(j−1)/j!) Σₛ (2s)c₂ₛ [z^(2s)] atanh(z)^j.                         (5)

Indeed only positive odd exponents eᵢ survive. For each monomial the multinomial coefficient times the simplex integral of Πxᵢ^(eᵢ−1) is (2s)/Πeᵢ. Thus there is no boundary divergence here. The coefficients c₀,c₂,…,c₁₈ are 0,0,219/4,−579/4,−629,3940,−8537,9329,−5168,1156. Formula (5) gives M₂=257/330, M₄=−5244859/5457375 and M₆=340429753/638512875. Summing (5) over all even j≥2 gives φ′(1)=1/2 since (cosh(2 atanh z)−1)/2=z²/(1−z²). In particular M₂+M₆>1.31. Absorbing every positive six-prime term in addition to C₂ would make the mean of A negative for all sufficiently small fixed γ. Changing the positive multiplier 7 cannot repair that specific absorption. The balanced six-prime shape has K₆=74548570/43046721>1.73 at equal log proportions. This obstruction concerns this choice of polynomial. It gives no lower bound of that size at every reflected target.

## A different test with a narrow transition

The identity used here is the complement involution d↔v/d in an actual squarefree integer. The reflection into the original margin still requires the true logarithmic prime labels. Fix a dyadic or rational 0<σ<1/16. Let H(z) be the integral of 2772u⁵(1−u)⁵ from 0 to z on [0,1], extended by 0 below and 1 above. For t≥0 set

    f₀(t)=H((1/2−t)/σ),
    f₁(t)=−t[1−H((t−σ/2)/(σ/2))],
    fσ(t)=f₀(t)+f₁(t).

The two transitions have disjoint interiors. Thus 0≤fσ≤1, fσ(0)=1, fσ′(0)=−1, and it vanishes to order six at the midpoint. Use Gσ, L, C₂,σ, Aσ, Rσ from the initial two-factor construction, replacing f by fσ, and choose γ=σ⁸. In particular the semiprime coefficient uses 1−fσ(t) for the smaller log proportion t. For t≤σ it is at most t. For σ<t<1/2−σ it is zero. Thus |Aσ| has the same g₀ majorant up to an absolute constant independent of σ; its semiprime integral is O(σ). To extend (2), approximate the symmetric semiprime profile after dividing by both log proportions by a fixed symmetric polynomial, as in the three-prime argument. At either end of the angular interval it has a finite limit. For the right-hand divisor series, fσ(t)=1−t for t≤σ/2. All remaining smooth pieces in the principal term have d≥v^(σ/2). The same reciprocal Möbius tail estimate and bounded variation give a power saving for each fixed σ. Thus (2) and (3) apply under Dirichlet ERH. The order of choices is σ first and n sufficiently large depending on it.

For squarefree v>1 let J(v)=Σ_{d|v,d²<v} μ(d). Write k=ω(v). If k is even, J=0 exactly by complementary pairing and Σμ(d)=0. For any k≥2 with a prime factor exceeding √v, J=0 exactly by summing all divisors of the complementary product. There is no equality d²=v on this squarefree support. For k=3 and the largest prime below √v, J=−2. For k=5 and the largest prime below √v, J=6−2e where e counts unordered pairs whose product exceeds √v. Every such pair meets every other one, whence e≤4. Counting eligible triples by their complementary pairs proves the formula.

Fix K. In the sum at an individual even target, the contribution of all squarefree v with 3≤k≤K and a prime ≤n^γ to |Aσ Gσ| is O(σ³) in units Dₙ=𝔖(n)n/Z², plus o(1). Indeed a compact extension of fσ to the negative real axis has Fourier transform bounded by Cσ⁻⁵(1+|t|)⁻⁵, by five integrations by parts. The constants in the two-form small-prime estimate above for Aσ are absolute. On the remaining v, replacing Gσ by (log v/Z)J(v) in these rows costs altogether

    O_K(σ[1+log(1/γ)]^(K−1)) Dₙ + o_{K,σ}(Dₙ).                              (6)

To see this, discard v<n/log⁴ n at cost O_K(n/log⁴ n), since |Gσ|, |J| and |Aσ| are bounded there for fixed k. The difference per subset is ≤σ except on |log d/log v−1/2|≤σ, where it is ≤1. Fix the largest prime q of v and all other factors, of product T. We have q≥n^(1/(2K)) here. On each T the sum of |Aσ(n−Tq)| over primes q≤n/T in this range is O_K(Dₙ/T). Apply the two-form estimate on length n/T≥n^(1/(2K)), majorizing the prime q by a constant depending on K times g₀(q). The extra local factor at primes dividing T is bounded in terms of K. The masks at primes dividing n are retained. Endpoint m<√n may be removed in aggregate. Without a subset condition the sum of 1/T is O_K((1+log(1/γ))^(k−1)) by Mertens. For a subset near the midpoint choose its side of the partition that omits q. On that side one prime r has log r/Z≥1/(3K). For fixed other factors the allowed log r/Z lies in an interval of length O(σ)+O(log log n/Z) independent of q, since log v/Z=1+O(log log n/Z). Its reciprocal prime sum is O_K(σ)+o(1) uniformly in the interval. The remaining k−2 reciprocal sums retain their logarithms. There are finitely many choices depending only on K. This proves (6) with true multiplicities, including both signs. Consequently every preassigned finite range of even factor counts, and the whole largest-prime-above-square-root part of any preassigned finite range, can be omitted at arbitrarily small cost in this auxiliary inequality. Retained three-prime rows with prime partner have favorable sign up to the same cost. The bound has no asserted uniformity in K.

There is a quantitative reason the order of K and σ matters. At powers of two n, take the ordinary, unreflected sum over odd squarefree v≤n. On paper under RH it has ΣGσ(v)∼n/Z for each fixed σ. The principal divisor density for uniform integers is (1/2)Π_{p>2}(1−1/p²−(1/p−1/p²)p^(−s)); after extracting 1/ζ(1+s) its analytic factor at zero equals one. The integer progression errors, the cutoff and the first derivative calculation follow the proof of (2) with uniform counts in place of prime progression estimates. For the parity twist, putting v=dw gives μ(v)μ(d)=μ(w) on squarefree coprime factors. Summing μ(w) over w≤n/d, (w,2d)=1, under RH gives O_ε(n^ε(n/d)^(1/2+ε)) on every prefix by removing the Euler factors at 2d. Restore the explicit log and fσ by bounded variation, then sum over d≤√n. Thus Σμ(v)Gσ(v)=O_{ε,σ}(n^(3/4+ε)) and the full even-factor signed mass is (1/2+o(1))n/Z. For each fixed even k≥2 its ordinary absolute mass is O_k((σ³+σ[1+log(1/γ)]^(k−1))n/Z)+o(n/Z). Use the same proof as (6) with a prime-count upper bound on q in place of two forms; the tiny-factor error follows from the one-form multiplicative upper bound and the same Fourier majorant. For k=2 the explicit integral already gives O(σ). The even mass therefore moves beyond any preassigned K when σ is made small after K. In particular the estimates cannot simply be summed over all k with the error in (6).

The normalization can also be traced at each individual target. The two functions f₀ and f₁ give separate kernels G₀,G₁ by the same linear divisor sum. Formula (2) with left mass Aσ gives Aσ*G₀=o(Dₙ) and Aσ*G₁=𝔖(n)ΣAσ/Z+o(Dₙ) because their derivatives at zero are 0 and −1. Yet G₁ vanishes on every v without a prime factor ≤v^σ. Discarding that whole component would spend the positive principal term. Neither of these identities gives the required upper bound on Aσ*Rσ.
## Signed progression estimates on both sides of the midpoint

The even-factor part of the flat kernel has a symmetric expression valid on **all** squarefree v>1. Put W(t)=1−f₀(min(t,1−t)) on [0,1], extended by zero. Then

    1_{μ(v)=1}G₀(v) = −(log v/2Z) μ²(v) Σ_{d|v} μ(d) W(log d/log v).           (7)

For even factor count use the full alternating sum of one, which vanishes. For odd factor count the symmetric divisor sum cancels in complementary pairs. The function W is smooth through 1/2, supported on [1/2−σ,1/2+σ], and bounded by one. This converts the even contribution at arbitrarily high factor counts to a signed divisor progression sum that extends *past* the square root. Restricting d breaks the odd-factor cancellation. All the estimates below are for pieces of the full expression on the right of (7), with no extra parity filter.

Here is a sector with cancellation at each even n. Throughout take 0<σ≤1/20000. Mark d when it contains a prime of log-base-n exponent in each of [0.025,0.02501] and [0.08030,0.08031]. Under Dirichlet ERH the part of (7) on marked d convolved with the genuine L is o(Dₙ). This also holds with C₂,σ, or with the part of Aₛ on which the smaller prime is at least n^0.43. Thus this estimate includes some actual prime and composite left inputs, arbitrary right factor counts, and the moving midpoint. It does not include all of Aₛ.

For the prime input, expand μ²(v) using b²|v with b≤log^J n as above, and write Q=[d,b²]. Ignore m or v below n/log^E n at o(n/log² n) cost for large E, by Cauchy and the fixed divisor moments. A modulus hitting the two bands has Q=q₁q₂q₃ where q₂ and q₃ are the chosen marked primes. Choose the least prime in each band to assign the modulus once. For fixed b each Q has at most 2^ω(b) preimages d. The fixed residue a=n satisfies the consistency modulo q₁q₂ in Maynard's Theorem 1.2. For all prefixes x between n/log^E n and n take δ=1/4000, Q₂=x^0.02502, Q₃=x^0.08032 and Q₁=x^(1/2+δ)/(Q₂Q₃). These dominate the actual qᵢ including the square factors in q₁. Indeed 40δ<0.02502<1/20−7δ, and 1/10+12δ−0.02502<0.08032<1/10−4δ−3(0.02502)/5. The left-over exponent 1/2+σ−0.025−0.08030 is strictly below 1/2+δ−0.02502−0.08032. Logarithmic factors and conversion from n to x fit within the strict margins. The sum of absolute prime-count errors for this class is O_D(n/log^D n) for any D after absorbing the logarithmic multiplicities. Integration of the prefix bounds with the d-dependent W introduces O_σ(log n) at most, since its derivative in x and that of the log weights are bounded by O_σ(1/x+1/(n−x)) on the retained interval. The small prefix endpoints in the principal expression can likewise be bounded using reciprocal totients. [Maynard, Theorem 1.2 and Propositions 5.2–5.3](https://arxiv.org/pdf/2006.08250)

For balanced left semiprimes with both factors at least n^0.43, use Proposition 5.3 of the same paper. In that proposition put the prime from the 0.08030 band in its small modulus group and all other modulus factors, including the extra square factor, in the large group. Their dyadic exponents are 0.08030+O(0.00002)+o(1) and at most 0.420+o(1). The sevenfold large plus twelvefold small exponent is below 3.91. The smaller input prime length lies between x^0.429 and x^(0.5+o(1)) for x the dyadic product of the lengths. This lies strictly above the large-modulus exponent plus twice the modulus excess beyond 1/2 and below one minus the large-modulus exponent. Choose the proposition's ε sufficiently small within those margins. Its residue consistency is automatic for n. The prime coefficients on intervals satisfy its Siegel-Walfisz condition under the assumed Dirichlet ERH, including the excluded primes dividing n. Product endpoints and bounded angular weights can be restored by subdividing prime ranges into relative log^(−D) intervals for large fixed D. Away from the discarded endpoints, freezing smooth weights costs O_σ(log^(E+O(1)−D) n) per entry, and there are only logarithmically many rectangles to sum against arbitrarily strong logarithmic savings. At sharp outer product endpoints the additional boundary strips cost o(n/log² n) by the divisor moment bound. Symmetrize the ordered factors and correct squares at O(n^(1/2+o(1))). The principal term uses the actual unit mask on the product. For C₂,σ the remaining nonzero unbalanced part has a smaller prime p≤n^σ. Fix p and apply Theorem 1.2 to the other prime up to x/p in class n/p modulo Q (inverse modulo Q); terms with (p,Q)>1 have no hits. Its modulus exponents still fit the displayed margins since 1/(1−σ)≤1.000051. The sum of the resulting n/(p log^D n) errors costs at most an extra O(log log n). Cut the angular weights by partial summation and keep the p-divisibility restriction in the principal sum.

It remains essential to sum the **signed principal contribution**. Use inclusion-exclusion for the presence of a prime in each band. A product a of i≥1 and j≥1 pinned distinct primes from the two bands then divides d, with its inclusion-exclusion multiplicity. Across d in the support of W, either the exponent of a is at most 0.49631 or it is at least 0.5015 and cannot occur. To verify the gap, check [0.025i+0.08030j, 0.02501i+0.08031j] for 1≤i≤21, 1≤j≤7, the larger indices being outside the range. The largest upper endpoint below the gap is attained at (7,4). Remove also e=(d/a,rad b), a divisor of rad b. For squarefree d=a e t the remaining signed factor in the principal density is μ(t)/φ_E(t), with (t,abn)=1, and an additional condition (t,m)=1 when the left unit mass requires it. The denominator from a and b is φ_E(a)φ_E(b²). The support forces t≥n^0.003 for all large n. The tail of Σ_{(t,M)=1} μ(t)/φ_E(t) beyond T is O_ε(M^ε T^(−1/4+ε)) under RH, uniformly for M polynomial in n. To see this, extract 1/ζ(1+s) from its Dirichlet series; the remaining Euler product has absolutely summable coefficients with weight t^(1/4), of total O_ε(M^ε). Apply the RH reciprocal Möbius tail to the convolution. Restore W by bounded variation. The sums of 1/φ_E(a) over all pinned products are bounded by the Euler products on the two fixed prime bands. Also Σ_b 2^ω(b)/φ_E(b²) converges. This proves the stated negligible signed contribution; simply replacing progression counts by their means and then taking absolute values of d would lose this step.

## Divisors with a large product of small prime factors

The same prime progression estimates apply to an entire further family, without a bound on the number of factors. Fix η=1/100000 and write r(d) for the product of the prime factors of squarefree d that exceed n^η. In (7) restrict to d with r(d)≤n^0.39. For each of the left inputs treated above, this part has absolute signed value

    O_η(σ) Dₙ + o_{η,σ}(Dₙ).                                                    (8)

This is an estimate for the signed sum, so it can be removed at an arbitrarily small prescribed cost by fixing σ sufficiently small after η. In fact the same bound holds after restricting r to any chosen subset of its possible values. This permits taking the union with the marked family above and treating their overlap exactly once.

For such d its remaining small-prime part has exponent at least 0.109 for large n on the retained support. Multiply its primes in order until the product first exceeds n^0.025, then use the unused primes until a second product first exceeds n^0.08030. The overshoot each time is at most n^η, so both products lie in the same exponent windows as before. This deterministic assignment counts each d once and the theorem on progressions does not require its two factors to be prime. The discussion of Q, its multiplicities and all left inputs applies unchanged, with these products as q₂,q₃. Only the signed principal calculation changes.

In that calculation fix r and e=(d/r,rad b). Write d=r e s, where every prime of s is at most y=n^η and (s,M)=1 for M containing n,b,r and the left unit exclusions that apply. A prime above y dividing b is impossible for large n. Up to the outside factors μ(r)μ(e)/[φ_E(r)φ_E(b²)], the coefficient is μ(s)/φ_E(s). As a Dirichlet convolution, the small-prime restriction equals the unrestricted coefficient on (t,M)=1 convolved with coefficients on a whose primes all exceed y and avoid M. The latter are multiplicative with value (p−1)^(−j) at p^j. This follows directly by canceling the large-prime Euler factors. Write λ=log v/Z, α=log(er)/Z, and integrate the resulting W((αZ+log a+log t)/log v) against t first.

Put T=exp(Z^(1/4)). The RH tail argument for the unrestricted t sum, also with one log moment, gives o(Z^(−D)) for any fixed D past T, uniformly for polynomial-size even M. Indeed at a shift of −1/8 the absolute product of the removed local Euler factors is at most exp(O(Z^(1/8))) by splitting primes dividing M at Z. The RH tail of the reciprocal Möbius function absorbs this loss. Partial summation restores the bounded smooth test. On t≤T expand the weight to first order in log t/log v. Its constant term sums to zero and its log moment is −𝔖(M), from the derivative at zero of the same Euler product. The Taylor error is O_σ((log T)³/Z²)=o_σ(1/Z), as Σ_{t≤T}1/φ_E(t)≪log T. Consequently the inner signed sum is

    −𝔖(M) W′((α+log a/Z)/λ)/log v + o_σ(1/Z).

The outer positive coefficients on a≤n have bounded total O_η(1). Their repeated large primes have negligible mass, as do the omitted primes dividing M above y. The prime number theorem and partial summation identify their limiting measure in the variable z=log a/Z as an atom at zero and the density
     
    ρ_η(z) = Σ_{j≥1} (1/j!) (1_{s≥η}/s)^{*j}(z),

where the convolution is ordinary additive convolution on the nonnegative real axis. Only finitely many j occur below one. The limit for W′ is uniform in all the actual α,λ by compactness and uniform continuity for fixed σ, and is uniform in polynomial-size M by the preceding bound on omitted large primes. On its support z lies between 0.10 and 0.52 since r≤n^0.39, e≤log^J n and λ=1+o(1). The density is Lipschitz there, with a constant depending only on η. The j=1 term is smooth there. For j≥2 convolve a bounded density with a function of bounded variation on the compact interval, and sum finitely many terms. The atom gives zero. Integration by parts therefore bounds the integral of W′((α+z)/λ) by O_η(σ), because W is bounded by one on an interval of length 2σ. This cancellation between the two sides of the square root is necessary for (8). The factors 𝔖(M)/𝔖(n) are O_η(b^ε) for fixed ε>0 and large n: the prime factors of r and the at most two retained left prime factors outside n,b have size tending to infinity, or are absent from the exclusions. Sum 1/φ_E(r) over r with primes above y using the bounded reciprocal Euler product, then sum 2^ω(b)b^ε/φ_E(b²) with ε<1/2. The left prime or two-prime mass is O(n/Z). This proves (8) on paper.

For (7) the remaining prime-left divisor sum can thus be restricted, up to these two errors, to d that miss at least one marked band and have r(d)>n^0.39. All estimates here keep μ(d) and the exact divisor multiplicity. This partial cancellation does not finish even the flat even-factor contribution: the remaining divisors, the unbalanced part of Aₛ, and the odd and slope terms must all be accounted for to prove (3).
## The remaining divisor with a prime above the two-fifths power

In (7) take the genuine left prime L and the class d with a prime p>n^(2/5). At σ≤1/20000 this family is disjoint from both previously discarded classes. Its large-prime part exceeds n^0.39, and p together with both marked primes would exceed the upper support for d. Each d has a unique such p. Write d=ps, v=pT and keep precisely squarefree T coprime to pn, and p∤n. The two minus signs from (7) and μ(p) cancel. The exact actual contribution, with the left cutoff and unit masks as before, is

    (1/(2Z²)) Σ_T μ²(T) Σ_{p>n^(2/5), p and n−Tp prime}
       log(n−Tp) log(Tp) Σ_{s|T} μ(s) W(log(ps)/log(Tp)).                     (9)

There can be two different large primes in v. They give two distinct sets of actual divisors and both must be retained. The sum over s is inside the signed prime-pair row. This identity uses a genuine prime on each of the two affine forms p,n−Tp. Neither original parity control gives those prime labels on the same support.

For an individual T compare that prime-pair sum with integration in x against 𝔖(n)h(T)dx/log x once log(n−Tx) has been included in the prime sum. This is a comparison function, with no prime-pair conjecture assumed. The local factor follows by counting the roots of x(n−Tx) modulo each prime, with (T,n)=1. Use the same s, W, bulk endpoints and logarithm of Tx in the integral. After summing over T the value of the comparison at an individual even n, under ordinary RH, is

    −[ (1/2) ∫_{1/2−σ}^{1/2+σ} W(z) dz/z² + o_σ(1) ] Dₙ.                    (10)

In particular this comparison has favorable sign for every sufficiently large even n. It does not bound (9). For (9) and (10) the same derivation permits any fixed σ<1/16; the smaller upper limit on σ was needed for the progression estimates above.

To derive (10), interchange the integral and the sums over s,T. Fix s and write T=st with squarefree t coprime to sn. The prefix sum of μ²(t)h(t) on these units is d_{sn}X+O_ε((nsX)^ε√X) for t≤X. Its Dirichlet series has a factor ζ, and the remaining product has absolutely convergent coefficients to the right of 1/2 because h(ℓ)=1+O(1/ℓ) for odd primes. Removing the Euler factors at sn costs O_ε((sn)^ε) there. The density is

    d_M = Π_{ℓ|M}(1−1/ℓ) Π_{ℓ∤M}(1−1/ℓ)(1+h(ℓ)/ℓ).

For s squarefree and (s,n)=1, h(s)d_{sn}/s=d_n Π_{ℓ|s} b(ℓ) with b(ℓ)=h(ℓ)/(ℓ+h(ℓ)). The total error over s and x is O_{ε,σ}(n^(3/4+σ/2+ε)): here s≤n^(1/2+σ)/x and the sum of the square-root errors is at most n^(3/4+σ/2+ε)/x before integrating in x. Smooth logs and endpoints cost logarithms. After substituting v=xts in the principal integral, use the unrestricted signed coefficients μ(s)Π_{ℓ|s}b(ℓ). Their Dirichlet series vanishes at zero; its derivative is exactly 1/d_n. Indeed at each prime outside n the product of the local density and (1−b(ℓ))/(1−1/ℓ) is one. At a prime dividing n the density cancels the removed zeta factor. Taylor expansion at s=1 in the **logarithmic argument** of W, with s≤exp(Z^(1/4)) and the RH tail and bounded derivatives as in (8), now gives

    d_n Σ_s μ(s)b(s) W(log(xs)/log v)
       = −W′(log x/log v)/log v + o_σ(1/Z).

Here b(s) is the multiplicative product on squarefree s coprime to n. The error is uniform for bulk v and x. The x-integral has measure dx/(x log x) after restoring the density and changing variables to v. On bulk v the full support of W′(log x/log v) lies above n^(2/5). The resulting integral is ∫W′(z)dz/z=∫W(z)dz/z², and the v-interval has length n(1+o(1)). This proves (10). The actual endpoints v or m below n/log^E n cost o(Dₙ) by the divisor moment argument. For the model the same conclusion follows by the displayed squarefree prefix estimate and the signed divisor evaluation on the bulk; if v<√n its absolute cost is O(n^(1/2+o(1))) by the divisor bound and integration over x,T. For √n≤v<n/log^E n the integral of |W′| against dx/(x log x) is bounded for fixed σ even when the lower x cutoff meets its support. Excluding primes p|T costs O(n^(1−2/5+ε)) in the actual sum by summing over p²|v; the continuous model uses the stated primitive local factors.

The actual (9) can also omit all T with a prime ≤n^a at absolute cost O_σ(a Dₙ)+o(Dₙ) **after** summing over all s|T. Fourier inversion of W gives the product bound above on the prime factors of T, since the additional phase from log p has absolute value one. For each fixed p apply the two-form estimate to u,n−pqu after extracting a small q|T, costing O_σ(Dₙ/(pq)) times its local Fourier weight, since n/(pq) remains a fixed power of n for a<1/8. The remaining sum of 1/p over n^(2/5)<p≤n^(1/2+σ) is bounded. A similar argument with the factor (3/2)^ω(T) bounds the tail ω(T)>H by O_σ((3/2)^(−H)Dₙ). These bounds use the signed divisor sum at the same T; applying absolute values to separate s terms would change them. The model obeys the corresponding small-factor and many-factor estimates by the one-form multiplicative bound on T, integration over x, and h(T) at its local primes. These arguments leave a true centered prime-pair sum at each T.

The unproved step for this family is a one-sided bound on (9) minus its individual T comparisons, with the same log(ps)/log(Tp) cutoff and all the Möbius multiplicities. Equation (10) determines only the summed comparison. The other remaining divisor shapes and left profiles must also be bounded to obtain (3), and ultimately 7P−S≥0 for the fixed choice c=1/4 on the original support.

If T is itself prime, its only eligible divisor in (9) is s=1. On bulk v the two primes then both have exponent in [1/2−σ−o(1),1/2+σ+o(1)], hence both are counted as large prime choices. These rows reconstruct exactly the balanced semiprime part of G₀, already subtracted in the two-prime profile. Their absolute actual and model contributions are O(σ Dₙ)+o(Dₙ) by the two-form upper bound with the first prime fixed and its reciprocal sum across that interval. More generally, for any fixed K and κ=σ⁸ the rows with ω(T)≤K and smallest prime above n^κ have absolute cost O_K(σ[1+log(1/κ)]^K)Dₙ+o(Dₙ) when evaluated termwise in s. For the actual sum use the subset constraint in the proof of (6), choosing the largest prime of v for the two-form upper bound, even when that prime belongs to T. The number of possible large-prime choices in v is at most two. In the model fix T, use x≤n/T and log x≫Z, and note that T/s has log-base-n exponent 1/2+O(σ)+o(1). A prime of this complementary subset bounded below in exponent restricts its reciprocal sum to O_K(σ)+o(1). These estimates and the small-factor and high-count estimates leave K<ω(T)≤H for arbitrarily prescribed fixed K, where σ is chosen after K and H after σ.

There is a further exact sign when v=pqS contains two primes above n^(2/5). No divisor in the central support contains both primes or neither, since S<n^(1/5). On exchanging p and q, the term with s|S on one side matches S/s on the other with the same W and relative sign μ(S). Thus for odd ω(S) the entire giant-prime component is zero at that v. For even ω(S) one copy counted twice is the correct multiplicity. This is a pointwise identity of the actual sum. It does not permit erasing those rows from the continuous T comparison without a separate estimate of their model contribution.

On this two-large-prime sector the continuous comparison can in fact be symmetrized too. For T=qS there is a unique q>n^(2/5), S<n^(1/5), and only s|S can contribute in (9). In the comparison integrate in x for the prime p and sum over the remaining prime q. Under ordinary RH replace the latter sum by integration in y against dy/log y. This yields, up to O_{ε,σ}(n^(0.85+σ/2+ε)), the following **ordered** comparison:

    (𝔖(n)/(2Z²)) Σ_{S, (S,n)=1} μ²(S) h(S) (1+μ(S))
       ∫∫_{n^(2/5)<x<y, x y S in the retained interval}
          log(xyS) [Σ_{s|S}μ(s) W(log(xs)/log(xyS))] dx dy/(log x log y).       (11)

Indeed h(q)=1+O(n^(−2/5)). Restoring this factor costs O(n^(3/5+ε)) by the elementary integral over xyS≤n and the divisor bound on S. For fixed S,x,s the q cutoff has prefixes at most n/(Sx); the log and W weights have total variation O_σ(log^C n). The RH prime-count error on that row is O_{ε,σ}(n^ε√(n/(Sx))). Primes q dividing nS cost only logarithmically many terms per row. Sum over s|S, S≤n^(1/5), and integrate x≤n^(1/2+σ). The total prime-count error is at most n^(1/2+ε) times O(n^(1/10)) times O(n^(1/4+σ/2)). The restrictions on xyS are symmetric. In the resulting double integral swap x and y, and replace s by S/s in the swapped half. Symmetry of W gives exactly the factor 1+μ(S). The diagonal of this integral has measure zero. On the discrete side p=q was already excluded by squarefreeness. Thus all two-large-prime rows with odd ω(S) can be removed from the **actual-minus-comparison** sum as a group with power-saving error, even without fixing their number of prime factors. For even ω(S) the remaining ordered comparison in (11) must still be compared with true prime triples satisfying m+Spq=n.

## Finite checks and reproduction

At n=1048576 the polynomial divisor enumeration and a separate factor-subset enumeration agreed to 1.34×10⁻¹⁵. The original genuine and control ratios were −0.30489161, +1 and −1. For the narrow kernel at σ=1/32 the four-factor and six-factor sharp J columns both vanished exactly, including 12,421 and 34 nonzero-left rows respectively. The 1,588 five-factor rows had signed normalized mass 0.967107 for Gσ and 1.008311 for J. These finite tests use a left prime cutoff of 3 in the auxiliary profiles. The original issue detector in each test uses its actual cube-root cutoff.

A separate integer experiment uses the literal exponent windows of (7). On two even targets, 448091897706415976133128623784828681414640 and 448076620032589968125494529146554404075606, the true prime partner was 2¹²⁷−1. Enumerating all divisors of its reflected squarefree partner gave respectively one marked central divisor below and one above the square root, both with Möbius sign +1. The script checks this prime by Lucas-Lehmer and checks all the smaller primes by trial division. The power comparisons for the windows are exact. The seven-factor variant tests that an odd complete symmetric sum can have a nonzero marked subsum.

For the giant-prime family at σ=1/32, direct divisors and the (p,T,s) enumeration reproduced the same signed sums. With 256 midpoint panels per T,s the normalized actual-minus-comparison estimates at n=1006 and 8192 were +0.030750 and −0.029382. The quadrature error bounds were respectively 0.001917 and 0.003055 before floating-point roundoff. For each integration interval [l,r], log(Tx)/log x decreases and W(log(sx)/log(Tx)) has variation at most two. The product has variation at most 3(1+log T/log l), giving the displayed quadrature error after multiplication by interval length divided by the number of panels. At 1048576 the actual +0.163486 came from positive terms +0.209378 and negative terms −0.045892. Its finite comparison was +0.167582, while the coefficient of the **asymptotic** comparison in (10) was approximately −0.062575. At the same n, the two-large-prime pairing canceled 675 odd-remainder rows pointwise within rounding tolerance, with total absolute size 0.040782 before pairing. Their finite continuous comparison was 0.0000061 in the same units. All six original detector replays kept the same factorization weights in B and U, returning exact opposite control signs. None is a machine proof of the issue.

The five reproducible computation listings follow. From the repository root the first command extracts them to a new temporary directory; the remaining commands use the same shell.

```bash
b012_replay_dir=$(mktemp -d)
python3 - "$b012_replay_dir" <<'PY'
import re, sys
from pathlib import Path
note = Path("attack/audit/B012_MIDPOINT_DIVISOR_TEST.md").read_text()
for name, body in re.findall(r"^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^\x60\x60\x60$", note, re.M | re.S):
    (Path(sys.argv[1]) / name).write_text(body)
PY
python3 "$b012_replay_dir/b012_triprime_certificate.py" 6
python3 "$b012_replay_dir/b012_midpoint.py" --triples 4096 30030 65536 131074 510510 1048576
python3 "$b012_replay_dir/b012_narrow_kernel.py" --width 0.03125 4096 65536 131074 510510 1048576
python3 "$b012_replay_dir/b012_narrow_kernel.py" --width 0.125 65536 131074 1048576
python3 "$b012_replay_dir/b012_tagged_midpoint.py"
python3 "$b012_replay_dir/b012_tagged_midpoint.py" --even
python3 "$b012_replay_dir/b012_giant_prime_rows.py" --panels 256 1006 8192 1048576
```

<details>
<summary>b012_triprime_certificate.py</summary>

#### b012_triprime_certificate.py

```python
"""Rational upper bound for the positive three-prime angular integral."""
from fractions import Fraction as F
from math import comb
from sys import argv

ONE={(0,0):F(1)}
X={(1,0):F(1)}
Y={(0,1):F(1)}
def add(*parts):
    out={}
    for p in parts:
        for k,c in p.items(): out[k]=out.get(k,0)+c
    return {k:v for k,v in out.items() if v}
def scale(p,c): return {k:v*c for k,v in p.items() if v*c}
def mul(p,q):
    out={}
    for (i,j),c in p.items():
        for (k,l),e in q.items(): out[i+k,j+l]=out.get((i+k,j+l),0)+c*e
    return {k:v for k,v in out.items() if v}
def coef(p,x):
    out={}
    for v in reversed(p): out=add(mul(out,x),scale(ONE,v))
    return out
def k(x):
    y=add(ONE,scale(x,-2)); y=mul(y,y)
    P=coef([1,F(1,2),-27,59,-34],y)
    return mul(add(ONE,scale(y,-1)),mul(P,P))
def values(p,x,y):
    return sum(c*x**i*y**j for (i,j),c in p.items())
def bern(p):
    n=max(i for i,j in p); m=max(j for i,j in p)
    D=2**56
    mat=[[0]*(m+1) for _ in range(n+1)]
    for i in range(n+1):
        for j in range(m+1):
            v=sum(c*F(comb(i,a),comb(n,a))*F(comb(j,b),comb(m,b)) for (a,b),c in p.items() if a<=i and b<=j)
            mat[i][j]=-((-v*D).__floor__())
    return mat
def split1(v):
    left=[v[0]];right=[v[-1]]
    while len(v)>1:
        v=[(a+b+1)//2 for a,b in zip(v,v[1:])]
        left.append(v[0]);right.append(v[-1])
    return left,right[::-1]
def split(mat):
    top,bottom=zip(*(split1(row) for row in mat))
    def along_x(rows):
        l,r=zip(*(split1(col) for col in zip(*rows)))
        return list(zip(*l)),list(zip(*r))
    return (*along_x(top),*along_x(bottom))
def make(region):
    if region==0:
        s=scale(X,F(1,2));r=scale(Y,F(1,2));rp=add(ONE,scale(r,-1))
        c=k(X); acc={}; z=ONE
        for j in range(2,19):
            h={}
            for i in range(1,j):
                t=ONE
                for _ in range(i-1): t=mul(t,r)
                for _ in range(j-i-1): t=mul(t,rp)
                h=add(h,scale(t,comb(j,i)))
            acc=add(acc,scale(mul(z,h),-c.get((j,0),0)));z=mul(z,s)
        return acc
    a=scale(X,F(1,4)) if region==1 else add(scale(ONE,F(1,4)),scale(X,F(1,12)))
    width=scale(a,F(1,2)) if region==1 else scale(add(ONE,scale(a,-3)),F(1,2))
    b=add(scale(ONE,F(1,2)),scale(a,-1),mul(width,Y)) if region==1 else add(a,mul(width,Y))
    c=add(ONE,scale(a,-1),scale(b,-1))
    return add(k(a),k(b),k(c),scale(ONE,-2))
def multiplier(zone,l,r,b,t):
    if zone==0: return r/(4*(2-r))
    amin=F(1,4)*l if zone==1 else F(1,4)+l/12
    pairs=[]
    for x in (l,r):
        a=x/4 if zone==1 else F(1,4)+x/12
        for y in (b,t):
            h=F(1,2)-a+a*y/2 if zone==1 else a+(1-3*a)*y/2
            pairs.append((h,1-a-h))
    den=min(p[0] for p in pairs)*min(p[1] for p in pairs)
    return 1/(8*den) if zone==1 else (1-3*amin)/(24*amin*den)
def total(zone,mat,level,i=0,j=0,den=1):
    if not level:
        m=sum(max(v,0) for row in mat for v in row)
        return F(m,2**56*len(mat)*len(mat[0])*den**2)*multiplier(zone,F(i,den),F(i+1,den),F(j,den),F(j+1,den))
    out=F(0)
    for z,sub in enumerate(split(mat)):
        out+=total(zone,sub,level-1,2*i+z%2,2*j+z//2,den*2)
    return out
if __name__=='__main__':
    depth=int(argv[1]) if len(argv)>1 else 4
    bounds=[total(j,bern(make(j)),depth) for j in range(3)]
    print('ceilings in millionths',[-(-x*10**6).__floor__() for x in bounds])
    print('sum < 0.12:',sum(bounds)<F(12,100))
```

</details>

<details>
<summary>b012_midpoint.py</summary>

#### b012_midpoint.py

```python
"""Numerical identities for the squarefree midpoint divisor weight on one even target."""
from argparse import ArgumentParser
from math import gcd, fsum, log, prod, isqrt
import json
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def polynomial(x):
    y=x*x
    return 1+y*(.5+y*(-27+y*(59-34*y)))

def phi(x):
    # Cancellation at x=0 is below the precision of these finite comparisons.
    return 1-(1-x*x)*polynomial(x)**2

def factors(v,sp):
    out=[]
    while v>1:
        p=sp[v]; v//=p
        if v%p==0: return None
        out.append(p)
    return out

def experiment(n,triples=False):
    sp=least_factors(max(n,100000))
    Z=log(n); tiny=3; W=int(n**.425)
    lam,kinds,controls=arrays(n)
    L=[0.]*n; C=[0.]*n; G=[0.]*n; nums=[0]*n
    high=[False]*n; simple=[False]*n; old=[0.]*n
    logs=[log(max(v,1)) for v in range(n)]
    largest_error=0.
    # First computation uses the cutoff at the exact square root of v.
    mu=[0]*n; mu[1]=1
    for d in range(2,n):
        p=sp[d]
        if d//p%p: mu[d]=-mu[d//p]
    for d in range(1,isqrt(n-1)+1):
        if mu[d]:
            for v in range(max(2,d*d),n,d):
                if mu[v] and gcd(v,n)==1:
                    G[v]+=mu[d]*phi(1-2*logs[d]/logs[v])
    for v in range(2,n):
        if not mu[v] or gcd(v,n)>1: continue
        fs=factors(v,sp); k=len(fs)
        nums[v]=k
        if k==1 and v>tiny: L[v]=logs[v]/Z
        if k==2 and fs[0]>tiny:
            x=(logs[fs[1]]-logs[fs[0]])/logs[v]
            C[v]=logs[v]/Z*(1-x*x)*polynomial(x)**2
        largest=fs[-1]; T=v//largest
        ds={1:1}
        for p in fs[:-1]: ds.update({d*p:-sign for d,sign in list(ds.items())})
        if largest>T:
            high[v]=True
            second=fsum(sign*phi(1-2*logs[d]/logs[v]) for d,sign in ds.items())
            if T>W and len(fs)>=3 and largest>W and fs[0]>tiny and sp[T]*W>=T and max(fs[:-1])<=W:
                simple[v]=True
                old[v]=-mu[T]*logs[largest]/Z
        else:
            ds.update({d*largest:-sign for d,sign in list(ds.items())})
            second=fsum(sign*phi(abs(1-2*logs[d]/logs[v])) for d,sign in ds.items() if d*d<=v)
        largest_error=max(largest_error,abs(second-G[v]))
        if k==1: assert abs(G[v]-1)<1e-10
        if k==2 and fs[0]>tiny: assert abs(C[v]-logs[v]/Z*G[v])<1e-9
        G[v]*=logs[v]/Z
    assert largest_error<1e-8
    if triples:
        for v in range(2,n):
            if nums[v]==3 and sp[v]>tiny: C[v]=max(0.,G[v])
    A=[7*(l-c)-int(kind==-1) for l,c,kind in zip(L,C,kinds)]
    def conv(a,b): return fsum(a[n-v]*b[v] for v in range(1,n))
    S=[int(k==-1) for k in kinds]
    pp=fsum(lam[n-m] for m in range(2,n) if kinds[m]==1)
    ss=conv(S,lam)
    R=[g-l-c for g,l,c in zip(G,L,C)]
    corr=conv(A,G); rem=conv(A,R)
    identity=7*(conv(L,L)-conv(C,C))-conv(S,L)-conv(S,C)
    assert abs(corr-rem-identity)<1e-8*n
    # Exact finite loss from using the original prime cutoff at n^(1/3).
    prime_overhang=fsum(7*L[m]*L[n-m] for m in range(2,n) if L[m] and kinds[m]!=1)
    missed=ss/Z-conv(S,L)
    assert (7*pp-ss)/Z >= identity-missed-prime_overhang-1e-8*n
    singular=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,len(sp)) if sp[p]==p)
    unit=singular*n/(Z*Z)
    cells={}
    for v in range(2,n):
        if nums[v]>=3 and A[n-v] and R[v]:
            key=(str(nums[v]),'high' if high[v] else 'low')
            cells[key]=cells.get(key,0.)+A[n-v]*R[v]/unit
    triple_rows=[v for v in range(2,n) if nums[v]==3 and sp[v]>tiny and L[n-v]]
    removed_triples=fsum(7*L[n-v]*max(G[v],0) for v in triple_rows)/unit
    if triples: assert all(R[v]<=1e-12 for v in triple_rows)
    prime_rows=[v for v in range(2,n) if simple[v] and L[n-v] and kinds[n-v]==1]
    def posneg(seq):
        vals=[7*L[n-v]*seq[v]/unit for v in prime_rows]
        return [fsum(max(w,0) for w in vals),fsum(min(w,0) for w in vals)]
    return dict(n=n,triples=triples,positive_triprime_before=removed_triples,issue=[(ss-pp)/(ss+pp),*controls],mu_replay_error=largest_error,
                actual=(7*pp-ss)/(Z*unit),model=fsum(A)*singular/(Z*unit),
                kernel=corr/unit,remainder=rem/unit,reflection=identity/unit,
                by_cell={'_'.join(k):v for k,v in cells.items()},simple_hits=len(prime_rows),
                prior_parts=posneg(old),new_parts=posneg(R))

def exact_shape(ws):
    # Positive integer log coordinates provide an exact rational polynomial check.
    total=sum(ws); signed={0:1}
    for a in ws:
        new=signed.copy()
        for k,v in signed.items(): new[k+a]=new.get(k+a,0)-v
        signed=new
    def numerator(j):
        x=total-2*j
        # 2 total^8 times P(x/total)
        P=2*total**8+total**6*x*x-54*total**4*x**4+118*total**2*x**6-68*x**8
        return 4*total**18-(total**2-x**2)*P**2
    low=sum(v*numerator(j) for j,v in signed.items() if 2*j<=total)
    full=sum(v*numerator(j) for j,v in signed.items())
    if len(ws)%2==0: assert full==2*low
    if len(ws)>18: assert full==0
    return low
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('targets',type=int,nargs='+')
    parser.add_argument('--triples',action='store_true')
    args=parser.parse_args()
    assert exact_shape(list(range(1,21)))==0
    assert exact_shape(list(range(1,19)))!=0
    assert exact_shape(list(range(1,20))+[1000])==0
    assert exact_shape(list(range(1,21))+[1000])==0
    for n in args.targets: print(json.dumps(experiment(n,args.triples)),flush=True)
```

</details>

<details>
<summary>b012_narrow_kernel.py</summary>

#### b012_narrow_kernel.py

```python
"""Test the narrow transition and its sharp subset counts at a fixed target."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from math import comb, fsum, gcd, log, prod
from sys import path
path.insert(0, "attack/src")
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def step(z):
    if z <= 0: return 0
    if z >= 1: return 1
    return sum((-1)**j * comb(5,j) * z**(6+j)/(6+j) for j in range(6))*2772

def components(t,s):
    flat = step((.5-t)/s)
    slope = -t*(1-step((t-s/2)/(s/2))) if 0<=t<s else 0.
    return flat, slope

def prime_factors(v,sp):
    fs=[]
    while v>1:
        p=sp[v]; v//=p
        if v%p==0: return []
        fs.append(p)
    return fs

def subsets(fs):
    ds={1:1}
    for p in fs: ds.update({d*p:-sign for d,sign in list(ds.items())})
    return ds

def run(n,width):
    sp=least_factors(n); Z=log(n)
    lam,kinds,controls=arrays(n)
    primes=[0.]*n; composite=[0.]*n
    labels=[0]*n; hard=[0]*n; gs=[0.]*n; slopes=[0.]*n
    for v in range(2,n):
        if gcd(v,n)>1: continue
        fs=prime_factors(v,sp)
        if not fs: continue
        lv=log(v)
        k=len(fs); labels[v]=k; ds=subsets(fs)
        hard[v]=sum(sign for d,sign in ds.items() if d*d<v)
        terms=[(sign,*components(log(d)/lv,width)) for d,sign in ds.items() if d*d<v]
        slope=fsum(w*b for w,a,b in terms)
        G=fsum(w*(a+b) for w,a,b in terms)
        gs[v]=lv/Z*G; slopes[v]=lv/Z*slope
        assert fs[0]<=v**width or slope==0.
        assert k%2 or hard[v]==0
        if k>=2 and fs[-1]**2>v: assert hard[v]==0
        if k==3: assert hard[v]==(-2 if fs[-1]**2<v else 0)
        if k==5 and fs[-1]**2<v:
            E=sum((p*q)**2>v for i,p in enumerate(fs) for q in fs[i+1:])
            assert E<=4 and hard[v]==6-2*E
        if k==1 and v>3:
            primes[v]=lv/Z
            assert abs(G-1)<1e-9
        if k==2 and fs[0]>3:
            a,b=components(log(fs[0])/lv,width)
            composite[v]=(1-a-b)*lv/Z
            assert abs(composite[v]-gs[v])<1e-9 and composite[v]>=-1e-10
    A=[7*(l-c)-int(s==-1) for l,c,s in zip(primes,composite,kinds)]
    scale=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,n) if sp[p]==p)*n/Z**2
    rows=defaultdict(lambda:[0,0.,0.])
    for v in range(2,n):
        k=labels[v]
        if k>=3 and A[n-v]:
            pair=rows[k]
            pair[0]+=1
            pair[1]+=A[n-v]*gs[v]/scale
            pair[2]+=A[n-v]*log(v)/Z*hard[v]/scale
    P=fsum(lam[n-i] for i,k in enumerate(kinds) if k==1)
    S=fsum(lam[n-i] for i,k in enumerate(kinds) if k==-1)
    def con(x,y): return fsum(x[n-i]*y[i] for i in range(1,n))/scale
    semi=[int(k==-1) for k in kinds]
    residual=[g-l-c for g,l,c in zip(gs,primes,composite)]
    reflection=7*(con(primes,primes)-con(composite,composite))-con(semi,primes)-con(semi,composite)
    assert abs(con(A,gs)-con(A,residual)-reflection)<1e-7
    print(n,width,'ratios',[(S-P)/(S+P),*controls],'flat',con(A,gs)-con(A,slopes),'slope',con(A,slopes),'rows',dict(rows),flush=True)

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('n',type=int,nargs='+');p.add_argument('--width',type=float,default=1/32);args=p.parse_args()
    assert abs(step(F(1,2))-F(1,2))<1e-12
    for n in args.n: run(n,args.width)
```

</details>

<details>
<summary>b012_tagged_midpoint.py</summary>

#### b012_tagged_midpoint.py

```python
"""Exact arithmetic for the two exponent windows and genuine reflected examples."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod,log

def isprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def primefrom(p,excluded=()):
    p=int(p)|1
    while p in excluded or not isprime(p): p+=2
    return p
def ll(q):
    assert isprime(q)
    m=2**q-1;x=4
    for j in range(q-2): x=(x*x-2)%m
    return x==0
def window(n,p,u,v): # bounds in hundred-thousandths
    a,b=F(u,100000),F(v,100000)
    return pow(p,a.denominator)>=pow(n,a.numerator) and pow(p,b.denominator)<=pow(n,b.numerator)

h=F(1,100000); u=2500*h; w=8030*h; D=F(1,4000); s=F(1,20000)
q2=u+2*h;q3=w+2*h
assert 40*D<q2<F(1,20)-7*D and F(1,10)+12*D-q2<q3<F(1,10)-4*D-3*q2/5
assert F(1,2)+s-u-w < F(1,2)+D-q2-q3
boxes=[(i*u+j*w,i*(u+h)+j*(w+h)) for i in range(1,22) for j in range(1,8)]
assert max(b for a,b in boxes if a<=F(1,2)+2*s)==F(49631,100000)
assert min(a for a,b in boxes if a>F(1,2)+2*s)==F(1003,2000)
assert ll(127)
m=2**127-1
from sys import argv
for side in [-1,1]:
    N=11**40*99//100
    q=primefrom(int(N**float(w))+1)
    # Try actual primes in the two windows, then realize two nearby products.
    for p3 in range(q,q+12,2):
        if not isprime(p3): continue
        V=N-m
        nominal=isqrt(V)
        dgoal=nominal*(10000+side*3)//10000
        r=primefrom(isqrt(dgoal//(11*p3)))
        r2=primefrom(dgoal//(11*p3*r),[r])
        d=11*p3*r*r2
        egoal=V//d
        t=primefrom(round(egoal**(1/3)))
        t2=primefrom(t+14,[r,r2,t])
        t3=primefrom(egoal//(t*t2),[r,r2,t,t2])
        tail=[t,t2,t3]
        if '--even' in argv:
            t=primefrom(isqrt(isqrt(egoal)))
            t2=primefrom(t+12)
            t3=primefrom(t2+12)
            t4=primefrom(egoal//(t*t2*t3),[t,t2,t3])
            tail=[t,t2,t3,t4]
        e=prod(tail); v=d*e;n=m+v
        if not window(n,11,2500,2501) or not window(n,p3,8030,8031): continue
        fs=[11,p3,r,r2,*tail]
        assert len(set(fs))==len(fs) and gcd(v,m)==1 and m**3>n
        assert (d<e)==(side==-1)
        assert d**20000>=v**9999 and d**20000<=v**10001
        exact=tagged=0; tagged_divs=[]
        assert v*100**20000<102**20000
        near_lo=v**9999;near_hi=v**10001
        for k in range(len(fs)+1):
            for S in combinations(fs,k):
                j=prod(S)
                if j*j*102**2<v*100**2 or j*j*100**2>v*102**2: continue
                if not near_lo<=j**20000<=near_hi: continue
                exact+=(-1)**k
                if 11 in S and p3 in S:
                    tagged+=(-1)**k;tagged_divs.append(j)
        assert (len(fs)%2==0 or exact==0) and d in tagged_divs
        print('side',side,'n',n,'m',m,'factorization',fs,'near divisors',tagged_divs,'tagged sign sum',tagged,flush=True)
        break
    else: raise ValueError('no tagged prime in test window')
```

</details>

<details>
<summary>b012_giant_prime_rows.py</summary>

#### b012_giant_prime_rows.py

```python
"""Rebuild the central divisor sum by its unique large prime and measure a continuous comparison."""
from argparse import ArgumentParser
from math import gcd, log, prod, isqrt
from sys import path
from b012_narrow_kernel import prime_factors, subsets, step
path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,sig,panels):
    sp=least_factors(n); Z=log(n)
    lam,kinds,controls=arrays(n)
    singular=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,n) if sp[p]==p)
    unit=singular*n/Z**2
    def W(t): return 1-step((.5-min(t,1-t))/sig)
    odd_double_rows=0;odd_double_pieces=0.; odd_double_model=0.
    direct=0.; pos=0.; neg=0.; center=0.; hits=0; quadrature_bound=0.
    for v in range(3,n-1,2):
        m=n-v
        if sp[m]!=m or m<=3 or gcd(n,v)!=1: continue
        fs=prime_factors(v,sp)
        if not fs: continue
        both=sum(p**5>n**2 for p in fs)==2 and len(fs)%2==1
        drift=0.; pieces=0.
        for d,sgn in subsets(fs).items():
            if any(p**5>n**2 and d%p==0 for p in fs):
                val=-sgn*W(log(d)/log(v))*log(m)*log(v)/(2*Z**2)
                direct+=val; drift+=val; pieces+=abs(val)
        if both:
            assert abs(drift)<1e-10*max(1,pieces)
            if pieces>1e-10: odd_double_rows+=1;odd_double_pieces+=pieces
    for T in range(1,n):
        if (n-3)/T<=n**.4: break
        if gcd(T,n)!=1: continue
        fs=prime_factors(T,sp)
        if not fs and T>1: continue
        ds=subsets(fs)
        h=prod((p-1)/(p-2) for p in fs)
        for s,sign in ds.items():
            #  |log(s*x)/log(T*x)−1/2|<=sig is an interval in x.
            a,b=.5-sig,.5+sig
            lo=max(n**.4,(T**a/s)**(1/(1-a)))
            hi=min((n-3)/T,(T**b/s)**(1/(1-b)))
            if hi<=lo: continue
            def term(x):
                v=x*T
                return log(v)*W(log(s*x)/log(v))/(2*Z**2)
            for p in range(int(lo)+1,min(n,int(hi)+1)):
                m=n-p*T
                if sp[p]!=p or sp[m]!=m or m<=3 or gcd(p,n*T)!=1: continue
                val=sign*log(m)*term(p)
                pos+=max(val,0); neg+=min(val,0)
                if val: hits+=1
            quadrature_bound+=3*h*(hi-lo)*(1+log(T)/log(lo))/(2*n*panels)
            model_row=sign*singular*h*(hi-lo)/panels*sum(term(x)/log(x) for x in (lo+(j+.5)*(hi-lo)/panels for j in range(panels)))
            center+=model_row
            if len(fs)%2==0 and any(q**5>n**2 for q in fs): odd_double_model+=model_row
    assert abs(direct-pos-neg)<1e-7*n
    P=sum(lam[n-j] for j,k in enumerate(kinds) if k==1)
    S=sum(lam[n-j] for j,k in enumerate(kinds) if k==-1)
    limit=-sum(W(.5-sig+(j+.5)*2*sig/1000)/(.5-sig+(j+.5)*2*sig/1000)**2 for j in range(1000))*sig/1000
    print(n,sig,panels,'hits',hits,'sum/parts',direct/unit,pos/unit,neg/unit,'center',center/unit,'actual-center',(direct-center)/unit,'quadrature_bound',quadrature_bound,'limit',limit,'odd_two_large',odd_double_rows,odd_double_pieces/unit,odd_double_model/unit,'controls',(S-P)/(S+P),controls,flush=True)
if __name__=='__main__':
    a=ArgumentParser();a.add_argument('targets',nargs='+',type=int);a.add_argument('--width',default=1/32,type=float);a.add_argument('--panels',default=32,type=int);args=a.parse_args()
    for n in args.targets:run(n,args.width,args.panels)
```

</details>
