# A divisor identity at the actual Goldbach reflection

Issue 9 asks for one fixed c>0 and B≤(1−c)U at every required even n. Here P and S denote the prime and semiprime masses with weight Λ(n−m) counted once on 1<m<n, (m,n)=1, P⁻(m)³>n. Thus U=P+S, B=S−P, and 7P−S≥0 would give c=1/4. This note gives a conditional pointwise reduction on paper. The signed estimate at the end remains unproved. [Detector](B012_BILINEAR_PARITY_ATTACK.md)

## Divisor tests on the reflected cofactor

Let A be either of the two unweighted indicators on this support or their linear combination D=7Aₚ−Aₛ. We may also restrict A to any left prefix m≤ξ. Set Y=⌊n^(1/3)⌋, V=n^(1/20), and let q run through (q,n)=1, 1≤q<n/Y. Define

    Jq(A) = Σ_{d>Y, qd<n} Λ(d) A(n−qd),
    Hq(A) = 𝔖(n) h(q)/q · Σ_{m<n−qY} A(m),
    s(n)=n/φ(n),   K(n)=∏_{p∤n}(1−1/(p−1)²),   𝔖(n)=s(n)K(n),
    h(q)=∏_{p|q}(p−1)/(p−2),   C(k)=Σ_{p∤k}log p/(p−1)²   (k even).

There is no smooth-density approximation to the left prefix inside H. The right variables count each prime power divisor d with its own Λ(d). The q=1 term of J differs from the requested margin by O(Y log n) for D.

Under Dirichlet ERH, for some absolute δ>0 and all large even n,

    Σ_{u≤V, (u,n)=1} sup_ξ |Σ_{u|q} (Jq−Hq)(A 1_{m≤ξ})| ≪ n^(1−δ).       (1)

The arithmetic property used on the right is Σ_{d|v}Λ(d)=log v for every integer v. The original controls fail this identity even on the same target. At n=64, the positive control vanishes at reflected d=3 because 61 is prime. The negative control vanishes at d=29 because 35=5·7. Both left inputs pass the support mask. The identity at 1 forces any candidate right coefficient to vanish there, and at either prime forces its value to equal the logarithm. The issue ratios of the controls remain exactly +1 and −1.

To prove (1), sum Jq over q divisible by u and put v=(n−m)/u. The result is exactly

    Σ_{m≡n (u)} A(m) log((n−m)/u) − Σ_{d≤Y,(d,n)=1} Λ(d) Σ_{m≡n (ud)} A(m).    (2)

On the support, every small prime dividing ud is absent from m. For every reduced class mod ud the cumulative left mass equals the unrestricted cumulative mass divided by φ(ud), up to O(√n log^C n) under Dirichlet ERH. For primes this is the twisted prime number theorem. For semiprimes split the two prime variables into dyadic intervals, separate the product cutoff at a half-integer by Mellin inversion with logarithmic cost, and use the nonprincipal prime estimate in both factors. Divide the ordered count by two and restore half the squares. The square term is O(√n). The mask (m,n)=1 can be included in the characters by the principal character mod n. Since (ud,n)=1 this preserves nonprincipality. The estimates are uniform at both endpoints and apply to all three choices of A. Partial summation costs O(log n) in the first term of (2). The sum of these progression errors over u is O(VY√n log^C n). [Twisted estimates and product cutoff](B012_ROUGH_MAJOR_ARCS.md) · [Vaughan, §1](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

For each u, the small-divisor constant after extracting 1/φ(u) is

    Σ_{d≤Y,(d,n)=1} Λ(d)φ(u)/φ(ud)
      = log Y − γ + C_all − Σ_{p|n} p log p/(p−1)² − Σ_{p|u} log p/(p−1)²
        + O(Y^(−1/2) log^C n),

where C_all means the sum over **all** primes, including 2. Indeed φ(u)/φ(upᵏ) is 1/pᵏ at p|u and 1/φ(pᵏ) elsewhere. Start from Σ_{d≤Y}Λ(d)/d=log Y−γ+O(Y^(−1/2)log^C Y) under RH, obtained from the prime number theorem with its RH error by partial summation and the constant term of −ζ′/ζ at 1. The remaining series converge absolutely. Truncating the factors at p|nu costs O(log(nu)/Y) for the geometric prime-power tails. For the unrestricted correction split at p=√Y to obtain the displayed error.

For x=(n−m)/(uY)≥2, the sum of the proposed center over multiples of u has per-m weight

    𝔖(n)h(u)/u · Σ_{k<x,(k,n)=1} h(uk)/(h(u)k)
      = [log x + γ + Σ_{p|n} log p/(p−1) − C(nu)]/φ(u)
        + O_ε(n^ε x^(−1/2)/φ(u)).                                             (3)

To see this, expand h(uk)/h(u) as a sum over squarefree e|k, (e,nu)=1, with coefficient ∏_{p|e}1/(p−2). In the remaining harmonic sum impose coprimality to n by inclusion-exclusion. Replacing each harmonic number by its logarithm plus γ costs O((x/e)^(−1/2) τ(n) log^C n), also for omitted large divisors of n. The Euler series in e converges with a half-power to spare in this error bound. Its logarithmic moment divided by its mass is C(nu), since the probability of including p is 1/(p−1)². The leading constant follows prime by prime from (φ(u)/u)K(n)h(u)/K(nu)=1. The constants in (3) and the small-divisor sum add to log((n−m)/u). This uses p/(p−1)²=1/(p−1)+1/(p−1)².

Use (3) first on n−m≥n^(3/4), where x≥n^(11/30). The remaining endpoint band costs O(n^(3/4+ε)) per u even with absolute values. There the actual log is O(log n), the small-divisor sum is O(log^C n) and the reciprocal center is O(log^C n) by its positive Euler factors. These estimates and VY√n=n^(53/60) prove (1), for example with δ=1/25 after allowing sufficiently small ε. The same bound holds for each of the positive indicators separately.

## Removing small cofactor factors at a fixed power

For every fixed tolerance η>0 there is a fixed κ>0 such that, under the same assumption, uniformly in n and the prefix,

    |Σ_{P⁻(q)>n^κ} (Jq−Hq)(A)| ≤ η 𝔖(n)n/log n                              (4)

for all large n, with q=1 included. Here κ may depend on η. Absolute values are placed **after** the signed sum. The bound concerns the total over the surviving q, including the q=1 term that we need to isolate.

Here is a positive-weight proof that does not need a sieve asymptotic for a harmonic sequence with an atom at 1. Write z=n^κ. Partition the odd primes up to z not dividing n into bands (z^(2^(−i−1)),z^(2^(−i))], stopping below 3. At a given q let k_i count its distinct prime factors in band i. Choose an even r and r_i=r+2i. The alternating binomial sums through degrees r_i and r_i−1 bound 1_{k_i=0} from above and below. Call the upper one U_i, and their nonnegative difference E_i=binom(k_i,r_i). Then

    ∏U_i − Σ_i E_i ∏_{j≠i}U_j ≤ 1_{P⁻(q)>z} ≤ ∏U_i .

This follows by telescoping against the product of the exact indicators. Both outer polynomials are linear combinations of 1_{u|q} with u≤z^(2r+4) and coefficients bounded by 1 plus the number of bands. Fix κ=1/[20(2r+4)], so (1) transfers their weighted sums from J to H with power-saving error for the positive indicators.

To bound the width of this sandwich on H, replace its prefix mass by Σ|A|≪n/log n and use q^(−1)≤e q^(−1−t) for q≤n, t=1/log n. Extend to all positive q coprime to n. Under the normalized Euler weights h(q)/q^(1+t) the events p|q are independent with probability h(p)/(p^(1+t)−1+h(p)). Each band has total probability sum ≤C by Mertens' estimate, and its probability v_i of no hit is bounded below uniformly. Hence the expectation of E_i is at most C^(r_i)/r_i!, and the expectation of U_i is at most v_i+E[E_i]. Independence bounds the total sandwich width by the Euler mass times ∏v_i times O(b exp b), with b=Σ_i C^(r_i)/(v_i r_i!). The first two factors combine to the Euler product over p>z only, at most O(1+1/κ). For p up to n use Mertens, and beyond n partial summation of the prime counting upper bound gives a bounded tail at t=1/log n. Choosing r large makes (1+1/κ)b exp b arbitrarily small. Apply the result to Aₚ and Aₛ before taking their signed combination. This is a pointwise-in-n use of the genuine identity (2). [Classical combinatorial sieve inequalities](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## Which reflected composites still need a signed estimate

Across all q the weight of powers d=pᵃ>Y with a≥2 is O(n Y^(−1/2)log^C n). Indeed there are O(√T log T) such integers through T, each contributing O((n/d)log n). Hence in the remaining J terms d may be taken prime at this cost. For fixed q the absolute prime contribution satisfies

    |Jq| ≤ C 𝔖(n)h(q) (n/q)/log n .                                            (5)

For any upper endpoint Y≤X≤n/q, sieve d and n−qd over d≤X. Every retained d is a prime above Y and n−qd has no prime factor ≤n^(1/3). Sieve to a sufficiently small fixed power of X. At p∤nq there are two forbidden residues, at p|nq there is one. The dimension-two Selberg upper bound gives O(𝔖(n)h(q)X/log² X) hits. Multiplication by log n gives (5), also with X instead of n/q since X≥Y. The same bound holds for |Hq| at the full endpoint by the ordinary upper bound for rough m. [Upper sieve and uniform local factors](B012_ROUGH_LOCAL_WINDOWS.md) · [Selberg upper bound, Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Squareful q with P⁻(q)>z cost o(𝔖(n)n/log n) by (5) and Σ_{p>z}p⁻²≪1/z. For squarefree rough q with at least L prime factors use 1_{ω(q)≥L}≤2^(ω(q)−L). Their total normalized absolute cost is O(2^(−L)κ^(−2)), by expanding ∏_{z<p≤n}(1+2h(p)/p). Choose L after κ for the desired tolerance. This reduces the surviving q to products of a bounded number of distinct large primes. Merely knowing this number is bounded gives no sign.

There is also a uniform saving at comparable factor sizes. For any nontrivial divisor v of a surviving q write q=vb. Delete terms where d and v differ by a factor between n^(−ε) and n^ε. In H interpret d as the real number (n−m)/q and keep its actual m. Each dyadic ratio T≤d/v<2T costs O_κ(𝔖(n)n/log² n) absolutely for J and H. Indeed v≤√(n/(Tb)). In J use (5) with X=min(2Tv,n/(vb)); empty boxes with X≤Y do not contribute. For H the permitted m occupy an interval of length at most 2Tv²b, and an upper sieve gives O(Tv²b/log n) rough m since a nonempty ratio box has 2Tv>Y. Multiply by h(q)/q. Both estimates are O(𝔖(n)h(b)h(v)Tv/log n). The rough v≥z up to R=√(n/(Tb)) have weighted sum Σh(v)v≪_κ R²/log n by the upper sieve for ordinary rough integers. On these integers h(v)=O_κ(1). Finally Σ_{P⁻(b)>z, b≤n} h(b)/b≪_κ 1 by its Euler product. Summing the dyadic ratios costs O_κ((ε+1/log n)𝔖(n)n/log n). The same saving holds for comparable prime factors within q by (5) and the reciprocal prime sum in each dyadic ratio interval. Hence ε can be chosen after κ to discard these parts at any fixed tolerance. This argument controls absolute mass only in the specified narrow regions.

Let R be the discrepancy Σ(Jq−Hq) over q≥2 in the retained range, using the same cuts on both sides. Then, for any fixed tolerance, the preceding arguments give

    7P−S = 𝔖(n) Σ_m D(m) − R + O(η 𝔖(n)n/log n)                           (6)

for all sufficiently large even n under Dirichlet ERH, after choosing the cuts for the total tolerance. The first term is asymptotic to (7−log 2)𝔖(n)n/log n. On the full left support the prime density has coefficient 1, while the unordered rough semiprimes have coefficient log 2. The gcd mask does not change that leading term. What is needed in (6) is a **one-sided upper bound for R**, strictly below that main term by a fixed margin. A finite bridge would still be needed for a result stated at every target. [Left density](B012_ROUGH_MAJOR_ARCS.md)

Even exact small-u equations do not determine R. As a test of this inference alone, move any amount of a positive comparison sequence from q=1 to a single prime ℓ>V in range. Every test 1_{u|q} for u≤V has the same value on both positions. This comparison disregards qd=n−m. The genuine remaining estimate must exploit that relation or an equally strong arithmetic input.

## Removing all cofactors whose prime factors exceed n^(7/25)

A second reduction uses the same primes on the two sides of m+v=n. It removes an entire class of reflected composites without a signed estimate on that class. Fix α=7/25, B=2/3, Z=log n, and let Qα consist of q>1 with P⁻(q)>n^α and q<n/Y. The auxiliary profiles below carry the mask (m,n)=1 and vanish outside 1<m<n.

    L(m)=log m if m>Y is prime, zero otherwise,
    C(m)=Σ_{m=qd, q∈Qα, d>Y prime} log d,
    A(m)=7(L(m)−C(m))/Z − Aₛ(m).

A can include products of three primes outside the original detector. Only the auxiliary convolution uses A. The target P,S and their common weights retain their original definitions. Each distinct large prime divisor of m enters C at most once, and 0≤C(m)≤log m. Denote additive convolution evaluated at n by *. Reflection gives the exact identity

    A*(L+C) = 7(L*L−C*C)/Z − Aₛ*L − Aₛ*C.                                (7)

The mixed terms cancel with their actual weights by exchanging m and v. Since L≤Z Aₚ, equation (7) yields 7P−S ≥ A*(L+C) − (S−Aₛ*L). The latter loss is O(√n log² n) by counting small primes and proper powers on the reflected side. This one-sided step uses the nonnegativity of C*C and Aₛ*C. Both terms can instead be retained as explicit positive contributions.

The sum of J₁(A) and Jq(A) for q∈Qα agrees with A*(L+C) up to O(nY^(−1/2)log^C n) by the proper-power estimate above. Formulae (1) and (4) still hold for this A. For C, q can only be a prime or a product of two primes. Count the latter by ordered prime variables with half weight and a square correction. The product cutoff and logarithmic weights separate on each dyadic box as in the proof of (1). Three nonprincipal prime estimates multiply to O(√n log^C n) for three independent prime variables. For q=p² use the trivial O(R) bound on the p-variable of size R and the nonprincipal square-root bound on d, since R² times the d-scale is O(n) on a box intersecting the cutoff. If ud carries a prime p>n^α then u<p and left multiples of p may now be missing from the principal mean. For d≤Y these prime powers have exponent one, and removing the left multiples costs O(1+n/p) before multiplying by log p/φ(ud). Summing costs O(n^(1−α)log^C n/φ(u)) per u. Small primes below n^α still never divide a left argument. For (4) apply the positive sandwich separately to L/Z, C/Z and Aₛ; all have total O(n/log n). For (5) the left elements are all n^α-rough, enough for the same upper sieve with a fixed exponent. This verifies the required inputs for the auxiliary sequence.

The coefficient of n in Σ C is

    I = log(B/α) + (1/2) ∫_{α}^{B−α} log((B−s)/α) ds/s.

Indeed for each q the prime number theorem evaluates Σ_{Y<d<n/q}log d, and summing the errors costs o(n) since n/q≥Y. The lower cutoff costs O(Y · Q/log n)=O(n/log n) with Q=n/Y, by the upper bound for rough q. Prime divisors of n in these size ranges have negligible reciprocal weight. The reciprocal prime sum for q prime gives log(B/α); integrating the unordered two-prime sum gives the integral above, with negligible square correction. The local multiplier h(q)=1+o(1) in these ranges. Consequently ΣA∼[7(1−I)−log 2]n/log n and

    H₁(A)+Σ_{q∈Qα}Hq(A) ∼ (1+I)[7(1−I)−log 2] 𝔖(n)n/log n.                    (8)

For q≤Q/log²n, the missing prefix costs at most O(n/log²n) per unweighted mass. The remaining reciprocal sum of rough q is O_α(log log n/log n), by a dyadic upper sieve. These bounds justify replacing the moving prefixes in (8). Positivity here does not rely on numerical integration. With w=(B−α)/α=29/21, use log(1+x)≤x in the integral to get I≤log(50/21)+(w log w−w+1)/2<0.900. For example the inequalities log(50/21)<0.86751 and log(29/21)<0.32278 follow from the positive atanh series for log with its geometric tail. Thus 7(1−I)−log 2>0.006.

Choose the tolerance in (4) smaller than the constant in (8). The only discrepancy needing a signed upper bound in this reduction is

    Σ (Jq(A)−Hq(A)),   q≥2,   n^κ < P⁻(q) ≤ n^(7/25),   (q,n)=1.             (9)

Here κ is fixed after choosing the error, and q<n/Y. An upper bound below (8) by any fixed positive margin exceeding the tolerance would imply the desired strict domination for all sufficiently large n under Dirichlet ERH. The squareful, high-factor-count and close-factor regions can again be discarded at arbitrarily small total cost. The omission of q with all prime factors above n^(7/25) used the actual symmetric convolution (7); discarding those discrepancies by absolute size would lack justification.

At n=65536, in units 𝔖(n)n/log n, the two independent evaluations of (7) gave 3.292871, the center in (8) before replacing its prefixes by asymptotics gave 3.311172, and the actual 7P−S was 7.287280. At 510510 the corresponding values were 2.693390, 2.765780 and 7.030659. The genuine two-prime or three-prime cofactor profile at every argument was independently verified by ordinary factorization. The plus and minus original controls again gave +1 and −1.

### Why one nonnegative low-divisor filter leaves a deficit

Suppose one tries to eliminate *every* remaining cofactor using a single g(q)=Σ_{u|q,u≤V₀}λᵤ with g(1)=1 and g(q)≥0 for q≤Q. Put Y₀=n^β, Q=n/Y₀ and V₀=n^θ with fixed 0<θ≤1/2−β. The argument applies to any proposed real coefficients, including ones depending on n. For primes p>V₀ we have g(p)=1. For distinct coprime-to-n primes p,r in (√V₀,V₀] we have pr>V₀, pr≤Q, and g(pr)=g(p)+g(r)−1. Hence at most one prime in this interval has g(p)<1/2. Mertens' estimate gives

    Σ_{V₀^(1/2)<p≤Q,(p,n)=1} g(p)/p
       ≥ log((1−β)/θ) + (log 2)/2 − o(1) ≥ (3/2)log 2 − o(1) > 1.0397 − o(1).

For the genuine normalized composite profile built with g(q)log d, these prime q alone contribute this lower bound times n to its total before division by Z. To handle unrestricted sizes of the positive coefficients, use only the lower weights 1 and 1/2 in the indicated intervals, truncate q at Q/log²n, and use the uniform prime number theorem on d. The intervention of p|n is negligible since these primes exceed a fixed power of n. Thus replacing the entire composite profile by its reflection and using C*C≥0 cannot yield a positive principal coefficient by this filter and its first moment. This argument does not bound (9) for the genuine data. Retaining the positive C*C, using a signed cofactor comparison, or exploiting further matching constraints changes the question.


## A signed cofactor reduction that eliminates every prime q

Change the auxiliary parameters to β=1/20, Y=⌊n^β⌋, V=n^(11/25), W=n^(17/40), α=21/50 and B=1−β. Keep the cube-root cutoff in the **issue** indicators Aₚ and Aₛ. Define L,C,A as in (7), using primes above the new Y in L. Then the bound for (7) loses an additional O(n^(1/3)log n) from left primes between Y and the issue cutoff. This still leaves the original inequality intact up to a power-saving error. Formula (8) holds with the new B and α. Its constant is positive since I≤log(B/α)+(w log w−w+1)/2<0.833, with w=(B−α)/α; in particular 7(1−I)−log 2>0.47.

The divisor budget (1) for these parameters has total progression error O(n^0.99 log^C n). Every left entry is still Y-rough, but a prime p|u above Y may divide it. Replacing the principal mass with the full mass incurs, after summing, at most

    log^C n · Σ_{u≤V} φ(u)⁻¹ Σ_{p|u,p>Y} (1+n/p) ≪ n^(1−β)log^C n.

Indeed Σ_{p|u,u≤V}1/φ(u)≪log^C n/p for large p, by writing u=pᵏv. Every d≤Y is automatically coprime to a retained left entry. The other progression estimates still apply to prime products of at most three factors and the p² correction as above. In the endpoint band n−m<n^(3/4), replace the progression sums by their principal masses **first**, with the preceding global error. Each principal endpoint term is O(n^(3/4) log^C n/φ(u)), also for the center by its Euler product. The 1/φ(u) here matters for this larger V. Off that band x≥n^(3/4)/(VY)≥n^0.26, so (3) again gives a power saving after summing. This proves the analogue of (1) with some absolute power saving.

Fix z=n^κ with κ sufficiently small and call primes z<p≤n^α intermediate in the following formulas. Let t(q) be the product of the **distinct** intermediate primes dividing q and define

    g(q) = Σ_{u|t(q), u≤W} μ(u).

Then, at any prescribed fixed absolute tolerance η on the scale 𝔖(n)n/log n,

    |Σ_{P⁻(q)>z} g(q)(Jq(A)−Hq(A))| ≤ η 𝔖(n)n/log n.                       (10)

Use the sieve sandwich from (4) on primes up to z, this time with divisor support ≤n^(1/100). Its products with g have support ≤W n^(1/100)<V. Because the two prime sets are disjoint, a divisor in the product determines its two pieces uniquely. To justify the signed multiplier, majorize its modulus by b(q)=Σ_{u|t(q),u≤W}1. If U and U−D are the outer sieve bounds in (4), gU±bD bound the desired signed indicator on either side. Apply (1) to both polynomials for each positive input. On q≤n we have b(q)≤2^(1/κ). The width on H is bounded by this factor times the earlier Euler-product bound for D. Choose κ=1/[100(2r+4)] and increase the even truncation r. The factorial tail exp(−r log r+O(r)) beats 2^(1/κ). This establishes (10) with fixed κ for each η.

For t(q)=1 the multiplier equals one, giving exactly q=1 and Qα. For 1<t(q)≤W it vanishes. Since n^α<W, **every prime q outside Qα is eliminated** by (10) or the small-prime filter. The remaining one-sided upper estimate is now on

    R* = Σ_{P⁻(q)>z, t(q)>W, (q,n)=1} g(q)(Jq(A)−Hq(A)),     q<n/Y.         (11)

More precisely 7P−S ≥ H₁(A)+Σ_{q∈Qα}Hq(A)−R*−O(η𝔖(n)n/log n)−o(𝔖(n)n/log n), with an arbitrary fixed tolerance. All q in (11) have at least two distinct intermediate primes, and every true prime d in those terms satisfies d<n/W=n^(23/40). For exactly two tagged primes g=−1. For every surviving t there is the exact dual sum

    g(q) = −μ(t) Σ_{e|t, e<t/W} μ(e).

This follows by completing the divisor sum to zero and substituting e=t/u in the omitted part. It retains the sign of the surviving ordered factors. The sign of R* in the lower bound above is fixed; taking its absolute value term by term would discard information. The two-intermediate-prime contribution to R* at 65536 was +0.106652, with sum of absolute row contributions 0.942397 in units 𝔖(n)n/log n. At 131074 it was −0.025251 versus 0.925696 absolutely. These replays used small-prime cutoff 7 and the displayed powers for Y, W and α. The finite value of Y was 1. They verify the integer multiplier and the decomposition, without testing the asymptotic error in (10).

One can collect prime d across the exact same reflected argument v=n−m before estimating (11). For a squarefree v with precisely three intermediate prime factors p₁,p₂,p₃, one prime ℓ>n^α, no remaining factors, and p₁p₂p₃>W, let k be the number of its intermediate pairs with product >W. The actual right log weight in (11) at v is

    (1−k)log ℓ − Σ_{i: pᵢ>Y, (p₁p₂p₃)/pᵢ>W} log pᵢ.

For d=ℓ the truncated divisor sum on three primes is 1−k. For d=pᵢ passing the cutoff it is −1 exactly when the two remaining intermediate primes exceed W in product. In particular the weight vanishes when the only pair above W leaves a complementary pᵢ≤Y. This concerns the actual J part; the center has its own prefix and must also be accounted for. There is no uniform upper estimate on the surviving sum (11).


### How close the surviving right prime can be brought to the square root

For every fixed 0<ε<1/50, the same proof works with Y=⌊n^(ε/8)⌋, V=n^(1/2−ε/4), W=n^(1/2−ε/2), α=1/2−ε, and small-prime sieve divisor support n^(ε/8). Now VY√n≤n^(1−ε/8). The support of the product in (10) is strictly below V. Take κ sufficiently small after fixing ε and the error tolerance. The left profiles are n^(ε/8)-rough, with the same summable principal-mass corrections. The coefficient in (8) stays positive uniformly in these exponent choices: B≤1 and α≥0.48 give I≤log(1/0.48)+(w log w−w+1)/2<0.74 with w=0.52/0.48. Consequently every right prime in the remaining (11) is below n^(1/2+ε/2). This assertion concerns the signed remainder after the reflections and projections, not an exclusion from the actual original B or U.

There is an explicit formula on its portion having a prime ℓ>n^α in the reflected argument. Discard repeated prime factors at o(𝔖(n)n/log n) cost for fixed ε,κ. Repetitions within q were treated above. For a prime d|q with d>Y, the total actual absolute weight is at most O(n log n Σ_{d>Y} d⁻²) times the fixed bound on |g|; count q=dj, dj·d<n. For this formula deal only with actual J, leaving the corresponding H terms in (11). Every active squarefree v=n−m is z-rough because d>Y>z. Write v=ℓT. There cannot be two primes above n^α in a surviving v, since their product times W exceeds n. In the case that the selected d is itself one of two high primes, q would contain the other high prime and t(q)>W, again giving v>n. Thus every prime of T is intermediate and T>W. Also T/W<n^(3ε/2), and n^(1/2−ε)<ℓ<n^(1/2+ε/2). The combined J weight of **all** choices of which prime in v carries the logarithm is

    g(T)log ℓ + Σ_{p|T, Y<p<T/W} g(T/p)log p.

Indeed d=ℓ leaves cofactor T, while d=p must leave intermediate radical T/p>W. In particular, if P⁻(T)≥T/W, only the large prime can carry the weight and g(T)=−μ(T). In general, by the dual formula all divisor tests inside g(T) and g(T/p) then have dual divisor <n^(3ε/2). The complementary portion of (11) has all prime factors of v at most n^(1/2−ε). The narrow high-prime interval alone does not give an arbitrarily small bound here, since the sieve cutoff κ was chosen after ε. A signed estimate is still required.


### A version with no moving center in the remaining inequality

In the preceding construction take α=ω=1/2−ε/2, W=n^ω exactly. Every other parameter stays as above. The same proof removes all the prime q. For a cofactor already rough above z=n^κ, g(q) is now simply Σ_{u|q,u≤W}μ(u). This choice also permits evaluation of its **entire** center at once. Uniformly for 1<X≤n/Y, at any prescribed fixed tolerance after κ is chosen sufficiently small,

    Σ_{q<X, P⁻(q)>z, (q,n)=1} h(q)g(q)/q = 1 + O(η) + o(1).                (12)

On rough q≤n the difference h(q)−1 is O_κ(n^(−κ)); all primes p|n above z cost O_κ(n^(−κ)log^C n) here. The bounded factors 2^(1/κ) are fixed while n grows. Remove those masks. Completing the divisor sum in g over all u gives exactly one, since Σ_{u|q}μ(u)=0 except at q=1. The discarded tail for X>W equals

    Σ_{W<u<X, P⁻(u)>z} μ(u)/u · Σ_{k<X/u, P⁻(k)>z}1/k .

The positive inner sum decreases with u and is O(1/κ) by its Euler product. Uniformly for fixed κ and 0≤s≤1 the cumulative reciprocal Möbius sum over z-rough u≤n^s tends to ρ(s/κ), where ρ is the Dickman function. For completeness, expand squarefree u into at most 1/κ distinct primes. Mertens' estimate gives the limiting signed simplex integrals with k variables tᵢ≥1, Σtᵢ≤s/κ and measures dtᵢ/tᵢ, with factors (−1)ᵏ/k!. Repetitions cost o(1). Convergence is uniform by monotonicity of each unsigned cumulative integral and continuity of its limit, including the constant q=1. Differentiating the integrals gives yρ′(y)=−ρ(y−1) above 1, with ρ=1 on [0,1]. The identity yρ(y)=∫_{y−1}^yρ(v)dv yields positivity, monotonicity and ρ(y)≤1/⌊y⌋!. Abel summation now bounds the omitted tail in (12) by O(ρ(ω/κ)/κ)+o(1), uniformly in X. For X≤W there is no tail. These errors and the sieve error in (10) can be made small simultaneously.

Define the actual signed right profile

    T(v) = Σ_{v=qd, d>Y prime, P⁻(q)>z, t(q)>W} g(q) log d,   (v,n)=1,

with zero elsewhere. Use (12) at X=(n−m)/Y in the full weighted H. Replacing Σ_{m<n−Y}A by ΣA costs O(Y). Formulae (7), (10) and (12) yield

    7P(n)−S(n) ≥ 𝔖(n)Σ_m A(m) − Σ_{m+v=n} A(m)T(v)
                  − O(η𝔖(n)n/log n) − o(𝔖(n)n/log n).                        (13)

The coefficient of n/log n in ΣA is 7(1−I)−log 2, which is positive for this choice as well. The cofactor test and the reflection leave an actual signed convolution in (13), with no moving prefix center to estimate. The earlier formula in the one-large-prime region remains valid with the new α; in particular T/W<n^ε there. This gives a sufficient problem for every sufficiently large even n. It does not settle the sign.

There is an arithmetic check on replacing T by unconditional means. Let G(v) be the full signed cofactor sum with all q including 1, with primes d>Y and the same g and rough filter. At fixed exponents its normalized mean is 1+O(η)+o(1), by (12) and the prime number theorem. But its Liouville-twisted mean is O(η)+o(1). Indeed λ(d)=−1, so after summing d and dividing by n the latter is

    − Σ_{q<n/Y, P⁻(q)>z} λ(q)g(q)/q + o(1).

Deleting primes dividing n and the lower endpoint Y causes o(1); the latter costs at most O_κ(Y · (n/Y)/log n) before normalization. For the sum expand g. On squarefree u the coefficient μ(u)λ(u) is +1. For each u≤W the inner rough harmonic Liouville prefix at n/(uY) differs from the corresponding Möbius prefix by o(1) uniformly: non-squarefree rough k have reciprocal mass O_κ(log n/z). Its limiting value is at most ρ((1−β−ω)/κ). Sum the positive outer reciprocal rough weights at cost O(1/κ). This proves the assertion. In contrast the normalized ordinary and twisted means of L are respectively +1 and −1; for C they are I=I₁+I₂ and I₁−I₂, where I₁=log(B/α) and I₂ is the two-prime integral in (8). Thus T has ordinary mean −I+O(η)+o(1) and twisted mean 1−I₁+I₂+O(η)+o(1). These are sums over v divided by n. The known small mean of G against Liouville allows an abstract product measure tilted by 1−λ(m)λ(v) to preserve its conditional first moment up to the same tolerance while erasing the prime-prime cell. This comparison has independent index variables before the tilt; the estimate needed in (13) is on the genuine m+v=n diagonal.


### Both signs are large on the surviving near-square-root terms

The unsigned obstruction in (13) already occurs when the left m is a genuine prime and the only right weight at v is −μ(T)log ℓ. For fixed ε and sufficiently small fixed κ, each of the positive and negative parts of this subfamily has size

    ≫ log(ε/κ) · 𝔖(n)n/log n

at some arbitrarily large even targets. The targets for the two signs may differ. The implicit constant can be taken absolute for 0<ε<1/50. Hence one cannot bound the positive contribution by the available margin merely by discarding the negative one as κ decreases.

To prove this, take x large and select disjoint exponent intervals indexed by t=2ʲκ, with 2t≤ε/2. Choose squarefree composite integers T satisfying

    2x^(ω+t) < T < x^(ω+2t)/2,      P⁻(T)>3x^(2t).

Each interval supplies a reciprocal mass bounded below by an absolute constant **for each Möbius sign**. To verify this, use the positive simplex expansion of the rough harmonic sum, as in (12) with all signs positive and the local exponent 2t. Its limiting cumulative function H(y) starts at 1, has H′(y)=1/y on 1<y<2, and satisfies yH′(y)=H(y−1) for y>1. Thus H′≥1/2 for y≥1 by induction on unit intervals using (yH′(y))′=H′(y−1) above 2. The exponent width in units 2t tends to 1/2, so the unsigned mass is at least 1/4−o(1). The signed mass has modulus at most 2ρ(ω/(2t))+o(1) by the Dickman calculation. Squares cost o(1). Prime T cost at most log((ω+2t)/(ω+t))+o(1), less than 0.03 in this range. Multipliers 2, 1/2 and 3 at the cutoffs do not affect these limits for fixed exponents. This leaves a fixed positive mass of composite T of both signs.

For each T choose primes ℓ with 0.5x<Tℓ<0.7x and primes m in (0.6x,0.8x). Write n=m+Tℓ. All such n are even, in (1.1x,1.5x), and coprime to the displayed factors. In particular the left prime exceeds each factor of Tℓ. With the cutoffs evaluated at the **actual** n, ℓ>n^ω, T>W, and P⁻(T)>T/W. Every prime of the composite T is at most T/P⁻(T)<W. Thus this argument of T(v) has exactly one nonzero assignment and the genuine sign is −μ(T); A(m)=7log m/log n. The prime number theorem gives ≫x/T total log ℓ weight and ≫x/log x left primes. The high prime is unique in v, so no tuple is counted twice at fixed n,m. Summing the contributions of either sign over n therefore gives ≫x²/log x per exponent interval. Finally Σ_{even n≤2x}𝔖(n)≪x, by expanding the target's factors (p−1)/(p−2) in squarefree divisors and using the convergent Euler product of their reciprocal means. Pigeonholing gives the claimed single-target lower bound for that sign. This is an obstruction to absolute estimation of an actual subfamily, not a counterexample to the proposed upper bound on the whole signed convolution.

For a finite replay of the collected right weights run the third program below with `--equal --small 3 131074 1048576`. Here Y was raised to 3 so every contributing prime exceeds the finite small-prime cutoff. At 1048576 ordinary factorization verified the one-high-prime formula at 29,120 squarefree arguments; 327 of them required a nontrivial short-divisor sum. The complete signed convolution against T, in units 𝔖(n)n/log n, was −1.369862. This finite normalization is separate from the preceding asymptotic argument.


For a fixed n in a simple shell take θ(j)=log j on primes and zero elsewhere. Restrict to n/(3T)<ℓ<2n/(3T) with T<n/(3W), so the high prime exceeds W and the left prime lies in the same central third. Apart from the common factor −7/log n, the exact prime-left contribution is

    Σ_T μ(T) [ Σ_{ℓ prime in the interval} log ℓ · θ(n−Tℓ) − 𝔖(n)h(T)n/(3T) ]
       + (𝔖(n)n/3) Σ_T μ(T)h(T)/T.

Here T ranges over the squarefree composites in the frozen exponent intervals above, now formed with x=n and the true gcd mask. The second sum has size O(ε)+o(1) uniformly for the union of shells at fixed ε,κ: prime T removed from a shell cost O(t), the signed complete rough mass costs O(ρ(ω/(2t))), and the geometric sum of these Dickman tails is O(ε) by the factorial bound. The local factors h(T) differ from one by o(1), and excluded primes dividing n cost o(1). This computation removes the local mean without assuming a prime-pair asymptotic. The open question is the signed sum in brackets at an individual n, together with the other input types and the complementary portion of (13). For a broader finite sample at 1048576, with every eligible T from W+1 to n/(3W), the signed prime-left sum, its local center, and the unsigned prime-left sum were −0.330608, −0.343130 and 0.423005 in the normalization of (13).

## Numerical replay

At all six targets below the d-first enumeration and (2), computed separately using logarithms, agreed within 10⁻⁸ times the larger of n and the magnitude of the sum for every tested u and both prefixes. The finite cofactor filter is coprimality to 3·5·7·11. Direct filtering and full inclusion-exclusion agreed. The infinite singular product in the displayed center was truncated at max(n,100000) for these numbers alone.

| n | total discrepancy / H₁ | filtered q≥2 discrepancy / H₁ | prime q part / H₁ | J₁/H₁ |
|---:|---:|---:|---:|---:|
| 64 | 0.187818 | -0.017448 | -0.017448 | 1.367332 |
| 4096 | 0.144980 | 0.057814 | 0.057481 | 1.000881 |
| 30030 | −0.039728 | −0.060277 | −0.057246 | 1.020549 |
| 65536 | 0.061744 | 0.012951 | 0.013862 | 1.013881 |
| 131074 | −0.002845 | 0.001131 | 0.003844 | 1.019821 |
| 510510 | −0.023693 | −0.017703 | −0.013545 | 0.994010 |

The finite prime-q contribution changes sign. An argument that discards it as always nonpositive fails. The numerical equalities are checks of the decomposition. The exact issue theorem has no strict-checker verdict.

Run the following Python block at the repository root with the targets as arguments, for example `64 4096 30030 65536 131074 510510`.

```python
from math import gcd, fsum, log, prod
from sys import argv, path
import json
path.insert(0, 'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def run(n):
    lam,kind,ctrl = arrays(n)
    sp = least_factors(max(n,100000))
    z = int(n**(1/3))
    while (z+1)**3 <= n: z+=1
    while z**3>n: z-=1
    allp = [i for i in range(2,len(sp)) if sp[i]==i]
    # Truncate only the displayed infinite constant, never the exact identity.
    ss = prod((p/(p-1) if n%p==0 else 1-1/(p-1)**2) for p in allp)
    Q=(n-1)//z
    logs=[log(i) if i else 0. for i in range(n)]
    h=[1.]*(Q+1)
    for p in allp:
        if p>Q: break
        if n%p:
            for j in range(p,Q+1,p): h[j]*=(p-1)/(p-2)
    P=fsum(lam[n-m] for m in range(2,n) if kind[m]==1)
    S=fsum(lam[n-m] for m in range(2,n) if kind[m]==-1)
    full={}
    for xi in [n//2,n-1]:
        a=[(7 if k==1 else -1 if k==-1 else 0) if m<=xi else 0 for m,k in enumerate(kind)]
        pref=[0]
        for v in a: pref.append(pref[-1]+v)
        js=[0.]*(Q+1)
        for d in range(z+1,n):
            if lam[d]:
                for q in range(1,(n-1)//d+1): js[q]+=lam[d]*a[n-q*d]
        H=[0.]+[ss*h[q]*pref[n-q*z]/q if gcd(q,n)==1 else 0. for q in range(1,Q+1)]
        rs=[j-b for j,b in zip(js,H)]
        rows={}
        for u in (1,3,5,7,9,11,15,25,35):
            if gcd(u,n)!=1: continue
            left=fsum(js[u::u])
            total=fsum(a[n-u*v]*logs[v] for v in range(1,(n-1)//u+1))
            small=fsum(lam[d]*sum(a[n-u*k*d] for k in range(1,(n-1)//(u*d)+1))
                       for d in range(2,z+1) if lam[d])
            assert abs(total-small-left)<1e-8*max(n,abs(left))
            rows[u]=round((left-fsum(H[u::u]))/H[1],7)
        w=3*5*7*11
        wheel=fsum(rs[q] for q in range(1,Q+1) if gcd(q,w)==1)
        inc=fsum((-1)**(len(primes))*fsum(rs[prod(primes)::prod(primes)]) for primes in subsets([3,5,7,11]))
        assert abs(wheel-inc)<1e-8*n
        rough_excess=fsum(rs[q] for q in range(2,Q+1) if gcd(q,w)==1)
        slices={}
        def factors(v):
            out=[]
            while v>1:
                out.append(sp[v]); v//=sp[v]
            return out
        for q in range(2,Q+1):
            if gcd(q,n*w)>1: continue
            f=factors(q)
            group='prime' if len(f)==1 else 'squareful' if len(set(f))<len(f) else 'two' if len(f)==2 else 'three_or_more'
            slices[group]=slices.get(group,0.)+rs[q]/H[1]
        assert abs(fsum(slices.values())-rough_excess/H[1])<1e-8
        full[xi]=dict(slices=slices,divisor_residuals=rows,wheel_total=wheel/H[1],wheel_excess=rough_excess/H[1],actual=js[1]/H[1])
    return dict(n=n,Y=z,issue_ratios=[(S-P)/(S+P) if S+P else None,*ctrl],prefixes=full)

def subsets(ps):
    if not ps:
        yield []
        return
    for t in subsets(ps[1:]):
        yield t
        yield [ps[0]]+t

for n in map(int,argv[1:]): print(json.dumps(run(n)),flush=True)
```

The second replay checks (7) directly and by separate convolutions and factors each argument independently. Use the same targets.

```python
from math import gcd, fsum, log, prod
from sys import argv, path
import json
path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot

def test(n):
    lam, kinds, controls=arrays(n)
    sp=least_factors(max(n,100000))
    z=iroot(n,3)
    z0=iroot(n**7,25)
    Q=(n-1)//z
    ss=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,len(sp)) if sp[p]==p)
    L=[log(m) if k==1 else 0. for m,k in enumerate(kinds)]
    C=[0.]*n
    qs=[q for q in range(2,Q+1) if sp[q]>z0 and gcd(q,n)==1]
    for q in qs:
        for d in range(z+1,(n-1)//q+1):
            if L[d]: C[q*d]+=L[d]
    # Verify the cofactor profile independently by factoring the argument.
    for v in range(2,n):
        j=v
        primes=[]
        while j>1:
            p=sp[j]; primes.append(p)
            while j%p==0: j//=p
        other=fsum(log(p) for p in primes if gcd(v,n)==1 and p>z and v//p>1 and sp[v//p]>z0)
        assert abs(other-C[v])<1e-12*log(n)
    S=[int(k==-1) for k in kinds]
    Z=log(n)
    A=[7*(l-c)/Z-s for l,c,s in zip(L,C,S)]
    def conv(a,b): return fsum(a[m]*b[n-m] for m in range(1,n))
    profile=conv(A,[a+b for a,b in zip(L,C)])
    exact=7*(conv(L,L)-conv(C,C))/Z-conv(S,L)-conv(S,C)
    P=fsum(lam[n-m] for m in range(2,n) if kinds[m]==1)
    s=conv(S,lam)
    omitted=s-conv(S,L)
    assert abs(exact-profile)<1e-8*n and 7*P-s >= profile-omitted-1e-8*n
    prefix=[0.]
    for a in A: prefix.append(prefix[-1]+a)
    def h(q):
        f=1.
        while q>1:
            p=sp[q]; f*=(p-1)/(p-2)
            while q%p==0: q//=p
        return f
    center=ss*fsum(h(q)*prefix[n-q*z]/q for q in [1]+qs)
    unit=ss*n/Z
    return dict(n=n,cut=[z0,z],ratios=[(s-P)/(s+P),*controls],profile=profile/unit,
                center=center/unit,cofactor_mass=sum(C)/n,original=(7*P-s)/unit,
                normalized_CC=conv(C,C)/(Z*unit),omitted=omitted/unit)
for n in map(int,argv[1:]): print(json.dumps(test(n)),flush=True)
```

The third replay verifies (11), including its dual divisor sum and both signs of the two-prime discrepancy. Use targets `4096 30030 65536 131074 510510`.

```python
from math import gcd, log, fsum, prod
from sys import argv,path
import json
path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def run(n,small=7,equal=False):
    lam,kinds,ctrl=arrays(n)
    sp=least_factors(max(n,100000))
    y=iroot(n,20); a=iroot(n**21,50); W=iroot(n**17,40)
    if equal: a=W; y=max(y,small)
    Q=(n-1)//y
    h=[1.]*(Q+1)
    for p in range(3,Q+1):
        if sp[p]==p and n%p:
            for q in range(p,Q+1,p): h[q]*=(p-1)/(p-2)
    ss=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,len(sp)) if sp[p]==p)
    Z=log(n)
    L=[log(m) if m>y and sp[m]==m and gcd(m,n)==1 else 0. for m in range(n)]
    C=[0.]*n
    for d in range(y+1,n):
        if L[d]:
            for q in range(2,(n-1)//d+1):
                if sp[q]>a and gcd(q,n)==1: C[q*d]+=L[d]
    S=[int(k==-1) for k in kinds]
    A=[7*(l-c)/Z-s for l,c,s in zip(L,C,S)]
    prefix=[0.]
    for x in A: prefix.append(prefix[-1]+x)
    J=[0.]*(Q+1)
    for d in range(y+1,n):
        if lam[d]:
            for q in range(1,(n-1)//d+1): J[q]+=lam[d]*A[n-q*d]
    H=[0.]+[ss*h[q]*prefix[n-q*y]/q if gcd(q,n)==1 else 0. for q in range(1,Q+1)]
    def conv(x,b): return fsum(x[m]*b[n-m] for m in range(1,n))
    union=conv(A,[l+c for l,c in zip(L,C)])
    assert abs(union-(7*(conv(L,L)-conv(C,C))/Z-conv(S,L)-conv(S,C)))<1e-8*n
    tagged=set(p for p in range(small+1,a+1) if sp[p]==p and n%p)
    mu={1:1}
    for p in sorted(tagged):
        mu.update({u*p:-v for u,v in list(mu.items()) if u*p<=W})
    # Independent divisor convolution and truncated squarefree subsets.
    gu=[0]*(Q+1)
    for u,v in mu.items():
        for q in range(u,Q+1,u): gu[q]+=v
    delta=[j-b for j,b in zip(J,H)]
    group={'one_or_high':0.,'two_medium':0.,'more_medium':0.}
    mass2=0.
    for q in range(1,Q+1):
        if gcd(q,n)!=1 or (q>1 and sp[q]<=small): continue
        j=q; rad=1; count=0; factors=[]
        while j>1:
            p=sp[j]
            if p in tagged: rad*=p; count+=1; factors.append(p)
            while j%p==0: j//=p
        if 1<rad<=W: assert gu[q]==0
        if rad==1: assert gu[q]==1
        if rad>W:
            assert count>=2
            dual={1:1}
            for p in factors:
                dual.update({e*p:-sign for e,sign in list(dual.items()) if e*p*W<rad})
            assert gu[q]==-((-1)**count)*sum(dual.values())
        if count==2 and rad>W: assert gu[q]==-1
        if count and rad<=W: continue
        group['one_or_high' if not count else 'two_medium' if count==2 else 'more_medium']+=gu[q]*delta[q]
        if count==2: mass2+=abs(gu[q]*delta[q])
    def isrough(q): return q==1 or sp[q]>small
    divisors=fsum(v*fsum(delta[q] for q in range(u,Q+1,u) if isrough(q)) for u,v in mu.items())
    assert abs(divisors-fsum(group.values()))<1e-8*n
    unit=ss*n/Z
    extra={}
    if equal:
        T=[0.]*n; uncombined=0.; powers=0.; dense_J=0.
        for q in range(2,Q+1):
            if gcd(q,n)!=1 or sp[q]<=small or sp[q]>a or not gu[q]: continue
            dense_J+=gu[q]*J[q]
            for d in range(y+1,(n-1)//q+1):
                if lam[d] and not L[d]: powers+=gu[q]*lam[d]*A[n-q*d]
                if L[d]:
                    T[q*d]+=gu[q]*L[d]
                    uncombined+=abs(gu[q]*L[d])
        assert abs(dense_J-conv(A,T)-powers)<1e-8*n
        matches=0; simple=0
        for v in range(2,n):
            if gcd(v,n)!=1 or sp[v]<=small: continue
            rem=v; fs=[]
            while rem>1:
                p=sp[rem]; fs.append(p); rem//=p
            if len(set(fs))!=len(fs): continue
            hi=[p for p in fs if p>a]; t=prod(p for p in fs if p<=a)
            if t<=W or not hi: continue
            assert len(hi)==1
            ell=hi[0]
            val=gu[t]*log(ell)+fsum(gu[t//p]*log(p) for p in fs if p<=a and y<p and p*W<t)
            assert abs(val-T[v])<1e-10
            matches+=1
            if sp[t]*W>=t:
                simple+=1
                assert abs(val+(-1)**(len(fs)-1)*log(ell))<1e-10
        theta_true=theta_center=theta_abs=0.
        for t in range(W+1,(n-1)//(3*W)+1):
            if gcd(t,n)>1 or sp[t]<=small or sp[t]*W<t or sp[t]==t: continue
            rem=t; count=0
            while rem>1:
                p=sp[rem]; rem//=p
                if rem%p==0: break
                count+=1
            if rem!=1: continue
            assert gu[t]==-(-1)**count
            actual=fsum(L[ell]*L[n-t*ell] for ell in range(n//(3*t)+1,(2*n-1)//(3*t)+1))
            theta_true+=gu[t]*actual
            theta_abs+=actual
            theta_center+=gu[t]*ss*h[t]*n/(3*t)
        extra=dict(squarefree_high_checked=matches,dual_only_one=simple,
                   assembled_signed=conv(A,T)/unit,absolute_gain=(uncombined-fsum(map(abs,T)))/n,
                   ordinary_T=fsum(T)/n,prime_slice=[7*v/(Z*unit) for v in (theta_true,theta_center,theta_abs)])
    return dict(n=n,cuts=[y,small,a,W],controls=ctrl,profile=union/unit,
                signed_groups={k:v/unit for k,v in group.items()},two_medium_absolute=mass2/unit,
                divisor_sum=divisors/unit,**extra)
if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("targets",type=int,nargs="+")
    parser.add_argument("--small",type=int,default=7)
    parser.add_argument("--equal",action="store_true")
    args=parser.parse_args()
    for n in args.targets: print(json.dumps(run(n,args.small,args.equal)),flush=True)
```
