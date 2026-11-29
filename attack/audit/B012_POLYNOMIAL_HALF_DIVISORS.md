# Issue 9. Polynomial weights at the square root of the actual argument

There is a pointwise paper comparison that removes infinitely many factor counts exactly and uses no least-prime cutoff. Let π₁(v) be the indicator of a prime and use additive convolution at n. Define two dimensionless weights supported on squarefree v>1. Put

    u=1−2 log d/log v,
    E(u)=u²(2−u²),                    O(u)=u³(5−3u²)/2,
    T_F(v)=Σ_{d|v, d²≤v} μ(d) F(u),  C_F(v)=T_F(v)−π₁(v),  F=E or O.

Both polynomials equal one at 1 and have derivative zero there. Their zeros at 0 have orders two and three. On every prime T_F=1, so C_F is supported entirely on squarefree composites. For either choice on either leg, uniformly over sufficiently large even targets,

    P/J = Z² (C_F*C_G)(n)/(𝔖(n)n) + o(1),  Z=log n, J=𝔖(n)n/Z.       (1)

Here P gives each left prime m on the original rough unit support the true mass Λ(n−m). The elementary reductions from prime powers, units, small primes and log weights are those of the previous handoff. In particular replacing P/J by Z²(π₁*π₁)(n)/(𝔖(n)n) costs o(1). The upper sieve for prime pairs controls the logarithmic replacement outside the small endpoints. This comparison uses the genuine prime weight. The original plus and minus control measures retain B=±U on the identical issue support. No estimate for their strict domination follows. [Original weights and normalization](B012_ASYMMETRIC_PRIME_FILTERS.md)

## Which terms vanish

For v=∏p_i squarefree put x_i=log p_i/log v, so Σx_i=1 exactly. At a subset divisor, u=Σ ε_i x_i where ε_i=−1 for its selected primes and +1 elsewhere; μ(d)=∏ε_i. For even k=ω(v) and E, or odd k and O, the two complementary subsets have the same weighted value. Consequently T is half the sum over all sign choices. In a monomial u^j the latter signed sum is zero unless every variable occurs to a positive odd degree. This proves the exact formulas:

| weight | number of prime factors | value |
|---|---:|---|
| E | 2 | 16 x₁²x₂² |
| E | 4 | −192 ∏x_i |
| E | even ≥6 | 0 |
| O | 3 | 60 (∏x_i)(1−2Σx_i²) |
| O | 5 | −2880 ∏x_i |
| O | odd ≥7 | 0 |

These formulas include arbitrarily small actual prime factors. They require the center √v, rather than the fixed cutoff √n. The entries of the other parity still occur, with the original signed weights.

The ordinary angular masses on these four nonzero composite classes are respectively +4/3, −4/3, 0 and −1 in units n/Z. Use measure (1/k!)∏x_i⁻¹ dx₁…dx_{k−1} on the simplex. For k=2 the integral is 8∫₀¹x(1−x)dx. For k=4 and 5 the products cancel and the simplex volumes are 1/6 and 1/24. For k=3 the mean of Σx_i² on the simplex is 1/2. The logarithmic factors make the boundary integrable; sums over primes with any x_i≤δ cost O_k(δ)n/Z here, for instance by summing the weighted reciprocal small primes and using a largest prime of exponent ≥1/k. Thus the negative mean of the odd O-composites comes entirely from products of exactly five primes. Every five-by-five contribution to O*O is nonnegative. Its independent angular coefficient alone is one. The signed three-factor terms on O do not have a fixed sign.

If v has a prime p>√v, every divisor on the selected side divides b=v/p and every divisor of b is on that side. Then T_F is a full finite difference of the polynomial F(1−2x) in the log coordinates of b. In particular it is zero if ω(b)>deg F. Thus every surviving E input with ≥6 factors, and every surviving O input with ≥7 factors, also has all prime factors ≤√v. On the borderline with p>√v, five-factor E has value −384 times the product of the four other proportions and six-factor O has value −5760 times the product of the five others.

## The pointwise comparison

Here are details on the moving square root, the squarefree masks and the modulus range. They also indicate why the zero of order at least two at the midpoint matters. Write D=√n/Z^B and K=Z^H, where the fixed constants are chosen in the order described below. By fixed divisor moments and Cauchy or Hölder, intervals of length n/Z^A at the endpoints can be removed at cost o(n/Z²) for large A in every convolution here. The coefficients are bounded by 1+τ(v). Choose A first. On the remaining interval both log v and log(n−v) are Z+O_A(log Z). Choose B>A+H sufficiently large after the squarefree and distribution error targets.

1. Expand each squarefree mask μ²(v)=Σ_{k²|v}μ(k), truncating k at K with an o(n/Z²) error in the physical sums. The exceptional v have some divisor k² with k>K. Their number is O(n/K+√n), and the difference is bounded by a fixed divisor power on that set. Fixed divisor moments at v and n−v and Hölder prove the assertion for H sufficiently large. We may keep the exact squarefree mask when bounding upper tails by absolute values. In the principal densities below the k-sums can also be completed. After expanding both short masks and taking absolute values, use Rankin's bound K^(−1/2)k^(1/2) on an omitted k. At a prime marked in either divisor d,e the unrestricted local absolute contribution starts at O(1/p), and those p are ≤n. A square mark costs O(p^(−3/2)) even with the Rankin weight, also if it is marked on both sides. Use compatibility of the congruences or bound by the reciprocal lcm without it. The product is O(Z^C) for an absolute C; the infinite product over p>n converges. The prime-leg density uses 1/φ(q) in place of 1/q, with the same estimate. Increase H once to absorb these errors.
2. For π₁*T_F keep only d≤D. For a dropped d in (D,√n], |F(1−2 log d/log v)|≪_B(log Z/Z)^s on the bulk, with s≥2 its order at 0. On the reduced progression n−v≡n mod d the Brun–Titchmarsh bound gives O(n/(φ(d)Z)) possible primes. The sum of 1/φ(d) over this interval is O_B(log Z); this follows by expanding d/φ(d) as a divisor sum. Nonreduced terms have the prime dividing n; the sum of their actual divisor multiplicities is n^o(1). Thus the dropped terms are o(n/Z²). For d≤D the truncated mask gives modulus q=[d,k²]≤D K². Choose B sufficiently large for the Bombieri–Vinogradov maximal endpoint bound with any prescribed fixed log saving, allowing the multiplicity τ(q)^O(1) by Cauchy and trivial individual bounds. Partial summation is valid for the bounded polynomial in log d/log v and the bulk endpoints; its total variation is bounded independently of d. The principal factor at a given v is the mean of the squarefree-marked divisor test in a reduced prime progression. After completing the square masks its Euler expression in the divisor variable is

       ∏_p a_p (1−b_p p^(−s₁)).

   For p|n, a_p=1 and b_p=0. Otherwise a_p=1−1/(p(p−1)) and a_p b_p=1/p. This follows by counting the residue v≡0 mod p and removing v≡0 mod p² while n−v is a unit mod p. The prime integral has measure dv/log(n−v).
3. For T_F*T_G write each test as its short d≤D part plus its upper tail. Evaluate the signed combination full*short + short*full − short*short. In each of these three sums one divisor is ≤D and the other ≤√n. After the square masks are truncated, counting integers in the two compatible classes by their reciprocal lcm has total interval-end error O(K² D√n). The moving restrictions d²≤v, e²≤n−v cut out intervals, and the smooth polynomial product on each has bounded variation. Choose B>2H+10. The remaining tail*tail has absolute weight per pair of divisors O_B((log Z/Z)^(s_F+s_G)). Its unweighted count on unit or nonunit inputs alike is

       ≪ n Σ_{g|n} (1/g) (1+log(√n/D))² + n.

   Indeed d,e∈(D,√n], compatibility forces gcd(d,e)|n, and each pair admits at most 1+n/[d,e] solutions. Summing reciprocals after dividing by their common g gives this bound, uniformly also for g>D. The reciprocal sum over g|n costs O(log Z). As s_F+s_G≥4 this tail is o(n/Z²). This proves that no distribution assertion above the square root has entered the argument.
4. The double principal factor has Dirichlet series in d,e

       ∏_p A_p (1−b_p p^(−s₁)−b_p p^(−s₂)+c_p p^(−s₁−s₂)).

   For a uniform residue v mod p² keep v and n−v both nonzero mod p². A_p is the surviving fraction. Let h=1 if p²|n and h=2 otherwise, so A_p=1−h/p². For p∤n, A_p b_p=(p−1)/p² and c_p=0. For p|n, A_p b_p=A_p c_p=(p−h)/p². These formulas include p=2. The finite replay checks them by direct enumeration. For the mixed case remove one factor 1/ζ(1+s₁); for the double case remove 1/(ζ(1+s₁)ζ(1+s₂)). The remaining regular coefficients have weighted absolute sum ≪(log Z)^C with weight h₁^(1/log Z)h₂^(1/log Z). Away from p|n their local nonconstant terms start at O(p^(−2+2/log Z)), including the higher geometric terms from dividing by the zeta factors. At p|n the possible O(p^(−1+2/log Z)) terms are harmless: split at Z⁴, sum reciprocals below there, and use Σ_{p|n} log p≤Z above it. The constant products of A_p or a_p are bounded. This argument handles the dependence on the actual target.
5. To see the resulting cancellation, fix a bulk v, write Z_v=log v and R(x)=F(1−2x). For cutoff Y equal to D or √v the one-variable Möbius part after convolution with a regular coefficient of index h is

       Σ_{j≤Y/h} μ(j) R((log j+log h)/Z_v)/j.

   Indices h>n^.1 can be discarded at arbitrary log saving by the preceding weighted absolute bound and trivial harmonic sums. For h≤n^.1 the endpoint Y/h is a fixed power of n. Expand the polynomial in log j about log h. By the prime number theorem for μ and partial summation, the j-sum of the constant moment tends to zero with arbitrary log saving, the first moment tends to −1, and all remaining fixed moments tend to finite constants with arbitrary log saving. This follows also by differentiation of 1/ζ(1+s) at zero with the partial-sum tails estimated by the prime number theorem. Since R′(0)=0 the full expression is O((1+log h)/Z²), plus an arbitrary log saving. In the double principal form apply this to both variables before summing the absolute regular coefficients. Their log moments cost powers of log Z. The mixed total including its prime measure is O(n(log Z)^C/Z³), and each double principal term is O(n(log Z)^C/Z⁴). The uniform o(n/Z²) conclusions and the exact convolution expansion of (T_F−π₁)*(T_G−π₁) prove (1). [Distribution estimates and the analytic conventions already used in the project](B012_COMPACT_DIVISOR_COMPARISON.md)

## A comparison with one surviving odd composite class

Step 5 also evaluates polynomials F with F(1)=1, any F′(1), and midpoint zero of order ≥2. Put α_F=2F′(1), and H_n=𝔖(n)n/Z². The first Möbius moment contributes α_F/Z_v, with error O((1+log h)/Z²) in that step. The value at zero of the mixed regular factor is exactly 𝔖(n). At a prime it is the probability that v is a unit given n−v is a unit, divided by 1−1/p. The squarefree mask then imposes no further condition. The double regular factor is also 𝔖(n), by dividing the probability that both are units by (1−1/p)². In the bulk Z_v=Z+O(log Z), and 𝔖(n)≪log Z. Consequently

    (π₁*π₁)(n)/H_n
      = α_F+α_G−α_F α_G + (C_F*C_G)(n)/H_n + o(1).                  (2)

One choice is F=E and G(u)=u³. Then α_F=0, α_G=6. On G the only surviving *odd* composite class is triples, with weight +24 x₁x₂x₃. This follows immediately from the same sign sum. On E the only even composite classes are the semiprimes and four-prime products tabulated above. Thus a uniform lower bound (C_E*C_G)(n)/H_n≥−5.99 would suffice for large n. The sign and the constant 6 are essential.

There is an unconditional obstruction to dropping all compensating positive products in this test. The E four-prime contribution has negative ordinary mass −4/3. On G, three disjoint positive families already have combined ordinary mass 1/2+6log 2. For semiprimes the integral is ∫₀^(1/2)[1−(1−2x)³]/[x(1−x)]dx=1+2log 2. The triples contribute 2. On four primes with largest proportion s>1/2, all divisors of the smaller cofactor occur, giving +48 times the product of the three smaller proportions. Its angular integral is 4∫_(1/2)^1 (1−s)²ds/s=4log 2−5/2. Thus, averaged over even targets in [N,2N], the magnitude of just these adverse ordered products is (2/3+8log 2+o(1)) times the mean H_n, greater than 6.21. Use prime-product counts over the triangle, as for the previous triple average; all boundary integrals converge, and even arguments with a fixed factor 2 have lower order for these weighted families. A lower bound using the baseline 6 and subtracting all adverse terms in absolute value while discarding the positive terms is impossible even on average.

For a signed comparison preserving the compensating E orientations, let θ_j(p)=(log p)^j on primes and zero elsewhere. Write ⊛ for multiplication-convolution, (f⊛g)(v)=Σ_{ab=v}f(a)g(b). On squarefree inputs the complete even-composite E part has the exact factorization

    (log v)^4 C_{E,even}(v)
      =8 [ (θ₂ + θ₁⊛θ₁) ⊛ (θ₂ − θ₁⊛θ₁) ](v).                        (3)

The positive mark counts the ordered prime factors, and the signed mark distinguishes a prime from a product of two primes. On squarefree b the latter equals −Σ_{d|b}μ(d)(log d)². The two mixed orientations cancel when the factors are summed with their actual orders, since multiplication-convolution is commutative. In a physical sum against C_G(n−ab), squarefreeness of ab and both true marks remain mandatory. Equation (3) permits an attack on the positive semiprime and negative four-prime contributions at once. It does not bound their signed sum.

A parity coupling tests the limits of these evaluations, including the nonzero constants. Write M(f) for the coefficient of n/Z in a one-variable total. The single ordinary Euler calculation gives M(T_F)=α_F, since conditioning on a unit at each prime removes the squarefree condition and the ordinary regular factor at zero is one. Also M(λ T_F)=0. For this last claim complement the divisor of each squarefree input v=bd, b≤√v. Its signed weight becomes μ(d) F(1−2log b/log(bd)), with (b,d)=1 and b squarefree. For each b≤√n the maximal Möbius sums in d≤n/b, coprime to b, save any power of log n on this scale. This follows from the prime number theorem for μ by convolution with the geometric Euler factors at primes of b. Their absolute coefficient sum at reciprocal exponent 1−1/log Z is a power of log Z uniformly for b≤√n; truncating the convolution at n^.1 gives the same bound for its tail with an arbitrary log saving. Partial summation handles the polynomial and d≥b. Summing the errors over b retains arbitrary log savings. Since λ is −1 on primes, M(C_F)=α_F−1 and M(λ C_F)=1.

Weight independent one-argument pools by 1+ρλ(v)λ(w), with −1≤ρ≤1. On this nonnegative comparison table the normalized C_F,C_G entry is (α_F−1)(α_G−1)+ρ, while the prime-prime entry is 1+ρ. Hence (2) holds on the table for every one of these polynomials simultaneously. At ρ=−1 the prime entry vanishes exactly. This comparison is not a model of the actual equation v+w=n. It identifies why optimizing the polynomial constants using only these table identities cannot finish the proof.

At n=65536 the genuine even E contribution against the cubic composite weight was +2286.9318. In (3), mixed prime/semiprime orientations of total absolute weight 2566.2227 canceled before this sum. The next target-specific test is to compare the two signed b choices in (3) on the actual equations ab+qd=n, tagging the right cubic triple by its least prime q. Keep the marks (log b)² on b prime and −2log p log p′ on b=pp′, the same positive a mark, all factor orders, and the exact H_n normalization. For one fixed left tag a, q determines b mod q. A product of the two marginal counts cannot yield the sign of this covariance by the preceding parity coupling. The other cubic and odd-E inputs still enter (2).

## Removing small prime factors from the O comparison

The following bounds use the order-three midpoint zero. They give control uniform in the number of factors, which does not follow from checking the Walsh formulas for finitely many k. Suppose the opposite argument m=n−v has a multiplier of absolute value at most one supported on P⁻(m)>n^a, with a>0 fixed. A normalized prime leg away from the small endpoint meets this condition. In units 𝔖(n)n/Z² the absolute cost of O inputs with P⁻(v)≤n^ν is O_a(ν(1+log(1/ν)))+o_a(1) for small fixed ν. The cost of Ω(v)≥K is O_a((2/3)^(K/2))+o_a(1) for large fixed K. Here and below the input is squarefree, and constants can depend on the fixed polynomial.

Indeed the function x↦O(1−2x) cut off at x=1/2 has bounded third weak derivative. Pair subset divisors in each of the smallest j coordinates, j≤3, to bound its absolute sum by C·2^k times the product of those j log proportions. Discard v<n/Z^B at negligible cost by divisor moments for fixed large B. Then log v≍Z. Fix a very small constant s₀, say <1/100. If the third least prime lies below n^s₀, group its log exponent in (s/2,s] dyadically down to the integer prime 2. Mark the three smallest primes, of product b≤n^(3s₀). Every remaining factor in v/b is >n^(s/2). To majorize j^Ω(v/b) for j=2 or 3, use its exact interpretation as the number of ordered allocations of the remaining distinct primes among j factors. Choose a largest of these j factors as the free variable, at cost at most j. For fixed other factors of product d, the free integer e lies below n/(bd), and n/(bd)≫n^.29 in every nonempty case, since d≤(n/b)^((j−1)/j). All fixed cofactors are n^(s/2)-rough.

Apply an ordinary upper sieve in e to e having no small prime ≤n^(s/2) and n−bde having no prime ≤n^a. For an upper bound the latter cutoff may be reduced to n^a₀ for a sufficiently small fixed 0<a₀≤a. Use sieve levels that are small fixed powers of n; the interval for e has polynomial length uniformly. At a prime not dividing nbd the two exclusions are distinct if both apply. At primes dividing n the possible coincidence costs the local factor of 𝔖(n), up to an absolutely convergent product. If a prime divides bd, losing the opposite test costs at most (1+O(1/p)); the factor at 2 is bounded separately. Thus the count is

    ≪_a 𝔖(n) n/(bd s Z²) · ∏_{p|bd}(1+C/p),

with an absolute C, also for the last dyadic bins s≍1/Z. One can obtain the two different cutoffs by multiplying two nonnegative one-dimensional upper sieve weights, each of level a sufficiently small fixed power, one in each variable e and n−bde. Their integer-progression errors sum to less than a fixed small power of the available length. For the principal upper bound, alternatively sieve primes through min(n^a₀,n^(s/2)) in dimension two, then the remaining single exclusions in disjoint prime ranges in dimension one. The usual upper sieve bounds in the two independent prime ranges give the product of their local avoidance factors, and the product levels leave a power for the progression remainders. This latter argument directly handles the coincident classes; overlapping sieve primes cannot just be treated as independent.

For each of the j−1 fixed cofactor variables its reciprocal sum is O(1/s) by the Euler product over n^(s/2)<p≤n. The factors 1+C/p from d are harmless here, since the changed local factors have error O(1/p²). In b there are at most three primes. Summing their marks uses Σ_{p≤n^s} (log p)/(pZ)≪s. Thus the total normalized bound per bin, with the three log marks and j^Ω in the integrand, is O_a(s^(3−j)). For j=2, requiring one of the three primes ≤n^ν improves this by a factor O(min(1,ν/s)). Summing the geometric bins gives the asserted small-prime cost. If fewer than three primes lie below n^s₀, mark just those primes, use their at most two finite differences, and sieve the remaining cofactor at the fixed threshold n^s₀ along with its opposite argument. If one marked prime lies below n^ν their reciprocal log sums give O_a(ν). The number of remaining factors is bounded in this case. This also gives a uniform absolute bound for the whole comparison.

For K large the third least prime has exponent ≤1/(K−2) when k≥K. On those inputs bound 2^k by (2/3)^(K/2) (√6)^k, then apply Cauchy to the positive j=2 and j=3 sums *in each bin*. Their geometric mean costs O_a(s^(1/2)); the sum of these bounds is bounded uniformly as the last bin tends to zero. This gives the asserted exponential tail. The signed equality on odd k≥7 remains exact.

For clarity, a compact all-target version of (1) with F=G=O can now use these two positive estimates successively. First replace the prime on one leg by −C_O against the opposite prime, and trim to fixed ν,K at any desired tolerance. The surviving left profile is bounded and continuous on each ordered compact prime box. Against such a fixed profile A the mixed sum A*T_O also has size o(𝔖(n)n/Z²). For the short moduli in the proof above apply restricted prime-product Bombieri–Vinogradov to positive boxes; its main measure is the ordinary profile mass O(n/Z), and its one-variable Euler coefficient is as in step 2. Omit prime divisors of n from A at n^(1−ν+o(1)) cost; large prime factors of the modulus in a principal profile cause a power-saving error after summing reciprocal moduli. For d>D one only needs to count n^ν-rough m in one reduced progression mod d≤√n, bounded by O_ν(n/(φ(d)Z)) by the elementary upper sieve. Approximate continuous profiles by positive box bounds using the absolute estimate above. Now replace the opposite prime, then trim its small and high factors using the first retained roughness. The two tolerances must be chosen successively. The result uses explicit finite lists of squarefree shapes on both sides, with no odd count above five and with every input of ≥7 factors having largest prime ≤√v. The argument still requires the signed lower bound in (1).

For E*E equation (1) proves an all-target comparison with no input having even Ω≥6 anywhere in the physical sum. For O*O neither input can have odd Ω≥7. The two infinite exclusions refer to different signed sums. Multiplying E and O on a single argument would change the distribution level and has not been justified. At n=65536 the exact ordered prime count was 870; the signed E-composite square was 868.2481, made up of +1494.8541 and −626.6060. The individual mixed and double-test terms in the finite identity were large and are included in the replay.

A remaining one-sided estimate with explicit weights is Z²(C_O*C_O)(n)/(𝔖(n)n)≥.01 for all sufficiently large even n. Together with (1), S/J≤4log 2+o(1), and a finite bridge it would suffice for the issue theorem. Neither this lower bound nor the original strict domination has been proved. In particular a positive five-by-five average does not bound the other physical signs at a given n.

## Four marked primes on the positive five-by-five term

One can keep more than 99.58 percent of this family's **independent angular mass** in the unconditional product-of-means evaluation, with two genuine primes marked on each leg. For one squarefree quintuple order the proportions x₁≤⋯≤x₅. Its positive weight 2880∏x_i cancels the singular denominators in the prime-product measure, leaving the uniform distribution on the ordered simplex, normalized to mass one. Tag a=p₁p₂. In the new coordinates s₁=5x₁, s₂=4(x₂−x₁), s₃=3(x₃−x₂), s₄=2(x₄−x₃), s₅=x₅−x₄ the distribution is uniform on the full simplex Σs_i=1. The exponent of a is (2/5)s₁+(1/4)s₂. For 1/4<t<2/5 the part above t is a simplex at the vertex with value 2/5. The fractions of its four incident edges are (2/5−t)/(2/5−1/4) on one edge and (2/5−t)/(2/5) on the other three. Hence

    Pr(x₁+x₂>1/3) = (2/5−1/3)^4 / [(2/5−1/4)(2/5)³] = 1/486.

Keep a≤n^(1/3−δ) and likewise on the other leg, with δ>0 small fixed. Also retain the previous fixed rough and bulk restrictions with arbitrarily small angular loss for these particular positive weights. The two tag exponents satisfy both strict large-sieve margins in the companion note; each remaining cofactor consists of exactly three primes. Its exact live progression is ab+cd=n with two-prime tags a,c and three-prime cofactors b,d. Denote its signed empirical covariance, summed over cells, by E₅₅. The product of the empirical means divided by H_n is arbitrarily close to (485/486)², which exceeds .99588, by (3) of the companion note and the angular calculation. The discarded terms in the physical five-by-five family are nonnegative whatever their actual mass at this particular n. They can be omitted in a one-sided lower bound. [Composite tags and exact live denominators](B012_LEAST_PRIME_LINES.md)

More explicitly, let R be the full physical C_O*C_O sum restricted to pairs other than five-by-five, before any truncation. For any prescribed ε the fixed parameters can be chosen so that

    P/J ≥ (485/486)² + (E₅₅+R)/H_n − ε                              (4)

at every sufficiently large even n. Thus, for instance, (E₅₅+R)/H_n≥−.98 with total error <.001 would suffice for the issue at large n. This is an unproved lower bound. The parity-opposite table erases every physical candidate for its five-by-five entry while retaining the independent one-leg angular masses. A pointwise estimate must constrain which triples of remaining primes occur at the same position on these exact lines. Even a positive lower bound for the good five-by-five sum alone would still require treating R.

At n=2005706 the retained positive family had six ordered pairs. Its dot product was 2.34829 and its covariance was +0.61086 in the displayed cells. At 2097152 two ordered pairs gave a dot product of 0.74325 and a covariance of −1.19815. The finite thresholds use the exact cube test on the two-prime tag.

## Finite replay

The first checks use rational proportions and exact rational arithmetic. The actual integer inputs are factored and their real log weights are checked up to the tolerances shown. The finite convolution includes both mixed terms and the test-test term; it does not use a large-n approximation.

### polynomial.py

```python
"""Check the moving half-divisor identities and the signed convolution including its corrections."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def poly(x,tag):
    if x>Q(1,2):return 0
    u=1-2*x
    return u**2*(2-u**2) if tag=='E' else u**3*(5-3*u*u)/2
def exact(xs,tag):
    return sum((-1)**i*poly(sum(s,Q(0)),tag) for i in range(len(xs)+1) for s in combinations(xs,i))
for k in range(2,13):
    xs=[Q(i*(i+1),sum(j*(j+1) for j in range(1,k+1))) for i in range(1,k+1)]
    e=exact(xs,'E');o=exact(xs,'O')
    if k==2:assert e==16*prod(xs)**2
    if k==4:assert e==-192*prod(xs)
    if not k%2 and k>4:assert e==0
    if k==3:assert o==60*prod(xs)*(1-2*sum(x*x for x in xs))
    if k==5:assert o==-2880*prod(xs)
    if k%2 and k>5:assert o==0

def run(n):
    sp=least_factors(n);vals={}
    for x in range(2,n):
        v=x;ps=[]
        while v>1:ps.append(sp[v]);v//=ps[-1]
        if len(ps)!=len(set(ps)):continue
        ds=[(1,1)]
        for p in ps:ds += [(d*p,-s) for d,s in ds]
        he=ho=0.;L=log(x)
        for d,s in ds:
            if d*d>x:continue
            u=1-2*log(d)/L
            he+=s*u*u*(2-u*u);ho+=s*u**3*(5-3*u*u)/2
        k=len(ps); xs=[log(p)/L for p in ps]
        if k==1:assert (he,ho)==(1.,1.)
        if k==2:assert abs(he-16*prod(xs)**2)<1e-10
        if k==3:assert abs(ho-60*prod(xs)*(1-2*sum(y*y for y in xs)))<1e-10
        if k==4:assert abs(he+192*prod(xs))<1e-10
        if k==5:assert abs(ho+2880*prod(xs))<1e-10
        if k>4 and k%2==0:assert abs(he)<1e-10
        if k>5 and k%2==1:assert abs(ho)<1e-10
        vals[x]=(int(k==1),he,ho)
    for i,j in ((1,1),(1,2),(2,2)):
        corr=[0.]*5;pos=neg=0.
        for x,aa in vals.items():
            bb=vals.get(n-x)
            if not bb:continue
            p,t=aa[0],aa[i];q,u=bb[0],bb[j]
            z=(t-p)*(u-q)
            for k,y in enumerate((p*q,z,p*u,t*q,t*u)):corr[k]+=y
            pos+=max(0,z);neg+=min(0,z)
        assert abs(corr[0]-corr[1]-corr[2]-corr[3]+corr[4])<1e-7
        print(n,('E','O')[i-1]+('E','O')[j-1],'prime count, signed composite, mixed left/right, test-test, positive/negative',
              [round(y,4) for y in corr+[pos,neg]])
    for p in (2,3,5,7,11):
        pairs=[(a,(n-a)%(p*p)) for a in range(p*p) if a and (n-a)%(p*p)]
        qo=[len(pairs),sum(a%p==0 for a,b in pairs),sum(b%p==0 for a,b in pairs),sum(a%p==b%p==0 for a,b in pairs)]
        missing=1 if n%(p*p)==0 else 2
        assert qo==[p*p-missing,p-(missing if n%p==0 else 1),p-(missing if n%p==0 else 1),(p-missing if n%p==0 else 0)]
    _,_,controls=arrays(n);assert controls==[1.,-1.];print('controls',controls)
if __name__=='__main__':
    for n in (30030,65536,135134):run(n)
```

### orientations.py

```python
"""Track the two ordered orientations in E_even and the signs against the cubic test."""
from fractions import Fraction as Q
from math import log,prod
from collections import defaultdict
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n):
    sp=least_factors(n);meta={};marks={}
    for m in range(2,n):
        b=m;ps=[]
        while b>1:ps.append(sp[b]);b//=ps[-1]
        if len(set(ps))<len(ps):continue
        L=log(m);ds=[(1,1)]
        for p in ps:ds +=[(d*p,-w) for d,w in ds]
        t=sum(w*(1-2*log(d)/L)**3 for d,w in ds if d*d<=m)
        xs=[log(p)/L for p in ps];k=len(ps)
        if k==3:assert abs(t-24*prod(xs))<1e-10
        if k==4 and ps[-1]**2>m:assert abs(t-48*prod(xs[:-1]))<1e-10
        if k>=5 and k%2:assert abs(t)<1e-10
        if k==1:
            J=L*L;marks[m]=(J,J)
        if k==2:
            J=2*prod(log(p) for p in ps);marks[m]=(J,-J)
        even=16*prod(xs)**2 if k==2 else -192*prod(xs) if k==4 else 0.
        meta[m]=(k,t-int(k==1),even,ds,ps[-1]**2>m)
    score=0.;direct=0.;mixed=0.;negative=0.;positive=0.;shapes=defaultdict(float)
    for m,(k,t,E,ds,big) in meta.items():
        if n-m not in meta:continue
        other,G,_,_,ibig=meta[n-m];terms=[]
        for d,s in ds:
            b=m//d
            if d not in marks or b not in marks:continue
            terms.append(8*marks[d][0]*marks[b][1]/log(m)**4)
        assert abs(sum(terms)-E)<1e-10
        if k==3 and terms:
            assert abs(sum(terms))<1e-10
            mixed+=sum(abs(w*G) for w in terms)
        score+=sum(terms)*G;direct+=E*G
        if k==4 and (other in (2,3) or (other==4 and ibig)):
            assert G>=-1e-10
            shapes[other]+=E*G
        negative+=min(0,E*G);positive+=max(0,E*G)
    assert abs(score-direct)<1e-8
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'even E vs composite cubic',round(score,4),'signed parts',round(positive,4),round(negative,4),
          'mixed orientations canceled abs',round(mixed,4),'4 vs 2/3/large-prime-4',
          [round(shapes[i],4) for i in (2,3,4)],controls)
if __name__=='__main__':
    # A rational lower bound for log 2 from its atanh series.
    lower=2*sum(Q(1,3)**(2*k+1)/(2*k+1) for k in range(6))
    assert Q(2,3)+8*lower>Q(621,100)
    for n in (30030,65536,135134):run(n)
```

### five_rows.py

```python
"""Two marked primes on each of two genuine quintuple inputs."""
from collections import defaultdict
from fractions import Fraction as R
from math import gcd,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
assert ((R(2,5)-R(1,3))**4/((R(2,5)-R(1,4))*R(2,5)**3))==R(1,486)
def run(n):
    sp=least_factors(n);lo=n//8;hi=n-lo+1
    F={};pool=set()
    for m in range(lo|1,hi,2):
        if gcd(m,n)!=1:continue
        b=m;ps=[]
        while b>1:ps.append(sp[b]);b//=ps[-1]
        if len(ps)!=5 or len(set(ps))!=5:continue
        a=ps[0]*ps[1];w=2880*prod(log(p)/log(m) for p in ps)
        F[m]=(a,w)
        if a**3<=n:pool.add(a)
    total=good=base=0.;nhit=ngood=Ncell=0
    for m,(a,w) in F.items():
        if n-m not in F:continue
        A,W=F[n-m];total+=w*W;nhit+=1
        if a in pool and A in pool:good+=w*W;ngood+=1
    actual=cov=0.;W=2;bins=3;width=(hi-lo+bins-1)//bins
    for a in pool:
        for A in pool:
            if gcd(a,A)!=1:continue
            step=a*A;m0=a*(n*pow(a,-1,A)%A);m0+=step*((1-m0)%2)
            step*=2;rows=defaultdict(list)
            for m in range(lo+(m0-lo)%step,hi,step):
                if gcd(m,n)>1:continue
                t,x=F.get(m,(0,0.));b,y=F.get(n-m,(0,0.))
                rows[(m-lo)//width].append((x if t==a else 0.,y if b==A else 0.))
            for li in rows.values():
                u=sum(x for x,y in li)/len(li);v=sum(y for x,y in li)/len(li)
                actual+=sum(x*y for x,y in li);base+=len(li)*u*v
                cov+=sum((x-u)*(y-v) for x,y in li);Ncell+=1
    assert abs(actual-good)<1e-8 and abs(actual-base-cov)<1e-8
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'quintuple pairs,retained,tag cells',nhit,ngood,Ncell,'full mass,good,product of means,covariance',
          [round(z,5) for z in (total,good,base,cov)],controls)
if __name__=='__main__':
    for n in (262144,960960,1685462,2005706,2097152):run(n)
```
