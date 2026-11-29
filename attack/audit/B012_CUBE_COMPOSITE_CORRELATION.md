# A cube-root divisor test and a correlation supported on two composites

The exact issue inequality is B≤(1−c)U for a fixed c>0 at every required even n. On 1<m<n, (m,n)=1 and P⁻(m)³>n, let P,S be the prime and semiprime masses, each m counted once with Λ(n−m). Then U=P+S, B=S−P, and 7P−S≥0 suffices for c=1/4. The deductions here are on paper under Dirichlet ERH. They give a sufficient fixed-target bound involving only pairs of composites and identify the part of that bound still missing. No exact issue proof has passed the checker. [Starting point, equations (9)–(11)](B012_MIDPOINT_DIVISOR_TEST.md#the-remaining-divisor-with-a-prime-above-the-two-fifths-power)

## What happens to the two large primes

The mixed second log difference suggested in the previous checkpoint has both signs on actual prime rows, even with the same target and the same small factors. At n=2³² take v=15pq, p=7151. For q=20047 and q=37463 the partners n−v are respectively the primes 2144625841 and 276498601. Both p,q exceed n^(2/5). At width 1/32 the sums of the old W at p,3p,5p,15p with signs +,−,−,+ were −0.78102 and +0.02239. The program below checks every prime by sieve or trial division. Pointwise curvature on these rows does not prescribe their sign.

Use a different auxiliary test. Write Z=log n, y=n^γ for fixed small γ>0, and take all profiles below on 1<v<n, (v,n)=1. For 0≤λ≤1 put

    Gλ(v) = 1_{P⁻(v)>y} μ²(v) Z⁻¹ Σ_{d|v, d³≤v} μ(d) [log v−λ log d],
    L(v)  = (log v/Z) 1_{v prime, v>y},
    Dλ(v) = Gλ(v)−L(v).

The letter λ here is a slope parameter. Liouville signs are written explicitly as (−1)^Ω. For squarefree v remove every prime above v^(1/3), and call the product of the remaining primes T. If T³≤v, the tested divisors are exactly all divisors of T. The sum of their Möbius coefficients is zero for T>1. The log moment is −log T when T is prime and zero if T has two or more distinct factors. Thus Gλ on these rows is log v/Z for T=1, λ log T/Z for prime T, and exactly zero otherwise. If v has two primes above v^(1/3), T³<v automatically. This disposes of every such row with composite T for either sign of the left weight. It applies in particular to both parities of the earlier two-large-prime remainder S with at least two factors.

A reflected criterion can also absorb the positive exceptions exactly. Let C equal Gλ on squarefree semiprimes and on three-prime v with two factors above v^(1/3), and vanish elsewhere. Here and below the y and unit masks apply. This is nonnegative. Its ordinary mass in units n/Z is at most

    log 2 + λ log(3/2) + λ/4 + o(1).

For the first two terms integrate 1 on 1/3<t≤1/2 and λt on 0<t≤1/3 against dt/[t(1−t)], using the smaller prime's log proportion t. For the third, the small prime's log cancels its reciprocal proportion. The integral is λ/2 times the integral of dx dz/(xz) over x,z>1/3, x+z<1. This triangle has area 1/18 and 1/(xz)<9. Removing factors below y or dividing n can only decrease the bound. In the auxiliary convolution with A=7(L−C)−Aₛ, where Aₛ indicates the original cube-root-rough semiprimes including squares, the identity A*(L+C)=7(L*L−C*C)−Aₛ*(L+C) is exact. Gλ−L−C vanishes everywhere on the two-large-prime class. On the other squarefree triples its value is zero or negative. If λ=1/6 then 7(1−log 2−λ log(3/2)−λ/4)−log 2>0.68. Its associated principal term still needs a bound on the complementary signed sum. The ordinary masses used here follow by the prime number theorem on fixed log-proportion intervals, with γ held fixed. The uniform mixed-moment argument below applies to C as well by separating at most three prime variables, or just to L and Aₛ in the criterion that follows.

## An exact reduction with no prime partner in the remaining sum

Write convolution at n as *. Since Dλ=Gλ−L, two exact expansions give

    7L*L−Aₛ*L = 7Dλ*Dλ + Aₛ*Dλ + 7(2L*Gλ−Gλ*Gλ)−Aₛ*Gλ.                     (1)

Both entries of Dλ*Dλ are squarefree rough composites. Aₛ*Dλ also has composite inputs on both sides. The comparison to the issue has the correct direction:

    (7P−S)/Z ≥ 7L*L−Aₛ*L−O(n^(1/2+o(1))).                                   (2)

For the positive term use log m/Z≤1. Prime inputs below the original cube-root cutoff cost at most O(n^(1/3)); the omitted proper prime powers on the negative side cost O(n^(1/2+o(1))), including their endpoints. Primes ≤y on the reflected side cost O(y). The original Λ weights, gcd, squares and strict roughness threshold are intact. The reduction uses the same ordinary prime label at m and n−m, with θ(p)=log p. Both synthetic controls fail this premise on the original support: at n=64 the plus control vanishes opposite the prime 3 because 61 is prime, and the minus control vanishes opposite 29 because 35 is semiprime. Their original ratios are +1 and −1 when their unsigned masses are nonzero.

Here are the principal terms in (1), with their accuracy as γ becomes small. Let Dₙ=𝔖(n)n/Z², where 𝔖(n)=(n/φ(n))Π_{p∤n}(1−1/(p−1)²). Let ρ denote Dickman's function, equal to one on [0,1], zero on negative arguments, with uρ′(u)=−ρ(u−1) for u>1. Use η for Euler's constant and put u=1/(3γ). Then

    kλ = exp(−η)[3uρ(u) + λ∫₀^{u−1}ρ(s)ds].
    (L*Gλ, Aₛ*Gλ, Gλ*Gλ)/Dₙ = (kλ, (log 2)kλ, kλ²) + O(eγ) + oγ(1).         (3)

Here eγ tends to zero more rapidly than any fixed power of γ. All target errors are uniform for large even n at fixed γ. In particular kλ→λ. The proof below also gives the mixed versions for the second cutoff used later.

**Local arithmetic.** In the bulk m,v≥n/log^E n one may omit the squarefree mask on a rough variable during the principal calculation. The number with a squared prime >y is O(n/y+√n), and divisor multiplicities cost n^o(1). The same estimate handles errors from a prime >y dividing n or a shared large prime in the integer count, since a shared prime in an actual pair divides n. For the corresponding two-divisor principal sums the reciprocal contribution of a shared prime >y is O_γ(n^(−γ+o(1))). Discarding either endpoint costs o(Dₙ) for E sufficiently large: on rough support the divisor/factor counts are bounded in terms of γ, and the left indicators are bounded. The principal endpoint estimates follow either from the full rough reciprocal divisor sum or by replacing endpoints by fixed small positive proportions and then sending them to zero.

For L*Gλ or Aₛ*Gλ, expand d with P⁻(d)>y and impose the remaining primes ≤y on v using upper and lower sieve weights at level n^a. One can take any sufficiently small fixed a with 1/3+a<1/2. Perform this separately for each sign of μ(d), using the nonnegative factor log v−λ log d. A reduced progression modulo d times the sieve modulus gives its principal mass and an O(n^(1/2+o(1))) prefix error under Dirichlet ERH for either left profile. For primes this is the twisted prime estimate. For Aₛ use its two primes >n^(1/3), prime-product cutoff separated by truncated Perron and correction of repeated primes. The nonprincipal character occurs on both variables, giving a product of square-root bounds on each dyadic box. Prime factors dividing n are excluded. If a large prime divides the tested modulus, the principal unit correction is negligible after reciprocal summation: a left prime sharing it is either small itself or, for Aₛ, a multiple of that prime; the reciprocal-modulus correction after exchanging the finite sums is O(n^(1−γ+o(1))). Sharp d³≤v and bounded log weights are handled by partial summation. For the three-prime positive profile C the two extra angular cuts compare integer monomials, for example q²>pr. Truncated Perron for ratios with polynomial-size integer numerator and denominator separates these variables with logarithmic losses; equality of distinct-prime monomials is treated directly. In a repeated-prime diagonal p²q the single prime q still gives a square-root bound, even when the squared character on p is principal. [Prime and two-prime estimates](B012_ROUGH_MAJOR_ARCS.md)

On the retained reduced classes the bad density at a small prime ℓ is 1/(ℓ−1) for ℓ∤n and zero otherwise; L and Aₛ have no small factors in the bulk. For C all factors are >y by its definition. Mertens' product gives the sifted density (1+o(1))exp(−η)𝔖(n)/(γ Z). Primes dividing n above y change this by 1+o(1) uniformly. The dimension-one fundamental lemma incurs relative error O(exp(−c a/γ)) for γ sufficiently small compared with a. This weaker exponential form suffices here. The absolute reciprocal sum over rough d≤n is O(1/γ) by the Euler product, so the signed result costs at most O(γ^(−C) exp(−c a/γ))Dₙ. The sum of progression errors costs n^(1/2+1/3+a+o(1)). [Koukoulopoulos, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

For Gλ*Gλ select the two rough divisors d,e first. On (d,e)=1 the two divisibilities specify one residue modulo de. Sieve the remaining forbidden residues of m modulo primes ≤y. There are two at primes not dividing n and one at primes dividing n, including 2. The product is (1+o(1))exp(−2η)𝔖(n)/(γ Z)², and the dimension-two fundamental lemma has the same form of relative error. For a sieve modulus l there are at most 2^ω(l) residue classes. After partial summation, summing the integer progression errors costs n^(2/3+a+o(1)). For both local calculations first sum congruences with the original cutoffs; in the principal integrals log m/Z and log v/Z tend to one in the bulk. The signed prime-simplex measures are finite for each fixed γ, their moving boundaries have zero limiting measure except for the divisor 1, which is retained exactly.

**Scalar calculation.** The sum of μ(d)/d for rough squarefree d≤y^w tends to ρ(w) at each fixed w>0. Expand by the number j of primes, with sign (−1)^j/j!, and use the prime number theorem for the reciprocal measures dt/t on t=log p/log y≥1. The integrals have Σtᵢ≤w. Their sum satisfies the delay equation for ρ by differentiating the simplices. The analogous sum with an extra factor log d/log y tends to −∫₀^{w−1}ρ(t)dt, by marking one of the prime factors. Replacing 1/d by 1/φ(d) changes these fixed-γ integrals by o(1). This gives (3). The identities uρ(u)=∫_{u−1}^uρ and ∫₀^∞ρ=exp(η) may also be obtained from the delay equation and its Laplace transform, respectively. Indeed the Laplace transform of the signed reciprocal measure is exp(−∫₁^∞exp(−st)dt/t); dividing by s and taking s↓0 gives exp(η). The recurrence gives factorial decay of ρ. [Dickman function and sieve background](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Why the signs of the composite pairs matter

Take λ=1. A squarefree triple with one prime above v^(1/3) and smaller-prime log proportions a,b≤1/3 has D₁=−log p/Z if a+b>1/3, and D₁=0 otherwise. On the negative region the magnitude divided by log v/Z is exactly the remaining proportion 1−a−b. Its integral against the unordered reciprocal prime density cancels that last proportion. As γ tends to zero the resulting ordinary negative mass in units n/Z is

    (1/2)∫₀^{1/3} da/a ∫_{1/3−a}^{1/3} db/b = π²/12.

The other triple configurations have nonnegative weight. On a balanced distinct semiprime with both factors >n^(1/3), D₁=log v/Z and Aₛ=1. Consider just pairs consisting of one such semiprime and one negative triple. Both orders in 7D₁*D₁ and the one order in Aₛ*D₁ give negative sign. Averaged over even targets in [X,2X], their magnitude divided by the sum of Dₙ tends, as γ↓0 after X→∞, to 15(log 2)π²/12>8.55. The positive principal allowance in (1) tends only to 7−log 2<6.31. To verify the averaging, sum over the two prime products first in the triangle X≤m+v≤2X, then use the prime number theorem in their fixed angular boxes. The bulk log ratios tend to one and truncating the simplex at γ loses a quantity tending to zero by absolute integrability. For fixed γ, a common prime costs O_γ(X^(2−γ+o(1))). All primes are odd, so every counted sum is even. Finally Σ_{X≤n≤2X, even}𝔖(n)n∼3X²/2 by expanding the convergent mean Euler product; its local factor averaged over target residues is one, including the odd targets with zero singular series. Thus on some actual targets this single negative family already exceeds the available allowance. Keeping only negative terms in a pointwise lower bound cannot establish (1).

An angular comparison illustrates a separate limit. On a rough prime simplex of total exponent one let ν be the ordinary unordered reciprocal prime measure, including its atom of mass one at the prime shape. Let χ(x)=(−1)^j on a j-factor shape. The nonnegative symmetric pair measure (1−χ(x)χ(z))ν(dx)ν(dz) has zero prime-prime mass and twice the independent balanced-semiprime–prime mass. Its predictions for every bounded left profile F against Gλ on the right differ from independent predictions by (minus) the product of the two parity-twisted integrals. The right twisted integral is exponentially small as γ↓0. In detail, specifying the subset of factors in the divisor d reverses its Möbius sign inside χ. The marked subset has positive rough reciprocal measure, with an atom at zero and total O(1/γ) on [0,1/3]. The unmarked factors of total exponent 1−t have signed density ρ′((1−t)/γ)/γ by the same simplex expansion. Since 1−t≥2/3, this gives O(γ^(−2)ρ(2/(3γ)−1)). This comparison has only angular coordinates. It cannot realize the actual equation m+v=n. In particular, results on unrestricted reflected Liouville signs do not by themselves give a bound with both prescribed rough composite weights. Mangerel's GRH theorem concerns ordinary Liouville labels and supplies no such support or weights. [Mangerel, Theorem 1.2 and Proposition 1.4](https://arxiv.org/pdf/2412.17199)

## Removing the small denominators on both legs

Fix 0<δ<1/16, θ=1/2−δ, ε=3δ/2, and then sufficiently small γ compared with δ. For λ=1 mark the actual prime supplying log(v/d). For each squarefree rough v this rewrites G₁ as

    Z⁻¹ Σ_{p|v} log p Σ_{d|v/p, d³≤v} μ(d).

Let H(v) be this sum restricted to pd≤v^θ and let K=G₁−H. All unit, rough and squarefree masks remain. On a prime v>y, K=L exactly. Put E=K−L, supported entirely on composites. Equation (1) is also an exact identity with (Gλ,Dλ) replaced by (K,E).

For the three mixed moments in (3) replace kλ by

    k = exp(−η) [(1−θ)/γ + 1] ρ(1/(3γ)).                                      (4)

Errors are O(e_{γ,δ})+o_{γ,δ}(1), where one can take O_δ(γ^(−C)exp(−cδ/γ)) for the sieve contribution. In particular k→0. For H the modulus pd≤n^θ and each modulus gets at most 1/γ marks. One can take a=δ/4 in the preceding proof. In H*H the cost of integer progression errors is at most n^(2θ+a+o(1)); the prime and semiprime errors for a single H cost at most n^(1/2+θ+a+o(1)). Over the marked prime t=log p/Z the reciprocal log weight supplies dt. Requiring d coprime to p costs o(1) since p>y. In the bulk the coefficient for H is

    exp(−η)/γ ∫_γ^θ ρ(min(1/3,θ−t)/γ) dt.

Subtract from k₁ in (3) and use uρ(u)=∫_{u−1}^uρ. This gives (4) for θ>1/3+γ. Mixed integrals factor on the two divisor sides after discarding the negligible shared large primes. These calculations require the split by the total marked modulus pd. Splitting only by p would give a different principal term.

Collect all marks with q=pd. For a remaining v=qr define the signed coefficient

    w(q,r) = −μ(q) Z⁻¹ Σ_{p|q, p prime, (q/p)³≤qr} log p,                     (5)

on squarefree qr coprime to n, P⁻(qr)>y, r>1, q>(qr)^θ and P⁺(qr)³<(qr)². It is zero otherwise. Then E(v)=Σ_{qr=v}w(q,r) exactly. To justify the dominant-prime deletion, if p₀≥v^(2/3) then v=p₀T, T≤v^(1/3). For the p₀ mark all divisors of T occur above the pd cutoff and their signs sum to zero when T>1. All other marks give pd|T and fall below the cutoff. Prime v itself was removed by L. On the remaining composite integers q=v is impossible, since it would require a prime p≥v^(2/3). At fixed q the large-prime mask in (5) can be imposed solely on P⁺(q): r<v^(1−θ)<v^(2/3). For a given mark p its remaining real m=qr interval has m>(P⁺(q))^(3/2), m≥(q/p)³, qy<m<q^(1/θ). If v has two primes above v^(1/3) and a nontrivial remaining product, the contribution of either marked prime above v^θ also vanishes separately by the full divisor sum on that product.

Write a(q,r)=1 when r≤q are primes, r³>n and (qr,n)=1, zero otherwise, with the common range 1<qr<n. A square has just one assignment. The physical residual of (1) is

    T(n) = Σ_{qr+bk=n} [7 w(q,r)+a(q,r)] w(b,k).                              (6)

Every summand has (q,b)=1. Both complementary factors exceed y. Both denominators exceed their respective input to the power θ, also for a(q,r) since q≥√(qr). Every q mark in (5) retains its sign and log. There is no average over target n in (6). The source equation from the cofactor attack has the same linear form, but these weights and cutoffs were derived on the issue detector itself. [Earlier dense denominator shell](B012_W64_DENOMINATOR_PAIRS.md)

## The part with a long progression of complementary factors

The whole part of (6) with qb≤n^(1−ε), in units Dₙ, equals

    7 exp(−2η) ρ(u)² (1−ε−2θ)²/(2γ²) + O(e_{γ,δ}) + o_{γ,δ}(1).                (7)

After removing endpoints below n/log^E n, a(q,r) has q≥n^(1/2−o(1)) whereas b≥n^(θ−o(1)). Their product exceeds this cutoff because ε>δ. In the remaining w*w term, fix the coprime q,b. Write r=r₀+bj, k=k₀−qj, enumerating every integral solution with its true multiplicity. For every prime ≤y, q and b are units. The two forbidden residue classes in j coincide if and only if the prime divides n. Roughness of r,k thus has the same dimension-two local product as in (3). Square factors of either actual input, or a common large prime with n, are negligible in aggregate by the earlier bounds. The unweighted progression length per m-interval is its length divided by qb, up to O(1). Each pair of marks in (5) specifies just an interval from each side. The upper and lower sieve of level n^(ε/4) now costs at most n^(1−ε+ε/4+o(1)) in rounding and residue errors across all q,b and marks, since the count of denominator pairs with qb≤n^(1−ε) is O(n^(1−ε)log n). The absolute reciprocal sums of marks are bounded by a power of 1/γ. This establishes the local main term without treating the signed denominator coefficients as independent at an actual hit.

In the bulk, the exponents x=log q/Z and z=log b/Z range over x,z≥θ and x+z≤1−ε. Each is strictly below 2/3, so the dominant-prime deletion is automatic there. For a q mark p put t=log p/Z and s=log(q/p)/Z. The marked q has signed reciprocal density at x=t+s equal to ρ(u): the log-weighted prime t supplies length measure, and every s in [0,1/3] is admissible since x≥θ>1/3+γ. Summing the signed rough reciprocal divisor measure through 1/3 gives ρ(u), including the atom at q/p=1. The b density is the same. The triangle has area (1−ε−2θ)²/2. Fixed-γ prime-product integrals justify restoring all cross-coprimality requirements with o(1) loss. This proves (7), including its sign.

Consequently (1), (2), (4) and (7) reduce the unresolved pointwise estimate to the signed high part of (6) with qb>n^(1−ε). For any such coprime pair there are at most 1+n/(qb)<1+n^ε physical hits. A fixed positive lower margin on this high part, larger than the displayed calibration errors, would suffice at large even n. An equivalent sufficient criterion with an explicit positive comparison and the common Fourier frequency follows below. The constants δ and γ are fixed before sending n to infinity.

## A short-window comparison and the common Fourier frequency

Let Tₕ denote (6) restricted to qb>n^(1−ε). For an integer t near n define Tₕ,n(t) by keeping the original coefficient arrays and all their cuts frozen at n and imposing qr+bk=t. Keep (q,b)=1, and the masks for n on each input. In particular Tₕ,n(n)=Tₕ(n). Put B₀=Z exp(−√(log Z)), W=Π_{p≤B₀}p, J=ceil(√n log^C n) for sufficiently large fixed C. Then W=n^o(1) and JW=n^(1/2+o(1)). Put

    Av = Σ_{|j|<J}(J−|j|) Tₕ,n(n+jW)/J²,      Δ=Tₕ(n)−Av.

For each even n, Av/Dₙ is 7−log 2 minus the calibrated principal terms from (1), (4) and (7), up to O(e_{γ,δ})+o(1). In particular

    (7P−S)/Z ≥ (7−log 2)Dₙ + Δ + O(e_{γ,δ}Dₙ) + o_{γ,δ}(Dₙ).                  (8)

To see this, apply the physical identities and the progression estimates at each t=n+jW, with the same Z,y and base cutoffs. Keeping m,v<n instead of the full t range costs O_γ(JW)=o(Dₙ). All the bulk log proportions differ by o(1), uniformly. The cube-root cutoff in Aₛ is already frozen. A prime above y that divides n or t, or a common prime in the two candidate inputs, costs O(n^(1−γ+o(1))) per target after summing multiplicities. Smaller common primes are forbidden by roughness. Further, 𝔖(t)/𝔖(n)=1+o(1) uniformly: the targets agree at primes ≤B₀, the sum of reciprocals for B₀<p≤Z is O(1/√(log Z)), and the corresponding sum over prime divisors of either target above Z is O(1/log Z). Thus the calibrated averages have the same constants as the single target.

It remains to average L*L and Aₛ*L on the same shifts. Fix the first input m in the bulk. The second prime lies in class n−m mod W; on a reduced class its triangular mean is W/(φ(W)Z) plus O(√n log^C₁ n/J), by Dirichlet ERH and partial summation. Choose C>C₁+4. The nonreduced classes supply no bulk prime. The first input occupies the φ(W)-unit classes uniformly up to O(W√n log^C₂ n) in their aggregate mass, by the prime or two-prime progression estimates. The number of allowed first classes is Π_{p|W}(p−νₚ), with νₚ as above. Multiplying by W/φ(W)² gives the truncated singular series, equal to (1+o(1))𝔖(n). This proves that the two normalized averages tend to 1 and log 2. Only the high-part estimate in (8) uses all the factorization labels. [Related short-window estimates for the original detector](B012_ROUGH_LOCAL_WINDOWS.md)

Write e(t)=exp(2πit). Let U(α) be the finite sum of [7w(q,r)+a(q,r)]w(b,k)e((qr+bk)α) over the allowed high pairs of denominators and all their independent cofactor entries, including (q,b)=1. Define Fⱼ(t)=|Σ_{0≤j<J}e(jt)/J|². By exact Fourier inversion

    Δ = ∫₀¹ e(−nα)[1−Fⱼ(Wα)] U(α) dα.                                        (9)

Thus both denominators and all choices of their marked primes use the *same* target phase. Equivalently a finite Fourier grid of size greater than 2n+JW reproduces (9) exactly. Subtracting a pointwise modulus or independently smoothing the two legs changes this identity.

## Removing a range of rational frequencies on the high pairs

Take a fixed bulk γ₀n≤m,v≤n (γ₀>0). The discarded endpoints contribute O_γ(γ₀Dₙ)+o_{γ,γ₀}(Dₙ) to Δ: for the physical sum use the upper two-form sieve on the interval m<γ₀n or v<γ₀n, dimension two with y=n^γ; the bounded rough multiplicities may depend on γ. The same bound holds for all the shifted targets above, with their comparable singular series. Choose γ₀ after γ to make this loss arbitrarily small.

Put τ=θ−1/3. On the retained high-pair version of (9) all arcs

    α=a/l+β,    (a,l)=1,   1≤l≤n^A,    |β|≤n^(−1+B),
    A,B≥0 fixed,   5A+4B<τ                                                         (10)

together contribute o_{γ,γ₀,δ}(Dₙ) under Dirichlet ERH. For θ=0.49 this includes A=B=0.017. The range is independent of how small γ was chosen. Arcs are disjoint for large n. This estimate applies to the specified marked cube-root weights; it does not assert the same bound for other cofactor kernels.

Here are details of the proof. Split the two signed coefficients into their actual prime marks as in (5); on an a-term use its larger prime for the mark. Every distinguished prime p satisfies p≥m^τ because q>m^θ and q/p≤m^(1/3); the a-mark is ≥√m. Repeat on v. Hold all remaining factors fixed and write m=ip, v=jp′. Their reciprocal sums 1/i,1/j, with multiplicity, are O_γ(1) on each side by the rough Euler product and the bounded number of possible subsets. The within-leg cutoffs become intervals on the distinguished primes. For example the dominant-prime cut on a fixed other factor gives a lower bound on p, while the same cut on p gives an upper bound. The high-pair cutoff couples the marks only through mv>n^(1−ε)rk, where r,k are fixed in each such pair. The constant-sign coefficients are products of bounded log weights. All integer coprimality and distinctness conditions on fixed factors are retained. For a variable prime they can exclude at most O(log n+1/γ) specific prime values from its row, including coincidence with the other mark. The squares on the a-side cost O(n^(3/2+o(1))) before integration. These losses are power saving on (10).

For fixed remaining factors, replace each distinguished prime sum by its integral against dt/log t. For the rational phase on m the coefficient is μ(lᵢ)/φ(lᵢ), where lᵢ=l/(l,i); it is independent of the reduced numerator a. The other factor uses lⱼ. For verification expand the reduced additive phase in Dirichlet characters modulo lᵢ. The sum of the absolute Fourier coefficients is ≤√φ(lᵢ) by Cauchy and character orthogonality. Nonprincipal partial prime sums and the principal integral approximation have square-root prefix errors up to log powers under Dirichlet ERH. The remaining phase has variation O(1+n|β|) on each interval. Sum the individual errors using √(n/i)≪_{γ₀}(n/i)n^(−τ/2) whenever the row is nonempty. The first replacement can hold the other prime fixed, and the second can hold the first continuous variable fixed, so the moving hyperbola cut is preserved. The total error per α is O(n^(2−τ/2+A/2+B+o(1))). There are O(n^(2A)) arcs of length O(n^(−1+B)), giving o(Dₙ) by (10).

For the resulting integrals in m,v, the reciprocal factors are bounded by O_{γ₀,τ}(1/(ij Z²)). After extracting these bounds the two separate log factors have bounded total variation and derivatives O_{γ₀,τ}(1/n) on their intervals. The oscillatory double integral, including mv>C₀ for the fixed cutoff C₀, is bounded there by

    O_{γ₀,τ}(n² (1+n|β|)^(−3/2)).

For n|β|≥1 integrate once in v. The straight boundary terms give a second 1/|β| by integration in m. For the bulk derivative term interchange the integrals and integrate in m with v fixed. At the curved boundary the phase is m+C₀/m; where it meets this bulk box its second derivative is comparable to 1/n. The one-variable second derivative estimate and partial summation give O_{γ₀}(n(n|β|)^(−1/2)) there, in addition to the first 1/|β|. This explains the integrable exponent even with the product cutoff. The trivial area bound suffices when n|β|<1.

If l|W, the multiplier 1−Fⱼ(Wα) is O((JW|β|)²)=n^(−1+2B+o(1)). Even summing the individual numerators absolutely, these arcs are negligible in the indicated range. If l∤W, Fⱼ(Wα)≪l²/J² since ||Wa/l||≥1/l and W|β|=o(1/l). Its total absolute error over (10) is negligible. The remaining sum over a is now **signed** and gives the Ramanujan sum c_l(n). For nonsquarefree l the main term is zero: if p²|l and p∤n then c_l(n)=0, while if p|n every retained i,j is coprime to p and μ(lᵢ)=μ(lⱼ)=0.

For squarefree l average the two reciprocal-totient factors over i,j. The rough reciprocal mass of multiples of d|l among i is at most O_γ(1/d) for rough d (and zero if d has a prime ≤y). Thus Σ_i 1/(iφ(lᵢ))≪_{γ,A}1/φ(l); expanding φ((i,l)) by divisors costs at most 2 to the number of prime factors of l above y, bounded by 2^(A/γ). The j bound is the same, even after dropping cross restrictions for this absolute upper estimate. Integration in β therefore costs O_{γ,γ₀}(n/Z²) times Σ_{l∤W} μ²(l)|c_l(n)|/φ(l)². Its Euler-product tail is o(𝔖(n)): the sum of 1/(p−1) over p|n above B₀ is o(1), and the tail at p∤n is bounded by Σ_{p>B₀}1/(p−1)²=o(1). The whole absolute Euler product is O(𝔖(n)). This proves (10).

The unresolved estimate is a lower bound for the signed integral in (9) outside (10). For example a bound ≥−(7−log 2−0.1)Dₙ on that bulk complement at every large even target would suffice after choosing γ and then γ₀ so that the two error allowances are smaller than the margin. A finite bridge would still be required. No such pointwise bound is established here.

### Orthogonality across the reduced numerators

Keeping the reduced numerators together extends (10) to

    2A+4B < τ.                                                                  (11)

For θ=0.49 one may take A=B=0.025, or A=0.07 and B=0.002. In the latter case the conductor bound is larger and the arcs are narrower.

For a proof, keep i,j as above. Separate the exact product cutoff for integer denominators by the truncated Perron formula at floor(n^(1−ε))+1/2, with integration height n^C₃ for sufficiently large fixed C₃. Its cost in absolute integral norm is O(log n) on a line with real part 1/log n. The error is O(n^(−10)) per term by the half-integer gap for the integer product. This produces prime twists p^(it), p′^(it) with polynomial |t|. Under Dirichlet ERH every character twist of either prime sum differs from its principal weighted integral (zero for a nonprincipal character) by O(n^(B+o(1))√(n/i)), or with j on the other side, uniformly in t. This is the same explicit-formula bound used in the product-cutoff prime estimates: shift the truncated Perron integral of −L′/L(s−it,χ) to 1/2+1/log n, take the principal pole separately, then remove prime powers and integrate the remaining bounded log weights. The factor n^B pays for the additive β phase. When both sides are principal, reversing the separation gives the curved-boundary integral above. For the continuous variables the narrow region within 1/4 of the half-integer product cutoff can be treated directly: its area is O_{γ₀}(n²/n^(1−ε)) times the product of the bounded densities. This is power saving after summing the indicated arcs. Away from that region the Perron error has arbitrarily high power saving. Cross exclusions for a variable prime again have at most O(log n+1/γ) entries for each fixed box and the other variable. [Hybrid prime twists and separation in this repository](B012_ROUGH_MAJOR_ARCS.md)

At l∤W the negligible Fejér piece can be removed first. Write each separated prime sum as its rational main term plus a remainder Rᵢ(a). Upon summing the product there are two mixed terms and a product of two remainders. For a single remainder its Ramanujan projection satisfies

    |Σ_{a mod l}^* e(−na/l) Rⱼ(a)| ≪ l n^(B+o(1))√(n/j).

Indeed expand c_l(jp′−n)=Σ_{d|l, d|jp′−n}d μ(l/d). Each solvable congruence is one reduced class modulo d: (j,n)=1 rules out (j,d)>1, and a class which is not reduced gives no prime on the interval since its primes exceed l. Equidistribution of units gives exactly the rational main term being subtracted. Apply the progression error separately and sum d over divisors of l. Multiplication by the other main term and harmonic averaging over i cost only O_{γ,A}(1/φ(l)) beyond its unphased size. This last estimate also holds for nonsquarefree l since φ(l)/φ(lᵢ)≤(l,i) and i is squarefree with only primes >y. Thus summing all mixed errors over l and integrating in β gives O(n^(1−τ/2+A+2B+o(1))).

For the product of two remainders use the exact orthogonality calculation before taking a triangle inequality. If c=lᵢ, the additive character expansion in multiplicative characters has coefficients τ_c(χ)/φ(c); their squared absolute sum is one. All reduced residues modulo c occur equally often as a runs through the units modulo l. Therefore

    Σ_a^* |Rᵢ(a)|² ≪ φ(l) n^(2B+o(1)) n/i.

Cauchy for the two remainders costs only φ(l)n^(2B+o(1))√(n/i)√(n/j). Summing over the fixed cofactor products, the moduli and the β intervals gives O(n^(1−τ+2A+3B+o(1))). Both error exponents are <1 in (11). For l|W use the same expansion or the trivial bound on U and the Fejér saving: W=n^o(1), there are at most n^o(1) such numerators over all divisors of W, and the total is O(n^(3B+o(1))) with |U|≪_γ n². The principal–principal term for l∤W still has the integrable curved-boundary estimate and the Ramanujan tail proved above. This gives (11) on the actual restricted pairs. Squareful conductors can retain a nonzero product of remainders when both main terms vanish; (11) bounds this term in aggregate.

### Keeping the oscillation in the smooth integral

Two refinements enlarge the result. The entire bulk contribution is negligible if

    2A+2B < τ.                                                                  (12)

In the larger range 2A+B<τ the principal and both mixed projections are negligible in aggregate. Only the product of the two centered marked-prime sums can contribute there at issue scale. For θ=0.49, (12) allows A=B=0.039. With A=0.04 and B=0.05, the mixed estimate applies while (12) does not. These strict inequalities avoid limiting-exponent claims.

For the double remainder, preserve the separated prime-product cutoff from the previous argument. On the fixed bulk interval write a smooth compact extension of e(βm) in the coordinate x=log(m/n), equal to the original factor on the whole bulk. Its Fourier transform in x has L¹ norm O_{γ₀}((1+n|β|)^(1/2)): split at 1+n|β|, use Plancherel and Cauchy on the low frequencies, and use the L² norm of the first derivative and Cauchy with 1/|t| on the tail. Frequencies above n^C₃ can be discarded with arbitrary power saving by increasing C₃. Each resulting multiplicative twist of the distinguished prime still has polynomial height and the same square-root character error. The sharp one-dimensional input intervals remain with the prime sums. Consequently the factor n^(2B) in the double-remainder Cauchy estimate can be replaced by 1+n|β|. The integrated cost is O(n^(1−τ+2A+2B+o(1))).

The mixed term can be bounded without Perron separation, after reversing it on that term. Where a continuous variable meets the product cutoff, a strip of width one in the product of the denominators causes at most O(n^(1+ε+o(1))) in the full unnormalized mixed sum: for each discrete prime on the other leg the continuous bulk interval loses length O_{γ₀}(n/n^(1−ε)), with the reciprocal factors as in the double integral. The same strip covers changing the rounded threshold back to the specified real threshold. This is negligible when integrated over the stated arcs.

For example, integrate the i-leg first, pulling out its rational main factor and its reciprocal density bound 1/(iZ). With t=n|β| the weight on v then contains

    B(v) = e(βv) ∫_{m₀≤m≤m₁, mv>C₀} f(m)e(βm) dm,

where f and its total variation are bounded on a fixed bulk interval. Uniformly there |B(v)|≪n/(1+t). As a function of log(v/n) its weak derivative is O_{γ₀}(n). In fact the derivative of the exterior phase costs at most O(t)|B|, and the moving lower endpoint C₀/v has log derivative O(n) whenever it lies in the allowed interval. The integral is continuous when it fills or empties. Extend with a smooth cutoff on a slightly larger fixed bulk interval. The same Plancherel argument, now with these *two different sizes*, bounds the L¹ norm of the Mellin transform by O_{γ₀}(n/(1+t)^(1/2)). A polynomial-height truncation is enough by the first-derivative tail bound. The logarithm from a marked second prime may be kept in its own partial sum. Applying the Ramanujan progression argument to these twists gives the former mixed modulus bound times (1+n|β|)^(−1/2), with its n^B loss removed. Its β integral costs O(n^(−1+B/2)). Thus the mixed terms together cost O(n^(1−τ/2+A+B/2+o(1))). This proves the stated larger mixed range and (12). The principal–principal term retains the curved-boundary bound through both extensions.

### What the same bounds remove beyond (12)

On a dyadic annulus l of order n^A, a prescribed family of at most O(n^(A−s+o(1))) moduli has the same principal Ramanujan tail. In the mixed and double errors the modulus counts above save respectively n^s. The whole contribution is negligible when 2(A−s)+B<τ and 2A−s+2B<τ. In particular for powerful moduli (each prime divisor occurs at least squared) it suffices that

    (3/2)A+2B<τ.                                                               (13)

Such integers up to Q number O(√Q), by writing each as a²b³ with b squarefree and summing √(Q/b³). Dyadic summation introduces only logarithms. For θ=0.49, (13) includes A=0.09 and B=0.008. This includes the double remainder, which the nonsquarefree principal zero alone could not remove.

There is also a signed projection within the double remainder for **prime** l. Expand Rᵢ(a),Rⱼ(a) on the unit characters χ,ψ, keeping the same denominator and numerator a. Fix ξ=χψ before summing a. If l∤n the common-target coefficient has magnitude one for ξ principal and √l otherwise. The sum of the absolute products of the two additive Fourier coefficients along χψ=ξ is at most one by Cauchy: each coefficient vector has squared norm one, also if l divides i or j (the additive phase is then constant). With the separated hybrid twists this bounds each such projection by |Σ_a^*ξ(a)e(−na/l)| times n^o(1)(1+n|β|)√(n/i)√(n/j). If l|n only the principal product survives. Its extra factor at most l costs n^(A+o(1)) summed over prime divisors of this individual n. These estimates allow any preassigned ≤l^s product characters per prime, 0≤s<1/2, to be discarded from the double remainder when

    (3/2+s)A+2B<τ;       for the principal product alone, A+2B<τ.                (14)

Here the Fejér piece is negligible for l∤W by the same estimates (or take it out before splitting the numerator sum); for l|W retain its suppression. The assertion concerns the double remainder only where the larger mixed range does not apply. For instance at θ=0.49, A=0.06 and B=0.025, (12) does not apply, both mixed terms are negligible, and (14) removes up to l^(1/5) prescribed product characters per prime. Outside these families the sum over both characters and its true target Gauss coefficient is still required.

For composite moduli one can remove an entire range of **primitive conductors of the product**, with the same n across all moduli. If ξ modulo l is induced by a primitive character of conductor f|l, inclusion-exclusion on the primes of l outside f gives

    |Σ_{a mod l}^* ξ(a)e(−na/l)| ≤ √f τ(l) (n,l/f).

Indeed, after inserting a squarefree divisor d of the primes outside f, the remaining additive character sum runs over f times s=l/(df). It vanishes unless s|n. If s|n it is s times a primitive Gauss sum of magnitude at most √f, including the trivial primitive character at f=1. The coefficient bound along χψ=ξ is again one by orthogonality, also for nonunit i,j via pullback to the units modulo l. There are at most f choices of primitive character at f. Summing these target factors over l≤n^A and f≤n^a gives O(n^(A+3a/2+o(1))), using Σ_{h≤X}(h,n)≤Xτ(n). Hence the double remainder restricted to **all** products with conductor ≤n^a is o(Dₙ) whenever

    A+(3/2)a+2B < τ.                                                            (15)

For the example A=0.06, B=0.025, θ=0.49, all products of conductor ≤n^0.03 can be removed, also at composite moduli. The remaining product-character sums must retain the target Gauss factor. At modulus 127 in the finite test below the principal product accounts for +0.825238, whereas all other products together account for −36.861982. Discarding the other products on the basis of the principal one would lose most of the signed value.

## Using every prime factor on a complete set of rational centers

Assume Dirichlet ERH. Fix the parameters in (5), taking the free exponents rational, and keep the bulk fixed. In the exact high-pair sum (9), the complete sets of arcs with

    Q < l ≤ 2Q,   Q of order n^A,   |β|≤T/n,   T of order n^B,
    A>0, B≥0,   2A+B<1                                                         (16)

have total contribution o(Dₙ). For example A=0.48 and B=0.015 are allowed. This includes every product character in the example following (15). The gain uses the prime character estimate on *every* free factor of the genuine composite inputs. Multiplying a target-dependent parity control into the reflected coefficient would couple the two arrays. The controls' equality cases on the issue support remain as in (2).

Here are details including the effects of sharp cuts and common factors. Expand q/p, r, b/p′ and k into lists of primes greater than y, distinguishing the log marks. There are boundedly many slots for fixed γ. Unordered lists may be represented by ordered ones divided by their permutation counts. Repeated primes within a squarefree input and common primes between q and b must be excluded. Impose only the required exclusions, by inclusion-exclusion over equalities of slots. In an intersection of equalities, hold fixed every prime occurring in a group of two or more slots. Unconstrained slots on opposite legs may take the same value. A square on the a-leg is counted once under its own ordering convention. The remaining inequalities are comparisons of integer monomials, including the coupled product cutoff, the bulk interval, and comparisons of primes. A cutoff on the ratio of monomials is separated with a logarithmic L¹ cost in Mellin frequencies. For details, clear the fixed rational exponents. Unequal integer monomials of polynomial size have a log gap at least n^(−C). Smooth the step in that gap, with the transition to the side giving the specified truth value at equality. Smooth compact extension on the size range has Fourier L¹ norm O(log n) (one integration by parts up to the transition frequency, two in the tail), and a sufficiently large polynomial truncation gives arbitrarily small total error. Only a bounded number of inequalities occur. This argument retains the actual numerator, denominator and multiplicity of each term. Use dyadic boxes on prime sizes. A box intersecting the bulk has the product of its side lengths, after including fixed factors, comparable to n on each leg up to constants depending on γ. Keep a fixed smooth cutoff equal to one on this enlarged bulk when using Fourier inversion.

For each l first specify the slots whose prime divides l and their values. The number of such choices is n^o(1). Write G₁,G₂ for their products with multiplicity. All remaining primes are units mod l. Write H₁,H₂ for the products on the two legs from the fixed groups of size at least two outside l. Put hᵢ=GᵢHᵢ and Xᵢ=n/hᵢ. If a group prime in a dyadic interval of size V occupies e₁,e₂ slots, then e₁+e₂≥2. Summing (H₁H₂)^(−1/2) over these assignments costs at most n^o(1), since each such group costs at most O(V^(1−(e₁+e₂)/2)). The remaining single-slot prime products have size comparable to Xᵢ. Each associated integer has at most n^o(1) representations in a box, even with all labels retained. Primes dividing n stay excluded.

Set cᵢ=l/(l,Gᵢ). Split the reduced additive phase on each leg into its exact unit-group mean sᵢ=μ(cᵢ)/φ(cᵢ) and its nonprincipal multiplicative characters modulo cᵢ. For each nonprincipal character all singleton factors carry this same nonprincipal twist, with possibly different Mellin parameters from the cutoffs. The prime estimates preceding (10) give O(n^o(1)√Xᵢ) for their *product*, uniformly in a further common twist of polynomial height. An empty product costs one. For cᵢ=1 the centered part is zero. Fixing multiples of primes from l at the start is essential to this argument. [Hybrid character bounds for primes](B012_ROUGH_MAJOR_ARCS.md#character-estimates-and-nonunit-residues)

To pass to detunings without a pointwise n^B loss, put the unit-character weighted measure in x=log(m/n). Its Mellin transform has the preceding uniform bound. Keep frequencies |s|≤n^ε(1+T) by a smooth multiplier equal to one on the inner half. For |nβ|≤T testing the discarded frequencies against a fixed smooth cutoff times exp(2πi nβ exp x) costs O(n^(−D)) for any fixed D. Repeated integration by parts works because |s| dominates the derivative of the additive phase. The measure has polynomial total variation. The smoothed density has squared L² norm O(n^o(1) T Xᵢ), allowing arbitrarily small power losses throughout. Change coordinates to m/n=exp x on compact support and apply ordinary additive Plancherel. Orthogonality of the multiplicative characters over the reduced numerators, with their additive coefficient vector of squared norm at most one, now yields

    Σ_a* ∫_{|β|≤T/n} |centered leg i|² dβ ≪ φ(l) (T/n) Xᵢ n^o(1).

For the raw scalar leg before multiplication by sᵢ, additive Parseval over a full period 1/hᵢ gives the bound n^o(1) n(1+Thᵢ/n)/hᵢ² for its β-integrated square. This uses integer support hᵢ times integers and the multiplicity bound for each remaining integer. It also covers hᵢ near n. [Detuning localization by Mellin and additive Plancherel in the cofactor calculations](B012_TARGET_SPECTRUM.md)

Apply Cauchy on the same pair (a,β), then integrate the separating Mellin parameters in absolute value. The two centered legs together cost O(n^o(1) φ(l)T) per modulus after summing the fixed groups. For a mixed term use |s₁|φ(l)≤n^o(1)(l,G₁). Before summing assignments its bound is

    n^o(1) √(nT) (l,G₁)/(h₁√h₂) (1+√(Th₁/n)).

The first part costs O(n^o(1)√(nT)) per l. For the second use (l,G₁)/√(G₁G₂)≤√l and sum (H₁H₂)^(−1/2). This adds at most the factor √(Tl/n), bounded here. The other mixed term has the same bound. For two scalars the **signed** numerator sum is c_l(n). The two Parseval bounds give O(n^(1+o(1))|c_l(n)|/l²) per l after summing assignments: expand both parenthetic square roots, using the same group estimate and Tl/n≤1. The dyadic sum of (l,n)/l² is O(n^o(1)/Q) by expanding the gcd over divisors of this n. In total the three costs are bounded by n^o(1) times

    Q²T,                 Q√(nT),                 n/Q.

Each is o(Dₙ) in (16). On these moduli l∤W and Fⱼ(Wα)≪Q²/J² by separation of Wa/l from an integer. Even without the target sign the two-scalar bound sums to at most n^(1+o(1)), since the numerator factor is then φ(l). The displayed Fejér bound makes its contribution negligible. The other bounds already took absolute values. The arcs are disjoint for large n.

### Localizing the composite criterion at square-root denominators

The full composite convolution M=(7E+Aₛ)*E also gives a sufficient criterion. Freeze both coefficient arrays at n when averaging M on the shifts in (8). Write Δₘ for its value at n minus that triangular average. The full convolution includes every denominator pair. At any shift t a common prime of both denominators must exceed y and divide t. The number of corresponding first inputs is O(n^(1−γ+o(1))) uniformly, by summing n/p+1 over such prime divisors of t. The same argument handles the unit masks of n on shifted targets. The low product part (7) has the same calibrated value at n and on these shifts, up to its stated errors. Consequently (8) also holds with Δₘ in place of Δ. Removing the endpoints costs O_γ(γ₀Dₙ) in physical space as before. On this bulk Δₘ has the exact Fourier integrand

    e(−nα)[1−Fⱼ(Wα)] [7 Ê(α)+Âₛ(α)] Ê(α).                                     (17)

Every input on each side is composite. For every fixed 0<d<1/2 the integrals in (17) on the disjoint arcs

    l≤n^(1/2−d),   |β|≤1/(l ceil(√n)),   all reduced a mod l                      (18)

sum to o(Dₙ) under Dirichlet ERH. Here the little-o concerns the fixed bulk. The errors for returning to the pointwise issue margin are those in (8) and the chosen endpoint allowance. A signed lower bound on the complement of (18) is still needed. Every point there has a Dirichlet approximant with n^(1/2−d)<l≤ceil(√n) and |β|≤1/(l ceil(√n)). The assertion locates this remaining contribution for a pair of explicitly *composite* coefficient arrays.

For verification, (16) applies with the cross-product cutoff and cross exclusions omitted as well. For l≥n^a, with any sufficiently small fixed a>0, subdivide (18) into dyadic l-blocks. The proof of (16) uses only an upper bound for the common width in its mixed and centered parts. For the two scalar terms keep every numerator for each l at its actual width; the same β-Parseval estimate applies. Here Q²T≪Q√n≤O(n^(1−d)) and n/Q≤n^(1−a+o(1)). This removes all these blocks.

For small l one must address detunings up to order √n. The factorization of (17) permits smoothing the cutoffs of each input *separately*. Choose 0<κ sufficiently small compared with a,γ,d,τ. Smooth each log-size cutoff across relative width n^(−κ). The modified arrays differ on O(n^(1−κ′+o(1))) integers for some κ′>0, with bounded multiplicities at fixed γ. Indeed at a roughness boundary p≈y count multiples of the integers p in that interval, at cost O(n^(1−κ)+n/y). At d³≈m, d|m, sum O(1+n^(−κ)d²) over d≪n^(1/3). At q≈m^θ, q|m, sum O(1+n^(−κ)q^(1/θ−1)) over q≪n^θ. At p³≈m², p|m, sum O(1+n^(−κ)√p) over p≪n^(2/3). The single prime cutoff at the original cube root and the two bulk endpoints have the same elementary bound. Within a squarefree row one may allow repetitions by using ordered labels with their factorial normalization: any changed integer has a squared prime >y/2, accounting for O(n/y+√n). Squares of the original semiprime term can likewise be corrected at O(√n). Order-free pairs with factor 1/2 handle the distinct semiprimes. No cross-product cutoff is smoothed in this argument. The arrays have absolute values O_γ(1) for this purpose. By full-circle Parseval and Cauchy, the change in the integrated product on *any* measurable set of frequencies, with the bounded multiplier in (17), is O(n^(1−κ′/2+o(1))). In particular smoothing preserves the precision needed here.

In a smooth dyadic prime box the separated log-cutoffs have polynomially negligible total Mellin tail past n^(2κ), since their transition width is n^(−κ) and smooth cutoffs of arbitrary fixed order can be used. The prime dyadic boundaries themselves may be smooth. For any common transform frequency |s|>n^(3κ) up to a fixed polynomial, every free prime sum is O(n^o(1)√V) on a dyadic range of size V, **also for the principal character**. In fact its principal integral against dt/log t with the smooth dyadic cutoff is O_C(V(1+|s|)^(−C)); the additional finite number of shifts from separating log inequalities are O_γ(n^(2κ)) each. Choose C in terms of κ. The genuine prime discrepancy still has the square-root bound under ERH. Omitting primes dividing nl costs O(log n) per dyadic prime sum. As above, first fix the slots occupied by primes dividing l; their choices are n^o(1). Multiplying over the other slots gives the high-Mellin bound with √Xᵢ, now for *all* characters.

On a detuning annulus T≤n|β|≤2T with T≥n^(4κ), discard the Mellin frequencies |s|≤n^(3κ) as well as |s|>n^ε(1+T) when testing against the smooth additive phase on the bulk. In the low part the derivative of that phase has size ≫T on the fixed compact support and the discarded |s| are o(T). Repeated integration by parts has arbitrarily high power saving since T≥n^(4κ). The remaining band has the same Plancherel bound used in (16). Thus both uncentered transforms now satisfy that bound. Their complete cell product costs O(n^o(1) φ(l)T) per l. For dyadic l∼Q≤n^a the full allowed annulus costs O(n^o(1)Q√n), a power saving if a<1/2. The bounded Fejér multiplier may be kept throughout this absolute estimate.

Finally take a and κ small enough that 5a+16κ<τ. In the central small-l portion T≤n^(4κ), the one-mark estimate (10) applies to the original, unsmoothed product (17). Its proof has neither a moving product cutoff nor cross-factor exclusions here, and both prime-mark thresholds still hold. For these small l, (18) contains all that central width if a+4κ<1/2. The possible boundary dyadic annuli in the higher-β argument only restrict an absolute integral. These steps prove (18). The bounds use no numerical finite bridge and do not estimate the integral on the critical complement.

### Complete numerators at the critical moduli

There is an exact way to keep all reduced numerators for each modulus, even in the range where the simple cells overlap. It also removes every product character of small primitive conductor from a sufficient inequality. The following normalization of the delta symbol follows from the divisor involution. [Heath-Brown, *A new form of the circle method*, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084)

Choose a fixed nonnegative smooth bump w with compact support in (1,2) and positive integral. In this paragraph w denotes only this bump. Put Q=ceil(2√n), H=Σ_d w(d/Q), and for integers |s|≤n+JW put

    K_l(s) = H⁻¹ Σ_{j≥1} [w(lj/Q)−w(|s|/(ljQ))]/(lj).
    1_{s=0} = Σ_{l≤2Q} c_l(s) K_l(s).                                         (19)

Indeed Σ_{l|d} c_l(s)=d·1_{d|s}. For s≠0 the two sums over positive divisors of |s| cancel under d↔|s|/d. For s=0 the first sum is H and the second vanishes. If lQ>n+JW, K_l(s) is constant on the entire data range. In this top range the original arithmetic arrays can be tested at **β=0**, including their exact units and nonunits, with no interval partition.

For other l multiply nK_l(nu) by a fixed smooth cutoff equal to one on the full range of all s/n, including the shifts. Its Fourier transform k_l(b) satisfies |k_l(b)|≪_D(1+|b|l/Q)^(−D) uniformly for l≤2Q. To check this put V=Q/l, which is at least 1/2. Each of the sums Σ_j w(j/V)/j and Σ_j w(cV|u|/j)/j, c=n/Q², equals ∫w(t)dt/t up to O_D(V^(−D)) and O_D((V|u|)^(−D)) respectively when its scale exceeds one. This follows by Poisson summation on the smooth compactly supported function scaled to the j-variable. Differentiating the second remainder k times in u costs O_k(|u|^(−k)) with a correspondingly higher Poisson order. For V|u|≪1 the term is zero near u=0 and all its derivatives are O_k(V^k) on the transition. The prefactor n/(lH) has size O(V). Consequently the cut-off function has L¹ norm O(1) and k-th derivative L¹ norm O_k(V^k). Fourier inversion gives K_l(s)=n⁻¹∫k_l(b)e(bs/n)db for all the required integer arguments. The decay permits truncation at |b|≤n^η Q/l with arbitrarily high power accuracy for any fixed η>0.

Apply (19) to each s=m+v−t of the frozen full composite convolution, first at t=n, then on the triangular shifts. The same k_l(b) occurs for every t and for every reduced numerator. Equations (16)–(18) with this bounded weight remove all l≤n^(1/2−d), for fixed d>0. In detail choose the extra truncation exponent η smaller than the strict gaps in those proofs. The broadened arcs in the small-l smoothing step stay disjoint there because their overlap parameter is O(n^(η−d)). For small l and central b, the bounded scalar weight is independent of a so the Fejér/Ramanujan cancellation remains valid. Outside the center the absolute estimates apply. Thus only complete sums on n^(1/2−d)<l≤2Q remain in (19).

There is a further reduction **within** those complete sums. Fix 0<b₀<1/3 and 0<s₀<1/2. From the multiplicative expansion over a in (19) discard all product characters ξ of primitive conductor f≤n^b₀. Additionally discard any chosen family of at most l^s₀ products per l, including arbitrary real characters (there are n^o(1) of them). The aggregate removed contribution is o(Dₙ) under ERH. This statement includes the mixed terms with one exact unit mean. It applies to the centered combination of the frozen target and its shifts. The character projections refer to the full function of the reduced numerator, including every nonunit stratum. They do not assert smallness of a set of individual frequencies on the circle.

Here is the estimate. In a dyadic block of moduli l∼L set T≈Q/L, taking T≥1. Fourier tails or dyadic detuning annuli cost arbitrarily small power losses. For each individual t near n, the projection of the target phase is bounded by

    |G_l(ξ,t)| ≤ τ(l)√f (t,l/f) ≤ n^o(1) √(l(t,l)).

The first bound is the inclusion-exclusion estimate in (15); in the second use (t,l/f)≤l/f. It holds uniformly also for nonunit t. The frozen triangular comparison has total variation at most two, so it suffices to bound the same families at each such t. For two nonprincipal input characters, fix ξ before taking sizes. The sum of the absolute products of their additive Fourier coefficients along χψ=ξ is at most one. This holds for different reduced moduli c₁,c₂ by lifting their coefficient vectors to the units modulo l. The integrated bound for each pair of twists is O(n^o(1)T√(X₁X₂)/n), by the individual version of the detuning estimate in (16). Summing the fixed factor groups costs only n^o(1) as before. The resulting cost for products in a family is O(n^o(1)T Σ_{l∼L} Σ_ξ |G_l(ξ,t)|). For f≤F this is O(n^o(1) Q F^(3/2)), by the divisor sum in (15). For ≤L^s₀ products it is O(n^o(1) Q L^(1/2+s₀)), since Σ_{l∼L}√(t,l)≪Lτ(t). Both save a fixed power at the claimed thresholds.

For one scalar leg and a family of M products per l, the sum of the additive coefficient magnitudes of the eligible characters on the other leg is ≤√M. The raw scalar and single centered twist have integrated product at most n^o(1)√(nT)(1+√(Th₁/n))/(h₁√h₂). Multiply by |s₁|, by √M and by the largest target Gauss factor. The same fixed-factor sums as in (16) give cost ≪n^o(1)√(nT)√M Σ_{l∼L}√(l(t,l))/l, hence O(n^(3/4+o(1))√M). Use M≤Fτ(l) for the small-conductor family and M≤(2Q)^s₀ for the other one. Two scalar legs cost O(n^(1+o(1))/L) by target Ramanujan cancellation. This proves the removal also for the union of the families, by applying each absolute bound to disjoint selections.

Let R(n) be the part of the signed (19) comparison left by the modulus and character removals, on the fixed bulk. A sufficient statement at all large even n is

    R(n) ≥ −(7−log 2−0.1) Dₙ.                                                   (20)

Choose δ,γ,γ₀ in (8) to spend less than the 0.1 margin on calibration and endpoints. For example one may exclude f≤n^0.32 and up to l^0.49 further products at every critical l. No bound (20) has been proved. An all-target verdict would also require a finite bridge. All estimates for discarded families are unconditional finite identities followed by asymptotic bounds conditional on Dirichlet ERH.

On a prime top modulus l, one part of R admits a concrete description suited to comparing moduli. Let A(m)=7E(m)+Aₛ(m); for a character χ write Aχ=Σ_{l∤m}A(m)χ(m) and use Eψ on the other side. For ξ nonprincipal the two-nonprincipal-input contribution per ξ at t is exactly

    K_l(0) · l/(l−1)² · conjugate(ξ(t))
      · Σ_{χψ=ξ; χ,ψ nonprincipal} J(conjugate χ,conjugate ψ) Aχ Eψ.             (21)

Set ξ(t)=0 on nonunits. Expand the additive phases with τ(conjugate χ)/(l−1). For nonprincipal product ξ use τ(conjugate χ)τ(conjugate ψ)=J(conjugate χ,conjugate ψ)τ(conjugate ξ) and τ(conjugate ξ)τ(ξ)=ξ(−1)l. This keeps the exact target phase and may be averaged on the frozen shifts only after forming both input twists at the same modulus. The inner Jacobi sum is Σ_{z≠0,−1} χ(z) conjugate(ξ(z/(1+z))) under the change z=(1−x)/x. Thus the nonlinear argument is specified, and there is no common character modulo two distinct primes. Comparing only matching character indices across primes would depend on a choice of primitive roots. The remaining sums in (20) also include mixed high-conductor terms and composite moduli.

### Eliminating the mixed terms on a family of top moduli

There is a different estimate at the top which permits *all* output characters in the mixed terms. Suppose lQ>n+JW and l≤2Q, so l is comparable to √n. For either of the actual bulk profiles V=A,E above, and any integer b,

    Σ_m |V(m)c_l(m−b)| ≪_γ n τ(l)/log n.
    Σ_m |V(m)c_l(m)|   ≪_γ n/log n.

Indeed both profiles are bounded in terms of γ and supported on integers with every prime factor >y. In a progression m≡b mod d, d|l, sift out primes up to min(y,(n/d)^(1/20)) which do not divide d. The interval of progression indices has length O(n/d), and exactly one residue is forbidden at each such prime, also for nonunit b. The elementary dimension-one upper sieve gives O_γ((n/d)(d/φ(d))/log n) survivors. This follows, for example, from the upper linear sieve at level (n/d)^(1/2), with its divisor remainder a power saving at this top prime. Use |c_l(m−b)|≤(m−b,l)=Σ_{d|l,d|m−b}φ(d). In the second estimate only d with P⁻(d)>y can divide m. There are O_γ(1) such divisors of l since l≤2Q. [Upper-sieve background](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

The exact average of V̂(a/l) over the reduced a is therefore O_γ(n/(φ(l)log n)). Expand the product into its scalar and centered terms as functions of a. Summing against e(−ta/l), its two mixed terms and the scalar term together are bounded in absolute value by O_γ(n² τ(l)/(φ(l)log² n)). This follows by multiplying each exact mean by the first bound above with b=t and including the scalar correction with |c_l(t)|≤φ(l). Multiply by the constant K_l(0)≪1/n. On the family Ω(l)≤(log log n)/3, the sum of τ(l)/φ(l) on this fixed proportional interval tends to zero. One proof uses τ(l)≤2^Ω(l), weights (1/3)^Ω(l), and the mean bound Σ_{j≤X}(1/3)^Ω(j)≪X(log X)^(−2/3); the resulting exponent −2/3+(log 6)/3 is negative and l/φ(l)≪log log l. Thus these full mixed and scalar contributions are o(Dₙ), for each frozen t and its triangular average. The previously removed sparse product projections of the mixed terms are already small, so both removals may be used together. [Proof of the weighted mean bound](B012_ROUGH_MAJOR_ARCS.md#unconditional-removal-of-the-constant-and-linear-terms-on-sparse-factor-moduli)

On prime top moduli the double-centered term can also discard any prescribed o(log n) unit residues per modulus, before omitting product characters. Let X_l(u) denote the actual residue sum of A at u minus its unit-class mean on u≠0, with X_l(0)=0. Use Y_l for E. The double-centered projection is l Σ_u X_l(u)Y_l(t−u). Each residue sum has magnitude O_γ(n/(l log n)) by the same progression sieve. Since K_l(0)≪1/n and Σ_{l top prime}1/l≪1/log n, the chosen rows cost o(n/log² n). This applies, for example, to the rows v/m≡a/b mod l with coprime positive a,b≤(log n)^0.49 and l∤t: then u=tb/(a+b) is forced. Moduli dividing t are bounded in number here and their entire product costs O(n^(1/2+o(1))) per modulus by (16)'s individual estimates, including the scalar target factor. The row removal and the product-character removal are statements in different coordinates. No simultaneous bound on their intersection is assumed.

For the entire double-centered covariance at these top primes, one can discard all lifts with small *integer determinant* simultaneously across all residue rows. This result uses the residue formulation of the full covariance. Fix a top prime l∤t and for each unit slope z=v/m modulo l choose one coprime pair (a,b), b>0, with a≡zb mod l and max(|a|,b)≤ceil(√l). Dirichlet approximation gives such a pair; cancellation of a common divisor is valid since l is prime and exceeds the height. For example minimize (max(|a|,b),b,a) lexicographically to count each residue exactly once. The slope −1 cannot occur since t is a unit. Hence a+b≠0. The unit residue of m is determined by (a+b)m≡bt mod l.

To represent X_l(u)Y_l(t−u) before expanding the bounds, on every integer of the bulk in a nonzero class subtract its array's unit-class mean divided by the number of bulk integers in that class. These signed point entries sum exactly to the centered residue entries. They are bounded by O_γ(1), because each class has order n/l integers. For an actual pair in the chosen classes put

    k=(m+v−t)/l,    h=(bv−am)/l,
    (a+b)m=bt+l(bk−h),       (a+b)v=at+l(ak+h).                                (22)

Fix the slope and h. Write the two entries as representatives of their fixed classes plus l times integer coordinates. The equation for h is a line of primitive direction (b,a) in these coordinates. Its two coordinate intervals have length O(√n), so it contains at most O(1+√n/max(|a|,b)) hits. For H≈n^(1/4), the sum of this bound over all signed pairs |a|,b≤H is O(H²+√n H); it bounds the sum on the particular canonical representatives as well. The weight lK_l(0) is O(n^(−1/2)). There are O(√n) top primes, even using the integer count. For every frozen t, all lifts with |h|≤K therefore have absolute contribution O_γ((1+K)n^(3/4)). In particular |h|≤n^(1/4−ε) costs o(Dₙ) for any fixed ε>0. This deletion preserves every centered input point and its sign on the remaining lines. There is no assertion that the small-determinant bound survives an arbitrary product-character projection. One may keep the full double-centered contribution on top primes when using (22); the already-small families can still be removed on the other moduli.

At n=1006 and K=5 the frozen comparisons in (22) gave small and large determinant contributions +0.139966 and −1.230669 at l=43. At l=59 they gave +0.003916 and +0.000774. The reconstructed full covariances were independently checked by summing the residue means, and the integrality relation (22) held on every visit. Here t stays a unit at all tested shifts, so the principal product's target Gauss factor is constant and disappears in this particular finite centered difference. The large lifts still need their signed sum. At fixed a,b,k,h, candidate primes l satisfy the congruence l(h−bk)≡bt mod |a+b| of length scale n^(1/4); the two genuine coefficient values at the quotients in (22) remain coupled to that same l.

The actual rough support allows a wider deletion on top primes. For any fixed η>0 set K=n^(1/4)(log n)^(1−η). In the residue formulation of (22) one can discard **all** lifts with

    min(|h|, |bk−h|, |ak+h|) ≤ K                                                (23)

at total absolute cost o(Dₙ). Here one must retain the pointwise centering on the fixed integer bulk. The subtracted constant in a single residue is O_γ(1/log n) per integer: the unit mean is O_γ(n/(l log n)) and the residue has order n/l points. Thus each absolute centered coefficient is bounded by O_γ(1_{rough}+1/log n).

For h≠0 fixed, the line in (22) can be written (m,v)=(m₀+l b j,v₀+l a j). A containing interval of j has length of order √n/max(|a|,b), at least a constant times n^(1/4). Both slopes are nonzero. The determinant of the two affine forms is nonzero because bv₀−am₀=lh. A two-dimensional upper sieve for the two rough entries saves (log n)² up to a factor (log log n)^C, uniformly. The primes dividing a slope or the determinant are excluded in this estimate; they divide a nonzero integer of polynomial size, and their Euler factors cost at most (log log n)^C. One may sift up to n^e for a sufficiently small fixed e<γ compared with 1/4; there are two excluded residues at every other sifted prime. If a small prime forces an entire form to vanish modulo it there are no surviving rough entries of that form. The one-rough and unweighted components from the two pointwise means save the same two logarithms in combination. The h=0 part already costs O(n^(3/4)) by the previous counting bound. Now count top primes by O(√n/log n). Summing the nonzero |h|≤K as in (22) gives O_γ(K n^(3/4)(log log n)^C/log³ n)=o(Dₙ).

For the other bands write D=|a+b|, u=bk−h. If |u|≤K then |bt|≤Dn+O(√n K), which implies b≪D since √n K=o(n) and t≈n. There are O(D) slope pairs at each D≤O(n^(1/4)). If u=0, D divides t since (b,D)=1, and m is fixed. With O(n^(1/4)τ(t)) slope choices, all these terms cost O(n^(3/4+o(1))) even by trivial bounds on the free v entries. For u≠0 let g=(u,D). The congruence lu≡−bt mod D requires g|t and puts l in one residue modulo D/g. A nonreduced class gives no top prime. On this progression the first input m=(bt+lu)/(a+b) and l are nonproportional affine functions of the progression index; their determinant has magnitude |bt|/g>0. The containing interval of indices has length O(√n g/D), with that upper scale at least a constant times n^(1/4). Sieve l and m simultaneously as above. Counting just l in the term from the first pointwise mean supplies one logarithm there and the mean supplies the other. For each such l the sum of the absolute centered second entries in v≡t−m mod l is O_γ(n/(l log n)). Multiplying by lK_l(0) leaves a factor O_γ(1/log n). For fixed D,u and slope the resulting absolute bound is O_γ(√n g (log log n)^C/(D log³ n)). Dropping the canonical-representative test only enlarges this bound. Use

    Σ_{0<|u|≤K, (u,D)|t} (u,D) ≤ 2K Σ_{g|D,g|t} 1,
    Σ_{D≪n^(1/4)} Σ_{g|D,g|t} 1 ≪ n^(1/4) Σ_{g|t} 1/g ≪ n^(1/4) log log n.

The O(D) slope count now gives the same total bound as for small h. For |ak+h|≤K exchange the two inputs: |a|≪D and then b≪D, and the nonzero determinant is |at|/g. The argument is uniform on the frozen t and proves (23). At the finite cutoff K=5, n=1006 and l=43, the additional two bands after |h|≤5 accounted for −0.344360, leaving −0.886309. At l=59 the corresponding values were +0.000802 and −0.000028. None of these finite values is used to infer a sign in the unbounded range.

## Finite checks

The cube calculation separately enumerated divisors and prime-factor subsets. At n=1048576, y=3 and λ=1, 640 unit entries had two primes above their own cube root and at least two remaining prime factors; all 640 had zero cube weight. There were also 25,351 rows with one remaining prime. In units Dₙ, the composite side 7D₁*D₁+Aₛ*D₁ totaled 0.554568, with positive part 8.568509 and negative part −8.013942. Its separate principal terms in the finite identity gave 7L*L−Aₛ*L=6.437518, compared with the actual issue margin (7P−S)/Z=7.037119 in those units. Finite cutoffs in these tests illustrate the identities; they are outside the hierarchy for the asymptotic claims.

At θ=0.49 direct prime marks, collected divisors and enumeration of the physical CRT lines agreed. At n=8192 the enumeration checked all 258 oriented hits from (6). At 1048576 there were 122,306 hits, with normalized positive part 14.199812, negative part −14.148676 and signed value 0.051136. On the high part, the finite physical-minus-window comparison with W=30,J=9 changed from −0.102636 at 65536 to +0.092120 at 510510. Exact discrete Fourier inversion up to floating-point roundoff recovered both the smoothed and remaining sums at 240 and 1006, using 1024 and 4096 common Fourier modes. Every replay of the original detector used identical nonnegative weights in B,U and returned the exact control ratios +1 and −1. The finite genuine ratios at 65536 and 1048576 were −0.34288289 and −0.30489161.

At n=1187512 an independent marked cell used m=303p and v=515p′ with denominator marks 3p and 5p′; the equation has the hit (p,p′)=(1249,1571). In this calculation y=2. The finite Fourier main used the individual unphased prime sums, allowing a direct check of the mean and remainder split without a quadrature estimate. At l=49 both principal projections and both mixed terms vanished, yet the common-numerator projection was +36.032311. At l=127 the double remainder was −36.036745. Direct summation of c_l(303p+515p′−n) with both prime logs reproduced these blocks and all tested nonunit cases. The whole complement of (12) still needs a signed lower bound at every target, with only the double remainder left in the larger mixed range.

The complete-cell test kept all prime marks and the common denominator cutoff on 10,140 distinct weighted input pairs at n=1006. The double-centered integral, after the frozen comparison, was −0.840342 at l=31 and +0.531104 at l=33. For (17), using the cutoff l≤floor(n^(1/3)) in (18), the full composite difference at n=2048 was −50.61145. Its integral on those arcs was −18.46579 and its complement was −32.14566. These are unnormalized finite sums.

An independent test of (19) verified the delta identity for every integer offset |s|≤n+18 at five even targets from 240 to 4096. It split every constant-kernel top modulus into the exact primitive conductors of its numerator function by coset averaging and divisor inversion. At n=1006 the contributions from lower moduli, top conductors f≤10, and the other top conductors were respectively −10.627572, +0.664157 and −22.086642; their sum recovers −32.050058. The finite bump was a compactly supported polynomial of finite smoothness, sufficient for this identity test. For (21) at this same target the Jacobi and Gauss calculations agreed term by term in the nonprincipal product. The signed two-nonprincipal-input part was −1.090704 at l=43 and +0.004689 at l=59. On the unmodified issue detector the genuine ratio was −0.3856804 with control ratios +1 and −1. These comparisons test signs and normalizations, and provide no estimate for (20).

## Reproduction from the repository root

The listings below are standalone research computations using the two existing local sieve helpers. The commands extract the exact listings into a new temporary directory.

```bash
cube_replay_dir=$(mktemp -d)
python3 - "$cube_replay_dir" <<'PYFILES'
import re, sys
from pathlib import Path
note = Path("attack/audit/B012_CUBE_COMPOSITE_CORRELATION.md").read_text()
for name, body in re.findall(r"^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^\x60\x60\x60$", note, re.M | re.S):
    (Path(sys.argv[1]) / name).write_text(body)
PYFILES
python3 "$cube_replay_dir/b012_curvature_check.py"
python3 "$cube_replay_dir/b012_cube_rows.py" 4096 30030 65536 131074 510510 1048576
python3 "$cube_replay_dir/b012_cube_rows.py" --lam 0.16666666666666666 --y 2 8192 65536 1048576
python3 "$cube_replay_dir/b012_dense_square.py" --crt 240 1006 4096 8192
python3 "$cube_replay_dir/b012_dense_square.py" 65536 131074 510510 1048576
python3 "$cube_replay_dir/b012_dense_square.py" --crt --window 30 5 --spectrum 240 1006
python3 "$cube_replay_dir/b012_dense_square.py" --window 30 9 8192 65536 131074 510510
python3 "$cube_replay_dir/b012_character_replay.py"
python3 "$cube_replay_dir/b012_complete_cells.py"
python3 "$cube_replay_dir/b012_delta_centers.py"
```

<details>
<summary>b012_curvature_check.py</summary>

#### b012_curvature_check.py

```python
"""Find actual rows with opposite mixed differences at one even target."""
from math import isqrt,log,comb,gcd
from sys import argv
n=int(argv[1]) if len(argv)>1 else 2**32
small=int(n**.4)-2
while (small+1)**5<=n**2:small+=1
sieve=bytearray(b'\1')*(max(isqrt(n)+1,n//(15*small))+1)
sieve[:2]=b'\0\0'
for p in range(2,isqrt(len(sieve)-1)+1):
    if sieve[p]:sieve[p*p::p]=bytes(len(sieve[p*p::p]))
pr=[p for p,v in enumerate(sieve) if v]
def prime(t):
    if t<len(sieve):return sieve[t]==1
    return t>1 and all(t%p for p in pr if p*p<=t)
def W(z):
    a=(.5-abs(z-.5))
    x=(.5-a)*32
    if x>=1:return 0.
    return 1-2772*sum((-1)**j*comb(5,j)*x**(6+j)/(6+j) for j in range(6))
found={}
for i,p in enumerate(pr):
    if p<=small:continue
    if 15*p*p>=n:break
    for q in pr[i+1:]:
        v=15*p*q;m=n-v
        if m<=3:break
        if v<n//2 or gcd(n,v)>1:continue
        w=sum(s*W(log(p*d)/log(v)) for d,s in ((1,1),(3,-1),(5,-1),(15,1)))
        k='positive' if w>.02 else 'negative' if w<-.25 else ''
        if k and k not in found and prime(m):
            assert p**5>n**2 and q**5>n**2 and m+15*p*q==n
            found[k]=(p,q,m,w)
            print(n,k,found[k],flush=True)
        if len(found)==2:break
    if len(found)==2:break
assert len(found)==2
```

</details>

<details>
<summary>b012_cube_rows.py</summary>

#### b012_cube_rows.py

```python
"""Finite replay of the cube-root divisor weight and its additive square."""
from math import gcd, log, fsum, prod, isqrt
from argparse import ArgumentParser
from collections import Counter, defaultdict
from sys import path
path.insert(0, 'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def factor(v,lp):
    fs=[]
    while v>1:
        p=lp[v]; v//=p
        if v%p==0:return []
        fs.append(p)
    return fs

def all_divisors(fs):
    a={1:1}
    for p in fs:
        a.update({d*p:-sgn for d,sgn in list(a.items())})
    return a

def finite(n,y,lam):
    least=least_factors(n); z=log(n)
    theta,kinds,controls=arrays(n)
    L=[0.]*n;G=[0.]*n;C=[0.]*n;D=[0.]*n
    semi=[int(k==-1) for k in kinds]
    labels=[None]*n
    rows=Counter(); pieces=defaultdict(float); pos=neg=0.
    for v in range(2,n):
        if least[v]<=y or gcd(v,n)>1:continue
        fs=factor(v,least)
        if not fs:continue
        lv=log(v); ds=all_divisors(fs)
        val=fsum(s*(lv-lam*log(d))/z for d,s in ds.items() if d**3<=v)
        big=[p for p in fs if p**3>v];small=[p for p in fs if p**3<=v]
        T=prod(small)
        short=fsum(s*(lv-lam*log(d))/z for d,s in all_divisors(small).items() if d**3<=v)
        assert abs(val-short)<1e-12
        if len(fs)==1:L[v]=lv/z
        if len(fs)==2:C[v]=lv/z if len(big)==2 else lam*log(small[0])/z
        if len(fs)==3 and len(big)==2:C[v]=lam*log(T)/z
        if len(big)==2 or T**3<=v:
            pred=0. if len(small)>1 else (lv/z if not small else lam*log(T)/z)
            assert abs(val-pred)<1e-12
            rows[len(big),len(small)]+=1
        if len(fs)==3 and len(big)==1: assert val<1e-12
        G[v]=val;D[v]=val-L[v]
        labels[v]=(len(fs),len(big))
    def conv(X,Y):return fsum(X[m]*Y[n-m] for m in range(1,n))
    gg,lg,ll,dd,sd,sg,sl=[conv(*pair) for pair in [(G,G),(L,G),(L,L),(D,D),(semi,D),(semi,G),(semi,L)]]
    assert abs(ll-(dd+2*lg-gg))<1e-8*n
    assert abs(sl-(sg-sd))<1e-8*n
    for m in range(2,n):
        v=n-m
        w=7*D[m]*D[v]+semi[m]*D[v]
        if abs(w)>1e-12:
            assert labels[v] and labels[v][0]>=2
            assert (semi[m] or labels[m][0]>=2)
            if w<0: neg+=w
            else: pos+=w
            pieces[str((labels[m],labels[v]))]+=w
    S=conv(semi,theta)
    P=fsum(theta[n-m] for m,k in enumerate(kinds) if k==1)
    singular=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,n) if least[p]==p)
    unit=singular*n/z**2
    rk=lambda v:round(v/unit,7)
    print('n',n,'y',y,'lambda',lam,'issue',round((S-P)/(S+P),8),controls,
          'two_large_nonempty',sum(v for (big,k),v in rows.items() if big==2 and k>=2),
          'two_large_single',rows[2,1],'G*G,L*G,As*G',list(map(rk,(gg,lg,sg))),
          'composite_signed,pos,neg',list(map(rk,(7*dd+sd,pos,neg))),
          'left_prime_margin',rk(7*ll-sl),'actual',rk((7*P-S)/z),flush=True)
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('n',type=int,nargs='+');ap.add_argument('--y',type=int,default=3);ap.add_argument('--lam',type=float,default=1.);a=ap.parse_args()
    for n in a.n:finite(n,a.y,a.lam)
```

</details>

<details>
<summary>b012_dense_square.py</summary>

#### b012_dense_square.py

```python
"""Recover the signed high-denominator residual by divisors, factorizations and CRT."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from math import gcd,log,prod,fsum
from sys import path
path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
from b012_cube_rows import factor,all_divisors

def calc(n,theta,y,crt,window=None,spectrum=False):
    Z=log(n);lp=least_factors(n); prime= lambda t: t>1 and lp[t]==t
    lam,kinds,controls=arrays(n); semi=[int(k==-1) for k in kinds]
    L=[log(m)/Z if prime(m) and m>y and gcd(n,m)==1 else 0. for m in range(n)]
    E=[0.]*n; K=[0.]*n;rows=[{} for _ in range(n)];denom=defaultdict(dict)
    params=(theta.numerator,theta.denominator)
    cuts=[q**params[1] for q in range(n)] if n<=100000 else None
    def high(q,vpow):return (cuts[q] if cuts is not None else q**params[1])>vpow
    for v in range(2,n):
        if gcd(v,n)!=1 or lp[v]<=y:continue
        fs=factor(v,lp)
        if not fs:continue
        ds=all_divisors(fs);vpow=v**params[0]
        K[v]=fsum(log(p)*mu/Z for p in fs for d,mu in ds.items() if d**3<=v and d%p and high(p*d,vpow))
        E[v]=K[v]-L[v]
        if len(fs)==1 or fs[-1]**3>=v*v:
            assert abs(E[v])<2e-12;continue
        for q,mu in ds.items():
            if q==v or not high(q,vpow):continue
            w=-mu*fsum(log(p) for p in fs if q%p==0 and (q//p)**3<=v)/Z
            if w:
                r=v//q
                assert r>y and q>y and gcd(r,q)==1
                rows[v][q]=w;denom[q][r]=w
        assert abs(E[v]-fsum(rows[v].values()))<2e-12
    def conv(x,y):return fsum(x[m]*y[n-m] for m in range(1,n))
    raw=7*conv(E,E)+conv(semi,E)
    base=7*(2*conv(L,K)-conv(K,K))-conv(semi,K)
    assert abs(raw+base-7*conv(L,L)+conv(semi,L))<1e-8*n
    leftden=defaultdict(dict);leftrows=[]
    positive=negative=0.;count=0;by_sector=defaultdict(float)
    for m in range(2,n-1):
        rws={q:7*w for q,w in rows[m].items()}
        if semi[m]:
            r=lp[m];q=m//r
            assert r**3>n and r<=q
            rws[q]=rws.get(q,0)+1
        if window and rws:leftrows.append((m,rws))
        for q,w in rws.items():
            if crt:leftden[q][m//q]=w
            for b,z in rows[n-m].items():
                assert gcd(q,b)==1
                val=w*z
                positive+=max(val,0);negative+=min(val,0);count+=1
                by_sector[prime(q),prime(b)]+=val
    assert abs(positive+negative-raw)<1e-7*n
    if crt:
        ct=0;total=0.
        for q,rs in leftden.items():
            for b,ks in denom.items():
                if gcd(q,b)!=1:continue
                r=n*pow(q,-1,b)%b or b
                while r*q<n:
                    k=(n-r*q)//b
                    if r in rs and k in ks:
                        total+=rs[r]*ks[k];ct+=1
                    r+=b
        assert count==ct and abs(total-raw)<1e-8*n
    sing=prod(p/(p-1) if n%p==0 else 1-1/(p-1)**2 for p in range(2,n) if prime(p))
    unit=sing*n/Z**2
    P=fsum(lam[n-i] for i,k in enumerate(kinds) if k==1);S=conv(lam,semi)
    if window:
        from cmath import exp,pi
        W,J=window
        # eps=3*(1/2-theta)/2. The integer comparison implements the strict cutoff.
        tau=1-3*(Fraction(1,2)-theta)/2
        cutoff=int(n**float(tau))
        while (cutoff+1)**tau.denominator<=n**tau.numerator:cutoff+=1
        while cutoff**tau.denominator>n**tau.numerator:cutoff-=1
        def pair(x,z):
            return fsum(w*t for q,w in x.items() for b,t in z.items() if q*b>cutoff and gcd(q,b)==1)
        def at(t):
            return fsum(pair(ls,rows[t-m]) for m,ls in leftrows if 1<t-m<n)
        exact=at(n)
        avg=fsum((J-abs(j))*at(n+j*W)/J**2 for j in range(1-J,J))
        print('high shell',n,'W,J',W,J,'low,high,avg,diff',*[round(t/unit,8) for t in (raw-exact,exact,avg,exact-avg)],flush=True)
        if spectrum:
            P2=1
            while P2<=2*n+J*W:P2*=2
            ab=[0.]*P2
            for m,ls in leftrows:
                for v,rs in enumerate(rows):
                    if rs:ab[m+v]+=pair(ls,rs)
            assert abs(ab[n]-exact)<1e-9*n
            nonzero=[(i-n,v) for i,v in enumerate(ab) if v]
            ans=0j;av=0j
            for h in range(P2):
                sig=sum(v*exp(2j*pi*(h*i%P2)/P2) for i,v in nonzero)
                f=abs(sum(exp(2j*pi*(h*W*j%P2)/P2) for j in range(J))/J)**2
                ans+=sig*(1-f)/P2;av+=sig*f/P2
            assert abs(ans-(exact-avg))<1e-8*n and abs(av-avg)<1e-8*n
            print('common Fourier modes replayed',P2,flush=True)
    print(n,str(theta),y,'CRT' if crt else 'rows','count',count,'residue,pos,neg,base',*[round(v/unit,7) for v in (raw,positive,negative,base)],'integer_prime_denominators', {str(k):round(v/unit,7) for k,v in by_sector.items()},'original',round((S-P)/(S+P),8),controls,flush=True)
if __name__=='__main__':
    parser=ArgumentParser();parser.add_argument('n',type=int,nargs='+');parser.add_argument('--theta',type=Fraction,default=Fraction(49,100));parser.add_argument('--y',type=int,default=3);parser.add_argument('--crt',action='store_true');parser.add_argument('--window',type=int,nargs=2);parser.add_argument('--spectrum',action='store_true');args=parser.parse_args()
    for n in args.n:calc(n,args.theta,args.y,args.crt,args.window,args.spectrum)
```

</details>

<details>
<summary>b012_character_replay.py</summary>

#### b012_character_replay.py

```python
"""Ramanujan projection of two actual marked prime intervals at a common target."""
from cmath import exp, pi
from math import gcd,isqrt,log
def prime(p):return p>=2 and all(p%h for h in range(2,isqrt(p)+1))
def e(num,den):return exp(2j*pi*(num%den)/den)
def ram(t,l):return round(sum(e(a*t,l) for a in range(l) if gcd(a,l)==1).real)
def calc(l):
    i=303;j=515;n=i*1249+j*1571;Z=log(n)
    left=[p for p in range(1200,1481) if prime(p) and gcd(p,n)==1]
    right=[p for p in range(1550,1801) if prime(p) and gcd(p,n)==1]
    assert all((3*p)**100>(i*p)**49 and (3**3<=i*p) and i*p<n and p**3<(i*p)**2 for p in left)
    assert all((5*p)**100>(j*p)**49 and (5**3<=j*p) and j*p<n and p**3<(j*p)**2 for p in right)
    assert min(3*p*5*q for p in left for q in right)**200>n**197
    physical=sum(i*p+j*q==n for p in left for q in right)
    assert physical>=1
    def main(pr,i):
        f=l//gcd(i,l); units=sum(gcd(a,f)==1 for a in range(f))
        return ram(1,f)/units*sum(log(p)/Z for p in pr)
    main1=main(left,i);main2=main(right,j)
    terms=[0j]*4;rs={};ts={}
    for a in range(l):
        if gcd(a,l)!=1:continue
        R=sum(log(p)/Z*e(a*i*p,l) for p in left)-main1
        T=sum(log(p)/Z*e(a*j*p,l) for p in right)-main2
        rs[a]=R;ts[a]=T
        for k,val in enumerate((main1*main2,main1*T,R*main2,R*T)):terms[k]+=e(-n*a,l)*val
    counts={t:ram(t,l) for t in range(l)}
    direct=sum(log(p)*log(q)/Z**2*counts[(i*p+j*q-n)%l] for p in left for q in right)
    assert abs(sum(terms)-direct)<1e-7
    if prime(l):
        root=next(g for g in range(2,l) if len({pow(g,h,l) for h in range(l-1)})==l-1)
        residues=[pow(root,h,l) for h in range(l-1)]
        def coeff(values):
            return [sum(values[a]*e(-k*h,l-1) for h,a in enumerate(residues))/(l-1) for k in range(l-1)]
        cr,ct=coeff(rs),coeff(ts)
        groups=[]
        for k in range(l-1):
            gauss=sum(e(k*h,l-1)*e(-n*a,l) for h,a in enumerate(residues))
            groups.append(gauss*sum(v*ct[(k-u)%(l-1)] for u,v in enumerate(cr)))
        assert abs(sum(groups)-terms[3])<1e-7
        print('character products',l,'principal',round(groups[0].real,7),'other',round(sum(groups[1:]).real,7))
    print(l,'physical',physical,'fixed factors',i,j,'blocks',*[round(s.real,7) for s in terms],'direct',round(direct,7))
if __name__=='__main__':
    for l in [15,21,25,30,49,101,127]:calc(l)
```

</details>

<details>
<summary>b012_complete_cells.py</summary>

#### b012_complete_cells.py

```python
"""Finite projections of all high pairs at a common even target and arc width."""
from collections import defaultdict
from math import cos, fsum, gcd, isqrt, log, pi, sin
from sys import path
path.insert(0, 'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
from b012_cube_rows import factor, all_divisors

def rows(n, y):
    lp = least_factors(n)
    left, right = defaultdict(dict), defaultdict(dict)
    for v in range(max(2, n//10), n):
        if gcd(v, n) != 1 or lp[v] <= y:
            continue
        fs = factor(v, lp)
        if fs and len(fs) > 1 and max(fs)**3 < v*v:
            divs = all_divisors(fs)
            marks = defaultdict(list)
            for p in fs:
                for d, mu in divs.items():
                    q = d*p
                    if d % p and d**3 <= v and q < v and q**100 > v**49:
                        marks[q].append(mu*log(p)/log(n))
            for q, values in marks.items():
                wt = fsum(values)
                check = -divs[q]*sum(log(p)/log(n) for p in fs if q%p == 0 and (q//p)**3 <= v)
                assert abs(wt-check) < 1e-12
                left[v][q] = 7*wt
                right[v][q] = wt
        r = lp[v]
        q = v//r
        if q >= r and lp[q] == q and r**3 > n:
            left[v][q] = left[v].get(q, 0) + 1
    return left, right

def compare(n, moduli):
    left, right = rows(n, 2)
    cutoff = int(n**(197/200))
    while (cutoff+1)**200 <= n**197: cutoff += 1
    while cutoff**200 > n**197: cutoff -= 1
    pairs = []
    for m, a in left.items():
        for v, b in right.items():
            w = fsum(u*z for q,u in a.items() for d,z in b.items() if q*d > cutoff and gcd(q,d)==1)
            if w: pairs.append((m,v,w))
    lam, kinds, controls = arrays(n)
    pm = fsum(lam[n-m] for m,k in enumerate(kinds) if k==1)
    sm = fsum(lam[n-m] for m,k in enumerate(kinds) if k==-1)
    assert list(controls)==[1.,-1.]
    print('target',n,'pairs',len(pairs),'hits',sum(m+v==n for m,v,w in pairs),'issue B/U',round((sm-pm)/(sm+pm),7),'controls',controls)
    for l in moduli:
        units=[a for a in range(l) if gcd(a,l)==1]
        c=[round(fsum(cos(2*pi*((a*t)%l)/l) for a in units)) for t in range(l)]
        def kernel(t):
            return 1/n if t==0 else sin(pi*t/n)/(pi*t)
        def shift(h):  # width 1/(2n). The array and the bulk stay frozen at n.
            by_sum=defaultdict(float); components=[0.]*4
            for m,v,w in pairs:
                k=m+v-h
                x,y=c[m%l]/len(units),c[v%l]/len(units)
                d00=c[h%l]*x*y
                d01=x*c[(v-h)%l]-d00
                d10=y*c[(m-h)%l]-d00
                d11=c[k%l]-d00-d01-d10
                for j,block in enumerate((d00,d01,d10,d11)):
                    components[j]+=w*kernel(k)*block
                by_sum[k]+=w
            full=fsum(mass*kernel(k)*fsum(cos(2*pi*((k*a)%l)/l) for a in units) for k,mass in by_sum.items())
            assert abs(sum(components)-full) < 1e-8*(1+abs(full))
            return components
        W,J=6,3
        obs=shift(n)
        av=[0.]*4
        for j in range(1-J,J):
            for z,value in enumerate(shift(n+j*W)):
                av[z]+=(J-abs(j))*value/J**2
        print('l',l,'parts of centered integral',*[round(x-y,7) for x,y in zip(obs,av)])
if __name__=='__main__':
    compare(240,[9,13,16,17])
    compare(1006,[25,29,31,32,33,35])
    compare(2048,[37,41,45,49])

def critical(n):
    """Exact integrals on disjoint arcs for the full composite convolution."""
    left,right=rows(n,2)
    masses=defaultdict(float)
    for m,entries in left.items():
        for v,other in right.items():
            masses[m+v]+=fsum(entries.values())*fsum(other.values())
    d=isqrt(n-1)+1
    limit=1
    while (limit+1)**3<=n: limit+=1
    assert 2*limit<d
    units={l:[a for a in range(l) if gcd(a,l)==1] for l in range(1,limit+1)}
    def mobius(k):
        sign=1
        for p in range(2,isqrt(k)+1):
            if k%p==0:
                k//=p
                if k%p==0:return 0
                sign=-sign
        return sign if k==1 else -sign
    C={}
    for l in units:
        for t in range(l):
            a=sum(k*mobius(l//k) for k in range(1,l+1) if l%k==0 and t%k==0)
            assert a==round(fsum(cos(2*pi*((u*t)%l)/l) for u in units[l]))
            C[l,t]=a
    W,J=6,3
    def difference(h):
        shifts=[(h,1.)]+[(h+j*W,-(J-abs(j))/J**2) for j in range(1-J,J)]
        main=fsum(w*masses.get(t,0.) for t,w in shifts)
        major=0.
        for t,w in shifts:
            for k,mass in masses.items():
                s=k-t
                kernel=fsum(C[l,s%l]*(2/(l*d) if s==0 else sin(2*pi*s/(l*d))/(pi*s)) for l in units)
                major+=w*mass*kernel
        return main,major,main-major
    print('full composite kernel',n,'q<=',limit,'total,arcs,complement',*[round(x,7) for x in difference(n)])
if __name__=='__main__':
    for n in (240,1006,2048,3000,4096):critical(n)
```

</details>

<details>
<summary>b012_delta_centers.py</summary>

#### b012_delta_centers.py

```python
"""Complete delta-symbol numerators for the signed, frozen composite convolution."""
from cmath import exp
from collections import defaultdict
from math import fsum, gcd, isqrt, pi
from b012_complete_cells import rows

def calculate(n):
    Q=isqrt(4*n-1)+1
    W,J=6,3
    def bump(x): return ((x-1)*(2-x))**6 if 1<x<2 else 0.
    norm=fsum(bump(d/Q) for d in range(Q+1,2*Q))
    divisors=[[] for _ in range(2*Q+1)]
    for l in range(1,2*Q+1):
        for d in range(l,2*Q+1,l): divisors[d].append(l)
    mu=[0,1]+[0]*(2*Q-1)
    for l in range(2,2*Q+1): mu[l]=-sum(mu[d] for d in divisors[l][:-1])
    rams=[[0]]+[[sum(d*mu[l//d] for d in divisors[l] if t%d==0) for t in range(l)] for l in range(1,2*Q+1)]
    pos=[0.]*(2*Q+1)
    for d in range(Q+1,2*Q):
        for l in divisors[d]: pos[l]+=bump(d/Q)/(d*norm)
    left,right=rows(n,2)
    L={m:fsum(rs.values()) for m,rs in left.items()}
    R={v:fsum(rs.values()) for v,rs in right.items()}
    mass=defaultdict(float)
    for m,x in L.items():
        for v,y in R.items(): mass[m+v]+=x*y
    shifts=[(n,1.)]+[(n+j*W,-(J-abs(j))/J**2) for j in range(1-J,J)]
    offsets=defaultdict(float)
    for k,w in mass.items():
        for t,a in shifts: offsets[k-t]+=w*a
    extent=n+J*W
    folded=[offsets.get(s,0.)+(offsets.get(-s,0.) if s else 0.) for s in range(extent+1)]
    blocks=[0.]*(2*Q+1)
    for s,weight in enumerate(folded):
        kernel=pos.copy()
        for d in range(max(1,s//(2*Q)),s//Q+1):
            z=bump(s/(d*Q))/(d*norm)
            for l in divisors[d]:kernel[l]-=z
        components=[kernel[l]*rams[l][s%l] for l in range(1,2*Q+1)]
        assert abs(fsum(components)-float(s==0))<1e-10
        for l,part in enumerate(components,1):blocks[l]+=weight*part
    assert abs(sum(blocks)-folded[0])<1e-8
    top=extent//Q+1
    F=1
    while (F+1)**3<=n:F+=1
    small=large=0.
    for l in range(top,2*Q+1):
        if not pos[l]:continue
        units=[a for a in range(l) if gcd(a,l)==1]
        roots=[exp(2j*pi*t/l) for t in range(l)]
        def transform(src):
            folded=[0.]*l
            for m,x in src.items():folded[m%l]+=x
            return {a:sum(x*roots[(a*r)%l] for r,x in enumerate(folded)) for a in units}
        u,v=transform(L),transform(R)
        product={a:u[a]*v[a] for a in units}
        phase={a:sum(w*roots[(-a*t)%l] for t,w in shifts) for a in units}
        derived={}
        for d in divisors[l]:
            by=defaultdict(list)
            for a in units:by[a%d].append(product[a])
            mean={a:sum(vals)/len(vals) for a,vals in by.items()}
            value=pos[l]*sum(phase[a]*mean[a%d] for a in units)
            derived[d]=value-sum(derived[e] for e in divisors[d][:-1])
        assert abs(sum(derived.values())-blocks[l])<1e-8
        small+=sum(val.real for d,val in derived.items() if d<=F)
        large+=sum(val.real for d,val in derived.items() if d>F)
    print('delta',n,'Q',Q,'fixed total',round(folded[0],7),'lower moduli',round(sum(blocks[:top]),7),'top starts',top,'f<=',F,round(small,7),'higher',round(large,7))
    assert abs(folded[0]-sum(blocks[:top])-small-large)<1e-8
if __name__=='__main__':
    for n in (240,1006,2048,3000,4096):calculate(n)

def jacobi(n, l):
    from math import log
    left,right=rows(n,2)
    p=l;order=p-1
    assert all(p%d for d in range(2,isqrt(p)+1))
    primitive=next(g for g in range(2,p) if len({pow(g,i,p) for i in range(order)})==order)
    seq=[pow(primitive,h,p) for h in range(order)]
    idx={v:h for h,v in enumerate(seq)}
    mroots=[exp(2j*pi*h/order) for h in range(order)]
    aroots=[exp(2j*pi*h/p) for h in range(p)]
    def twists(rows):
        folded=[0.]*p
        for m,weights in rows.items():folded[m%p]+=fsum(weights.values())
        return [sum(folded[v]*mroots[h*k%order] for h,v in enumerate(seq)) for k in range(order)]
    U,V=twists(left),twists(right)
    gauss=[sum(mroots[h*k%order]*aroots[v] for h,v in enumerate(seq)) for k in range(order)]
    nlogs=[(idx[z],idx[z*pow(1+z,-1,p)%p]) for z in range(1,p-1)]
    results=[]
    for k in range(1,order):
        folded=0j; direct=0j
        for h in range(1,order):
            j=(k-h)%order
            if not j:continue
            # Multiplication over z uses the same nonlinear change for every h.
            J=sum(mroots[(h*z-k*w)%order] for z,w in nlogs)
            folded+=J*U[h]*V[j]
            direct+=gauss[-h]*gauss[-j]*U[h]*V[j]
        def evaluate(t):
            if t%p==0:return 0j
            A=p*mroots[(-k*idx[t%p])%order]*folded/order**2
            B=gauss[k]*mroots[(-k*idx[(-t)%p])%order]*direct/order**2
            assert abs(A-B)<1e-7*(1+abs(B))
            return A
        W,J=6,3
        results.append(evaluate(n)-sum((J-abs(j))*evaluate(n+j*W)/J**2 for j in range(1-J,J)))
    Q=isqrt(4*n-1)+1
    def bump(x):return ((x-1)*(2-x))**6 if 1<x<2 else 0.
    c=fsum(bump(d/Q)/d for d in range(p,2*Q,p))/fsum(bump(d/Q) for d in range(Q+1,2*Q))
    assert p*Q>n+18 and c>0
    assert abs((c*sum(results)).imag)<1e-8
    print('Jacobi fixed target',n,'prime',p,'nonprincipal product, both inputs centered',round((c*sum(results)).real,7))
if __name__=='__main__':
    for p in (43,59,67,83,107):jacobi(1006,p)

def ray_lifts(n, primes):
    L,R=rows(n,2)
    L={m:fsum(v.values()) for m,v in L.items()};R={m:fsum(v.values()) for m,v in R.items()}
    Q=isqrt(4*n-1)+1
    def w(x):return ((x-1)*(2-x))**6 if 1<x<2 else 0.
    norm=fsum(w(d/Q) for d in range(Q+1,2*Q))
    K=isqrt(isqrt(n))
    for p in primes:
        H=isqrt(p-1)+1
        lift={}
        for b in range(1,H+1):
            for a in range(-H,H+1):
                if a==0 or gcd(a,b)!=1:continue
                z=a*pow(b,-1,p)%p
                # Unique deterministic choice even when a residue has many representatives.
                choice=(max(abs(a),b),b,a)
                if z not in lift or choice<lift[z]:lift[z]=choice
        assert set(lift)==set(range(1,p))
        cells=[list(range(n//10+(u-n//10)%p,n,p)) for u in range(p)]
        def center(V):
            mu=fsum(w for m,w in V.items() if m%p)/(p-1)
            return [([V.get(m,0.)-mu/len(cells[u]) for m in cells[u]] if u else []) for u in range(p)]
        A,B=center(L),center(R)
        W,J=6,3
        shifts=[(n,1.)]+[(n+j*W,-(J-abs(j))/J**2) for j in range(1-J,J)]
        weight=p*fsum(w(d/Q)/d for d in range(p,2*Q,p))/norm
        assert p*Q>n+J*W
        small=large=raw=strip=both_large=0.; hits=0
        for t,c in shifts:
            assert t%p
            for u in range(1,p):
                v=(t-u)%p
                if not v:continue
                z=v*pow(u,-1,p)%p
                _,b,a=lift[z]
                raw+=c*weight*fsum(A[u])*fsum(B[v])
                for m,x in zip(cells[u],A[u]):
                    for s,y in zip(cells[v],B[v]):
                        det=b*s-a*m
                        assert det%p==0 and (m+s-t)%p==0
                        h=det//p;k=(m+s-t)//p
                        assert (a+b)*m==b*t+p*(b*k-h)
                        add=c*weight*x*y
                        if abs(h)<=K:
                            hits+=1
                            small+=add
                        else:
                            large+=add
                            if min(abs(b*k-h),abs(a*k+h))<=K:strip+=add
                            else:both_large+=add
        assert abs(raw-small-strip-both_large)<1e-8
        assert abs(raw-small-large)<1e-8
        print('prime ray lifts',n,p,'K',K,'small visits',hits,'small,large,whole',*[round(x,7) for x in (small,large,raw)],'nonzero h outside first cut: affine strips,rest',round(strip,7),round(both_large,7))
if __name__=='__main__':
    ray_lifts(1006,(43,59,67))
```

</details>
