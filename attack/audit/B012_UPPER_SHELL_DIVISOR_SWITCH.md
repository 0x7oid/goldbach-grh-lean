# Switching the complementary divisor in the dense cofactor shell

**Paper result, conditional on Dirichlet ERH.** In the balanced top shell of B-012, all four Möbius weights can be replaced at once by weights supported on squarefree integers with two factors greater than Z=M^(1/12−δ), for any fixed 0<δ<1/12 (round down). The difference in the complete signed sum is o(M²X), uniformly in n. In particular, a prime denominator disappears after combining its contribution with the prescribed composite terms. Its contribution on its own need not be small. The proof retains both denominator variables, both signs of h, the sharp interval and the original factorization multiplicities. This eliminates a family of terms with dense character spectra. The remaining terms and the exact rough inequality in issue 9 are unproved. [Definitions of M, X, the shell, the cuts and radial localization](B012_SHARP_SHELL_LOCALIZATION.md)

## Coefficients and range

Let H₁ denote the top of the dyadic harmonic interval and Y=M²/H₁. More generally, take Y≤M^(1−ε₀) for fixed ε₀>0, and Z a fixed positive power of M with Z⁴Y≤M^(1−ε₁) for fixed ε₁>0. The top shell has Y comparable to M^(2/3). On j∈I=[M,2M) define

    I_Z(j) = −μ²(j) Σ_{u,v≤Z, uv|j} μ(u)μ(v),
    L_Z(j) =  μ²(j) Σ_{u,v>Z, uv|j} μ(u)μ(v).

Both are signed coefficients of size M^o(1). They add to μ(j) exactly. Indeed set A=μ 1_{j≤Z}; the Dirichlet convolution identity (μ−A)*(μ−A)*1=μ−2A+A*A*1 uses μ*1 equal to the unit mass at one. On I, A=0. Multiply by the squarefree indicator. The result above replaces μ(j)log j with L_Z(j)log j at every one of a,b,c,d. L_Z(j)≠0 requires a factorization j=uvw with u,v>Z. This implies a divisor between Z and √j and a largest prime factor at most j/Z.

Write γ_t=−Σ_{uv=t, u,v≤Z}μ(u)μ(v), so that I_Z(j)=μ²(j)Σ_{t|j}γ_t, |γ_t|≤τ(t) and t≤T=Z². The proof uses both the free factor in this divisor sum and the signed reciprocals of the actual short Möbius coefficients. Substituting (1±λ)log for μ log loses the convolution identity with the constant-one sequence. A completely multiplicative twist instead replaces that free sequence by a weighted sequence. [A global comparison on the original detector](B012_GLOBAL_PRIME_WEIGHT.md)

## Localizing and removing large common divisors

Use the separated sum in the shell handoff with (a,b)=(c,d)=(b,d)=1. Its general leg has the equation

    ar+bk=n,   a,b∈I,

where k is a signed integer. The same equation with c,d holds on the opposite leg. The kernel K_bd(r) sums all j and all h. Restrict |r|≤R=YM^η, with η>0 sufficiently small. Then |k|≪R since n/M is comparable to X≲Y. The earlier radial tail estimate works with any separated inner and outer coefficients bounded by M^ε for every ε>0. Its Dirichlet polynomial estimate only needs their divisor bounds and the periods of the genuine congruence rows. Thus it applies to the original product and to the one with all four L_Z weights. The established cut transfer applies to the original product, before its replacement. No independent statement is made about a determinant mask imposed on individual terms of the convolution expansion.

Here and below losses M^O(η) or small fixed powers of a second cutoff can be absorbed by choosing them after ε₀, ε₁ and the positive exponent of Z. In the central box |K_bd(r)|≪X/Y. Its total variation when b runs monotonically through I is O((X/Y)(1+R/Y)). Differentiate the defining exponentials in log b, using |h(r−j)|/(bd)≪1+R/Y, and include the derivative of 1/(bd). This bound is uniform in d and r. The factors log a, log b add log powers on a monotone interval. For removing sparse or exceptional rows use the stronger global envelope X/(Y+|r|).

For each nonzero r the total absolute weight of one whole leg, after the elementary input bound, is O(M^(1+ε)). Fix a; for n−ar≠0 the denominator b is a divisor, and if n=ar there is at most one exceptional a with O(M) denominators. A sharper bound with bounded log weights follows by counting at most O(g_b) values of a per b when g_b=(b,n)|r with (a,b)=1. The rows r=0 or r=n/a at some a∈I may be set aside at cost O(M^(2+ε)X/Y) for the whole shell product, since there are at most 1+τ(n) such r. This handles k=0 before switching. For leg weights temporarily allowing (a,b)>1, counting gives the same pointwise divisor bound on the other rows.

For clarity these deletions can all be made first on the exact weighted integer sums, using absolute values. Choose D=M^ν for small fixed ν>0.

- Insert the common denominator cut with Σ_{v|(b,d)}μ(v). Its tail v>D costs O(M^(2+ε)X/D) before the other cuts are expanded. At fixed r the absolute single-leg row over v|b is ≪M^(1+ε)(v,(r,n))/v: sum over g_b|(n,r) the bound O(g_b M/[v,g_b]) for multiples of both v and g_b. For r≠0, Σ_{0<|r|≤S}(v,r,n)²≪S (v,n) M^ε. Also Σ_{v>D}(v,n)/v²≪τ(n)/D by expanding the gcd into divisors. Dyadically sum with the kernel envelope.
- Expand (a,b)=1 as Σ_{z|a,b}μ(z); every such z divides n. Terms with z>D cost O(M^(2+ε)X/D) since a is a multiple of z and b divides n−ar. The sum over z|n costs a divisor factor. The finite v sums cost at most τ(d) per actual tuple when bounding errors.
- The squarefree indicator in each short coefficient can be expanded as Σ_{j²|a}μ(j), or the corresponding formula for b. Truncate at j≤D. There are O(M/D+√M) integers in I divisible by such a large square. For bad a, count b by divisors. For bad b, before removing (a,b)=1 there are O(g_b) values of a on O(S/g_b) nonzero r in |r|≤S. Equivalently, after removing that coprimality, organize by h=(a,b)|n: set a=h a′, b=h b′ with (a′,b′)=1. Then g′=(b′,n/h)|r and at most O(g′) integers a′ occur. The sum over possible h per b is n^o(1). Either count bounds the averaged bad-b row by O(S(M/D+√M)M^ε). Finite divisor truncations cost at most n^o(1) per tuple.
- Where both weights in a leg are short, also restrict to (k,n)≤D and (s,n)≤D for the expansion index s|b of the b coefficient. If (k,n)>D, then (ar,n)>D, so (r,n)>√D or (a,n)>√D. The first event occupies O(Sτ(n)/√D) nonzero |r|≤S; the second restricts a to O(Mτ(n)/√D) choices. If (s,n)>D then (b,n)>D. For bad b use the preceding average per b and the O(Mτ(n)/D) bad denominators. Each deletion saves a fixed power.

In the bad-b count with a common divisor h, the first-input interval has length M/h, while its reduced period is (b/h)/g′, so the O(g′) bound is uniform in h. Multiplicities from the already expanded cuts remain at most products of divisor functions of numbers of polynomial size. The opposite leg can be any of the separated coefficients occurring in the replacement.

## A leg with one short divisor expansion and one genuine Möbius weight

At fixed r the sharp range for b after the switch is b=(n−ar)/k∈I, including negative k. The interval restriction and the kernel are of bounded variation in a, so partial summation bounds the result with the same maximal partial sum, uniformly in d. The roles of a,b are reversible here. Denote the signed input by m and the input with a free factor by j. Their multipliers in the equation are u,v′ equal to r,k in one order or the other. After the preceding divisor expansions one has m divisible by D₁ and j divisible by C, with C containing the short index t≤T. Apart from t, factors in C,D₁ are bounded powers of D. For the signed input write m=D₁ h. The weight vanishes unless D₁ is squarefree, and otherwise μ(m)=μ(D₁)μ(h)1_{(h,D₁)=1}.

For v′≠0 the progression constraint is D₁ h u≡n mod C|v′|. Divide out d₀=(D₁,C|v′|) if d₀|n, and write e=C|v′|/d₀. After fixing h₀=(h,e), which divides n/d₀, the remaining signed variable m′=h/h₀ is a unit modulo e′=e/h₀. It lies in an interval of scale A=M/(D₁h₀), with 2A≥1 if nonempty. Its additional mask consists only of coprimality to D₁h₀. The reduced equation is m′u≡N′ mod e′ for a fixed residue N′ at this v′. If g=(e′,N′), a complete period of u has g|u and u/g a unit modulo e′/g. On that orbit the sum of squared fiber masses, for any one set of partial input weights, is the character average of the squared twisted sums on the interval of m′.

Under Dirichlet ERH each such twisted μ sum, including an extra factor (m′)^(it) for polynomial |t|, is O_ε(√A M^ε) throughout the interval [A,2A]. The condition (m′,D₁h₀e′)=1 is absorbed by lifting the character; if h₀ is not squarefree or is incompatible with D₁ there is no contribution. This is the square-root bound for the reciprocal L-function from the shell handoff. It gives the following maximal square sum over |u|≪R for fixed v′ and h₀:

    ≪_ε M^ε A (1+R/e′).

To justify the maximum although endpoints depend on u, insert truncated Perron for a half-integer endpoint of the m′ sum, on Re(s)=1/log(2M) at polynomial height M^10. Its error is negligible since all m′≤2M. The endpoint factor has uniformly bounded modulus; the absolute inversion weight has logarithmic integral. Minkowski and character orthogonality at each common height give the same bound with log losses even when the supremum is taken before the u average. The factor (m′)^(-1/log(2M)) is harmless by partial summation. This avoids claiming a square-root bound in the length of an arbitrary short subinterval.

Here A≤M and A/e′=M d₀/(D₁ C|v′|)≤M/|v′|. Summing over the O(R) nonzero v′ and over divisors h₀|n therefore costs O(M^(1+ε)R) in squared mass. Cauchy over the O(R) possible k gives a row bound O(M^(1/2+ε)R) in the ℓ² norm over r, regardless of which multiplier is k. This is for a fixed choice of t and the small cut divisors, before multiplying by the kernel variation bound. The opposite leg has ℓ² norm O(M^(1+ε)√R). Sum t≤T absolutely and allow D^O(1) choices for the cuts; the uniform maximal bound allowed d to vary without introducing its own progression constraint. Dividing the resulting error by M²X gives

    ≪_ε M^(ε+O(η)) D^O(1) T √(Y/M).

This saves a power by T²Y=Z⁴Y≤M^(1−ε₁).

## A leg with two short expansions

It remains to handle the overlap where both a and b have a free factor. Write A=[t,A₀], B=[s,B₀], with t,s≤T and A₀,B₀ bounded powers of D from the cut divisors. In the equation ar+bk=n impose A|a and B|b. For each nonzero fixed r,k, let J be the integral in a over a∈I, (n−ar)/k∈I of the actual log weights and K_bd(r). It is independent of t,s and of the cut divisors. Let h=(Ar,B|k|). The sum on this progression has main term

    J · h/(AB|k|) · 1_{h|n}.

Indeed the allowed a form one class of period AB|k|/h if soluble. Partial summation bounds the error by O((X/Y) M^O(η) log² M) from the kernel variation, also for either sign of r,k. The aggregate endpoint errors per r, before pairing with the opposite leg, cost O((X/Y)M^(ε+O(η)) D^O(1) T² R). They save a power by the same threshold Z⁴Y<M^(1−ε₁).

Fix s and decompose t=uv in γ_t. Since μ is squarefree-supported, split u=e u′, v=f v′ into primes inside A₀B|k| and primes outside it. On a soluble progression, e and f divide rad(A₀) rad((B|k|,n)), up to redundant common factors; in particular each divides A₀(B|k|,n). The restriction on s,k made above gives (B|k|,n)≤B₀(s,n)(|k|,n)≤B₀D². Thus e,f and h are bounded by D^O(1). Now A=[ef,A₀]u′v′ and h=([ef,A₀]r,B|k|) is independent of u′,v′. The two reciprocal Möbius sums separate, one of them being

    Σ_{u′≤Z/e, (u′,A₀Bk)=1} μ(u′)/u′ ≪_ε M^ε (Z/e)^(−1/2).

Take D sufficiently small that e,f≤Z. This estimate follows under ERH by partial summation of the coprime Möbius bound to infinity. The full reciprocal sum is zero since 1/ζ has a zero at 1 and the finitely many omitted Euler factors are regular there. In applying the tail bound, factors polynomial in the modulus to an arbitrarily small power are absorbed in M^ε. Summing the e,f divisors and using |J|≪M(X/Y)log² M gives a bound per r for all these main terms of

    ≪_ε M^(1+ε) (X/Y) D^O(1) / Z.

Here Σ_{s≤T}|γ_s|/B≪log²(2M), since B≥s, and Σ_{1≤|k|≪R}1/|k| costs only a logarithm. The sum over the cut divisors and opposite leg, followed by the O(R) residues, still saves a power with ν,η,ε sufficiently small. This calculation uses both short factors in γ_t even when primes dividing n make the original residue class nonunit.

Finally (μ−I_Z) on both inputs of a leg differs from the genuine row by two one-short terms and one two-short term. Expand one leg and then the other, using the generic opposite-leg bound above. This proves the four-input replacement. No assertion about the sign or smallness of the remaining four-long product follows from the estimates.

## Reproduction and next inequality

Run `python3 attack/src/check_cofactor_divisor_switch.py`. It checks the convolution identity, restores the squarefree mask in each component, checks the switched rows for positive and negative k and zero residuals, and tests the integer progression period and the reciprocal factor splitting. It evaluates the complete signed kernel at every coprime denominator pair, assigning the original log weights to every ordered input. The recombination by number of long inputs is compared with the genuine total. The two cofactor controls fail the Möbius coefficient identity; the separate original controls on rough m have ratios +1 and −1 exactly.

The central part still to estimate has four weights L_Z, with the Möbius signs of both factors in each L_Z and the residual divisibility uv|j. Taking Z strictly below M^(1/12) matters. At the endpoint the simple row error T²R reaches the budget M per residue. The first untested central case is squarefree a,b,c,d each a product of two primes larger than Z. In that case L_Z equals 2 on each such integer: the two orders of the two primes. A cancellation argument for the entire remainder has to retain the companion configurations with more prime factors. A kernel verdict would additionally require the full one-sided transfer to the reflected Λ weights.

## A positive contribution of the full comparison scale

On squarefree j let s be the product of its prime factors ≤Z. Whenever s≤Z, every product of a subset of those factors lies below the cutoff. In the short divisor sum each such prime independently goes into u, into v, or into neither, with signs −1, −1, +1. Thus

    L_Z(j) = μ(s)(1+μ(j/s)).

A rough squarefree j with an even number of prime factors has coefficient +2, and one with an odd number has zero. Negative entries require a small prime factor. This identifies the signs on both the all-semiprime case and its potential compensating terms.

In fact the physical summands with all four inputs products of two distinct primes >Z give at least c M²X along an unbounded sequence of even targets, for an absolute c>0, even with the determinant and gcd cuts. This lower bound is unconditional for this restricted family. The four-input approximation itself still assumes Dirichlet ERH.

To see this, let N grow, put M₀=N^(3/5), X₀=N/(4M₀) and count one-leg tuples with a,b,r,k in small fixed relative windows centered at 1.4M₀, 1.9M₀, 0.75X₀ and ((4−1.4·0.75)/1.9)X₀ respectively. The windows can be chosen so that n=ar+bk is near N, a∈I_n, 1.8M_n≤b<2M_n and X_n/2≤r≤X_n. For example take all relative half-widths 1/1000 and then N sufficiently large for the integer endpoints. Take a to be a product of two primes with the smaller in [M₀^(1/5),M₀^(1/4)]; for b use [M₀^(1/3),M₀^(2/5)]. There are ≫M₀/log M₀ choices for each. Indeed PNT in the fixed relative interval for the larger prime gives ≫M₀/(p log M₀) choices for each smaller prime p, and the sum of reciprocals in the indicated power interval tends to a positive constant. The four prime-factor size ranges are disjoint for large N, so (a,b)=1 automatically. Choose odd r,k and (r,b)=1; there are ≫X₀² choices since the two primes dividing b exceed M₀^(1/3). Then n is even and (n,b)=1.

There are ≫M₀²X₀²/log² M₀ tuples and O(N) possible n. Fix an n with ≫MX/log² M tuples. For each r and b there is at most one a and k since b>M, the a window has length less than b and r is a unit mod b. Squaring the per-r counts and summing gives ≫M²X/log⁴ M ordered pairs. Repeated or noncoprime denominators cost O(M^(2−1/3)X) up to fixed constants because each b has just two prime factors ≥c M^(1/3) and there is at most one vertex per d. The ordinary diagonal, small determinant |ad−bc|≤n^(3/10), and large gcd (a,c)>n^(1/10) cost o(M²X/log⁴ M) by the earlier divisor count (here all physical residuals are nonzero). On this box the paired harmonic kernel is bounded below by an absolute positive constant: for each j in the kernel, 2πH|r−j|/(bd)≤2π/(4·1.8²)+o(1)<π/2, and HX/(bd) is bounded below. Multiplying by four factors 2 log j for the four input integers supplies the stated lower bound. This is a lower bound on a specified sub-sum; it supplies no sign for all other rows or for issue 9.

Run `python3 attack/src/check_cofactor_divisor_switch.py --physical`. On the wider physical box, at n=2²⁰ and 2²² the program found 5,702 and 68,646 ordered all-semiprime pairs after the actual cuts. Lower-bounding the real part of every individual harmonic gave positive contributions of at least 0.033867 and 0.063698 times M²X. These finite values use Z=2. The plus cofactor control agrees with the replaced genuine weights on each such term; the minus control vanishes there. The matched issue controls on the original m support are a separate comparison.

For a denominator b=sℓ with s≤Z its exact signed small factor appears, at a fixed r,a and rough ℓ, in a dyadic divisor sum over s|(n−ar)/ℓ with M≤sℓ<2M. Even the unrestricted mean square of the simpler sum Σ_{D≤s<2D, s|k}μ(s) fails to vanish as D grows. Taking the mean over one complete period in k gives

    Σ_{h<2D} φ(h) |Σ_{D≤s<2D, h|s} μ(s)/s|².

For D≤h<2D the inner sum consists of one term. Their total is bounded below by a positive absolute constant for all sufficiently large D. For example squarefree h have positive density; after deleting h for which Σ_{p|h}1/p exceeds a sufficiently large constant, a positive proportion remains by summing Σ_p 1/p². On that set φ(h)/h is bounded below by a constant. Therefore an absolute mean-square bound for this divisor sum, without the restriction involving the rough ℓ and the opposite leg, spends a constant even before log weights. The next issue for this route is the *signed cross term* between these small-factor sums and the positive rough semiprime rows at their common r, with the exact sharp endpoints. It must also account for inputs whose small-prime part exceeds Z.

## Signed cross terms on the physical interval

The next interval of small-prime parts has a second exact formula. For Z<s≤Z², inclusion-exclusion in the two cutoff divisors gives Σ_{u,v≤Z,uv|s} μ(u)μ(v)=−μ(s). Indeed the complete sum is μ(s), either upper tail contributes only u=s or v=s by Möbius inversion, and the double upper tail is empty. On this interval L_Z(j)=μ(s)(μ(j/s)−1). Thus the nonzero rough factor now has an odd number of prime divisors. Simply treating every s>Z as unconstrained loses a signed comparison.

Run `python3 attack/src/check_cofactor_small_parts.py`. It keeps all coprime ordered b,d in [1.8M,2M) with (bd,n)=1, X/2≤r≤X, the full sharp two-sided harmonic sum and Z=5, before the two cross-input cuts. Vertex contributions use L_Z(a)L_Z(b)log(a)log(b). The program splits them into both small-prime parts equal to one, other positive and negative vertices with both small parts ≤Z, and all remaining vertices. It expands the cosine through degree ten in 1/(bd), imposes (b,d)=1 by divisor inversion, bounds the Taylor remainder absolutely, and compares with direct geometric summation in h. At 32768 and 65536 it checks the entire matrix against direct pairing. The truncation bounds here exclude floating-point roundoff.

| n | Rough × rough | Rough × negative, both orders | Negative × negative | Whole tested sum |
|---:|---:|---:|---:|---:|
| 1,048,576 | 0.005312 | −0.017030 | 0.011896 | 0.000657 |
| 4,194,304 | 0.015292 | −0.039456 | 0.025132 | 0.001593 |
| 3,843,840 | 0.007367 | −0.007545 | 0.014774 | 0.021929 |

All entries are divided by M²X. These signed cancellations vary with the target. The last column includes the omitted cross groups.

There is a distinction between the positive diagonal obstruction in the preceding complete-period variance and the true *two-denominator* sum. With b=sℓ,d=tℓ′ and (b,d)=1 one necessarily has (s,t)=1. For intervals I_S⊂[S,2S), I_T⊂[T,2T), and any fixed polynomially bounded coprimality masks D₁,D₂, Dirichlet ERH gives

    |Σ_{s∈I_S,t∈I_T, (s,D₁)=(t,D₂)=(s,t)=1} μ(s)μ(t)/(st)|
          ≪_ε M^ε / √(ST).

Expand (s,t)=1 over common divisors h. The reciprocal Möbius bound on the multiples of h, by the coprime partial-sum argument above, is O(M^ε/√(hS)) on the first interval, and analogously on the second. Here a nonsquarefree h contributes zero. The sum over h now has coefficient μ(h), whose absolute value is at most one, in place of the φ(h) in the unsigned second moment. The bound follows even for partial endpoints.

For the top physical shell and s,t≤Z, fix a,c,r and the two rough parts ℓ|n−ar and ℓ′|n−cr, excluding the zero residuals and retaining (ℓ,ℓ′)=1. The remaining restrictions on s,t from (a,b)=(c,d)=(b,d)=1 split into their fixed coprimality masks and (s,t)=1. The b,d log weights and K_bd(r) have bounded partial and mixed variation up to log powers on their dyadic intervals, by differentiating the sharp sum in log b and log d. With the genuine small-factor signs, replacing the two divisibility indicators by 1/(st) thus contributes O(M^(2+ε) X/√(ST)) in a dyadic block: there are O(M²X) choices for a,c,r, and at most a divisor factor of rough parts for each. This statement is for the separated sum. In particular the independent mean is negligible if either small part has fixed power size. The remaining discrepancy involves the signed weights against

    1_{s | (n−ar)/ℓ} 1_{t | (n−cr)/ℓ′} − 1/(st)

on those coprime pairs, with their actual rough parts. A pointwise estimate there cannot use the positive common-divisor diagonal from a one-variable square. The small parts s or t of bounded size, the other sign ranges, and the off-physical portion require separate control.
