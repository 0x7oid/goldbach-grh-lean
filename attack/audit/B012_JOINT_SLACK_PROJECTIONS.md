# Primitive conductors in the two denominator sums of issue 9

The unproved issue bound is B≤(1−c)U for one fixed positive c at every required even target n. The support consists of 1<m<n with (m,n)=1 and P⁻(m)³>n, each m counted once, including squares. Both sums use Λ(n−m), including prime powers. With P and S the respective prime and semiprime masses, the sufficient choice c=1/4 gives the margin 7P−S. The results below are paper deductions and finite checks for the balanced dense upper shell. The uniform margin has no strict verdict. [Exact margin](B012_ROUGH_MAJOR_ARCS.md) · [Issue controls](B003_PARITY_ANALYSIS.md)

## A reduction using the denominator sign

Use M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, H=⌊n^(4/5)⌋, Y=M²/H comparable to X, and I=[M,2M) on the integers. The four genuine inputs have weight μ(j)log j. The separated sum has (a,b)=(c,d)=(b,d)=1. Both legs use the same r with b|n−ar and d|n−cr. The kernel is

    K_bd(r) = (bd)⁻¹ Σ_{H/2<|h|≤H} Σ_{j=1}^X exp(2πih(r−j)/(bd)).

Keep both orientations of every denominator pair. Use the existing cut transfer on the original sum before projection. In particular the projection statement does not impose a new determinant mask on character terms. [Sharp kernel and cut transfer](B012_SHARP_SHELL_LOCALIZATION.md)

Fix any A>0 and set L=log log(10M), G=exp(C_A L²), E=exp(L⁵). For sufficiently large n the full separated sum equals the following restricted sum up to O_A(M²X/log^A M), uniformly in n, without ERH:

1. Keep 0<|r|≤YG⁴ with gcd(n,r)≤G. Omit the rows n=ar for some a in I on both legs.
2. On each leg expand the congruence in unit characters as below. Keep only primitive conductors f>M/E on **both** legs. Use all characters of each retained conductor with their actual phases.

The arithmetic input is cancellation of the ordinary Möbius coefficient on **b**, even with a fixed coprimality condition. This selects whole conductors, whereas the earlier sparse-character bound allowed arbitrary subsets of prescribed size. The new sum still includes prime denominators with primitive characters and products of large primes. [Earlier multiplicative projections](B012_MULTIPLICATIVE_COFACTOR_MODES.md)

### Radial truncation with logarithmic accuracy

For the original bounded log weights, the one-leg absolute sum W(r) satisfies W(r) ≪ M log² M τ((r,n)). Indeed g_b=(b,n) must divide r, and for each b there are O(g_b) possible unit a in I. For each g_b|gcd(n,r) there are O(M/g_b) denominators. At r=0 and on the ≤τ(n) omitted zero-slack rows the pointwise bound gives a total O(M^(2+o(1))X/Y). For nonzero |r|≤2R one has

    Σ_r τ((n,r))⁴ ≪ R log^C M,
    #{r : (n,r)>G} ≪ R log^C M · G^(−1/L).

The first follows by counting multiples of divisors h|n and summing τ(h)⁴/h by an Euler product. For the second bound sum 1/h over h|n, h>G with Rankin exponent 1/L. The product of (1−p^(−1+1/L))⁻¹ over p|n is at most a power of log M. For p≤log² M use the reciprocal-prime bound, and above it use the number O(log M) of possible prime divisors. Cauchy and |K|≪X/(Y+|r|) now discard the bad rows to the required precision, taking C_A sufficiently large. Use R=X for the entire innermost interval and dyadic intervals thereafter.

For the outer radial tail use the smooth periodic partition and Mellin bound of the sharp-kernel handoff. On R≤|r|<2R, R≥2Y, put T=R/Y and f_b(r)=Σ_{a} μ(a)log(a) over the actual unit congruence. On good rows g_b≤G whenever the row occurs. Counting O(R/g_b) occupied multiples and O(g_b) candidates for each gives

    Σ_{r good,b} τ(b) |μ(b)log(b) f_b(r)|² ≪ G R M log^C M.

After imposing (b,d)=1 by divisor inversion, the log frequencies of multiples of v have spacing ≫v/M. The mean-value bound on a frequency interval of length T costs O(T+M/v); the sum over v costs at most the displayed τ(b). The Mellin transform at fixed r has size O((X/R)/√T) for |ξ|≤C T and O_k((X/R)|ξ|^(−k)) beyond. Thus the block divided by M²X is O(G log^C M (T^(−1/2)+√T/M)). Here R≪M², so √T/M≪1/√Y. Sum from R≥YG⁴. This argument localizes the original sum. The asymptotic does not extend the projected sum outside these rows. [Kernel transform and separated-frequency proof](B012_SHARP_SHELL_LOCALIZATION.md)

### The local factors and the signed reciprocal estimate

Fix a,c,r, write D_a=n−ar and D_c=n−cr, both nonzero, and put g=(n,r). A squarefree denominator b with (a,b)=1 has an admissible decomposition b=e v with e|g and (v,nr)=1. If a prime dividing b divides exactly one of n,r the congruence is impossible. At every admissible b the exact expansion is

    1_{b|D_a} = φ(v)⁻¹ Σ_{f|v} C_f(D_a),
    C_f(D_a) = ∏_{p|f} [(p−1)1_{p|D_a}−1].

It sums all primitive characters of conductor f, including the zeros at conductor factors where no nonprincipal character exists. The scalar principal contribution is 1/φ(v). For an actual nonunit shared prime, eligibility is forced and its factor is one. The same calculation applies to squarefree small parts s of b written b=sℓ after imposing ℓ|D_a and (s,ℓ)=1. The independent mean 1/s misses this dependence on the target.

In the full-denominator expansion put v=fu. Fix e,f,a,c,r and the opposite d, including (b,d)=1. Apart from a fixed factor, the variable coefficient is μ(u)/φ(u) on (u,D)=1 for a mask D≤M^C. For example one can take D=|n r|a f d. The size window in u is [M/(ef),2M/(ef)). For any subinterval of [V,2V] the absolute value of its signed reciprocal sum is

    ≪ log^C M [exp(−c₀√log V) + exp(−log V/(2L))],      2≤V≤2M.

To see this, write the Dirichlet series of μ(u)u/φ(u) with that mask as ζ(s)⁻¹ H_D(s). At p|D the correction factor is (1−p⁻ˢ)⁻¹. At other primes its coefficient at every positive prime power is −1/(p−1). The absolute series of H_D at 1−1/L is ≪log^C M by the preceding small/large prime split. Convolve with μ, use the classical unconditional Mertens bound up to the divisor cutoff √V, and the shifted absolute series on its tail. Partial summation gives the displayed bound. In particular f≤M/E implies V≥E/G, so the bound saves exp(−c₁L^(5/2)), up to log powers, for large M. It absorbs any fixed power of G. The log b and K_bd(r) have total variation O(log^C M · (1+G⁴) X/Y) in b in the retained range by differentiation of the finite kernel. [Lee and Leong, unconditional Mertens bounds](https://arxiv.org/abs/2208.06141)

There is no conductor-count loss. Write f=j t with j=(f,|D_a|). The quotient |C_f(D_a)|/φ(f) is at most 1/φ(t). Thus the sum of these quotients over f≤2M costs at most τ(|D_a|)log^C M. On the other leg even the **absolute** sum of any selected components over d is ≪τ(g)τ(|D_c|)log^C M before its input logarithms. Factor d=e' f' u', count the divisors (f',|D_c|) and sum 1/φ(t') and 1/φ(u'). This permits removing the first set of low modes with the opposite leg actual, and the second with the opposite leg already projected. The opposite denominator remains fixed inside the signed sum over u, so its coprimality mask stays exact.

Finally on |r|≤2R with R≥X the sum of τ(|D_a|)² over r,a, excluding zero slacks and r=0, is O(MR log^C M). Group by m=|ar| with multiplicity ≤τ(m), use Cauchy on τ(m) and τ(|n±m|)², and use MR ≫ n. The ordinary divisor moments follow from τ(k)^j≤d_{2^j}(k), where d_h counts ordered h-factorizations. A further Cauchy in a,c gives O(M²R log^C M) for the two-divisor product. Even the loss R/Y≤G⁴ from using the variation bound is absorbed by the reciprocal estimate. This proves the reduction.

### Which primitive terms still carry the actual congruence

At fixed e,b and j=(f,|D_a|), summing all the corresponding numerators gives zero if b misses the congruence. Every prime of v missing D_a can be assigned to f or omitted, giving the factor 1−1. At a hit the grouped numerator equals ∏_{p|j}(p−2), since each prime outside j is then omitted. In particular all primitive contributions at a hit are nonnegative before multiplying by the true signed weights. The extra conductors on missed congruences can have either sign.

In the physical semiprime construction from the previous handoff, both primes in b and in d exceed a constant times M^(1/3), the target is coprime to bd, and both congruences hold. The primitive terms f=b and f'=d therefore carry a fraction 1−O(M^(−1/3)) of the full characters at every such tuple. On an infinite sequence of even targets their original four-μ on-hit contribution alone is ≫M²X; the earlier construction used four coefficients of magnitude two instead of one. This lower bound concerns a positive sub-sum. It explains why even the surviving full-conductor terms need a signed comparison with other tuples. The plus cofactor control has positive weight on these semiprimes, and the minus cofactor control vanishes there. [Physical construction and positive kernel](B012_UPPER_SHELL_DIVISOR_SWITCH.md)

## A family where switching denominators at fixed inputs cannot change the sign

Take n to be the product of all primes through z and let z tend to infinity through the primes. Fix 1<β<2, put T=z^β, and restrict X/2≤r≤3X/4. Then z is asymptotic to log n by the prime number theorem. There are genuine tuples with the following properties:

- Both inputs a,c and the common r are coprime to n. At each of the two fixed inputs **every** denominator in the original I allowed by the congruence is the product of two distinct primes. All its Möbius signs are +1.
- With μ(a)=μ(c) nonzero, the contribution of these tuples, summed with the actual sharp kernel and permitted coprime denominator pairs, is ≫ M²X log² M/(log log M)⁶. The assertion also holds after the original diagonal, determinant and gcd cuts. The contribution with the opposite input sign is outside this lower bound.

Thus even an optimal rearrangement of all denominators at each fixed a,c,r, or summation of both signs of h there, leaves a positive sub-sum exceeding the comparison scale. Cancellation with different input signs or other rows remains possible and is needed for an absolute saving on the complete shell.

To prove the statements take primes f in [1.82M/T,1.85M/T] and u in [T,1.01T]. The denominators b=fu belong to [1.8M,2M). There are ≫M/(log M log T) distinct b, each coprime to n. Suppose f|D_a and (ar,n)=1. Since D_a is positive and D_a/f ≪ XT<M, **any** divisor b' of D_a lying in I must contain f. Write b'=fv. Then v is in [M/f,2M/f), entirely between z and z² for large z, and (v,n)=1. The only possibilities are primes and v<f. This uses the complete divisor list and the actual arithmetic of n−ar. Also f²>n for sufficiently large z, so each a,r can meet at most one prime in the f interval. On the chosen physical r interval, every real part cos(2πh(r−j)/(bd)) is bounded below by an absolute positive constant even for b,d in the full I, since HX/M² tends to 1/4.

Count the hits a,r,b with a squarefree and (ar,n)=1. For each b the count before taking squarefree tails has main term

    |I| · |[X/2,3X/4]| · φ(b)/b² · (φ(n)/n)² · Σ_{j≤J,(j,nb)=1} μ(j)/j²,

up to O(M^(1/2+o(1))), for J=log⁵ M. Expand (ar,n)=1 over s|n,t|n and use a=j²s a', r=t r'. When (j,n)=1 the two divisibilities on a combine this way. Terms with (j,b)>1 have no hit. For (j,nb)=1 the residual modular hyperbola has unit target n/(j²st) modulo b. There are τ(n)²J=M^o(1) rectangular counts. In each, normalized discrete Fourier completion gives the displayed area times φ(b)/b² and error O(√b log² b) with absolute constants for these two-prime b. Indeed the complete sums factor at f,u and are bounded by 4√b·gcd(h,k,b)^(1/2) when both frequencies are nonzero. The normalized interval transform has total absolute mass O(log b/e) at nonzero multiples of e|b, which absorbs the common factor. If just one frequency vanishes, use the Ramanujan sum and sum its divisor bound. Integer endpoint rounding costs O(1) in the main term. [Chan and Shparlinski, modular hyperbola completion at prime modulus](https://www.impan.pl/shop/en/publication/transaction/download/product/83339)

The truncated squarefree factor is bounded below by a positive constant for large M. Its tail costs O(X(M/J+√M) log n/log T) **in total**, since each a,r has at most one eligible f and at most O(log n/log T) possible primes u dividing D_a/f. The prime product estimate φ(n)/n ≍ 1/log z now gives ≫ MX/(log M log T (log z)²) actual hits. Use Cauchy over r and the two possible input signs to count ordered pairs of equal sign. For each r and b there is at most one a, since b>M and the hit is a unit congruence. Repeated f costs O(X · (M/(T log M)) · (T/log T)²) pairs. Repeated u costs O(X · (T/log T) · (M/(T log M))²). Both are little-o of the Cauchy lower bound. No cross coincidence f=u' can occur. The deleted cross-input cuts cost O(X M^(2−ε)) pairs for some ε>0 by the original divisor argument. Multiplying by the four log weights and the positive lower bound for K proves the claim. [Original cut counts](B012_SHARP_SHELL_LOCALIZATION.md)

At a fixed prime f hit, the primitive contribution of conductor f for b=fu is (f−2)/((f−1)(u−1)). Its partner at fu adds exactly the factor necessary to give

    [C_f(D_a)+C_fu(D_a)] / φ(fu) = [(f−2)/(f−1)] 1_{u|D_a}.

This holds on the unit support. At an actual hit the right side differs from one by O(T/M). On the primorial interval the entire reciprocal sum of μ(u)/φ(u), for (u,n)=1 and T≤u≤1.01T, is asymptotic to −log(1.01)/log T. Every surviving u is prime. A uniform estimate with arbitrary log M savings for such a short complementary factor cannot come from the signed reciprocal argument above.

## Numerical checks and remaining estimate

Run all of the following from the repository root:

    python3 attack/src/check_cofactor_slack_characters.py 65536 1048576 960960
    python3 attack/src/check_cofactor_slack_characters.py 65536 1048576 960960 --cutoffs 7 8 49 2
    python3 attack/src/check_cofactor_slack_characters.py 4194304 --cutoffs 21 2 21 3
    python3 attack/src/check_cofactor_slack_characters.py 1024 2730 4096 --full --cutoffs 7 2 7 16
    python3 attack/src/check_cofactor_slack_characters.py --primorial 9699690 223092870
    python3 attack/src/check_cofactor_slack_characters.py --fibers

For the earlier four-L_Z small-part question, the conditional unit mean is verified by enumerating every unit for s≤30. The sums below use the physical kernel and both denominator coprimality masks before cross-input cuts. For the central totals take −X≤r≤2X, r nonzero. At 960960 every prime through 7 divides n, so the fully centered product vanishes exactly for small parts made from these primes, also in the second small-part stratum. At 2²⁰ the actual, principal-product and centered-product normalized values for 2≤s,t≤7 were +0.001556, +0.000960 and +0.000464. On the positive physical rows they were −0.000093, +0.000330 and −0.000121. For 8≤s,t≤49 they were −0.000276, +0.000094 and −0.000308 on the central interval. These are separate matrix entries, with mixed terms needed to reconstruct the actual sum. At 2²² with Z=21 and 2≤s,t≤21 both cofactor controls are nonempty on the same squarefree inputs. Their central actual values were +0.0000595 and +0.050171, compared with +0.000514 for the genuine switched input.

For the original four μ weights on the full I, the program checks the fixed-(f,D_a) cancellation by integer arithmetic and compares the actual entry to direct geometric summation. At 4096 the central high-high contribution for f,f'>16 split into +0.029270, −0.004328 and +0.006008 from zero, one and two missed congruences, respectively, in units M²X. None of the missed weights appears in the original unexpanded sum. At 65536 the separate **issue** test over all rough m gave B/U ≈ −0.342883 for Λ and exactly +1 and −1 for the issue controls with their common normalization omitted.

In the primorial replay the f intervals are wider and the physical r window extends to X. At n=223092870 it tested 2,067,039 first-leg records after the unit masks, with 15,196 actual b hits. The normalized signed two-leg sums at f alone, at f paired with fu, and on the actual hits were +0.0000000185, +0.0000006445 and +0.0000006454. The actual equal-sign sub-sum was +0.00010843. The plus cofactor control gave +0.00087956 on those actual denominators and the minus cofactor control gave zero since b,d are semiprimes. These values include exact coprimality by divisor inversion. Reported kernel truncation bounds exclude floating-point roundoff.

For n=200560490130 the separate trial-division test enumerated every divisor of n−ar on 40 nonempty fixed-input sets satisfying the primorial conditions. It found 44 denominators, all with Möbius sign +1. The 40 inputs comprised 18 positive and 22 negative Möbius signs. These counts do not assert that the signs balance at each common r.

## Regrouping by the products that carry the signs

There is a second exact approach on the original squarefree four-input sum. Write h₀=(a,c), P₀=(a,d), R₀=(b,c). For every A>0 all three gcds may be restricted to at most D=log^(C_A) M at an absolute cost O_A(M²X/log^A M). Work on nonzero r and nonzero slacks after the preceding localization. For |r|≤2R with R≥X, count r,a,b,c with (b,c)>D before counting d. Each fixed b has O(R) pairs r,a since g_b|r and each such r has O(g_b) choices of a. The number of c is at most 2M Σ_{v|b,v>D}1/v. Summing first over b gives O(RM²/D) choices. The sum of τ(|D_c|)² over all r,a,b,c respecting the first congruence is O(M²R log^C M) by the divisor-moment argument, counting b by τ(|D_a|). Cauchy then inserts the possible d at a cost O(M²R log^C M/√D). Interchanging the legs treats P₀. For h₀ use O(M²/D) pairs a,c with a common divisor >D and the same Cauchy estimate with weights τ(|D_a|)τ(|D_c|). Multiply by the kernel envelope and the four log weights. This deletion works with absolute weights and carries no parity information by itself.

Write a=h₀P₀u, c=h₀R₀v, b=R₀s, d=P₀l, and set i=uv, j=sl. Then i,j are coprime and squarefree, (h₀,j)=1, and the exact four-input sign is μ(ij). Indeed the three gcds account for every prime appearing twice, since (a,b)=(c,d)=(b,d)=1. On the retained tuples the squarefree integer ij=abcd/(h₀P₀R₀)² is ≥M⁴/D⁶. In particular all factorizations of these same two indices have the **same sign**. On the primorial physical interval the real kernel is positive, so regrouping their multiplicities is insufficient to obtain cancellation there.

Put k=(n−ar)/b, k'=(n−cr)/d, and t=(n−(a+c)r)/(P₀R₀). The latter is an integer since P₀ and R₀ are coprime and each divides the numerator. Exact multiplication gives

    j k k' = n t + h₀² i r²,    s k = P₀ t + h₀v r,    l k' = R₀ t + h₀u r.

Because |t|≪ j YG⁴/M in the central region, at fixed i,j,h₀,r its residue modulo j/(n,j) fixes at most one t for large n. In fact (n,j)|r on actual tuples since j is squarefree, (h₀i,j)=1, and the displayed identity holds. Hence (n,j)≤G. When r divides n one can omit the whole row at total cost O(M^(2+o(1))X/Y) over all such r; this also handles t=0. For nonzero t,k,k', there are at most M^o(1) ordered lifts per i,j,h₀,r. Factor i and j, factor the nonzero product kk' given above with its signs, then recover P₀,R₀ by division by t and impose the original ranges and cuts. The kernel still depends on the reconstructed denominators and common r. The congruence alone includes spurious factorizations if those conditions are dropped.

The independent inverse enumeration at n=65536 recovered all 402 ordered lifts on 181 selected occupied (r,h₀,i,j), including groups with four different lifts and 90 groups of negative sign. It checked the predicted sign from the divisors of i and j. Use `python3 attack/src/check_cofactor_slack_characters.py --lifts 2730 4096 65536`. The remaining task for this formulation is a signed estimate **across distinct** i,j with the actual lift counts.

## An auxiliary additive frequency with the original denominator assignments

There is a way to test the new congruence without enumerating or replacing any factorization. Introduce an integer t directly as n−r(a+c), before dividing by common factors. On all retained central rows take R=YG⁴, T=⌈n+4MR⌉. In place of the original two tests use

    b | t+cr,   d | t+ar,   |t|≤T,
    ∫_{−1/2}^{1/2} exp(2πiα[n−r(a+c)−t]) dα.

The integral selects exactly one t and restores the original divisions with b assigned to a and d assigned to c. The α variable is independent of the original h in K_bd. Applying only the product congruence modulo bd would lose the assignments in general.

**Paper bound under Dirichlet ERH.** For fixed 0<δ<1/18 set Q=⌊M^(1/18−δ)⌋. The integral on the union of the circular arcs |α−k/v|≤Q/(vn), v≤Q, (k,v)=1, is o(M²X), uniformly in n. This is for the separated original genuine sum after radial localization and the logarithmic cuts on (a,d),(b,c). Leave (a,c) unrestricted in this calculation. The large-conductor projection is a separate representation and is not imposed here. These auxiliary major arcs do not give a bound on the complementary integral.

Here are details of the estimate. Fix b,d, q=bd, a value g=(r,n)≤G, and the two cross gcds with the opposite denominator. Require (r,b)=(n,b), (r,d)=(n,d), as on every actual row. Write B₁=(b,cr), B₂=(d,ar), l₁=b/B₁, l₂=d/B₂. These are fixed by the masks, with B₁B₂=M^o(1). The two congruences force t=B₁B₂z. On l₁ and l₂ their character expansions have phases χ(c)ψ(a)ω(r) overline(ω(z)), times unit constants, with χ mod l₁, ψ mod l₂ and ω=χψ. The product modulus q'=l₁l₂ is M^(2−o(1)), and each ω occurs exactly once. The normalization is 1/φ(q'). Characters vanish on nonunits. On writing r=g y, the exact r masks become coprimality conditions on y for polynomially bounded integers, or the class is empty. One can omit r|n entirely on the original sum by the pointwise row bound. Omitting those ≤τ(n) r in partial character sums costs M^o(1). There are M^o(1) choices of g and the two cross gcds.

On an arc write α=k/v+β, J=1+MR|β|, and first separate r by its residue modulo v. Consider ω whose primitive conductor does not divide v. On any prefix of such an r class its character sum is O_ε(√R M^ε) under ERH. For a nonunit class of y factor out its gcd with the progression modulus and use orthogonality on the resulting unit class. All resulting twists of ω stay nonprincipal. Polynomial coprimality masks cost M^ε by divisor inclusion. For a prefix of a nonprincipal character, and a prefix of μ times any character, the ERH bounds used here are the usual Perron bounds for L and 1/L on Re(s)>1/2. [Analytic input and mask handling](B012_SHARP_SHELL_LOCALIZATION.md) · [Product character sums](B012_MULTIPLICATIVE_COFACTOR_MODES.md)

Split the r interval into O(J) intervals such that M|β||r−r₀|≤1 in each. Absorb the fixed phases from k r/v and βr₀ into the two input weights. The factor exp(−2πiβ(r−r₀)(a+c)) has bounded mixed variation on the scaled a,c,r box. The kernel has variation M^o(1) on the whole central region. Multivariate partial summation therefore only costs M^o(1) on each box. In the character average the product of the two input sums has root mean square at most M^(1+o(1)): Parseval separately on l₂ and l₁, using at most 1+M/l_i=M^o(1) integers per class. The z-sum with its full additive phase has root mean square O(√T), since its length is <q' for large M. Cauchy gives the nonresonant bound per b,d of

    ≪_ε M^ε · v J M √(RT).

There are at most v exceptional ω of primitive conductor dividing v. For fixed r the twisted sum of μ(a) on its prescribed masks with phase exp(−2πiαra) costs O_ε(v J √M M^ε). In fact, divide a by its fixed cross gcd (which is squarefree), split the remaining variable into classes modulo v, factor out the gcd of each class, and use ERH on the resulting masked Möbius twist. The small additive detuning costs O(J) by partial summation. Use the identical bound on c, and the trivial r,z counts. After character normalization this costs

    ≪_ε M^ε · v³ J² RT/M

per b,d. This is where the genuine input signs matter. On matched squarefree inputs, 1±λ gives μ²±μ; with unit prime denominators excluding finitely many large primes its principal sum has a positive term of order M before the logs. The Möbius bound used on both genuine inputs does not apply to that term.

On the arcs MR/n=M^o(1), R=X M^o(1), T=n M^o(1). Integrate the two bounds over |β|≤Q/(vn) and sum the φ(v) centers for each v. Dividing by X per denominator pair gives

    ≪_ε M^ε [Q³ M^(−1/6) + Q⁵/M].

Here M√(RT)/(nX)=M^(−1/6+o(1)). Summing the O(M²) denominator pairs proves the claim for the specified Q. All original denominator and h multiplicities remain in this integral.

Run `python3 attack/src/check_cofactor_auxiliary_arcs.py 1024 2310 4096`. This replay uses the smaller physical box b,d∈[1.8M,2M), X/2≤r≤X and 0≤t≤n, large enough there. It fixes t first, sums the assigned two residue classes and independently evaluates the original two rows. The arc coefficients are the integrals at the integer defects, evaluated by Ramanujan sums and sines. At n=4096 there were 183496 auxiliary records, 116 exact hits, including 22 with a nonunit target. The actual, v≤3 arc and complementary genuine entries divided by M²X were −0.0051003, +0.0000895 and −0.0051898. At 2310 the corresponding entries were +0.0039070, −0.0005353 and +0.0044423. Small experimental cutoffs are finite diagnostics only.

### Combining the two deletions on the same integral

One can in fact keep only auxiliary characters with both primitive conductors >M/E and enlarge Q to M^(1/15−δ), for 0<δ<1/15 under Dirichlet ERH. To justify combining these restrictions, first integrate on the **whole** circle with the selected characters, fixing t=n−(a+c)r. Delete all r|n on the original sum, so t is nonzero. At a prime p|l₁, when t and cr are units, the primitive character sum at cr/(−t) equals (p−1)1_{p|n−ar}−1. At p|l₂ the corresponding expression uses n−cr. The unit masks additionally require (t,l₁l₂)=1. At the fixed forced factors B₁B₂ one keeps B₁B₂|t. Thus the local factors are precisely those of the earlier signed reciprocal proof, with different forced divisors.

For example write b=B₁ f u, with f the conductor. At fixed a,c,r,d,B₁,f the additional unit restriction just inserts t into the polynomial coprimality mask on u. The fixed choices enforce (b,r)=(b,n), (b,c), (a,b)=1 and (b,d)=1. There are at most G log^(C_A) M possibilities for B₁, and the same bound on B₂. The absolute sum over the opposite leg's projected terms is still bounded by that factor times τ(|D_c|)log^C M by splitting its conductor at gcd(f',|D_c|). The Mertens and variation argument therefore removes the low auxiliary conductors on the whole circle before any α cut. This uses the signed outer μ factors; the argument is unconditional.

For the major arcs of the retained integral, the character selection is fixed at given b,d,g and cross gcds. Every retained ω has primitive conductor >M²/E², so it cannot be induced by any v≤Q. For a common prefix of an r block let H_ω(l) be its ω sum in residue l modulo v, with the r masks. Orthogonality over the unit classes gives Σ_l |H_ω(l)|² ≪ R M^ε under ERH: divide out g, separate the gcd with v/(v,g), then use the mean square over the characters of this reduced modulus. Every resulting twist of ω is nonprincipal. Factoring a shared divisor from y costs zero if it is not a unit for ω; otherwise it leaves an ordinary character sum. Omitting r|n costs M^o(1) in this norm.

Apply Cauchy across the classes l for each ω and then over ω with the z-sum. The average over ω of Σ_l |A_ψ(l) C_χ(l)|² is at most v M^(2+o(1)) by the separate input Parseval bounds; each l only adds unit phases. The sharp character prefix bounds used after partial summation have common endpoints across l. This improves the nonresonant factor v to √v, giving O_ε(M^ε √v J M√(RT)) per pair. After integrating, the normalized total is O_ε(M^(−1/6+ε) Q² Σ_{v≤Q} φ(v)/v^(3/2)), which proves the claimed exponent. The bounds are paper results; the finite tests verify the exact auxiliary identity.

### What averaging over the remaining frequencies gives

The L² average of the coupled input over **all** α and product characters has a direct arithmetic interpretation. At fixed b,d and fixed masks write the input as the sum of the actual a,c,r weights with χ(cr)ψ(ar) exp(−2πiα(a+c)r), omitting harmless unit constants. Character orthogonality for two copies imposes l₁|cr−c'r' and l₂|ar−a'r'. Equality of the two additive frequencies makes these differences negatives of each other. Since |ar−a'r'|≪MR<l₁l₂, both differences vanish. For each r,a,c there are ≤2τ(|ar|) possible signed r' and they determine a',c'. With character average normalized, the α integral of the squared absolute input is therefore O(M^(2+o(1))R). Positivity allows this upper bound for any subcollection of the characters. At physical r where the kernel is positive, the surviving signs in this mean square are all positive because λ(ar)λ(cr)=λ(a)λ(c).

The separate z mean square is O(T). Cauchy over α and the characters now gives M^(1+o(1))√(RT) per denominator pair. The required comparison scale per pair is X. On R≈X and T≈n this bound loses a factor M^(3/2+o(1)). Thus this mean-square approach does not control the signed complementary integral. At defect w the auxiliary coefficient counts the same two congruences with target n−w and the frozen masks from n, subject to the t window.

For the next estimate choose a smooth W equal to one on [−1,1] and supported on [−2,2] and weight t by W(t/T). This preserves the integral at the actual equality. The major-arc prefix argument also holds for this window. Write ω* for the primitive product character of conductor F>M²/E². Expand the omitted Euler factors over e|q'/F, with coefficient μ(e) conjugate(ω*(e)). With L₀=T/(eB₁B₂), ξ=αeB₁B₂ and transform convention exp(−2πixy), each resulting z-sum is exactly

    [L₀ τ(conjugate(ω*))/F] Σ_k ω*(k) Ŵ(L₀(ξ+k/F)).

This follows by Poisson summation on each residue class modulo F and the primitive Gauss identity. Only |k+ξF|≤(F/L₀)M^η is needed for any fixed η>0: arbitrary Fourier decay absorbs all polynomial counts in the discarded tail. The natural width F/L₀ is M^(1/3+o(1)) at the balanced top. The finite replay `python3 attack/src/check_cofactor_auxiliary_arcs.py --completion` uses a plateau built from six uniform densities and compares the original induced sum with this formula, including its omitted prime 5. At primitive conductor 391 its largest absolute discrepancy on four frequencies was 2.2×10⁻¹². At n=12012 the separate actual-arc replay had all three coefficient comparisons nonempty and 164 nonunit hits. The central mathematical obstacle is a signed bound on these short dual sums **together with** the two input transforms, at the same α and r. The original issue still requires the uniform gap for the rough margin, including contributions outside this shell. No exact issue theorem has passed the checker.
