# Issue 9. Opposite errors at the middle divisor

The open inequality is B(n) ≤ (1−c)U(n) for a fixed c>0 throughout the issue range. On 1<m<n, (m,n)=1, P⁻(m)³>n, each m receives Λ(n−m) once, including reflected prime powers. P and S denote its prime and semiprime masses, including squares in S. Thus B=S−P and U=S+P. Write Z=log n, H=𝔖(n)n/Z², J=ZH, and π(v) for the prime indicator. The previous comparison gives P/J=(π*π)(n)/H+o(1) and S/J≤4 log 2+o(1), uniformly at large even n. Here * denotes additive convolution over positive arguments. The parity controls give B=±U on exactly the original support. All results below are paper calculations or finite replays. [Support and normalization](B012_COMPACT_DIVISOR_COMPARISON.md)

## Reassigning two marked primes

In the preceding positive five-by-five family mark any pair of distinct primes on each side whose product is ≤n^(1/3). On the physical solution ab+cd=n, the other three primes form b and d. The true positive weight is the product of the ten logarithmic marks with their coefficient from the five-factor formula. Divide that weight by the number of allowed pairs on each side before summing over their labels. A switch can exchange one member of a marked pair with one of its three complementary primes. Among the six proposals, make a self-loop for each disallowed destination. Adjacency on the remaining labels is symmetric, so the uniform distribution is stationary. A signed difference of any label statistic, averaged with the true multiplicities, consequently sums to zero on each individual solution. In the bulk b,d≥n^(2/3)/8. Moreover (b,d)=1 on the retained units. For fixed b,d, two solutions would have d dividing a−a′, but |a−a′|≤n^(1/3)<d at large n. The switch preserves the physical pair even when it provides many different cofactor labels.

The ordinary one-leg angular weight is uniform on the ordered five-factor simplex. In ascending coordinates x₁,…,x₅ form edges ij when xᵢ+xⱼ≤1/3. Up to boundaries of zero measure, no edge has probability 1/486. A nonempty star, including singleton, has probability 40/243. A triangle with no common vertex and no disjoint edges has probability 5/18. Thus two disjoint edges exist with probability 5/9. A singleton has probability 5/486. For the computation use sᵢ=(6−i)(xᵢ−xᵢ₋₁), x₀=0, so the transformed simplex is uniform. The star condition is x₁+x₂≤1/3<x₂+x₃, and the triangle condition x₂+x₃≤1/3<x₁+x₄. The rational replay intersects these half spaces with the simplex and sums simplex determinants. This angular frequency cannot by itself bound the target covariance. [Five-prime comparison](B012_POLYNOMIAL_HALF_DIVISORS.md)

## A paired evaluation with a sharp cutoff at the square root

Use fixed real polynomials F,G with F(1)=G(1)=1. On squarefree v>1 put

    T_F(v)=Σ_{d|v, d²≤v} μ(d)F(1−2 log d/log v),    C_F=T_F−π.

Set T_F=0 elsewhere. Put α_F=2F′(1). The double convolution can be evaluated without a zero of F or G at 0. If F+G vanishes to order at least two there, the two mixed prime convolutions can also be evaluated together. The resulting comparison is

    P/J = α_F+α_G−α_F α_G + (C_F*C_G)(n)/H + o(1).                  (1)

The arithmetic inputs distinguish the genuine coefficients. The mixed prime progression estimate applies to the reflected genuine primes. The reciprocal phases in the double sum come from the exact congruences for divisors of two integers adding to n. Substituting the issue's plus measure for a prime leg would invalidate the identification of P.

For the double sum truncate both squarefree masks at k,l≤Z^K. The omitted inputs are sparse and their divisor powers have bounded fixed moments as in steps 1 and 4 of the previous note. Remove endpoints of length n/Z^A by the same argument. Use a smooth partition with relative widths O(Z^(−L)) on both bulk arguments, bounded overlap, and derivatives of each cutoff in x/n of polylogarithmic size. Freeze the logarithms and square roots at the mesh values in each piece. The polynomial variations cost O(Z^(−L)) times divisor moments. All cut-crossings together on either argument are supported on v=db with |b−d|≪d Z^(−L)+1 and d≪√n. Their count is O(n Z^(−L)+√n). Hölder with divisor moments absorbs this set, uniformly also for the reflected argument. Take L large after the desired error. The principal evaluation can equally keep the partition frozen until after evaluating the Möbius moments.

For fixed square marks and boxes the remaining sums have separate coefficients on q=[d,k²], s=[e,l²], of divisor-bounded size. Count x≡0 (mod q), x≡n (mod s) against a smooth function w(x/n). On a dyadic box with qs≤n/Z^D, the elementary discrepancy per pair is bounded by the total variation of w and 1. Its aggregate over the short product boxes is negligible, choosing D after all mesh and mask powers. Otherwise q,s are √n times powers of Z within fixed bounds. Extract g=(q,s)|n, put Q=q/g, S=s/g, L₀=[q,s]. Poisson summation gives the main integral n/L₀ times the integral of w. With a consistent choice of Fourier sign the other terms are

    (n/L₀) ŵ(nh/L₀) e(h(n/g) Q⁻¹/S),      h≠0,    e(t)=exp(2πit).

The multiplicity of the large-g part causes no problem. Sum |ŵ| by integration by parts before taking absolute values of the q,s coefficients. If L₀/n is below a sufficiently small negative power of Z the prefactor is dominated by Fourier decay to arbitrary log order. The total number of original modulus pairs with multiplicity is O(n Z^C). In the remaining boxes g and the relevant |h| are polylogarithmic after Fourier truncation. Partial summation in Q and S separates the transform at polylogarithmic cost. For each h use Bettin and Chandee, Theorem 1, with numerator θ=h n/g and the single auxiliary index 1. The factor 1+|θ|/(QS)=1+|h|n/L₀ is polylogarithmic. The product of the two coefficient norms is ≤n^(1/2+o(1)). The larger term in the theorem's bracket is at most n^(7/20+1/8+o(1)); the other is at most n^(3/8+1/16+o(1)). This gives a total nonprincipal error n^(39/40+o(1)) after truncation, in addition to the chosen logarithmic tails. This use of the theorem is for the actual sum relation, with the CRT phase written above. [Bettin and Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769)

For each fixed position the principal Euler series in d,e is the one in steps 4–5 of the preceding note. Its regular coefficients after removing the two reciprocal zeta factors have polylogarithmic moments in log log n. Completing the square marks has the Rankin bound there, which used only bounded test weights. The two Möbius sums stop at fixed powers of n and have constant moment o(Z^(−D)), first log moment −1+o(Z^(−D)), and bounded higher fixed moments. The resulting principal value is α_F α_G H+o(n/Z²), with the same singular series since the regular factor at zero is the local probability of two units divided by (1−1/p)² at each prime. This calculation uses only the weights below each cutoff. The order of the jump at its upper end does not enter. Finally, reflection at the integer n gives the exact equality π*T_F+π*T_G=π*T_{F+G}. Step 2 of the preceding note evaluates this as (α_F+α_G)H+o(n/Z²) because the *sum* has the required midpoint zero. Expanding (T_F−π)*(T_G−π) gives (1). [Euler factors, uniform tails and mixed distribution](B012_POLYNOMIAL_HALF_DIVISORS.md)

## Two choices with disjoint left supports

For the first choice take F(u)=1, G(u)=2u²−1. The baseline in (1) is 8. Complementary divisors cancel on even factor counts in C_F. An odd composite with a prime above √v also vanishes, since the selected divisors are then exactly all divisors of its complementary cofactor. The sole even composite class on G is k=2 with weight 8x₁x₂, where xᵢ=log pᵢ/log v. In particular no four-prime input occurs on either side of this comparison. The right triples have positive weight 6−8Σxᵢ² when all three primes are below √v and 16x₁x₂ when x₃>1/2. The sharp left weight on the first of these triple shapes is −2.

An obstruction to dropping positive terms can be calculated without modeling any pointwise discrepancy. The ordinary mass of balanced unordered triples is π²/12 in the one-argument prime normalization. Indeed 1/(xyz)=1/(xy)+1/(xz)+1/(yz) when x+y+z=1. The balanced domain x,y≤1/2, x+y≥1/2 gives (1/2)∫₀¹−log(1−u)du/u. The ordinary right mass on semiprimes is 4, and the triples with x₃>1/2 have mass 8∫_{1/2}¹(1−s)ds/s. On the independent angular measure the magnitude of these two negative products already totals (4/3)π² log 2>8. This is an angular obstruction to that deletion. It gives no lower bound for any individual even n.

For the second choice take F(u)=u, E(u)=u²(2−u²), G=2E−u. The baseline is 4. On an odd squarefree v, pairing complementary subsets gives half a complete alternating sum of a linear function. It vanishes when k≥3. On k=2 the left weight is 2 min(x₁,x₂). If the largest prime is above √v and k≥3 the full finite difference in the other variables vanishes. For sorted four-factor inputs the left weight is

    −2 max(0,min(2x₁,1−2x₄)).

For x₄≤1/2 the singleton terms all occur. The three chosen pair sums are x₁+x₂, x₁+x₃ and min(x₁+x₄,x₂+x₃). Substitution yields the formula. For x₄>1/2 the finite-difference argument applies. Equal complementary products cannot occur on a squarefree integer v>1. The two left tests satisfy the physical identity T_const(v) T_linear(v)=π(v) on every integer. It follows from their disjoint composite parities and their common prime value.

For the sharp pair at n=65536, the two mixed terms were 5386.7537 and 58, the double sum was 987.4790, and the composite sum was −3587.2747. Their exact algebraic combination recovered the ordered prime count 870 to rounding. In the linear pair the composite sum was +783.4356 at the same n. For each test the original controls still gave +1 and −1. At n=4194304 the switch replay found 12 retained five-by-five hits and 102 distinct ordered cofactor pairs, each with one solution. The weighted switch difference was zero.

Either (C_const*C_{2u²−1})(n)/H ≥ −7.99 or (C_linear*C_{2E−u})(n)/H ≥ −3.99 uniformly for all large even n would now suffice for a positive P/J there. A bridge over the remaining targets would still be needed. The coarse nonnegative parity table 1+ρλ(v)λ(w) in the preceding note respects (1) even for these sharp polynomials. Its one-variable ordinary and twisted composite coefficients are α_F−1 and 1, as follows by the same Möbius moments and complementary-divisor identity at a sharp endpoint. At ρ=−1 its prime entry vanishes. An estimate on one-variable angular masses alone cannot provide the missing positive margin. The issue theorem has no checker verdict from these calculations.

## Compact weights with only odd composites on the left

There is a different comparison in which the left input is always odd in its number of prime factors and every prescribed finite list of even factor counts can be discarded on the right. Its baseline is zero. Throughout this section impose (v,n)=1 on both inputs and omit nonsquarefree v. Choose a fixed smooth L supported on x≤1 for x≥0, equal to one on a neighborhood of [0,1/2]. Define, for small fixed ℓ>0,

    K_ℓ(v)=Σ_{j|v} μ(j)L(log j/(ℓZ)),    A(v)=K_ℓ(v)T_const(v).

Take another small parameter s>0. Let V_s(v) be the analogous sum to T_const with a smooth cutoff in log d/log v that is one through 1/2−3s and zero from 1/2−2s onwards. Put D(v)=K_s(v)V_s(v) and G(v)=2D(v)−A(v). On all bulk primes A=D=G=1. On squarefree composites write A_c=A and G_c=G, extending both by zero elsewhere. The following comparison is uniform at every sufficiently large even target, unconditionally on paper:

    P/J = (A_c*G_c)(n)/H + o_{ℓ,s}(1).                               (2)

Here ℓ,s may be fixed arbitrarily small, subject to max(ℓ,s)<1/100. To verify (2), discard both arguments below n/log^C n at negligible cost by divisor moments. Use exactly one unit mask 1_{(v,n)=1}. Expand it in h|n and truncate at h≤n^κ. At most n^(1−κ+o(1)) inputs have a larger divisor h|n, and divisor powers on them cost n^o(1). All the other divisor indices may be restricted coprime to n *before* this expansion because the physical sum is already restricted to units. Expand the two squarefree masks as above, with polylog cutoffs. For the double sum A*G use the same smooth CRT argument, now with moduli at most n^θ for some θ<20/39, after choosing κ sufficiently small. To check the larger range, in dyadic boxes the norms are ≪(qs)^(1/2)n^o(1). The two terms in the one-frequency estimate cost at most n^(39θ/20+o(1)) and n^(15θ/8+o(1)) after multiplying the norms. At these moduli truncate the Fourier sum at |h′|≤n^γ [q,s′]/n for arbitrarily small γ, writing s′ for the second modulus. The prefactor n/[q,s′] compensates for the length, and the numerator factor and separations cost n^(O(γ)). For shorter natural lengths use smooth decay as above. Choose γ inside the power saving. The n^o(1) choices of mask divisors h|n do not consume this saving. Compatibility forces the two moduli to be coprime: any shared prime must divide n, while the right modulus is a unit mod n. Only the left modulus can contain the auxiliary h.

In the principal part hold all indices except the sharp d in A fixed. Before imposing d, let q₀=[j,k²,h] be the left modulus and t the right modulus. For primes in d dividing t the congruences are incompatible. For primes dividing q₀ the divisibility is automatic; those in h are excluded since (d,n)=1. Write d=e d′, where e|rad(jk), (d′,nq₀t)=1. The change from the base density is exactly 1/d′. The upper limit √v/e is a fixed power of n or larger. The uniform reciprocal Möbius bound in the companion dispersion note saves any desired log power for the d′ sum. The number of e is ≤τ(jk). Summing the absolute base densities with this factor and all the other short and long divisor indices costs only log powers. Indeed they are bounded by products of divisor moments times 1/q₀ and 1/t on compatible moduli; Σ_{h|n}1/h≪log log n, independent of the remaining, coprime indices. Hence A*G=o(n/Z²). Symmetry gives π*A+π*G=2π*D up to the negligible endpoints and primes dividing n. For D the combined modulus of j≤n^s, the long divisor and the square mask is below n^(1/2−s) times log powers. Bombieri–Vinogradov applies with the clipped endpoints, divisor multiplicities and smooth partial summation. In the main density hold j and the square mask fixed. As above remove forced divisors e|rad(jk). The varying cutoff is a bounded-variation mixture of sharp cutoffs at fixed powers near n^(1/2−2s); the remaining μ(d′)/φ(d′) on units is arbitrarily log-small there. Its Dirichlet series differs from that of μ(d′)/d′ on the allowed primes by a regular Euler product, with nonconstant coefficients O(1/p²) away from the excluded primes. This gives π*D=o(n/Z²) and proves (2). If a prime on the complementary leg divides n the error in the actual sum is n^o(1).

The cutoffs in (2) give an absolute compact approximation. Extend L smoothly with compact support on the full real line. By Fourier inversion |K_ℓ(v)| is bounded by the integral of |L̂(t)| times the product over p|v of min(2,2π|t|log p/(ℓZ)). The other divisor test on the same leg costs at most τ(v). Apply Henriot's upper bound for two nonproportional linear forms to these squarefree multiplicative majorants on the two legs. Their local values vanish at primes of n. The root product costs O(𝔖(n)/Z²), and the remaining Euler sums on each leg are O((2+|t|/ℓ)^C) for fixed C, by splitting the reciprocal prime sum at log p=ℓZ/(2+|t|). Fourier decay absorbs these powers at fixed parameters. The same bound works with an additional factor 2^ω(v) on either leg, with a larger fixed C. To remove an input divisible by p≤n^ν, first fix p∤n, extract its Fourier mark and apply the bound on u,n−pu at length O(n/p). A prime weight can be majorized by the multiplicative mark min(1,3log p/Z) on the bulk primes with the same unit restriction. The extra prime p in the leading coefficient costs a bounded factor. The sum over p contributes O_{ℓ,s}(ν) since Σ_{p≤n^ν}log p/p≪νZ. Consequently removing either input with more than K factors or with a factor ≤n^ν costs O_{ℓ,s}((2^(−K)+ν)H)+o(H). The constants depend on both fixed short cutoffs. No assertion uniform in ℓ or s is needed here. The polynomial norm in the upper bound is at most a fixed power of the interval length, translating the interval first if necessary. Only its upper bound is used. [Henriot, Theorem 3](https://arxiv.org/pdf/1102.1643) · [Henriot's erratum](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/nairtenenbaum-uniform-with-respect-to-the-discriminanterratum/B0BD208D979495FE06B8192209E710EA)

More specifically, fix ℓ, then any K₀. On even k=ω(v) the sharp A(v) vanishes identically. For G(v) to be nonzero, a subset divisor of v must lie between v^(1/2−3s) and √v, since V_s would otherwise give exactly T_const=0. For each even k≤K₀ the absolute contribution against |A_c| is
     
    O_{ℓ,k}(s (1+log(1/s))^(k−2) H) + o_{ℓ,k,s}(H).                 (3)

To prove this, choose a prime q in the subset and a prime p in its complement, both ≥n^(1/(4k)) on the bulk for s small. There are O_k(1) choices of the labels. Exclude nonunits, fix all factors except p, and write v=T p. The count with the fixed opposite weight |A_c(n−Tp)| is ≪_{k,ℓ} H/T. Apply the preceding two-form bound at length n/T≥n^(1/(4k)) with a prime majorant min(1,4k log p/Z) on the free p. The primes dividing T change the local product by at most ∏_{h|T, h prime}(1+O(1/h))=O_k(1). For this estimate use the left Fourier majorant before integrating; its constants are independent of s. The two right factors p,q cost at most two each in the right Fourier mark. For fixed other factors q occupies a log interval of length ≤4sZ because the subset product lies between n^(1/2−4s) and √n. Its reciprocal prime sum costs O_k(s)+o(1). Each remaining prime in the right Fourier bound costs O(log(2+|t|/s)) in reciprocal sum, including those below n^s. Integrating against the smooth Fourier transform proves (3). The count allowed the subset to vary and bounds its true finite multiplicity by 2^k. Thus at any given tolerance all even counts through any *prescribed* K₀ on the right can be removed. Choose s after K₀ and ℓ, then choose the final compact cutoffs after s. The estimate for the right even counts above K₀ depends on s. One cannot drop them all by interchanging these choices. On the left every even count vanishes and every contributing prime factor is ≤√m. On the right the largest factor on composite support is ≤n^(1/2+4s) for large n, by summing all divisors of the complementary cofactor if this bound fails.

In a balanced triple with all log proportions in [δ,1/2−δ], take ℓ and s sufficiently small after δ. Both K weights then equal one, T_const=V_s=−2 and the product on a pair of these triples is +4. The ordinary mass of this one-leg box approaches π²/12 as δ decreases. The product of independent masses multiplied by 4 consequently approaches π⁴/36. The next section gives a pointwise evaluation of the product of the *actual row means* for this positive family. This exceeds the coefficient one for the full comparison, so the other signed entries still matter.

## Marginal counts with the largest prime fixed on each side

On the positive balanced triples fix their respective largest primes b,d. They are distinct and coprime to n. Write m=ba, n−m=dc. Each of a,c must be a product of two actual primes, in the required order and size ranges. Every integer lift of ba+dc=n lies on a=a₀+dk, c=c₀−bk. On a compact bulk box with b≍B,d≍D below n^(1/2−δ) the length before imposing roughness is comparable to n/(bd), a positive power. In particular a fixed pair of *largest prime* tags can give several physical representations. With the three-prime cofactors in the five-factor switch, the complementary variables had at most one solution.

For a small fixed wheel containing 2 and all odd primes ≤w, split the line by the physical residue m mod W. One may increase the power of 2 in W separately for each dyadic B,D. Use only residues where m,n−m are units mod W and require (m,n)=1. In a cell of integer size N write F,G for the numbers on its two true lists and J₀ for the simultaneous hits. Put FG/N=0 in an empty cell. For a weighted list take its actual sum instead. Localizing m in finitely many fixed relative bulk intervals is allowed. The total physical count is exactly ΣFG/N plus Σ(J₀−FG/N). The last sum is the covariance still to be bounded.

The marginal replacement now works whenever B and D are both below √n by a fixed power. It exploits the varying class n/b mod d across the *actual other prime tag*. To see the gain put A₀=n/B, and let f(a) be a bounded cofactor list on length O(A₀), first on a rectangular box of the individual prime exponents. For a fixed s mod W consider integers a=s+Wj, and, for each prime d≍D not dividing nW, compare the sum in a given class mod d to 1/d of the total of that list. Summed over d and **all** classes, the squared errors are bounded by

    O((D+A₀/(WD)) Σ_j |f(s+Wj)|²).

Indeed additive orthogonality removes the zero frequency. The remaining fractions h/d for 1≤h<d and d prime are distinct and spaced by ≫D^(−2). Apply the ordinary additive large sieve on the j interval and divide by d. This works for the unit-slot indicator as well. Interval endpoints depending on b are handled by writing a prefix as at most O(log n) disjoint dyadic intervals. Sum the same bound over intervals at each level; the coefficient squares on that level are disjoint. A cutoff on the largest cofactor prime at the tag itself can either use the same disjoint-level argument in a second coordinate or be approximated by positive boxes before taking the mesh limit. The small omitted diagonal where a cofactor repeats its tag is included in this cutoff. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For a fixed residue of a mod W, as b varies the required class of j is (n/b−s)/W mod d. Its maximum multiplicity over b≍B is O(1+B/D). Summing over all physical residues permits this rearrangement since b is a unit mod W. Sum the coefficient squares over s, then use Cauchy over the O(BDW) cells. The aggregate absolute discrepancy in either list, divided by n, is at most

    O(log^C n) ( W max(B,D)²/n + 1/min(B,D) )^(1/2).                  (4)

Here C is fixed and can absorb a fixed number of maximal endpoints or log-bounded weights. For fixed angular and bulk meshes this argument is uniform in n. It uses a common cofactor list before sampling the residues. An unrestricted b-dependent coefficient could invalidate the multiplicity step. Formula (4) compares to the cofactor totals in their *actual W-classes*, with physical interval and factor cuts intact. Its proof uses no conjectural prime distribution. The older bound uniform over individually chosen residues required both x+2y and 2x+y<1 for tag exponents x,y. In particular it did not evaluate the whole balanced largest-prime family.

For a fixed wheel the ordinary prime number theorem in reduced classes evaluates the coarse cofactor means on fixed relative bulk intervals. After dividing by N and summing the product, the local multiplier is the one in steps 4–6 of the least-prime note: with n₀ the product of primes dividing n outside W it is (n₀/φ(n₀)) W·#{u mod W : (u(n−u),W)=1}/φ(W)². As the fixed w increases it approaches 𝔖(n) to relative error O(1/w). One way to check the substitution is to apply (4) also to N. Its predicted value is the interval length divided by bdW, times φ(n₀)/n₀, up to O(τ(n)/d) from direct scalar counting. The predicted left count is bounded by its predicted slot count since its list is a subset; the right has the same bound up to the small scalar slot error. For bounded lists, replacing F,G,N in FG/N costs at most a fixed multiple of their three absolute errors and this slot error, even at empty cells. This avoids division by the smallest empirical density. On a cofactor of two fixed-power primes, exclusion of a prime of n costs only a power in the ordinary scalar count. For fixed angular meshes the ordered genuine primes give the usual reciprocal-product integral by the prime number theorem. Approximate cuts by upper and lower boxes. The discarded physical boundaries cost arbitrarily little via the two-form upper sieve against the opposite fixed rough profile, and their marginal products by the same positive-box evaluation. This yields 4ΣFG/N divided by H as close to π⁴/36 as desired by taking the cuts in order. The factor 4 is the actual product of the two −2 weights on the selected triples. [Local factor and mesh calculations](B012_LEAST_PRIME_LINES.md)

Under Dirichlet ERH one may also evaluate these products with W of order n/(max(B,D)² Z^K), using K sufficiently large in (4). For clarity, in a fixed b and physical bulk interval, average the deviations of the cofactor totals across their reduced W-classes before multiplying the two means. Every nonprincipal character sum over the compact two-prime cofactor with interval and box cuts is O(√A₀ log^C n): separate a dyadic product cutoff by truncated Perron, then use the hybrid prime estimate on each factor with the same nonprincipal character. Removing primes of n costs O(log n) per individual prime polynomial. Repeated primes cost O(√A₀) on all classes before the division. Orthogonality gives sum of squared class errors ≪A₀ log^C n. Cauchy bounds the sum of their absolute errors by √(WA₀) log^C n per b. After division by d and summation over b,d this saves a power since W/A₀≪1/min(B,D). The principal term is the ordinary long-interval cofactor mass divided by φ(W), with the same prime-product integral as before. The radical of W is fixed and the cofactors are rough, so this restriction costs only the finite, eventually absent small primes. Predicted means after scalar replacement are bounded by polylogs times their slot count, which (4) absorbs by choosing K large. For these wheels the remaining unit cells have at most O((max(B,D)/min(B,D)) Z^K) underlying positions. For comparable dyadic tag sizes this is polylogarithmic. The exactly comparable region by itself has vanishing angular volume in the large-n limit; the full fixed positive family includes unequal scales. [Hybrid prime and product estimates](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md)

A separate unconditional bound concerns repeated cofactor visits at nearby positions on each actual line. Fix the compact cuts, any wheel above, and 0<ε<1. Across all largest-tag pairs the number of genuine simultaneous hits k with either a further allowed left input or a further allowed right input at k+hW, 0<|h|≤Z^(1−ε), is o(H). For fixed b,d,h the three required linear forms can be taken as a₀+dk, c₀−bk and a₀+d(k+hW), or the corresponding right translate. Every one is n^ν-rough. The full k range has length ≍n/(bd)≥n^(2δ) in the bulk, before splitting by W. A three-dimensional upper sieve at a sufficiently small fixed power counts at most O_{δ,ν}(n/(bd) · (log log n)^C/Z³) candidates. At primes away from bdnWh(n±hbdW) there are three distinct simple roots. The exceptional integer has polynomial size, and its reciprocal-prime product is at most a power of log log n. It is nonzero since b and d are units mod n. A prime causing total coverage can only reduce the count; small primes may also be omitted for an upper bound. The elementary integer-progression remainder for the upper sieve is harmless at this polynomial interval length. Sum the reciprocals of the actual b,d over their fixed-power prime ranges, and then over h. The factor Z^(−ε)(log log n)^C tends to zero. Distinct same-side visits at distance |h|W in this range also have coprime cofactors: a common cofactor prime would divide dhW, whereas it exceeds |h|, is a unit at W, and cannot equal d on the line. This deletion addresses nearby duplicates of *genuine hits*. It does not ensure an F and a G in the same cell occupy the same position.

For example at n=65536, using the finite bulk [n/8,7n/8] and balanced triples with least log proportion ≥.06, direct factorization gave 124 ordered hits on 120 different largest-tag rows. With a single physical interval, 272 rows had both lists nonempty and 152 of them were disjoint. The product of means was 133.487815. At 30030 there were two rows with both lists nonempty, both disjoint. These finite examples use the unit mask and distinct ordered prime factors and verify the line count by independent physical enumeration.

For one concrete sufficient bound take the parameters so that 4ΣFG/(NH)>2.69 asymptotically for the selected family, and the total absolute effects of the compact and low-even cuts are below .001H. Let E₃₃=4Σ(J₀−FG/N) and R be the entire retained signed composite sum outside that selected family. A lower bound (E₃₃+R)/H≥−2.67 for every sufficiently large even n would give a uniform positive P/J there by (2). The cutoffs, the finite bridge and the error bounds are part of this implication. The estimate of E₃₃+R is unproved. The overlap position of the two lists remains unknown even after their separate marginals have been evaluated.

## Composite tags and the signed lift offsets

Estimate (4) extends to ordered tagging rules with both tags squarefree, all their prime factors above n^ν, and each tag below n^(1/2−δ). The cofactor list must still be common on each fixed box, up to the maximal intervals and factor bounds above. For a composite d expand the nonconstant class projector via additive fractions of reduced denominator v|d, v>1. Its v-component is 1/k times the primitive-numerator projection normalized by 1/v, where d=kv. For fixed physical a-residue s mod W, the projected class (n/b−s)/W mod v does not depend on k. In the absolute error one may sum 1/k over k≍D/v, at cost O(1) per dyadic interval. Class multiplicities over actual b are now O(1+B/v). The additive large sieve applies to the primitive fractions for v≍T, since their spacing is ≫1/T² even for composite v. Their mean squared class sum has the same bound O((T+A₀/(WT))Σ|f|²) by the additive orthogonality at each v. Apply the proof of (4) with T in place of D, summing over log-many T between n^ν and D. Thus the final 1/min(B,D) term may be replaced by O(1/B+n^(−ν)) on that leg. Compatible rows require (b,d)=1. In the scalar means from which that restriction is subsequently omitted, overlapping tags cost O(n^(1−ν+o(1))) by summing 1/p² over shared p≥n^ν; sum over W classes before charging this omission. Distinct tag factorizations with distinct physical weights must still be counted individually. For products of a fixed bounded number of ordered primes, their possible allocations give bounded multiplicity.

In the preceding five-prime comparison one can now tag the two smallest primes on *every* retained quintuple: their product exponent is at most 2/5. One can often mark more factors. Three smallest have exponent (3/5)s₁+(1/2)s₂+(1/3)s₃ in the uniform simplex coordinates above. The portion above 1/2 is the simplex at the first vertex with relative volume 1·(3/8)·(1/6)²=1/96. Consequently 95/96 of the single-leg angular mass can leave at most two actual primes free. Four smallest have sum below 1/2 precisely when the largest exceeds 1/2, of probability 5(1/2)^4=5/16. These fractions are limiting ones: first keep a fixed gap δ under 1/2 and a lower cutoff ν on all primes, then let those margins decrease. One can use the unique largest eligible prefix of length 2, 3 or 4 on each box to avoid counting a representation multiple times. Thus the two-free-prime-or-fewer rows on both legs can capture independent mass arbitrarily near (95/96)². The single-free-prime rows on both legs have mass approaching (5/16)². This describes evaluated marginal products only. At n=2097152 the finite diagnostic with W=4 had 2 physical hits against a total marginal product 4.656109; 2.656109 came from distinct positions. An independent finite Fourier expansion reproduced the class error after all divisors of each composite tag were included.

For any cell on ba+dc=n keep its original integer line indices k, including their gaps after deleting nonunits. Define the additive covariance at offset h by the sum over i,j in the cell with j−i=hW of (F_i−F̄)(G_j−Ḡ), where the bars are the true per-cell means. Sum over the tags and physical cells, and call this C(h). Then Σ_h C(h)=0 exactly, and E₃₃=4C(0) for the positive triple family. In an off-center uncentered pair the two actual inputs m_i and n−m_j sum to n−hbdW. If a prime p is shared between their two true cofactors it must divide this integer. It is ≫n^ν and is coprime to bdW. The integer is nonzero, since b,d are units mod n and exceed one. Hence at most O_ν(1) primes can occur for each b,d,h, and each fixes one class of the original raw line index mod p. The number of these pairs for fixed b,d,h is O_ν(1+n/(bd n^ν)). This is independent of h as long as the indicated arguments stay in the physical interval.

In the product of means all such shared-prime off-center pairs together cost o(H), including unequal tag scales. For fixed dyadic ranges and a fixed relative bulk interval, write L₀≍n/(BDW) for the raw cell length. Where the unit slot count is at least c L₀/(log log n)^C, sum the bound just obtained for |h|≪L₀ and divide by the slot count. Summing over b,d gives O(n^o(1)(BD+n^(1−ν)))=o(n/Z²). Where the slot count is smaller, the predicted unit slot mean is ≫L₀/(log log n)^C by the scalar unit count. Charge the whole product of bounded means to the absolute slot error in (4), taking K large for the chosen log accuracy. A fixed sufficiently small c and large C make this comparison uniform. In particular the prime-overlap deletion is valid for the evaluated marginals, but it does not prove that the remaining disjoint-factor pairs migrate to the central position. For unnormalized genuine tuples it also saves a power summed over all 0<|h|≤n^(min(2δ,ν)−ε). This distinction matters when using the estimate on a centered sum.

At W=2 the centered triple calculation gave C(0)=−9.487815, C(1)=+7.468153 and C(−1)=−0.741155 at n=65536. At n=8200 it gave +1.5, −0.625 and −1.125. It uses every eligible physical position and verifies the centered zero-sum identity exactly with rational arithmetic. Neither an offset reversal nor the average over all offsets supplies the needed lower bound at h=0. A next test is to select the occupied off-center rows by the signed integer hWbd, compare the two true cofactor lists at their distinct offsets after deleting any common prime, and retain their two empirical centering terms. A bound on just one offset or on this positive triple family would still leave the other signed classes in (2).

## A single midpoint zero against genuine primes

The signed-divisor bound (6) in the companion note also applies directly to the genuine prime shift. It permits a *simple* zero at the midpoint in the mixed convolution. In particular there is a separate unconditional paper comparison

    P/J=(C_linear*C_linear)(n)/H+o(1).                                (5)

Both inputs here vanish on every odd composite, on all nonsquarefree integers, and on any composite with a prime >√v except semiprimes. This is the actual square-root cutoff with F(u)=u. At k=2 its weight is positive, 2 min(x₁,x₂); at k=4 it is the nonpositive four-prime formula above. The ordinary semiprime mass is 2 log 2 by direct integration with density dx/(2x(1−x)). Its square contributes independent coefficient 4 log² 2. Higher even classes still enter with signs. The comparison does not imply any positive lower bound for the full convolution at an individual target.

Here is the additional mixed estimate. Use the bulk and mask truncation from the double-sum comparison. For the mixed sum with π(n−v), apply Bombieri–Vinogradov to divisors below D₀=√n/Z^B as in the earlier polynomial proof, with B chosen after the square-mask cutoff. A smooth partition can be taken equal to one below D₀ and zero above 2D₀. The same first log moment evaluates its principal part, giving α_F H+o(n/Z²). It remains to remove D₀<d≤√v with the sign μ(d) present. A smooth dyadic partition has O_B(log Z) pieces d≍Y, n^(1/2)/Z^B≪Y≪√n. On these pieces extend u by using its positive part and F(0)=0. For a fixed polynomial this part has size O_B(log Z/Z) and is Lipschitz with derivative O(1/Z) in log d on the bulk. The squarefree mask is a bounded factor in v and may be kept outside the signed divisor sum. No prime distribution at moduli above √n is being assumed.

Split d=h w into its full part h on primes ≤z=n^e and its remaining rough factor w. Use 0<τ<.1 fixed, e=(log Z)^(−K) and λ=e² for a sufficiently large fixed K. Here Z=log n. The number of d≍Y excluded by h>n^τ or h≤n^λ is ≪Y(e/τ+λ/e+1/log z), uniformly on these dyadic scales, by the same ordinary log moment and upper sieve as in the proof of (6). For fixed d the shifted prime count is ≪n/(φ(d)Z) by Brun–Titchmarsh, unless (d,n)>1 and the prime divides n. The latter primes contribute at most n^o(1) total divisor occurrences across the entire mixed sum. Since d/φ(d)≪log Z, even before the signed saving these excluded d cost ≪n/Z times an arbitrarily large **chosen negative power of log Z**, per dyadic piece, by increasing K. This statement has factored out the size of the midpoint test.

On a retained smooth-part scale h≍H₁ write v=l w. For fixed l,w the value of v, its squarefree mask and the primality of n−lw are all fixed; h|l. A smooth dyadic cutoff on d and the midpoint weight can be frozen in relative h bins of width (log Z)^(−J₀). The change of the product is O_B((log Z)^(1−J₀)/Z). Indeed the dyadic cutoff is smooth with bounded logarithmic derivative and the positive-part test is continuous at the square root. Its frozen value vanishes unless w≍Y/H₁. The error over all positive labels on this dyadic d scale is bounded by the Brun–Titchmarsh sum over d above, using Σ_{d≍Y}1/φ(d)≪1. One may enlarge the dyadic support by a fixed factor for this bound. Choose J₀ large. The remaining signed h sum on each fixed h interval is S_I(l) of (6). Multiplication by μ(w) costs at most one.

Discard shifted primes ≤n^.01 at power-saving cost. For fixed l, bound the number of rough w≍Y/H₁ with n−lw prime by

    ≪ (Y/H₁) 𝔖(n) · (l/φ(l))^C /(e Z²).

One may restrict to (l,n)=1 as above. To see the bound, sieve the two distinct classes for w through z and the single prime-class condition through a small fixed power of n thereafter. At p|n the coinciding roots cost the binary singular factor up to an absolutely convergent product. At p|l the missing root costs at most (1+O(1/p)), and 2 is handled separately. Use the upper sieve on the disjoint prime ranges with product level a small power of the interval length; Y/H₁≥n^.39 for large n. Equivalently use their two upper weights and the Chinese remainder theorem for the principal factors. The elementary progression remainders save a power. All implicit constants here can be taken independent of the inverse polylogarithmic e by using a fixed sieve level and the uniform upper fundamental lemma. Since 𝔖(n) and l/φ(l) cost at most fixed powers of log Z, sum (6) up to l≪nH₁/Y. This upper bound exceeds H₁² by a power. For each dyadic H₁ and frozen bin the cost, before multiplying the midpoint weight, is

    ≪ n/Z² · Z^(−δ_F/2) (log Z)^C′.

There are O(Z) dyadic H₁ scales and only powers of log Z in the mesh. The fixed loss 1/e has been absorbed in C′. The support saving of Ford and the signed second moment in (6) therefore give o(n/(Z (log Z)^A)) for any fixed A on the retained part. Multiplying by the size O_B(log Z/Z) and summing the O_B(log Z) dyadic d scales makes the full upper tail o(n/Z²), including the chosen cutoff errors. Together with the double evaluation this proves (5) on paper. A sharp constant against a single prime does not have the extra 1/Z from the midpoint weight. [Signed quadratic form and Ford's theorem](B012_LEFT_DIVISOR_DISPERSION.md#cancellation-on-the-full-möbius-denominator-interval)

The same argument extends (1) whenever F+G has a simple zero at 0. For instance F=1 and G=2u−1 gives the alternative baseline 4 with a pure odd left composite input. For (5) the entire positive semiprime-by-semiprime contribution can be marked by the smaller prime on each leg, leaving one genuine prime on each affine list. After taking fixed lower and upper angular gaps the tags are below √n and formula (4) evaluates the actual product of their marginal means. Let the gaps shrink to capture independent coefficient arbitrarily close to 4 log² 2. Merely dropping the other even classes is unjustified. In particular the two-parity table with ρ=−1 has zero even-even entry as well as zero prime-prime entry. The remaining gap is specific to the equation at the target.

## Exact signed mass at every even factor count

For squarefree v with k≥2 prime factors and xᵢ=log pᵢ/log v, the linear weight has an integral that combines its divisor signs before estimation. On even k=2j, writing the positive part as half the absolute value plus a linear term and using the Fourier integral for |x| gives

    C_linear(v) = (−1)^(j+1) 2^k/π ∫₀^∞ ∏ᵢ sin(t xᵢ) dt/t².            (6)

The constant and linear terms vanish in the full alternating sum. For odd composite k the coefficient is zero. In particular (6) does not assign a fixed sign to all actual integers of a given even factor count. On six nearly equal log proportions the weight approaches +2. When x₆<1/2 and 1/2−x₆<x₁, all proper subsets of the other five are below half, their full product is above it, and the only selected divisor containing p₆ is p₆ itself. Subtract the missing full linear difference on those five primes to get −2(1−2x₆)<0. Both are open six-prime shapes.

For each fixed even k the ordinary angular coefficient I_k can nevertheless be evaluated with its sign. Integrate (6) against dx₁⋯dx_{k−1}/(k!∏xᵢ) on Σxᵢ=1. Equivalently integrate the degree-one homogeneous extension of the weight on all xᵢ>0 against exp(−Σxᵢ)∏dxᵢ/xᵢ, dividing by k!: the radial integral is ∫exp(−r)dr=1. The signed integral separates because ∫₀^∞ exp(−x) sin(tx)dx/x=arctan t. Absolute Fubini holds at each fixed k: the corresponding one-variable absolute integral is O(t) near zero and O(log(2+t)) at infinity. Hence

    I_k = (−1)^(k/2+1) 2^k/[π(k−1)!] ∫₀^(π/2) u^(k−1) cot u du.         (7)

This includes I₂=2 log 2 and I₄=(3/2)ζ(3)−(π²/3)log 2, the latter by integrating log sin u via its cosine series. In particular the ordinary signed moments alternate and satisfy a factorial bound. This controls their *signed angular means*. It does not bound the total absolute mass of six-prime inputs or the target covariance.

An alternative exact expression for any even k≥4 uses the two least primes p,q. Put x=2log p/log v, y=2log q/log v and s_d=1−2log d/log v. Then

    C_linear(v)=Σ_{d|v/(pq)} μ(d) length([0,x] ∩ [s_d−y,s_d]).         (8)

This is the second finite difference of the positive-part function at s_d, in increments x,y. The paired divisor v/(pqd) has the same Möbius sign and the same length. This identifies the actual signed numbers whose opposite values must be compared at m+v=n. A new test is to fix the two least primes on each leg of the even comparison, sum the true near-square-root divisor signs in (8), and check whether the additive constraint correlates the two sums after subtracting their evaluated semiprime marginals. Equation (7) alone is compatible with zero prime mass in the parity-opposite table.

## External semiprime asymptotic tested against the normalization

The 2025 preprint *On Representations of Even Integers as a Sum of Two Semiprimes* cannot supply the missing semiprime term. For a bounded window W as in its introduction, the number of possible first inputs up to n is O(n log log n/log n), by summing the prime-count upper bound over the smaller prime ≤√n. Each first input determines its complement. Thus an order-n lower bound with a singular series bounded away from zero contradicts this elementary upper bound for that W. Separately, Proposition 1 states a distribution estimate for bounded bilinear coefficients. In any positive fixed dyadic rectangle choose both coefficients to be the indicators of residue one mod 3. The class one discrepancy at q=3 alone is half the total mass, of order X, since all products are units in that class. The displayed log saving fails under those coefficient assumptions. No external lower bound from that paper has been used here. [Preprint, Theorem 1 and Proposition 1](https://www.preprints.org/manuscript/202510.2442/v1)

## Finite replays

Save the named blocks in a temporary directory and run them with Python from the repository root. Integer counts and rational identities are exact. Logarithms and Fourier phases use floating point.

### switches.py

```python
"""Change two-prime tags with their exact multiplicities on the primitive five-by-five support."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import gcd,log,prod,isqrt
import sys
sys.path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays

def quints(n):
    maxp=max(32,n//(3*5*7*11)+1)
    s=bytearray([1])*(maxp+1);s[:2]=bytes(2)
    for p in range(2,isqrt(maxp)+1):
        if s[p]:s[p*p::p]=bytes(len(s[p*p::p]))
    ps=[p for p in range(3,maxp+1,2) if s[p] and n%p]
    out={}
    def rec(i,m,ls):
        k=5-len(ls)
        if not k:
            if n//8<=m<n-n//8:out[m]=ls
            return
        for j in range(i,len(ps)):
            p=ps[j]
            if m*p**k>=n:break
            rec(j+1,m*p,ls+(p,))
    rec(0,1,());return out

def run(n):
    f=quints(n);hist=Counter();nc=Counter();degrees=defaultdict(set);wt=sw=rejected=0.;ret=0
    def tags(xs):
        return [a*b for a,b in combinations(xs,2) if (a*b)**3<=n]
    def matrices(S,t):
        E={a:[p for p in S if p!=a and gcd(a,p)>1] for a in S}
        assert all(len(y)<=6 for y in E.values())
        # The proposals sending outside the allowed set keep their starting label.
        return {a:E[a]+[a]*(6-len(E[a])) for a in S}
    for m,fs in f.items():
        if n-m not in f:continue
        gs=f[n-m];A=tags(fs);C=tags(gs)
        if not A or not C:continue
        ret+=1;w=2880**2*prod(log(p)/log(m) for p in fs)*prod(log(p)/log(n-m) for p in gs)
        wt+=w;hist[len(A),len(C)]+=1
        for z,L in ((fs,A),(gs,C)):
            if not any(gcd(a,b)==1 for a,b in combinations(L,2)):nc['no disjoint alternative']+=1
            if len(L)==1:nc['unique']+=1
        left=matrices(A,fs);right=matrices(C,gs)
        def obs(a,c):return (a-c)/(a+c)
        for a,c in product(A,C):
            b=m//a;d=(n-m)//c
            degrees[b,d].add((a,c))
            assert a*b+c*d==n and gcd(b,d)==1
            for aa,cc in product(left[a],right[c]):
                k=w/(36*len(A)*len(C));sw+=k*(obs(aa,cc)-obs(a,c))
                if aa==a or cc==c:rejected+=k
    assert abs(sw)<1e-7 and all(len(v)==1 for v in degrees.values())
    _,_,controls=arrays(n);assert controls==[1.,-1.]
    print(n,'retained hits, full weight',ret,round(wt,6),'tag sizes',dict(sorted(hist.items())),
          'per-leg switches',dict(nc),'cofactor pairs',len(degrees),'switch difference',round(sw,9),
          'at least one held',round(rejected,6),controls)
if __name__=='__main__':
    for n in (1685462,2005706,2097152,4194304):run(n)
```

### angles.py

```python
"""Exact four-dimensional ordered-simplex volumes by recursively coning over its facets."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from math import factorial
def reduce_rows(rows, n):
    a=[list(map(Q,r)) for r in rows];i=0;det=Q(1)
    for k in range(n):
        j=next((j for j in range(i,len(a)) if a[j][k]),None)
        if j is None:continue
        if i!=j:a[i],a[j]=a[j],a[i];det=-det
        v=a[i][k];det*=v;a[i]=[x/v for x in a[i]]
        for j in range(len(a)):
            if i!=j and a[j][k]:
                r=a[j][k];a[j]=[x-r*y for x,y in zip(a[j],a[i])]
        i+=1
    return i,(det if i==n else 0),a
# In s1..s4 coordinates s5=1-s1-s2-s3-s4. The threshold sums below omit s5.
units=[tuple(int(i==j) for i in range(4)) for j in range(4)]
base=[((0,)+u) for u in units]+[(1,-1,-1,-1,-1)]
co={}
for i,j in combinations(range(5),2):
    co[i,j]=tuple(Q((i>=h)+(j>=h),5-h) for h in range(4))
def volume(tests):
    # Test pairs above or below 1/3.
    hs=tuple(base)+tuple(tuple(c*sg for c in (-Q(1,3),)+co[key]) for key,sg in tests)
    vs=set()
    for ww in combinations(hs,4):
        _,det,M=reduce_rows([w[1:]+(-w[0],) for w in ww],4)
        if not det:continue
        v=tuple(row[-1] for row in M)
        if all(w[0]+sum(a*b for a,b in zip(w[1:],v))>=0 for w in hs):vs.add(v)
    vs=tuple(vs);sets=[]
    for w in hs:
        sets.append(frozenset(i for i,v in enumerate(vs) if w[0]+sum(a*b for a,b in zip(w[1:],v))==0))
    @lru_cache(None)
    def rank(ids):
        if not ids:return -1
        v=vs[next(iter(ids))]
        return reduce_rows([[x-y for x,y in zip(vs[i],v)] for i in ids],4)[0]
    @lru_cache(None)
    def pieces(ids):
        d=rank(ids)
        a=tuple(sum(vs[i][k] for i in ids)/len(ids) for k in range(4))
        if d==0:return ((a,),)
        faces={ids&t for t in sets if rank(ids&t)==d-1}
        return tuple((a,)+v for f in faces for v in pieces(f))
    ids=frozenset(range(len(vs)))
    if rank(ids)<4:return Q(0)
    return sum(abs(reduce_rows([[x-y for x,y in zip(a,v[0])] for a in v[1:]],4)[1]) for v in pieces(ids))
none=volume([((0,1),1)])
star=volume([((1,2),1),((0,1),-1)])
only=volume([((0,2),1),((0,1),-1)])
triangle=volume([((0,3),1),((1,2),-1)])
assert none==Q(1,486) and volume([])==1
print('none, only one, star including singleton, triangle without common vertex, two disjoint',none,only,star,triangle,1-none-star-triangle)
```

### half_pair.py

```python
"""Two opposite midpoint defects and a separate check of each squarefree half-divisor weight."""
from collections import defaultdict
from math import gcd,isqrt,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(n);values={}
    for v in range(2,n):
        fs=[];b=v
        while b>1:fs.append(sp[b]);b//=fs[-1]
        if len(set(fs))!=len(fs):continue
        ds=[(1,1)]
        for p in fs:ds += [(d*p,-m) for d,m in ds]
        Z=log(v);T=[0.]*4
        for d,m in ds:
            if d*d>v:continue
            u=1-2*log(d)/Z;E=u*u*(2-u*u)
            for j,w in enumerate((1,u,u*u,E)):T[j]+=m*w
        k=len(fs);pi=int(k==1);largest=fs[-1];xs=[log(p)/Z for p in fs]
        assert abs(T[0]*T[1]-pi)<1e-9
        if k%2==0:assert T[0]==0
        if k>1 and k%2:assert abs(T[1])<1e-10
        if k>2 and largest**2>v:assert abs(T[1])<1e-10
        if k>1 and largest**2>v:assert T[0]==0
        if k==2:assert abs(T[1]-2*min(xs))<1e-10
        if k==3 and largest**2<v:assert T[0]==-2
        if k==4:
            # The centered density of a sum of uniforms is unimodal; an elementary
            # equivalent formula on the ordered four exponents is in the text.
            x,y,z,u=xs
            val=-2*max(0.,min(2*x,1-2*u))
            assert abs(T[1]-val)<1e-9
        values[v]=(pi,k,T,fs)
    pairs=[(0,2),(1,3)] # (F,V) means G=2V-F
    for f,V in pairs:
        stats=[0.]*7;blocks=defaultdict(float)
        for m,(p,i,T,_) in values.items():
            if n-m not in values:continue
            q,j,S,_=values[n-m];A=T[f];B=2*S[V]-S[f]
            c=(A-p)*(B-q)
            for h,y in enumerate((p*q,A*B,p*B,A*q,c,2*p*S[V],p*B+A*q-2*p*S[V])):
                stats[h]+=y
            blocks[i,j]+=c
        assert abs(stats[6])<1e-7 and abs(stats[0]-(stats[4]+stats[5]-stats[1]))<1e-7
        if f==0:assert all(abs(w)<1e-8 for (i,j),w in blocks.items() if i%2==0 or (j>=4 and j%2==0))
        else:assert all(abs(w)<1e-8 for (i,j),w in blocks.items() if i%2)
        print(n,'pair',f,V,'prime, tests, mixed1,mixed2, composite, paired mixed',[round(s,4) for s in stats[:6]],
              'four largest signed classes',[(key,round(w,3)) for key,w in sorted(blocks.items(),key=lambda x:-abs(x[1]))[:4]])
    _,_,controls=arrays(n); assert controls==[1.,-1.]
if __name__=='__main__':
    for n in (30030,65536,135134):run(n)
```

### compact_pair.py

```python
"""Test the exact paired convolution and its support, including the unit mask."""
from math import gcd,log
from collections import defaultdict
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def L(x):
    if x<=.5:return 1.
    if x>=1:return 0.
    from math import exp
    a,b=x-.5,1-x
    return 1/(1+exp(max(-690,min(690,1/b-1/a))))

def run(n,ell,s):
    least=least_factors(n)
    data={}
    for v in range(2,n):
        if gcd(v,n)>1 or v<n//8 or n-v<n//8:continue
        fs=[]; z=v
        while z>1:
            p=least[z];fs.append(p);z//=p
        if len(set(fs))<len(fs):continue
        ds=[(1,1)]
        for p in fs:ds += [(d*p,-w) for d,w in ds]
        def K(h):return sum(w*L(log(d)/(h*log(n))) for d,w in ds)
        sharp=sum(w for d,w in ds if d*d<=v)
        def V(d):
            t=log(d)/log(v)
            return L(.5+(t-(.5-3*s))/(2*s))
        smooth=sum(w*V(d) for d,w in ds)
        # The bulk restriction makes K=1 on every prime retained in this test.
        pi=int(len(fs)==1);a=K(ell)*sharp;d=K(s)*smooth
        if not len(fs)%2:
            assert sharp==0
            if abs(d)>1e-10:
                assert any(.5-3*s<log(j)/log(v)<=.5 for j,w in ds if j*j<=v)
        if pi: assert abs(a-1)+abs(d-1)<1e-9
        data[v]=(a,d,pi,len(fs))
    totals=[0.]*6; parts=defaultdict(float)
    for m,(a,d,p,i) in data.items():
        if n-m not in data:continue
        b,e,q,j=data[n-m];g=2*e-b
        c=(a-p)*(g-q)
        for k,y in enumerate((p*q,a*g,p*g,a*q,c,2*p*e)):totals[k]+=y
        parts[i,j]+=c
    pp,ag,pg,ap,cc,pm=totals
    assert abs(pg+ap-pm)+abs(pp-cc-pm+ag)<1e-7
    assert all(abs(y)<1e-7 for (i,j),y in parts.items() if not i%2)
    print(n,ell,s,'prime, double, paired mixed, composite',[round(y,4) for y in (pp,ag,pm,cc)],'even right, 3x3',round(sum(y for (i,j),y in parts.items() if not j%2),4),round(parts[3,3],4))
    assert arrays(n)[2]==[1.,-1.]
for n in (8192,30030,65536,135134):
    for ell,s in ((.008,.006),(.12,.08)):
        run(n,ell,s)
```

### large_tags.py

```python
"""Largest genuine prime tags, complete affine lifts, and both true semiprime lists."""
import sys
from collections import Counter
from math import gcd, log
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    sp=least_factors(n)
    lo,hi=n//8,n-n//8
    tags=[p for p in range(3,int(n**.5)+1) if sp[p]==p and n%p]
    def shape(m,t):
        if not lo<=m<=hi or m%t: return 0
        a=m//t
        if a<4: return 0
        p=sp[a]; q=a//p
        return int(sp[q]==q and p<q<t and t*t<m and log(p)>=.06*log(m))
    A={m for m in range(lo,hi+1) if gcd(m,n)==1 and any(shape(m,t) for t in [max(factors(m,sp))])}
    physical=len([m for m in A if n-m in A])
    for H in (1,4,16):
        total=means=0
        occupied=Counter();pairs=0
        for b in tags:
            for d in tags:
                if b==d:continue
                a0=n*pow(b,-1,d)%d
                base=b*a0;step=b*d
                m=lo+(base-lo)%step
                S=Counter();F=Counter();G=Counter();J=Counter()
                while m<=hi:
                    if gcd(m,n)==1:
                        i=min(H-1,(m-lo)*H//(hi-lo+1));l=shape(m,b);r=shape(n-m,d)
                        S[i]+=1;F[i]+=l;G[i]+=r;J[i]+=l*r
                    m+=step
                pairs+=int(any(J.values()))
                for i,k in S.items():
                    total+=J[i];means+=F[i]*G[i]/k
                    if F[i] and G[i]:
                        occupied['both marginal lists nonempty']+=1
                        if not J[i]:occupied['disjoint']+=1
        assert physical==total
        print(n,'cells',H,'physical',total,'marginal product',round(means,6),'covariance',round(total-means,6),'hit rows',pairs,dict(occupied))
    assert arrays(n)[2]==[1.,-1.]
def factors(v,sp):
    while v>1:
        p=sp[v];yield p;v//=p
for n in (8192,30030,65536,135134):
    run(n)
```

### conductors.py

```python
"""Composite rough tags, the nonzero additive conductors, and unequal terminal lifts."""
from cmath import exp,pi
from collections import Counter
from math import gcd,isqrt,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n,W):
    sp=least_factors(n)
    lo,hi=n//8,n-n//8
    def ff(v):
        f=[]
        while v>1:
            p=sp[v];f.append(p);v//=p
        return f
    dsets={}
    for v in range(lo,hi+1):
        if gcd(n,v)!=1:continue
        f=ff(v)
        if len(f)!=5 or len(set(f))!=5:continue
        k=max(j for j in (2,3,4) if prod(f[:j])**2<=n)
        t=prod(f[:k]);dsets.setdefault(t,{})[v]=k
    tags=list(dsets)
    allm={m for t in tags for m in dsets[t]}
    physical=sum(n-m in allm for m in allm)
    joint=0;mu=0.; offsets=Counter();gain=Counter(); tests=0
    for b in tags:
        for d in tags:
            if gcd(b,d)>1 or gcd(b*d,W)>1:continue
            a0=n*pow(b,-1,d)%d
            step=b*d
            m0=lo+(b*a0-lo)%step
            cells={}
            for m in range(m0,hi+1,step):
                if gcd(m,n)>1:continue
                u=m%W; F,G=cells.setdefault(u,([],[]))
                F.append(int(m in dsets[b]));G.append(int(n-m in dsets[d]))
            for u,(F,G) in cells.items():
                NN=len(F);joint+=sum(x*y for x,y in zip(F,G));mu+=sum(F)*sum(G)/NN
                # Physical lift offsets from m must use the integer spacing, not
                # positions in a list after the nonunit coordinates were removed.
                idx=[m for m in range(m0,hi+1,step) if m%W==u and gcd(m,n)==1]
                for i,x in enumerate(F):
                    for j,y in enumerate(G):
                        if x*y:
                            h=(idx[j]-idx[i])//(step*W);offsets[h]+=1/NN
                            if h==0:gain[(dsets[b][idx[i]],dsets[d][n-idx[j]])]+=1
            if tests<12 and d<220 and b<240:
                s=next(iter(dsets[b]))//b%W
                raw=[m//b for m in dsets[b] if m//b%W==s]
                residue=n*pow(b,-1,d)%d
                delta=sum(x%d==residue for x in raw)-len(raw)/d
                cond=0j
                for q in range(2,d+1):
                    if d%q:continue
                    for h in range(1,q):
                        if gcd(h,q)==1:
                            cond+=sum(exp(2j*pi*(x-residue)*h/q) for x in raw)/d
                assert abs(cond-delta)<1e-8;tests+=1
    assert joint==physical and abs(mu-sum(offsets.values()))<1e-8 and tests
    print(n,W,'tag counts',dict(Counter(k for a in dsets.values() for k in a.values())),'joint, mean',joint,round(mu,6),'hit tag sizes',dict(gain),'offset zero, nonzero',round(offsets[0],6),round(mu-offsets[0],6),'conductors tested',tests)
    assert arrays(n)[2]==[1.,-1.]
for n in (1685462,2097152):
    run(n,4)
```

### terminal_offsets.py

```python
"""Centered lift shifts in the balanced three-prime lists, with all unit positions retained."""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt,log
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,W,full=False):
    sp=least_factors(n);lo,hi=n//8,n-n//8
    tags={}
    for m in range(lo,hi+1):
        if gcd(m,n)>1:continue
        p=sp[m];q=sp[m//p];b=m//(p*q)
        if p<q<b and sp[b]==b and b*b<m and log(p)>=.06*log(m):
            tags.setdefault(b,set()).add(m)
    C=Counter();P=Counter(); collide=Counter();hits=0
    for b,SS in tags.items():
        for d,GG in tags.items():
            if b==d or gcd(b*d,W)>1:continue
            start=b*(n*pow(b,-1,d)%d);step=b*d;k=(lo-start+step-1)//step
            cells={}
            while start+k*step<=hi:
                m=start+k*step
                if gcd(m,n)==1:
                    cells.setdefault(k%W,[]).append((k,m in SS,n-m in GG,m))
                k+=1
            for seq in cells.values():
                N=len(seq);F=sum(x for _,x,_,_ in seq);G=sum(y for _,_,y,_ in seq)
                if F*G==0:continue
                for i,x,y,m in seq:
                    hits+=x*y
                    for j,x1,y1,v in seq:
                        h=(j-i)//W
                        C[h]+=Fraction((x*N-F)*(y1*N-G),N*N)
                        if x and y1:
                            P[h]+=Fraction(1,N)
                            common=gcd(m//b,(n-v)//d)
                            assert (n-h*W*b*d)%common==0
                            if common>1:
                                assert h
                                collide[h]+=1
    assert sum(C.values())==0 and C[0]==hits-sum(P.values())
    if full:
        print(n,W,'hits',hits,'mean',round(float(sum(P.values())),6),'C(0),C(1),C(-1)',*[round(float(C[h]),6) for h in (0,1,-1)],'shared off-center factors',sum(collide.values()),'nonzero lift offsets',max(map(abs,P),default=0))
        assert arrays(n)[2]==[1.,-1.]
    return C[0]
if __name__=='__main__':
    for n in (8192,65536,135134):run(n,2,True)
    pos=next(n for n in range(8194,10300,2) if run(n,2)>0)
    run(pos,2,True)
```

### shifted_and_dense.py

```python
"""True right Möbius rows, the paired shift, and a single-zero midpoint against reflected primes."""
from collections import defaultdict
from math import gcd,log,isqrt
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n,z):
    M=iroot(n**3,5);X=n//(4*M);sp=least_factors(n)
    def factor(v):
        f=[]
        while v>1:
            p=sp[v];f.append(p);v//=p
        return f
    def divisors_mu(f):
        ds=[(1,1)]
        for p in set(f):ds += [(p*d,-sg) for d,sg in ds]
        return ds
    def part(t):
        f=factor(t)
        if len(f)!=len(set(f)):return None
        h=w=1;sg=1
        for p in f:
            if p<=z:h*=p;sg=-sg
            else:w*=p
        return h,w,sg,(-1)**len(f)
    direct=defaultdict(int);G=defaultdict(list)
    for r in range((X+1)//2,3*X//5+1):
        for t in range((9*M+4)//5,2*M):
            s=part(t)
            if not s or gcd(t,n*r)>1:continue
            h,w,sh,st=s
            if not 2<=h<=2*M//X:continue
            a0=n*pow(r,-1,t)%t
            for a in range(M//2+(a0-M//2)%t,5*M//2+1,t):
                l=(n-r*a)//w;g=gcd(r,n)
                assert l%h==0 and gcd(l,r)==g and (l//g)%h==0
                direct[r,a]+=st
                G[r,a,w].append((h,sh))
    restored=defaultdict(int)
    for (r,a,w),terms in G.items():
        j=(n-r*a)//(w*gcd(r,n))
        expected=[(h,sh) for h,sh in divisors_mu(factor(j)) if 2<=h<=2*M//X and (9*M+4)//5<=h*w<2*M and gcd(h,n)==1 and max(factor(h))<=z]
        assert sorted(terms)==sorted(expected)
        restored[r,a]+=(-1)**len(factor(w))*sum(sh for _,sh in terms)
    assert restored==direct
    if n==1020472: assert sorted(G[37,4801,349])==[(21,1),(23,-1)]
    print(n,'dense retained hits, grouped terms, sign-adapted absolute row total',sum(len(t) for t in G.values()),len(G),sum(abs(s) for s in direct.values()))
    pi={p for p in range(2,n) if sp[p]==p};T={}; tail=free=0.;lo=isqrt(n)//3
    for v in range(2,n):
        f=factor(v)
        if len(set(f))!=len(f):continue
        tu=0;Gd=defaultdict(list)
        for d,sd in divisors_mu(f):
            if d*d>v:continue
            u=1-2*log(d)/log(v)
            tu+=sd*u
            if n-v in pi and d>lo:
                h,w,sh,_=part(d)
                tail+=sd*u;Gd[w].append((h,sh))
        for w,terms in Gd.items():
            free+=(-1)**len(factor(w))*sum(sh*(1-2*log(h*w)/log(v)) for h,sh in terms)
        if len(f)>1 and len(f)%2:assert abs(tu)<1e-9
        T[v]=tu
    pp=sum(n-p in pi for p in pi);mix=sum(T.get(n-p,0.) for p in pi);test=sum(t*T.get(n-v,0) for v,t in T.items())
    comp=sum((t-int(v in pi))*(T.get(n-v,0)-int(n-v in pi)) for v,t in T.items())
    assert abs(tail-free)<1e-8 and abs(pp-comp-2*mix+test)<1e-7
    print(n,'prime pairs, mixed, double, even composite square, signed upper mixed tail',pp,*[round(x,5) for x in (mix,test,comp,tail)])
    assert arrays(n)[2]==[1.,-1.]
for n in (8192,30030,65536,135134):run(n,7)

run(1020472,29)
```
