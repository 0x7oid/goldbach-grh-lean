# Issue 9. The short left divisors on the dense unit denominator range

Consider the actual common row before forming its square. Write M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, X/2≤r≤3X/5, a,t≍M, (t,n)=1 and ar+tz=n. The a and t intervals are as in the balanced probe. For left and right coefficients f and β denote its row sum by

    V_r(f,β)=Σ_{ar+tz=n} f(a) β(t) W(r,a,t).

Every eligible t and every actual lift a is counted. Use a fixed smooth physical mark W in the scaled coordinates, with derivatives at most fixed log powers and bulk support, or the two actual endpoint marks and density correction described below. Sharp dyadic r,t cuts can stay on the corresponding coefficients. The statement does not allow a freely chosen multiplier on two different solutions after squaring. Assume |β(t)|≤M^o(1) and Σ_{t≍M}|β(t)|≪M log^C M for a fixed C. Examples are μ(t), the prime indicator, and the signed compact divisor coefficient in the earlier prime probe. [Exact dense row](B012_DILATED_DENOMINATOR_ROWS.md) · [Prime endpoint replacement](B012_COMPACT_DIVISOR_COMPARISON.md)

For fixed positive powers A=M^α and B=M^β₀ with α+β₀<2/15, write μ_{≤A} and μ_{>A} for the restricted arithmetic functions. In the following formulas the products are Dirichlet convolutions:

    I = −μ_{≤A} * μ_{≤B} * 1,      J₀ = μ_{>A} * μ_{>B} * 1.

Since μ*1 is the unit, μ=I+J₀ on a>max(A,B), exactly. The two additional terms supported on a≤A or a≤B have already been omitted. For every fixed K the paper estimate is

    ‖V(I,β)‖₂ ≪_K M√X/(log M)^K.                                      (1)

In the remaining J₀ one may also omit the triples a=xyb with xy≤M^θ, uniformly at the same error, for any fixed θ<2/15. The conditions x>A,y>B and each individual μ(x)μ(y) remain. In particular a prime a never enters J₀. Taking α=β₀ just below 1/15 eliminates every a with a prime above O(M^(14/15+ε)), since its complementary factor is then too small to supply the second long divisor. On the additional range xy>M^θ, the free b is at most O(M^(1−θ)). Squareful a must participate in the identity before any restriction: I and J₀ can both be nonzero there.

## A reciprocal sum with a fixed common divisor

Test (1) against arbitrary complex w_r of norm at most √X. It suffices to bound the contracted error by MX/log^K M. On inserting d|a, write a=db. First omit r with (r,n)>n^γ and d with (d,n)>n^γ for a small fixed γ. There are ≪X n^(−γ+o(1))+n^o(1) such r. Each absolute row with all divisor multiplicities is ≪M n^o(1), by counting a and the divisors of n−ra. Cauchy handles the discarded w. For large (d,n) the physical a is divisible by a divisor of n exceeding n^γ, giving ≪M n^(−γ+o(1))+n^o(1) possible a per row. In the principal term the same deletion is controlled by the reciprocal sum over multiples of this common divisor. These absolute errors save a power.

Fix d, rather than combining it into the coefficients on rd before taking the square. The congruences on the physical coordinate x=ra are rd|x, t|n−x. Since t is a unit mod n, (rd,t)=1 at a solution. Poisson summation on x gives the principal density 1/(rdt) and the nonzero terms

    n/(rdt) · ŵ(nh/(rdt)) e(nh inverse(rd mod t)/t).

Smooth partitions in r/X, t/M and x/n separate the actual mark. Equivalently freeze the scaled r,t in bins of relative width n^(−γ), making O(n^(O(γ))) bins. Inside each keep w_r and β(t) unchanged. Reciprocity puts the phase modulo rd, with numerator −nh times the inverse of t; the additional phase is e(nh/(rdt)). In dyadic boxes retain |h|≪n^(O(γ))rdt/n by smooth decay. The prefactor n/(rdt) compensates for the length of this h range up to n^(O(γ)). If the natural length is <1, integration by parts either kills it at power accuracy or its reciprocal is n^(O(γ)). The smooth transform and the reciprocal extra phase can be separated by two-variable partial summation with total cost n^(O(γ)). For example use the same normalized integration variables on the dyadic intervals for all h and take the absolute integral of the derivative bounds. This retains the averaging over h for each fixed pair of partial-summation endpoints.

Write T≍M for the right interval scale. In the separated sum Cauchy in t removes the arbitrary β into its norm ≪M^(1/2+o(1)). For r≠r′ put k=(r,r′), r=ku, r′=kv. Combining the two reciprocal phases gives modulus L=dkuv and numerator N=±nh(v−u) on units modulo L. Completing the t interval gives a Ramanujan mean ≪T(N,L)/L and an error ≪n^o(1)√(L(N,L)). Indeed the zero Fourier coefficient is the complete Ramanujan sum and every other coefficient is a complete Kloosterman sum with the usual Weil bound; the normalized interval coefficients have harmonic sum O(log L). On the retained r,r′,d we have

    (N,L) ≤ n^(3γ) (h,L) k (v−u,d).

Here (v−u,uv)=1. Uniformly over every initial interval 1≤h≤H, the mean of (h,L) is ≤τ(L), also bounding the mean of its square root. Split the signs of h. The off-diagonal errors, after averaging h, are bounded by n^(O(γ)+o(1)) times

    T k²(v−u,d)/(dX²)  +  √d X (v−u,d)^(1/2).

For a fixed r and k|r, sum over v≍X/k by expanding the gcd into divisors of d. For the second term the sum of its gcd factor is ≪τ(d)(X/k+√d); summing over k|r costs X n^o(1) when d<X. For the first term the corresponding sum is ≪τ(d)(X/k+d); multiplying by k² and summing costs ≪d X² n^o(1). The diagonal r=r′ contributes at most T. The same maximum row sum applies after swapping r,r′. Thus the weighted square is bounded by the maximum row sum times ‖w‖₂². Cauchy also in h gives the bound for the averaged absolute bilinear form at this fixed d:

    n^(O(γ)+o(1)) ‖w‖₂ ‖β‖₂ (√T+d^(1/4)X).

This step uses all r on the true hit progression, all nonzero dual frequencies up to Fourier truncation and the same right coefficient on the row. For d≤D, with divisor-bounded coefficients, the total error divided by MX is

    ≪ n^(O(γ)+o(1)) (D/√X + √(X/M) D^(5/4)).                       (2)

In particular (2) saves a power for D≤M^(2/15−ε) as X≍M^(2/3). Estimating independently all moduli q=rd as if they had no common d would instead yield the weaker condition D<M^(1/9−ε). The estimates pertain to this balanced corner. [Complete Kloosterman bound and reciprocal sums](https://arxiv.org/pdf/1502.00769)

## The signed principal term and the true marks

With the basic smooth mark and fixed unit t, nonzero terms need (r,t)=1, (d,t)=1. The principal integral at fixed r,t is a common scale O(M/t) times 1/d. For d=xy the two signed prefixes are μ(x)μ(y) with x≤A, y≤B. Their coprime reciprocal sums are arbitrarily log-small for fixed power cutoffs. Indeed for m≤n^C the series of μ(j)1_{(j,m)=1}/j is obtained from the reciprocal zeta function by convolution with the Euler product over p|m of (1−p^(−1−s))⁻¹. Its absolute coefficients have total ≪(log log n)^C′, even with index weighted by index^(1/log log n) for large n. Split off indices >n^δ at arbitrary log saving, then use the prime number theorem for μ at the remaining fixed-power endpoints. This bound is uniform. For xy≤M^θ with x>A and y>B the inner y reciprocal sum has two endpoints ≥B whenever the sum is nonempty. It is uniformly log-small with no need to drop signs in an inner block. The outer harmonic sum costs only O(log M). This proves both principal cancellations. Sum over t using the assumed first absolute moment and over r using Σ|w_r|≤X.

The specific prime endpoint mark is a product or sum of bounded smooth scaled factors, logarithms, the piecewise polynomial endpoint kernel, and the factor ρ(a(n−ra))=(6/π²)∏_{p|a(n−ra)}p/(p+1). The fixed integral remainder uses bounded integrals of the same smooth factors. For the density factor expand over squarefree s|a(n−ra) with coefficient μ(s)/∏_{p|s}(p+1). Values s>n^κ cost O(n^(−κ+o(1))) per hit by the divisor bound. For s≤n^κ expand its union of prime tests by inclusion-exclusion into i|a,j|n−ra with i,j|s. The absolute coefficient sum for each s after this expansion is ≤3^ω(s)/s. The moduli become r[d,i] and [t,j]. Retain fixed i,j,d and split t by (t,j). The scale of the right modulus and the fixed common divisor on the left change by at most n^κ. A common factor g of the two new moduli must divide n, hence divides j because (t,n)=1. Split by g, require g|r[d,i], and use reduced coprime moduli. More explicitly, fix e=(r,g), write r=eR and u₀=g/e. One has u₀|[d,i] on those r, and the reduced left modulus is R times the fixed [d,i]/u₀. The reduced right modulus is a fixed rational multiple of t on each right class, with distinct integer indices; missing positions remain zero. The scale of the row index and the two coefficient norms meet (2) up to n^(O(κ)), and the shift is n/g. The new gcds with n/g are bounded by n^(O(κ+γ)). The scalar prefactors after reduction cost at most n^κ. There are at most n^(O(κ)) mask subdivisions even by direct summation. Fix κ,γ sufficiently small relative to the strict exponent margin in (2).

For the principal sum at r,t,i,j, the x,y prefixes may have primes dividing s. Split each squarefree prefix into that part (a divisor of s) and its coprime remainder. All primes of t outside s are forbidden. After imposing i,j and the two fixed parts, each remaining prefix contributes its exact reciprocal weight on the common progression, including 1/p² when x and y share a residual prime p. Indeed the imposed divisibility is by their product xy. The base density is at most the original O(M/t); extra congruences only restrict it. The remaining cutoffs are still positive powers of M when κ is sufficiently small relative to α and β₀. In the hyperbolic cut xy≤M^θ the inner lower bound on the residual y is ≥B/s. The two split factors and interval endpoints therefore cost at most τ(s)^C times an arbitrary log saving in the principal term. Summing the mask coefficients costs log powers. Removed gcd restrictions can be restored in the principal sum by the preceding absolute deletion. For piecewise smooth endpoints first smooth in x/n at scale n^(−γ) and freeze the other two coordinates. A sharp a-boundary removes O(M n^(−γ)+1) positions per row for a fixed a endpoint. Boundaries depending on t of a signed endpoint kernel can be treated by its Lipschitz bound where continuous. At the actual excluded equality a=M or 2M there are only n^o(1) t hits per row. Fixed z endpoints can equivalently be handled in t bins; the boundary in ra then has the same power width on the scaled interval. For the latter varying boundaries one must allow the number of t bins when taking absolute errors: freeze t on a finer mesh than the boundary width only if separately controlling those boundary counts. For a sharp sloping z cut a direct positive smooth majorant for its transition strip with the same divisor expansion and (2) suffices. Its principal term before signed cancellation is O(n^(−γ) MX log^C M), by integrating at each fixed r,t. One can choose successive small smoothing and mesh exponents, all below the spectral margin. These arguments do not cover arbitrary discontinuous marks.

For the genuine prime endpoint, under Dirichlet ERH the earlier right-hand replacement approximates V(μ,π) by −V(μ,C_t) in row norm up to an arbitrarily small fixed multiple of M√X. The remaining right coefficient C_t is on squarefree composites with prime factors in fixed power ranges and has polylogarithmic first absolute moment. Applying (1) to precisely that right coefficient gives −V(J₀,C_t) with the same fixed allowance and a vanishing log error. This retains the original signs and true ordered occurrences. In particular the residual requires two nontrivial Möbius factors on the left and genuine compact composite denominators on the right. Its row norm, and the other parts of the issue, still require estimates. This reasoning does not replace the plus or minus control by such a product. They give ±U termwise on the original support.

At n=1000038 the unweighted prime-denominator box had 636 ordered hits. With prefix cutoffs 4 and 5 its row totals for μ,I,J₀ were 15,16,−1. The corresponding totals with β=μ were −35,16,−51. Direct division in a and counting the b progression at each fixed d=xy agreed exactly on every row, including squareful inputs. These finite cutoffs test identities; they do not verify the asymptotic estimate or the issue claim.

## Moving the remaining sign onto a short smooth divisor

On the same dense rows there is a different reduction for an arbitrarily small *fixed* normalized error. Assume Σ|β(t)|≪M and |β(t)|≤M^o(1). A bounded physical mark suffices. For the endpoint probe put the factor log M into β and divide the smooth mark by log M. The prime count, or the total short divisor square on the eligible compact t, gives the stated first moment. For z=M^e let g=g_z(a) contain the full powers of primes ≤z in a, so a=gv and P⁻(v)>z. Choose τ<θ<2/15 first. At a prescribed error one can choose positive e≪τ and then 0<λ≪e so that V(μ,β) differs by at most that error times M√X from

    2 Σ_{ar+tz′=n} μ(g) β(t) W(r,a,t)
         ·1_{M^λ<g≤M^τ, g squarefree, v squarefree, ω(v) even}.        (3)

Here z′ denotes the physical cofactor and z the small-prime threshold; (3) is a vector indexed by r. The requirement v>1 follows from a≍M and g≤M^τ. Every prime factor of v lies between M^e and O(M^(1−e)). The factor 2 may be changed to −2 if the parity of v is changed to odd. This uses the genuine Möbius identity μ(a)=μ(g)μ(v). It is not a corresponding identity for the physical issue's arbitrary nonnegative control coefficients.

First estimate the unsigned cost of g>M^τ. The exact log g is Σ_{p≤z, p^j|a}log p. For p^j≤M^θ use (2) with the positive coefficients on these divisors divided by log M. In the principal density their total is bounded by Σ_{p≤z}log p/((p−1)log M)≪e. If a higher prime power occurs, it has a divisor p^j between M^(θ−e) and M^θ. There are at most z such smallest threshold-crossings, one for each p, giving at most O(M^(1−θ+2e)+M^e) positions per r by direct counting. Divisor and pointwise β bounds absorb this at a power saving. Cauchy or duality with |w_r| as before gives O(e/τ)+o(1) in the normalized row norm by Markov. A count with both µ and its parity replacement may use this same positive bound.

On each squarefree smooth g≤M^τ enforce gcd(v,∏_{p≤z}p)=1 with upper and lower dimension-one sieve weights of level M^(θ−τ), supported on d|v. On expanding, the total modulus on a is gd, with the product required even when a prime divides both g and d. There are at most τ(j) choices at j=gd≤M^θ. Thus (2) estimates the error on the actual common row even for the unsigned upper-minus-lower bracket after taking |w_r| and |β|. For fixed r,t with (r,t)=1, excluded primes of t have local density zero, the others 1/p. The fundamental lemma evaluates the principal sieve factor as

    V_t(z)(1+O(ε_s)),   V_t(z)=∏_{p≤z, p∤t}(1−1/p),

with ε_s tending to zero as s=(θ−τ)/e increases. The upper and lower weights may be chosen independently of t. The dimension-one product bound holds uniformly when primes are omitted. To handle signed μ(g) or β, subtract the approximating divisor sum and control the discrepancy by the nonnegative gap. The error after summing g is uniform because V_t(z)∏_{p≤z,p∤t}(1+1/p)≤1. [Fundamental lemma for sieve weights, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

For the scalar signed projection μ(g), completing the reciprocal g sum gives V_t(z)². The absolute error of completion is O(e/τ), by the same log moment for the positive Euler product ∏(1+1/p), multiplied by V_t(z). Uniformly V_t(z)≪log log M/log z. For the cost of the small values g≤M^λ, upper bound their reciprocal sum by ∏_{p≤M^λ,p∤t}(1+1/p). After multiplication by V_t(z) this is O(λ/e)+o(1), since t has at most O(1/λ) prime factors above M^λ. These bounds also hold with unrestricted powers of g for positive upper bounds by using factors (1−1/p)⁻¹. Squareful v contributes a power saving per row by the union over p>z with p²|a, at most O(M/z+√M) positions. Now use μ(a)=μ(g)(1+μ(v))−μ(g), including squareful inputs before the removal. This proves (3) for smooth marks without a density factor.

For the bounded factor ρ(a(n−ra)), primes of t and of (r,n) can first be extracted as separate scalar factors in t and r; the two sets are disjoint on a unit hit. For the remaining primes larger than a fixed H, the error in replacing their product by one is bounded by Σ 1/p over p|a or p|n−ra. For p>n^κ the bound per position is O_κ(n^(−κ)). For H<p≤n^κ the positive version of the progression estimate in (2), with the additional single divisibility condition, gives total normalized cost O(Σ_{p>H}1/p²)+o(1). Indeed at p∤t the extra density is at most 1/p for either condition, unless p|r and p|n, which was already extracted. In this error estimate one may drop other density factors. In the first condition p|a one can drop the restriction p∤t since unit hits already imply p∤a if p|t. A fixed extra class p|n−ra in the second condition is the mask j=p in the proof of (2). The power loss from summing these p is harmless for small κ. For p≤H left over, split their finitely many classes in r,t,a. In the g sum first split off g's part on these primes and in the sieve impose the remaining small conditions exactly. At the other primes p>H the preceding products apply unchanged. At the fixed primes the counts for a=g v depend on the prescribed valuations of a and on t and r. Multiplication by the part of g prime to those fixed primes permutes the admissible v classes, so their density is independent of that part of g. The exact class may vary with the residue of t. All these costs depend only on H. Take H first and e,λ afterwards. This also justifies the signed projection for the actual density mark. The truncated density and the full one differ by the same positive estimate in the parity replacement because |μ(g)(1±μ(v))|≤2.

The remaining signed square is supported on genuinely separated reduced smooth ratios. For a fixed g≥M^λ the row's absolute weight is at most M^(1−λ+o(1)) by enumerating its multiples a and the divisors of n−ra. The full absolute row is O(M) by summing |β| over the O(1) lifts per t. In a pair g,g₁ set u=g/(g,g₁), u₁=g₁/(g,g₁). If min(u,u₁)≤M^η for any η<λ, one of the two g's has at most τ(g) M^η possible partners in the corresponding orientation. Their total squared-row contribution is O(M^(2−λ+η+o(1))X) in absolute value. In particular all equal g pairs and every bounded-height reduced ratio may be discarded at a power saving.

For the remaining denominators and cofactors, fix v,t. Since k=rg≤O(XM^τ)<t, k is the unique positive representative of n/v mod t on a hit. For a second v₁,t₁ obtain k₁ in the same way. Every eligible common row r divides G=(k,k₁) and must be counted with its own true mark. Write r=G/j, k=Gu, k₁=Gu₁. Then g=ju, g₁=ju₁ and, on squarefree g,g₁,

    μ(g)μ(g₁) = μ(u)μ(u₁),         (u,u₁)=1.                           (4)

The Möbius sign is constant over every eligible divisor r for this fixed ordered tuple, although its endpoint marks need not be constant. Cancellation from changing only the representative r cannot be inferred. Formula (4) keeps factor repetitions across distinct tuples and the two endpoint signs. At n=1048576 with the diagnostic z=7, the full-box squared sum on the retained even cofactors was 1272, of which the part with min(u,u₁)≤2 was 1544. The prime-endpoint values were 15.45228 and 21.87371, respectively. Thus the omitted part can be negative in the signed square expansion; an unsigned replacement changes the test.

For the full unit box β(t)=μ(t) there is also a two-sided version under Dirichlet ERH. Apply the previous complete-residue estimate to the *right* small-part projection first, while the left coefficient is still the full μ(a). Indeed, for each j|t up to M^θ′, θ′<1/6, write z′=(n−ra)/t. Requiring j|t is exactly jz′|n−ra, in addition to the original unit test and cuts. The complete-residue estimate summed over z′≍X costs M^(1/2+o(1))X in row norm per j, for the bounded marks of that argument. The level M^θ′ therefore permits arbitrary divisor-bounded sums at a power saving. The absolute errors in imposing the right small-part restriction and the smooth cutoff are bounded by the one-dimensional integer sieve in t since there are O(1) lifts a per t and the left |μ|≤1. For these positive errors one may drop the t-unit restriction and other bounded marks. The same large- and small-g estimates just proved apply to the ordinary integers t. Thus at arbitrarily small fixed cost replace μ(t) by 2μ(g′) supported on t=g′w with w a squarefree product of an even, positive number of primes above M^e′ and M^λ′<g′≤M^τ′, τ′<θ′. Its first absolute mean is bounded. Applying (3) to this actual replacement leaves both v and w squarefree and even in their factor counts. The sign in the bilinear row now comes from μ(g)μ(g′) and the actual mark. Restrict any ERH assertion here to the row range and test marks of (8) in the cited analysis. [Complete-residue estimate (8)](B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md)

At fixed v,w write k=rg,l=z′g′. One has kv+lw=n with gcd(v,w)=1 since w|t and (t,n)=1. Also k<w and l<v for sufficiently large n, since τ+τ′<1/3. Consequently the two integers k,l are uniquely determined by v,w. The short signed labels are divisors of k and l, with the true ranges on r,z′ and both denominators; the sign and the multiplicity of those divisors remain to be controlled. For the prime endpoint use the earlier right prime-to-compact replacement followed by (3), without assigning a Möbius coefficient to a prime indicator. Neither version gives the outstanding cancellation across genuinely different reduced ratios, or the original strict verdict.

## Cancellation on the full Möbius denominator interval

In the balanced unit box with a fixed bounded smooth mark, the full denominator coefficient μ(t) admits a stronger estimate. Let |f_r(a)|≤1 be arbitrary and keep it *independent of t* at a given r,a. Allow fixed interval cuts on a,t and marks uniformly Lipschitz in t/M with bounded constant, or finite sums of these. For the t interval considered above,

    ‖V(f,μ)‖₂=o(M√X).                                                   (5)

This is an unconditional paper bound on a dense coefficient case. It includes the four-Möbius product in its complete common-row square on unit denominators. The proof first sums the signs of the *short* divisor of t at fixed r,a and fixed rough cofactor. It would fail for arbitrary signs on t or for a multiplier that depends freely on the two denominator choices in the square. In particular replacing μ(t) by a prime indicator with its logarithmic mark does not follow from (5).

Here is the signed divisor estimate used for (5). For H≤h≤2H, a fixed subinterval I, and N≤T^C, put

    S_I(j)=Σ_{h|j, h∈I, (h,N)=1, P⁺(h)≤z} μ(h).

Assume T^λ≪H≪T^τ with fixed positive λ,τ and z=T^e with e>0. In the following estimate λ and e may even be inverse powers of log log T, provided their inverse powers are fixed in advance. If Y≥H² and Y≪T^C then

    Σ_{j≤Y}|S_I(j)| ≪ Y (log T)^(−δ_F/2) (log log T)^C′,
    δ_F=1−(1+log log 2)/log 2>0.                                      (6)

Ford's divisor-interval theorem bounds the number of possible nonzero j by O(Y/(log H)^δ_F). A second-moment bound with the Möbius signs is essential. Expanding the square and replacing floors by their arguments costs O(H²). In the resulting quadratic form use gcd(h,h′)=Σ_{d|h,h′}φ(d). The normalized main term is bounded by

    Σ_{d≤2H} φ(d)/d² · |Σ_{j∈I/d, (j,dN)=1, P⁺(j)≤z} μ(j)/j|².

Only admissible squarefree d are needed; dropping that outer restriction increases the bound. For K≍H/d, first omit the smoothness condition in the inner sum. Its absolute bound b(K) is O(1) on each dyadic interval, uniformly in its two endpoints. Above K=exp((log log T)^3) it is ≪(log log T)^C/(log(2K))³. Indeed remove the primes of dN by convolution with the positive regular Euler product in the principal-term proof above. The indices larger than √K cost at most exp(−log K/(2log log T)) times a power of log log T; on the others use the Möbius prime number theorem. Hence the sum of b(K) over all dyadic K is at most a power of log log T. Imposing P⁺(j)≤z convolves this unrestricted Möbius function with the indicator of integers whose prime factors are all >z and coprime to dN, including 1. On every dyadic scale B containing such nontrivial integers their reciprocal sum is O(1/log z). This follows by the elementary upper sieve on [B,2B] through min(z,B^c) for a fixed small c, since B≥z/2. For the 1 contribution retain b(K). The others cost at most (log log T)^C/log z, summing b(K/B) over the scales. Since the outer reciprocal d sum is O(1) per dyadic interval, the second moment is ≪Y(log log T)^C′ under the stated z range. Cauchy with Ford's support bound proves (6). It allows (h,N)=1 even when N has many small factors. [Ford, equation (1.1)](https://arxiv.org/pdf/math/0607473)

For (5), split t=h w with h its entire part on primes ≤z=M^e and w rough. Use the exact factorization μ(t)=μ(h)μ(w). Truncate M^λ<h≤M^τ for any fixed 0<τ<1/6. By summing over t with its O(1) lifts per row the unsigned truncation error is O((e/τ+λ/e)M)+o(M) uniformly in r. For the upper tail use Σ_{p^j|t,p≤z}log p and the ordinary floor estimate; the total floor error for the powers ≤2M is O(z log² M). For the lower tail sum over h≤M^λ and bound the count of the rough w by ≪M/(h log z) using the elementary upper sieve, since M/h≥M^(1−λ). Then Σ_{h≤M^λ}1/h≪1+λ log M. These are ordinary positive bounds with no density assumption on the f_r(a). The true unit restriction can be dropped in these upper bounds.

For fixed r put g=(r,n), R=r/g. Discard r with g>M^γ at negligible cost in row norm by the earlier exceptional-row count. Use z′ for (n−ra)/t, and set l=z′h so a=(n−lw)/r. On a unit-denominator hit (w,r)=1 and (l,r)=g, since any prime dividing w,r would divide n. Thus l=g j, (j,R)=1, and w is in the reduced residue (n/g)/j mod R. Also (h,n)=1, so h|l if and only if h|j. For h≍H, w≍M/H and j≪XH/g. Fix j,w. The left coefficient f_r(a), the rough sign μ(w), and every restriction involving only r,a,w are independent of h. The surviving h sum is exactly S_I(j) at N=n for a clipped h interval. For each fixed j, the elementary progression upper sieve bounds the number of eligible rough w in its dyadic range by

    ≪ M/(H R log z) · R/φ(R).

The length before roughness is at least a fixed multiple of M^(1/3−τ), uniformly for the permitted r. Choose e small enough for that sieve. After multiplying (6), at Y≍XH/g≥H² for sufficiently small γ, the bound per dyadic H is at most

    O( M/(e log M) · (log M)^(−δ_F/2) (log log M)^C ).

Here X/(gR)≍1 and R/φ(R)≪log log M. There are O(log M) scales. To handle variable I without taking a maximal estimate in (6), subdivide w on each scale into fixed relative bins of width η. Freeze its value *only for the t=hw cuts*. A changed endpoint forces actual t into a relative O(η) strip at one of the fixed marked t endpoints, whose cost over all scales is O(ηM+1) per row. Every positive tuple has its unique smooth part h, so these labels cannot create an extra log factor. Approximate a smooth t mark by fixed bins in t; its uniform error also costs O(ηM). Freeze t cuts in w bins of smaller width if there are many t bins. All the resulting finite factors precede the limit M→∞. Keep the original a=(n−lw)/r throughout. This proves (5) by successively choosing e,λ and mesh efficiencies at the desired tolerance and then taking M large. A bounded factor depending only on r,a, including ρ(a(n−ra)), is already permitted.

For the extra restriction (t,t′)=1 in the common-row square, truncate Σ_{j|t,t′}μ(j) at a sufficiently large fixed J. The larger j cost O(M²X/J) because each t has O(1) integer lifts per row and Σ_{j>J}^{2M}⌊2M/j⌋²≪M²/J. For fixed squarefree j, adding j|t in (5) imposes j|h for large n. Extract j from the short squarefree divisor and the divisible variable; apply (6) with the additional coprimality at j and the scale H/j. If (j,n)>1 there are no unit hits. Thus each of the finite row squares is negligible, then let J increase. In this unit case (a,t)=1 follows from ar+tz′=n. Coincident denominators have at most O(MX) pairs, and equal left positions with coprime distinct t,t′≍M are impossible because tt′>n. The proof estimates the signed *complete physical row*, which corresponds to recombining the frequencies with their actual transform. It does not bound arbitrary restrictions to h or arbitrary nonseparable pair marks. Nonunit denominators, logarithmically weighted primes and the original B-012 theorem are outside the conclusion of (5).

The unsigned multiplication-table sparsity cannot simply be applied on the left to an arbitrary dual weight b_r. For example, when k is squarefree and b_r=μ(r), all the terms μ(h)b_{k/h} for h|k have the same sign μ(k). The numerator-side grouping would then lose the signed quadratic form used in (6). This is one concrete obstacle to extending (5) to the outstanding prime endpoint norm.

## Localizing (5) on the dense upper frequency band

The same signed Möbius denominator bound extends in *mean over rows* to X≲R₀≤M^(1+c) for each fixed c<1/19, with r≍R₀ or −r≍R₀. On this range the conclusion is o(M√R₀), for the rectangular a,t unit box just specified. This extension allows one to choose an actual upper frequency cutoff below the top frequency, not merely to recombine all frequencies. Here the row variable is allowed to be signed and the complementary cofactor need not be positive. This is the appropriate extension for Fourier inversion of the rectangular congruence box.

Indeed the per-row absolute bound is O(M), so it suffices to show Σ_r|V_r|=o(M R₀). Truncate the short smooth part h of t and freeze the h interval in w bins just as above. For all r the O(1) lifts per t give the same per-row truncation and mesh costs. Discard rows with (r,n)>n^γ at a power saving for small fixed γ. Also discard |n−ra|≤R₀ M n^(−γ) at cost O(M n^(−γ)+1) possible a per row times n^o(1), with a separate O(M τ(n)) total for n=ra. The high-gcd deletion already handles those equalities on the large row ranges here. Split the signs of l. For g=(r,n), write s=|r|/g, j=|l|/g. As above (s,n/g)=1, (s,j)=1, and w≡±(n/g)/j mod s. On each h scale H₁ and fixed relative w bin discard the a cutoff for an upper bound after taking |S_I(j)|. Keep j≲R₀H₁/g and j≫R₀H₁ n^(−γ)/g. Upper-sieve the rough w in its bin by dimension-one weights of level M^κ with z=M^e, e sufficiently small after κ. Smoothly majorize the whole w bin, using a fixed smooth function of w/(M/H₁); this can only increase the upper bound with the nonnegative sieve majorant. The signed individual divisor terms are then evaluated by Poisson.

For each sieve divisor d≤M^κ put w=dv. All admissible jd are coprime to s. The zero frequency gives the bin integral times M/(H₁s) and the sieve upper density ≪(s/φ(s))/log z. For the nonzero frequencies k the prefactor is M/(H₁ds), and the phases and transform arguments are

    e(±k(n/g) inverse(jd mod s)/s),       kM/(H₁ds).

Use (6) in the principal part over j, and sum over O(R₀/g) choices of r/g. This costs O(R₀ M (log M)^(−δ_F/2) (log log M)^C /(g e log M)) per scale. The sum of 1/g over g|n costs at most O(log log M).

For the other frequencies apply Bettin–Chandee with modulus lengths bounded by R₀ M^(τ+κ) and O(R₀) and with single numerator ±k n/g. The two coefficient lists are |S_I(j)| on the multiples jd and the row-modulus indicator on s; the first is divisor-bounded. On each dyadic box the transform is rapidly decaying past |k|≈H₁ds/M. Up to the small power allowed by smoothing, the prefactor compensates the number of frequencies. If that length is very short, integrate by parts before summing, as in the midpoint proof. The extra numerator factor costs only n^(O(γ)), since |k|(n/g)/(jds)≪n^(O(γ)) n/(M R₀) and R₀≳X. Partial summation in s separates the smooth transform at this cost. With both modulus lengths ≤(M R₀)^θ, θ<20/39, the two norm-and-bracket costs are ≤(M R₀)^(39θ/20+o(1)) and ≤(M R₀)^(15θ/8+o(1)). These save a power. Writing R₀=M^ρ, the required strict margin is 19ρ+39(τ+κ)<20. It is available uniformly for ρ≤1+c. Choose τ,κ,γ and the smoothing exponent sufficiently small inside that margin, allowing even the sum over individual d≤M^κ and the n^o(1) choices g|n. One then has room for the O(log M) dyadic h scales. Take the fixed truncation and mesh tolerances as in (5). This proves the stated uniform mean estimate. The use of the reciprocal bound here estimates a positive majorant *after* the short Möbius divisors have been added with their true signs. [Bettin and Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769)

More explicitly, in Wave 57 take α_a=μ(a) on the full fixed a interval, β_b=μ(b) on a fixed b≍M interval with (b,n)=1. Require (b,d)=1, (a,b)=(a′,d)=1. Let q=bd. Localize the separated product at frequency scale H₀=M²/R₀ with coefficient

    (X/q) Φ(b/M,d/M,hR₀/q),                                           (7)

where Φ is smooth on the fixed denominator ranges and Schwartz in the last argument with uniform seminorms. The entire signed sum over b,d,h and both left variables is o(M²X) for M^(1−c)≲H₀≲M²/X with fixed c<1/19. To check the transfer, perform Poisson on the complete h sum at each b,d using its true CRT phase. The coefficient on a common integer row r is (X/R₀) times the inverse Fourier transform of Φ in its last argument evaluated at r/R₀, up to the consistent Fourier sign. Smoothly extend in the other two variables and expand in an absolutely convergent double Fourier series there. The tail costs an arbitrarily small multiple of M²X, since every unit denominator has O(1) lifts and all row kernels decay rapidly in r/R₀; derivatives in the smooth parameters give summable tails uniformly. For a fixed Fourier index pair the two denominator modulations are fixed smooth marks. Use Cauchy on their row norms, and truncate the pair coprimality mask by the O(1/J) argument after (6). Rows |r|≪ηR₀ or |r|≫R₀/η can be discarded at arbitrary fixed cost by the trivial row bound and Schwartz decay. On the remaining dyadic rows the extended estimate applies; constant multiples of X or M^(1+c) can be absorbed into the strict exponent margins.

This also bounds a whole smooth upper band with the original upper window: subtract from the smooth top-scale window ŵ(Xh/q) the same window multiplied by χ(h/H₀), where χ is one near zero and smoothly compactly supported. For the subtracted window put ξ=hR₀/q. Its symbol is ŵ((X/R₀)ξ)χ((b/M)(d/M)ξ), with uniform seminorms, so only two applications of (7) are needed. No accumulation of O(log M) separate shell bounds is required. The scalar h=0 term by itself is negligible in a rectangular four-Möbius test by the prime number theorem for μ on units of each denominator. The signed estimate here covers the dense primitive unit case with its smooth frequency weight. It leaves, among other cases, the log-weighted prime probe, sharp or freely coupled additional offsets, and the physical one-sided inequality. [Original CRT phases and bandwidth](B012_W57_COFACTOR_CRT_PARSEVAL_BAND.md)

## Finite replays

Save the named blocks in a temporary directory and run them with Python from the repository root. Integer counts and rational identities are exact. Logarithms and Fourier phases use floating point.

### left_prefix.py

```python
"""Recover every ordered prefix hit on the dense unit box by two enumerations."""
from collections import Counter
from math import gcd, isqrt
import sys
sys.path.insert(0, 'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n, A, B):
    M = iroot(n**3, 5)
    X = n // (4*M)
    lo, hi = M//2, 5*M//2
    sp = least_factors(hi+1)
    def mu(k):
        val = 1
        while k > 1:
            p = sp[k]
            k //= p
            if k % p == 0:
                return 0
            val = -val
        return val
    def divs(a):
        return [v for j in range(1,isqrt(a)+1) if a%j==0
                for v in ((j,) if a==j*j else (j,a//j))]
    I, J, D = {}, {}, Counter()
    for x in range(1,A+1):
        for y in range(1,B+1):
            D[x*y] -= mu(x)*mu(y)
    for a in range(lo,hi+1):
        ds = divs(a)
        I[a] = sum(D[d] for d in ds)
        J[a] = sum(mu(x)*mu(y) for x in ds if x>A for y in divs(a//x) if y>B)
        assert mu(a)==I[a]+J[a]
        if sp[a]==a: assert J[a]==0
    ts = range((9*M+4)//5,2*M)
    for mode in ('mobius','prime'):
        actual, small, long, fourth = Counter(), Counter(), Counter(), Counter()
        pairs = 0
        for r in range((X+1)//2,3*X//5+1):
            for t in ts:
                beta = mu(t) if mode=='mobius' else int(sp[t]==t)
                if gcd(t,n*r)>1 or not beta: continue
                c = n*pow(r,-1,t)%t
                for a in range(lo+(c-lo)%t,hi+1,t):
                    pairs+=1
                    actual[r]+=beta*mu(a)
                    small[r]+=beta*I[a]
                    long[r]+=beta*J[a]
                for d,mult in D.items():
                    if not mult or gcd(r*d,t)>1: continue
                    b0 = n*pow(r*d,-1,t)%t
                    bmin,bmax = (lo+d-1)//d,hi//d
                    count = (bmax-b0)//t-(bmin-1-b0)//t
                    fourth[r]+=beta*mult*count
            assert actual[r]==small[r]+long[r] and fourth[r]==small[r]
        print(n,mode,'ordered hits',pairs,'sum mu,I,J',sum(actual.values()),sum(small.values()),sum(long.values()),'row squares',*[sum(v*v for v in V.values()) for V in (actual,small,long)])
    assert arrays(n)[2]==[1.,-1.]

for args in ((65536,3,4),(1000038,4,5),(1048576,5,6)):
    run(*args)
```

### smooth_prefix.py

```python
"""Small-prime part and the common row multiplicity for the endpoint and full unit boxes."""
from collections import defaultdict
from math import comb,gcd,log,pi,prod,isqrt
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n,z):
    M=iroot(n**3,5);X=n//(4*M);sp=least_factors(n)
    def fs(k):
        while k>1:
            p=sp[k];yield p;k//=p
    def mu(k):
        f=list(fs(k));return (-1)**len(f) if len(f)==len(set(f)) else 0
    def cdf(y):
        y*=64
        if y<=-2:return 0.
        if y>=2:return 1.
        return sum((-1)**i*comb(4,i)*max(0.,y+2-i)**4 for i in range(5))/24
    def ker(y):return (cdf(y)-(cdf(y-.05)+cdf(y+.05))/2)/2
    rr=range((X+1)//2,3*X//5+1)
    for mode in ('full','endpoint'):
        rows=defaultdict(list);coef={};tot=[0.]*4
        for r in rr:
            for t in range((9*M+4)//5,2*M):
                if gcd(r*n,t)>1:continue
                if mode=='endpoint' and sp[t]!=t:continue
                a0=n*pow(r,-1,t)%t
                for a in range(M//2+(a0-M//2)%t,5*M//2+1,t):
                    mark=mu(t) if mode=='full' else 0.
                    if mode=='endpoint':
                        D=n-r*a
                        rho=6/pi**2*prod(p/(p+1) for p in set(fs(a))|set(fs(D)))
                        for end,sg in ((M,-1),(2*M,1)):
                            if a!=end and abs(end-a)<(.05+2/64)*t:
                                mark+=sg*ker((end-a)/t)*log(a)*(1-1/t)*(M*log(t)/(t*log(M))-(.5+(1-log(2))/(2*log(M)))*rho)
                    if not mark:continue
                    g=prod(p for p in fs(a) if p<=z);v=a//g
                    x=mu(g)*mark
                    for i,c in enumerate((mu(a)*mark,x,x*(1+mu(v)),x*(mu(v)-1))):tot[i]+=c
                    if not 2<=g<=2*M//X or x==0 or mu(v)!=1:continue
                    k=r*g
                    assert 0<k<t and gcd(t,v)==1 and pow(v,-1,t)*n%t==k
                    idx=(v,t);rows[r].append((idx,g));coef[r,idx]=2*mark
        assert abs(tot[0]+tot[1]-tot[2])+abs(tot[0]-tot[1]-tot[3])<1e-7
        table=defaultdict(list);direct=0
        for r,L in rows.items():
            direct+=sum(mu(g)*coef[r,i] for i,g in L)**2
            for i,g in L:
                for j,g1 in L:table[i,j].append(r)
        tot2=0.; small=0.;rep=0
        for (i,j),rs in table.items():
            v,t=i;vv,tt=j
            k=n*pow(v,-1,t)%t;k1=n*pow(vv,-1,tt)%tt;G=gcd(k,k1);u=k//G;w=k1//G
            rec=[r for x in range(1,isqrt(G)+1) if G%x==0 for r in ((x,) if x*x==G else (x,G//x))
                 if (r,i) in coef and (r,j) in coef]
            assert sorted(rs)==sorted(rec)
            rep+=int(len(rs)>1)
            for r in rs:
                assert mu(k//r)*mu(k1//r)==mu(u)*mu(w)
                b=mu(u)*mu(w)*coef[r,i]*coef[r,j];tot2+=b
                if min(u,w)<=2:small+=b
        assert abs(direct-tot2)<1e-6
        print(n,mode,'mu, small sign, two projectors',[round(y,5) for y in tot],'square, ratio min<=2',round(direct,5),round(small,5),'ordered pairs, multiple r',len(table),rep)
    assert arrays(n)[2]==[1.,-1.]
for n in (65536,1000038,1048576):
    run(n,7)
```

### two_short_parts.py

```python
"""Recover both short divisors from the two even cofactors before computing each signed row."""
from collections import Counter,defaultdict
from math import gcd,isqrt,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n):
    M=iroot(n**3,5);X=n//(4*M); sp=least_factors(5*M//2+1)
    def divs(k):
        return [v for j in range(1,isqrt(k)+1) if k%j==0 for v in ((j,) if j*j==k else (j,k//j))]
    def part(a):
        f=[];k=a
        while k>1:
            p=sp[k];f.append(p);k//=p
        g=prod(p for p in f if p<=7); v=a//g
        if len(set(f))<len(f) or sum(p>7 for p in f)%2 or v==1:return None
        if not (1<=g<=max(3,isqrt(M//X))):return None
        return g,v,(-1)**sum(p<=7 for p in f)
    left={a:s for a in range(M//2,5*M//2+1) if (s:=part(a))}
    right={t:s for t in range((9*M+4)//5,2*M) if gcd(t,n)==1 and (s:=part(t))}
    V=defaultdict(dict);Y=defaultdict(dict)
    for a,(g,v,sgn) in left.items():V[v][g]=sgn
    for t,(h,w,sgn) in right.items():Y[w][h]=sgn
    direct=Counter();dual=Counter();packs=defaultdict(list)
    rr=range((X+1)//2,3*X//5+1)
    for r in rr:
        for t,(h,w,sh) in right.items():
            if gcd(r,t)>1:continue
            a0=n*pow(r,-1,t)%t
            for a in range(M//2+(a0-M//2)%t,5*M//2+1,t):
                if a not in left:continue
                g,v,sg=left[a]; z=(n-r*a)//t; k=r*g;l=z*h
                if not (0<k<w and 0<l<v):continue # exact finite cuts for the asymptotic uniqueness
                direct[r]+=4*sg*sh;packs[v,w].append((r,g,z,h))
    tuples=0;amb=0
    for v,gs in V.items():
        for w,hs in Y.items():
            if gcd(v,w)>1:continue
            k=n*pow(v,-1,w)%w;l=(n-k*v)//w
            if not(k and 0<l<v):continue
            rec=[(k//g,g,l//h,h) for g in divs(k) if g in gs and k//g in rr
                 for h in divs(l) if h in hs]
            assert sorted(rec)==sorted(packs.get((v,w),[]))
            for r,g,z,h in rec:dual[r]+=4*gs[g]*hs[h]
            tuples+=len(rec);amb+=int(len(rec)>1)
    assert direct==dual
    print(n,'tuples, occupied cofactor pairs, pairs with multiple tuples',tuples,len(packs),amb,'row total, square',sum(dual.values()),sum(s*s for s in dual.values()))
    assert arrays(n)[2]==[1.,-1.]
for n in (65536,1000038,1048576,4194304):run(n)
```

### short_divisor_moments.py

```python
"""Integer divisor sums and the independently diagonalized signed reciprocal second moment."""
from fractions import Fraction as Q
from math import gcd
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
def run(H,Y,z,N):
    sp=least_factors(2*H);lam={}
    for h in range(H,2*H):
        x=h;f=[]
        while x>1:
            p=sp[x];f.append(p);x//=p
        if len(f)==len(set(f)) and max(f)<=z and gcd(h,N)==1:lam[h]=(-1)**len(f)
    s=[0]*(Y+1);hit=set()
    for h,m in lam.items():
        for j in range(h,Y+1,h):s[j]+=m;hit.add(j)
    U=sum(abs(x) for x in s);V=sum(x*x for x in s)
    floor=sum(w*v*(Y//(a*b//gcd(a,b))) for a,w in lam.items() for b,v in lam.items())
    main=sum(Q(w*v*gcd(a,b),a*b) for a,w in lam.items() for b,v in lam.items())
    diag=sum(sum(gcd(i,d)==1 for i in range(1,d+1))*sum((Q(w,a) for a,w in lam.items() if a%d==0),Q(0))**2 for d in range(1,2*H))
    assert V==floor and main==diag and abs(Q(V)-Y*main)<=len(lam)**2
    assert U*U<=len(hit)*V
    print(H,Y,z,N,'marked divisors, possible inputs, sum abs, sum squared, reciprocal prediction',len(lam),len(hit),U,V,round(float(Y*diag),5))
for args in ((32,5000,31,2),(96,50000,43,130),(221,103997,97,2310)):
    run(*args)
```

### upper_band.py

```python
"""A smoothly localized frequency band by direct CRT sums and by every signed common-row lift."""
from cmath import exp
from math import pi,gcd,ceil
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot
from check_rough_unit_rotations import arrays

def run(n):
    M=iroot(n**3,5);X=max(2,n//(4*M)); sp=least_factors(2*M)
    def mu(k):
        s=1
        while k>1:
            p=sp[k];k//=p
            if k%p==0:return 0
            s=-s
        return s
    T=[t for t in range(M,2*M) if gcd(t,n)==1 and mu(t)]
    v={}
    for t in T:
        a=[0]*t
        for j in range(M,2*M):
            if gcd(j,t)==1:a[(n*pow(j,-1,t))%t]+=mu(j)
        v[t]=a
    for R in (X,M):
        phys=0j;freq=0j;zero=0.;band=0.
        for b in T:
            for d in T:
                if gcd(b,d)>1:continue
                q=b*d;wt=mu(b)*mu(d)
                phys+=wt*X/R*sum(exp(-pi*(r/R)**2+2j*pi*r/R)*v[b][r%b]*v[d][r%d] for r in range(-6*R,6*R+1))
                left=[sum(c*exp(2j*pi*u*h/b) for u,c in enumerate(v[b]) if c) for h in range(b)]
                right=[sum(c*exp(2j*pi*u*h/d) for u,c in enumerate(v[d]) if c) for h in range(d)]
                ib,idd=pow(d,-1,b),pow(b,-1,d)
                for h in range(-ceil(5*q/R),ceil(7*q/R)+1):
                    w=X/q*exp(-pi*(h*R/q-1)**2).real*wt
                    a=w*left[h*ib%b]*right[h*idd%d]
                    freq+=a
                    if h==0:zero+=a.real
                    if .5<=h*R/q<=1.5:band+=a.real
        assert abs(phys-freq)<1e-7
        print(n,'M,X,R',M,X,R,'physical and Fourier',round(phys.real,6),round(freq.real,6),'imag',round(freq.imag,6),'zero, central band',round(zero,6),round(band,6))
    assert arrays(n)[2]==[1.,-1.]
for n in (240,360,840):run(n)
```
