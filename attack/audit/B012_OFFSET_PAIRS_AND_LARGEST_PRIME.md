# Endpoint pairs and the largest prime factor of the reflected argument

Issue 9 asks for one fixed positive c with B ≤ (1−c)U, uniformly on its even targets. On 1<m<n, (m,n)=1, P⁻(m)³>n, let P and S count the prime and semiprime left inputs, each with the same weight Λ(n−m), once per m. Squares count once. Then U=P+S and B=S−P. The choice c=1/4 is equivalent to 7P−S≥0. The estimates below are paper deductions. The exact issue theorem remains open.

## Signed pairs in the dense cofactor range

Use k=0, ℓ=1 of (7) in the prime probe, M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, good rows X/2≤r≤3X/5 with (r,n)≤M^o(1), and T=[9M/5,2M). Set D=n−ra, t∈T, t|D, (t,n)=1, z=D/t. Use the compact even mean-zero kernel ψ of radius θ<1/8 from (9), and F(x)=∫_{−∞}^x ψ. The support makes the interval [M−θt,2M+θt] shorter than t. A prime t has at most one lift a on a row. In fact every eligible composite t does too, since (r,t)=1 follows from t|n−ra and (n,t)=1. Also D<M² for large M, so at most one of the primes in T can occur for fixed a,r. [Original probe and complete-residue bound (8)](B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md) · [Physical kernel (9)](B012_TWO_SIDED_DIVISOR_SWITCH.md)

Put l=(M−a)/t, u=(2M−a)/t. The integrated log kernel is exactly log a [F(u)−F(l)]+∫_l^u ψ(s)log(1+ts/a)ds. The endpoint offsets x=a−A use A=M or 2M, with signs − and +. Multiply by μ(a)(1−1/t)[M log(t)/(t log M)−g₀ρ(aD)], where g₀=1/2+(1−log 2)/(2log M) and ρ(w)=(6/π²)∏_{p|w}p/(p+1). Keep this same mark on every extension below. The two ends do not overlap, F(0)=0, and the integrated remainder is separate. For a pair at a common row the exact equation is t₂z₂−t₁z₁=r(A₁−A₂+x−y).

For nonzero endpoint offsets and any bounded real sequence c_g, write c_g=Σ_{q|g}(μ*c)(q). The ordered sum with c_g at g=gcd(|x|,|y|) becomes a sum over q of products of two row sums restricted by q|x and q|y. This retains both orders, the diagonal and both choices of ends. At most O(M/q) nonzero offsets on an end are divisible by q≤O(M), with M^o(1) divisor lifts per offset. Hence the absolute cost from q>Q is O(M^{2+o(1)}X/Q). The analogous bound for g>Q follows by summing over common divisors. Nothing makes the unrestricted q=1 contribution small.

For a different test set Y=M^(1/6−ε), 0<ε<1/6. On unit t in T insert the nonnegative coefficient
     
    H_Y(t) = Σ_{p^j|t, p^j>Y} log(p)/log(t) = 1 − Σ_{d|t, d≤Y} Λ(d)/log(t).

This equals one on the genuine primes in T. Let P_r^(q) be the prime endpoint sum on q|x and C_r^(q) the sum over composite t=pb, b≥2, ordinary prime p>Y, with the same mark times log(p)/log(t). Each different prime label p counts. There is no identical integer a on the two legs: if a prime u∈T divides the same D as a distinct composite t∈T, then u does not divide t (<2u), so ut divides D, contrary to D<M². This holds even at different chosen ends.

Under Dirichlet ERH, for some κ,δ>0 depending on ε, uniformly for q≤M^κ, the row norm of P^(q)+C^(q) is O(M^(1−δ)√X). To see the short-divisor side of the identity, sum z≍X and d≤Y, with dz|D. Invert (t,n)=1 with a divisor v|n. Expand the density as in the proof of (8), giving masks j|a, j'|D with log-power total coefficients. The modulus of ar≡n is [z[d,v],j'] ≫X. In the complete-class proof of (8) additionally restrict a≡A mod q. After (a,modulus) and j|a are extracted, the extra congruence is either inconsistent or one class on the remaining variable modulo a divisor of q. Split by its gcd with that modulus, extract this gcd from the squarefree Möbius input and use character orthogonality on the resulting units. These operations cost at most q^O(1); Perron still permits row-dependent interval ends. Bounded variation in a of the smooth mark and integrated remainder costs powers of log M, since r/z=O(1), a,t≍M. Thus the short side costs q^O(1) M^(1/2+o(1))XY, below M√X by a power. Removing the large marked proper powers h=p^j>Y, j≥2, costs M^o(1)(M/√Y+√M) per good row: h|D has at most 1+(r,h)O(M/h) solutions, (r,h)≤(r,n) on a hit, and each hit has M^o(1) lifts t. Use Σ_{p^j>Y,j≥2, p^j≤2M}1/p^j ≪ log(M)/√Y. This proves the stated norm after decreasing κ. In particular each bounded gcd-weighted prime-prime endpoint pairing equals the negative of the corresponding prime-composite pairing up to O(M^(2−δ')X), by Cauchy, inversion above, and a sufficiently small power cut Q.

The second leg may also be required squarefree and free of primes ≤w, while retaining O_A(M²X/log^A M) error. First insert the same roughness mask on *all* the marked denominators including primes. Truncate its inclusion-exclusion at even K≈C_A log log M, w=M^(c_A/log log M), w^K≤M^(ε/4). The extra switched modulus is z[d,v,j₀] with j₀≤w^K, before combination with j'. This factor count fits the power saving. For roughness approximation the absolute remainder on each row, before signs, is at most a power of log M times M(Σ_{p≤w}1/p)^K/K!+w^K, increasing the multiplicative log factor on both terms. Each t has at most one a and H_Y≤1. Choose C_A large. In the bounded-gcd pairing apply this last error to the entire second leg against the O(M log M) absolute mass on the first, before decomposing c_g. This avoids paying a power of M for a logarithmic error. The truncated weights in the large-q tail are divisor-bounded. Finally remove nonsquarefree rough t by counting t divisible by p², p>w, at cost O((M/w+√M)log^O(1) M) per row. The residual is an actual common-row pairing of two distinct signed Möbius inputs, a prime t on one side and a squarefree t'=pb on the other with every prime of b>w. Its required sign or saving is unknown.

At n=2²² the full prime square with the integrated remainder was 137.51288, of which 0.29621 was the effect of the log remainder. The distinct ordered gcd groups 1, 2–7, ≥8 were +8.85239, −25.14022, +11.04009. With finite cut Y=3 the endpoint square alone was 137.2167; its mixed term −PC was +109.8863. At 2²⁰ the same mixed term was −30.9426. The short and proper-power corrections are material at these finite sizes. The offset diagnostic also inserts 1±μ(a) on identical squarefree prime-hit lists. The original physical parity ratios at the three offset targets were exactly +1 and −1 separately.

## An unconditional reduction on the full physical sum

Write Z=log n, J=𝔖(n)n/Z, where 𝔖(n)=2∏_{p>2}(1−1/(p−1)²)∏_{p|n,p>2}(p−1)/(p−2) for even n. Use A(m)=7 on the issue prime inputs, −1 on the issue semiprimes and zero elsewhere. The same calculation works with either nonnegative left indicator individually. Fix small η>0, β=1/2−η, γ=η^(3/2), Y=n^β, y=n^γ. Write v=n−m. Set

    K(y,Y)=Σ_{m, v>1, P⁻(v)>y} A(m) [log v−Σ_{d|v,d≤Y}Λ(d)],
    C(y,Y)=Σ_{m, v squarefree composite, P⁻(v)>y, P⁺(v)>Y} A(m) log P⁺(v).

The factor in brackets is nonnegative before the left sign. In C each reflected composite occurs just once, via v=bp with p=P⁺(v), b>1, (p,b)=1 and P⁺(b)<p. For fixed small η and all large even n, the following is a paper estimate, uniform in the target:

    (7P−S)/J = (7−log 2)e^(−γ_E)(1−β+γ)/γ − C(y,Y)/J
               + O(√η + exp(−c/√η)/γ) + o_η(1).                         (1)

Here γ_E is Euler's constant. All quoted O constants in the η-dependent displayed terms may be taken absolute for η sufficiently small. For separate prime and semiprime profiles replace 7−log 2 by 1 and log 2 respectively. The same estimates hold uniformly for γ between η^(3/2) and twice that value, and β between 1/2−2η and 1/2−η, in the sense of first fixing these exponents. A strict upper bound on C/J a fixed positive amount below the displayed main constant, with the errors made smaller than that amount, would give the large-target margin. The main constant has order 1/γ, while the needed slack is on the absolute J scale.

**Evaluation of K.** For a left profile, its cardinality is (a+o(1))n/Z with a=1 or log 2, by the prime number theorem and the ordinary integral over the smaller prime. The square contribution can be omitted from the entire physical test at cost O(√n log n). The left gcd mask changes the full bounded-log test by O(n^(2/3+o(1))), since every excluded left prime divisor of n exceeds n^(1/3). In the progression calculation use the two profiles without this mask, sieving the right argument at primes ≤y outside n. A right small prime dividing n would also divide the rough left input, which is impossible. For primes use Bombieri–Vinogradov. For the distinct semiprime profile use Liu, Park and Song, Theorem 3.2 with both prime intervals the same, both above n^(1/3), all ordinary primes, u=1. Endpoints at an exact prime cube affect O(n^(2/3)) entries before the test. Their result gives arbitrary logarithmic savings for the sum, up to any fixed exponent <1/2, of the largest reduced-class discrepancy from the actual reduced mass divided by φ(q). No GRH is needed. [Liu, Park and Song, §3](https://people.math.harvard.edu/~pspark/boundedgaps.pdf) · [Montgomery and Vaughan, §§20.2, 21.2–21.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Apply the upper and lower dimension-one sieve separately to the nonnegative counts. Use auxiliary level n^(η/2), s=η/(2γ), local density 1/(p−1) outside n, and product V_n(y) over these primes. Uniform sieve dimension follows from the Mertens product, skipping primes of n only improves the upper ratio. The fundamental lemma gives relative error O(exp(−c s)) for large s. For the unmarked part replace log v by Z: v<n/log⁴ n costs O(n/log³ n); elsewhere the log error is O(log log n) and the sieved count is O_η(J/Z). For the marked part remove right prime powers with exponent ≥2 and base >y at cost O((n/y+√n)log^O(1)n). A base ≤y is impossible on this support. Each ordinary marked prime y<p≤Y, p∤n has additional density 1/(p−1). The test moduli are dp≤n^(1/2−η/2) with d supported on the small sieve primes. A marked modulus has a unique distinguished large prime. Sieve coefficients have modulus ≤1; the factor log p costs at most Z in the discrepancy sum. Main terms may use the total left mass instead of its reduced mass: d only has primes <n^(1/3), and the missing left mass for p>n^(1/3) is O(n/p+1). After division by φ(dp) and multiplication by log p its sum over p,d is O(n^(2/3+o(1))). The sum of log p/(p−1) over the marked range is (β−γ)Z+O(1), using Mertens and the negligible effect of the omitted divisors of n. Finally V_n(y)=(1+o_η(1))e^(−γ_E)𝔖(n)/(γ Z), uniformly; the tail from p>y dividing n is negligible. These calculations give K/J=a e^(−γ_E)(1−β+γ)/γ+O(exp(−c/√η)/γ)+o_η(1).

**Multiple labels.** The identity Σ_{d|v}Λ(d)=log v supplies the mark. On primes v>Y the weight is exactly Λ(v). All omitted genuine primes or powers of base ≤Y contribute O((Y+√n)log^O(1)n). Nonsquarefree rough v cost O((n/y+√n)log^O(1)n), counting multiples of p² first. For the remaining v there are at most two prime labels >Y because 3β>1. When v=b p q, Y<p<q, fix b,p, with b≤n^(1−2β), P⁻(b)>y (allow b=1) and (bp,n)=1. The second prime q≤L=n/(bp), L≥Y, satisfies P⁻(n−bpq)>n^(1/3). An upper sieve on ordinary primes q, omitting ℓ|nbp, removes the single unit class q≡n/(bp) mod ℓ for each other ℓ≤n^(1/30). Bombieri–Vinogradov in q up to a fixed power <1/2 of L bounds the total errors uniformly in bp and the changing target class. Sifting to n^(1/30) leaves O(𝔖(n)L/Z²)+O_A(L/Z^A) primes. The upper sieve constant is absolute for β>0.4; factors of bp outside n change the local product by 1+o_η(1), since each exceeds y. Sum log p≤Z, Σ_{Y<p≤√n}1/p ≪ (1/2−β)+o(1), and Σ_{b≤n^(1−2β),rough}1/b ≪ 1+(1−2β)/γ by the Euler product. Thus the omitted second marks cost O(η(1+η/γ)J)+o_η(J), including both left profiles. This proves (1) on paper. The numerical replay accounts for the second mark and all the prime-power terms exactly before taking the asymptotic estimate.

**A stratum whose mass is determined.** Let γ₁=η^(3/2), γ₂=2γ₁, β₁=1/2−2η, β₂=1/2−η. Take the signed four-corner difference of C(n^γ,n^β) in (1). The full target 7P−S cancels. The remaining single count is over squarefree composite v with n^γ₁<P⁻(v)≤n^γ₂ and n^β₁<P⁺(v)≤n^β₂, weighted by log P⁺(v). On each of the two physical left profiles its mass divided by J is

    a e^(−γ_E)(β₂−β₁)(1/γ₁−1/γ₂)
       + O(√η + exp(−c/√η)/γ₁) + o_η(1).                              (2)

The main term is of order 1/√η with an absolute relative O(η) error as η tends to zero after n tends to infinity. Thus the actual semiprime-to-prime ratio in this reflected composite stratum is log 2+O(η)+o_η(1) at every sufficiently large even center. The prime and semiprime strata here refer to the *left* input. The reflected weight is supported on composites and differs from Λ. The direct and the largest-prime-first enumerations at 65536 both gave prime mass 296.99405, semiprime mass 138.69817 for thresholds (3,13], (17,53]. The original and the stratum-restricted parity controls use the same positive mark for both of their signed and unsigned counts and attain +1 and −1. The genuine premise used in (1) is that the same reflected Λ contributes exactly the prime and proper-power parts of the divisor identity.

Differences of thresholds leave the additive constant 7P−S undetermined. In particular, (2) cannot anchor (1) where C is zero: forcing the least and the largest factor cuts to rule out every composite requires much larger thresholds than the simultaneous distribution budget n^(1/2−η/2) above. A pointwise one-sided estimate on the surviving largest-prime sum is open.

## Removing the prime on the left as well

There is a second use of distribution in progressions. It applies to the exact, **single** largest-prime weight C₀(v)=log P⁺(v) on the squarefree composite support in C(y,Y), zero elsewhere, with (v,n)=1. It gives an unconditional paper reduction of (1) to a correlation with two composite inputs. Fix 0<δ<1/12, put D=⌊n^(1/2−δ)⌋, and on left units define

    H_D(m)=Σ_{d|m, d≤D} μ(d),
    H(m)=μ²(m) 1_{P⁻(m)>w} H_D(m),    w=n^(cδ/log log n).

Here c>0 is a sufficiently small absolute constant, fixed below. All sums continue to have 1<m<n. Denote the two original left indicators by I_P,I_S and put k=e^(−γ_E)(1−β+γ)/γ. Then

    (7P−S)/J = (7−log 2)k + J⁻¹ Σ_m [7(H(m)−I_P(m))+I_S(m)] C₀(n−m)
                 + O(√η + exp(−c₁/√η)/γ) + o_{η,δ}(1).                 (3)

For m>max(D,n^(1/3)), H−I_P vanishes on every prime. The small range costs O(n^(1/2+o(1))) and can be dropped. Squares in I_S count once. For m>D² any negative row in (3) needs a squarefree m with at least three distinct primes, least factor >w, largest factor <m/D ≤ n/D, and at least two primes ≤D whose full product exceeds D. Indeed if the product of the small primes is ≤D then every subset of them occurs and their alternating sum is zero, or one if the set is empty. If the largest prime is ≥m/D then all divisors of its complementary factor occur and cancel (the large prime is >D when m>D²). A semiprime m>D² has at most one small prime. The entire omitted range through D² costs O(n^(1−2δ+o(1))) at this fixed δ. Positive semiprime terms, including I_S when H=0, are retained in (3).

**Orthogonality used in (3).** Uniformly in the even target at fixed exponents, Σ H(m)C₀(n−m)=o(J). In fact the claim for H_D alone already follows by Bombieri–Vinogradov for the right weight. A squarefree rough v has at most 1/γ prime factors. For each factor count r≥2, the condition P⁺(v)>n^t is the difference of two squarefree r-fold product indicators, with all prime factors in (y,n] or all in (y,n^t]. The identity log P⁺/Z times the large-factor indicator equals β times that indicator at t=β plus its integral over β≤t≤1. Apply Theorem 3.2 separately to these indicators. Its error is uniform in the prime intervals. The theorem's main term uses the reduced mass at its modulus. A divisor of n above y removes O(n^(1−γ+o(1))) entries, and may be omitted in this calculation before reimposing the unit mask. This also holds with a divisor-bounded multiplier in the left variable. [Liu, Park and Song, Theorem 3.2](https://people.math.harvard.edu/~pspark/boundedgaps.pdf)

Here are details for the masks in H. For each auxiliary l|m, (l,n)=1, l≤n^(δ/2), expand d≤D. The modulus is [d,l]≤n^(1/2−δ/2). Split d=u t, u|rad(l), (t,nl)=1. The principal coefficient, after replacing reduced C₀ mass by total C₀ mass, is

    1/φ(l) Σ_{u|rad(l)} μ(u) Σ_{t≤D/u,(t,nl)=1} μ(t)/φ(t).

The inner sum is O_A(log^(−A)n) uniformly in u,l. To verify this from the ordinary prime number theorem with the classical zero-free region, divide its Euler product by that of μ(t)/t. For p∤nl the resulting coefficient at p^j is −1/[p^j(p−1)], for p|nl it is p^(−j). The product of absolute coefficients weighted by t^(1/log log n) is bounded by log^O(1)n. For p|nl split at log² n and use nl≤n^O(1). Truncating this quotient convolution at (D/u)^(1/2) has error smaller than any inverse log power; on the rest use Σ_{a≤x}μ(a)/a≪_A log^(−A)x. This proves the coefficient estimate. Reduced-to-total replacement costs O(n^(1−γ+o(1))) across all moduli even with divisor-bounded multiplicities: missing v have a prime p>y dividing the modulus, and the main-term weight 1/φ(q) contributes another factor O(n^o(1)/p) on summing over q divisible by p. The extra factor Z from log P⁺ is harmless.

Impose squarefreeness by Σ_{s²|m,s≤n^(δ/16)}μ(s). The omitted square-divisor multiples cost O(n^(1−δ/16+o(1))) in the weighted sum. Impose roughness by inclusion-exclusion through even K=⌊C log log n⌋ rounded to an even integer, w^K≤n^(δ/8). Its absolute pointwise error is bounded by the number of K-element subsets of the small prime divisors. The sum of these errors over m≤n is at most n(Σ_{p≤w}1/p)^K/K!, which saves any prescribed power of log n for a sufficiently large fixed C. Multiplying by divisor weights still saves any fixed number of log powers: the error is ≤τ(m), and the range τ(m)>log^B n is bounded by an ordinary fixed divisor moment with B chosen first. Then choose c small enough. The combined extra divisor l=[s²,j] is ≤n^(δ/4), and all its multiplicities, and those of [l,d], are bounded by fixed powers of the divisor function. Summing the principal coefficient costs at most another fixed power of log n. The same divisor weights are allowed in the discrepancy sum by Cauchy and the individual trivial O(n log^O(1)n/q) bound. This proves orthogonality including both masks. Subtracting the original signed C in (1) and adding 7 times this negligible quantity gives (3).

**Why the positive terms are necessary.** Write H⁻=max(−H,0). Orthogonality and H=1 on the bulk prime inputs imply

    Σ H⁻(m) C₀(n−m) ≥ Σ I_P(m) C₀(n−m) − o(J)
                      ≥ [k−O(1)−O(√η+exp(−c₁/√η)/γ)]J − o_{η,δ}(J).

For the second line use the prime-only version of (1) and P≪J, the elementary upper sieve on the two prime arguments; proper powers cost O(√n log² n). I_S vanishes at every negative bulk row of H. Hence for small fixed η, seven times the negative mass alone exceeds the positive principal allowance (7−log 2)kJ at **every sufficiently large even target**, since k grows like 1/γ. Keeping that mass and discarding all positive composite rows cannot prove (3). This obstruction uses the true coefficients, the ordinary Dirichlet convolution identity, and distribution of the squarefree marked products. Replacing the physical coefficient with a plus control invalidates those input identities.

**The part with all left factors above a fixed power.** Fix σ>0 and then take δ small compared with σ and γ. On m with P⁻(m)>n^σ one may replace H_D by H at the exact divisor cutoff √m (keeping the squarefree mask) in the paired sum, with error O_{σ,γ}(δ J)+o_{η,δ,σ}(J). First omit m≤n/log⁴n, where |H_D|≤2^(1/σ) on this range and C₀≤Z. Else a changed divisor d lies between n^(1/2−δ) and √n for large n. Write m=d j. Both d,j are n^σ-rough, and n−dj is y-rough. Fix unit d and apply an upper sieve in j≤n/d to the two linear forms j,n−dj using primes up to n^min(σ,γ,1/100). The joint count is O_{σ,γ}(𝔖(n)n/(dZ²)); the extra local factor over p|d, p∤n is bounded since P⁻(d)>n^σ. The reciprocal sum of these rough d in the indicated log interval is O_σ(δ)+o_σ(1) by the elementary one-dimensional upper sieve and partial summation (or a dyadic covering). Multiplication by the maximum right weight Z gives the error. This argument sums actual divisor occurrences and permits ignoring signs only in this narrow band.

For squarefree composite m with an even number of primes, complementary divisors have the same Möbius sign, so H_{√m}(m)=0 exactly. For a squarefree triple it equals −2 if all three primes are below √m and zero otherwise. In the latter case the two smaller primes and their product are all below √m. Thus on P⁻(m)>n^(1/5) the only negative H contribution remaining to this accuracy is −2 on triples with P⁺(m)<√m. The possible four-prime rows cancel, while the original I_S term is still positive. The other left range w<P⁻(m)≤n^(1/5) needs a signed estimate. For it, taking its unique least prime p and writing m=pa gives the exact difference H_D(pa)=Σ_{d|a, D/p<d≤D} μ(d) on squarefree m. A next target is its joint sum with the balanced triples and C₀ on the reflected side, preserving this actual divisor multiplicity. Bounding all negative triple and multifactor rows alone has the obstruction above.

At n=65536, D=79, w=3, y=5, Y=47, the direct signed C was 60102.020 and 7ΣHC₀ was 38305.056. The signed composite correction in (3), before neglecting 7ΣHC₀, was −21796.964. Of its negative rows above D² there were 563 triples and 37 four-prime inputs. The replay uses the actual finite correction and does not assume asymptotic orthogonality at this size.

**A fixed positive power on the left.** For the sufficient criterion with any prescribed absolute slack one can replace w in (3) by n^σ for a sufficiently small *fixed* σ>0, at the cost of that slack times J. First fix η,δ. For the raw H_D restrict d to n^σ-rough divisors, (d,n)=1. Sieve the remaining condition P⁻(m)>n^σ in the progression m≡0 mod d with auxiliary level n^(δ/2) using the same distribution theorem on C₀. All small sieve primes are coprime to d. The reduced-class factors at p∤n are 1/(p−1); at p|n the physical units have already been imposed. For primes above the right roughness threshold y, the correction from using the reduced-to-total right mass summed over the moduli is O(n^(1−γ+o(1))) as before. The right total is O(n/γ) by the upper bound on rough integers and the maximum log weight. Apply the upper and lower sieve separately for the two signs of μ(d), now summing 1/φ(d) only over the rough divisors, ≪1/σ. The signed principal d-sum tends to ρ((1/2−δ)/σ), with ρ Dickman's function. Indeed 1/φ(d) can be replaced by 1/d at o_σ(1) cost, then the prime number theorem gives the alternating simplex sum with j prime exponents ≥1 scaled by σ, total ≤(1/2−δ)/σ, and unordered factor 1/j!. Its derivative satisfies uρ'(u)=−ρ(u−1) with ρ=1 through u=1. Dropping squareful rough m costs O(n^(1−σ+o(1))). The resulting absolute allowance for Σ HC₀/J is

    O(ρ((1/2−δ)/σ)/(γσ) + exp(−c₂δ/σ)/(γσ²)) + o_{η,δ,σ}(1).

This tends to zero as σ decreases after η,δ are fixed. Thus in (3) one can work exclusively with squarefree left factors all larger than a fixed power at the cost of an arbitrarily small additive allowance. The choice σ≪δ for this argument matters: the separate bound for replacing D by √m has a constant depending on its *lower factor threshold*. It can be used above the fixed one-fifth power by choosing δ small there first. Extending that replacement simultaneously to the new smallest σ by the same bound has no justification.

A preprint on unrestricted sums of two semiprimes does not supply the needed correlation. For an ordinary bounded smooth weight the count in its (1) is at most a constant times the number of semiprimes up to N, which is o(N) by the prime number theorem. This conflicts with the asserted uniform positive order-N main term for that normalization. The pointwise estimate here also requires specified factor intervals and signed multiplicities. [Caraccioli Abrego, (1) and Theorem 1](https://www.preprints.org/manuscript/202510.2442/v1/download)

## A one-sided bound through the one-seventh power

One can bound the adverse high-least-factor rows with a positive coefficient left over. The last paragraph gives the centered estimate with the coefficient needed on the absolute J scale. Use the prime-only form of (3). For each desired small error first take η small, then δ small relative to γ and the *fixed* threshold 1/7 in the exact square-root comparison above, then σ small for the positive-power left mask. Take n sufficiently large in terms of all three. The total additive error may be made ≤εJ. Put u=n^(1/7). On the bulk with P⁻(m)>u there are at most six primes. Use squarefreeness and the divisor cutoff √m for H. The even counts cancel. On primes H−I_P=0. Triples contribute −2 precisely when all three factors are <√m. For five primes every single factor is <√m: its four complementary factors exceed n^(4/7). If b is the number of two-factor products above √m, complementing those pairs to triples gives H_{√m}=6−2b. Any two such heavy pairs meet. A family of pairwise intersecting two-element sets is either a star or contained in a triangle, so b≤4 and a negative value requires a four-edge star. Its center p is the largest prime, and p times the smallest other prime exceeds √m. The product of the four inequalities gives p³>m. In the bulk m≥n/log⁴n, this implies p>n^(8/25) for large n. The negative contribution is again just −2. The finite pair n=18067576, m=17967521, v=100055 realizes this star, so deleting all five-prime rows on an assumed nonnegative sign would be wrong.

Use two nonnegative upper indicators: squarefree triples whose factors all lie in (n^(1/7),√n], and squarefree five-prime products whose factors exceed n^(1/7), one exceeding n^(8/25). At most one prime in the latter can exceed this extra threshold. Each indicator obeys the required progression theorem with any logarithmic saving. Since C₀ is bounded pointwise by the nonnegative marked weight in K, its correlation with either indicator is bounded above by (t k + O(exp(−c/√η)/γ)+o_η(1))J, where t n/Z is that profile's leading natural mass. This follows by precisely the same nonnegative sieve and marked-modulus calculation as for K. The kernels and their natural masses are independent of η here.

For triples the leading mass t₃ is the integral of 1/(6xyz) in dx dy over 1/7≤x,y,z≤1/2, x+y+z=1. This follows by the prime number theorem in the three-factor count, integrating the last prime up to n divided by the product of the first two. For five primes, label the unique large one a=1−Σxᵢ. The four others are unordered. Their simplex has xᵢ≥1/7 and Σxᵢ≤1−8/25, so

    t₅ ≤ (25/8) 7⁴ (19/175)⁴ / (4!)² < 0.001811.

For a rational upper bound on t₃ take a grid of mesh 1/L, L=2800. For each square whose lower corner is (i/L,j/L) and that can intersect the domain, use the cell upper contribution L/(6ij max(L/7,L−i−j−2)), rounded up in units 10^(−12). The integer sum is 490400702013 in those units. The exact loop and a finite star are reproduced below. Hence κ=1−2(t₃+t₅) is greater than 0.0155 using the upper indicators. The conservative constant 0.0155 can be used directly without evaluating either integral further.

Define the true remaining sum R by the following conditions: m=p d j, m>D², P⁻(m)=p in (n^σ,u], m squarefree, (m,n)=1, D/p<d≤D, d|m/p, v=n−m as in C₀. Use one contribution μ(d) log P⁺(v) per such divisor of m/p, including both signs. There is no new right weight in either original issue mass; C₀ enters only this comparison. By (3) for the prime profile and the upper bounds just proved, for the ordered choice of fixed parameters,

    P(n) ≥ 0.0155 k J + R(n) − ε J.                                      (4)

The true asymptotic coefficient allowance is at least 1−2(t₃+t₅); 0.0155 is a deliberately rounded lower bound. In (4) the high positive terms can be dropped, because the negative terms in that region have already been bounded on the actual reflected support. In contrast, dropping positive terms throughout the entire composite sum fails by the earlier lower bound for H⁻. The identity for R follows by extracting the unique least prime p in H_D(m). On m>D² with p≤u<D, any two-prime m gives H_D=0. Individual divisor terms in the expansion may still cancel on composites with a large prime; retaining all of them is valid.

The elementary two-linear-form upper sieve gives S≤C J with an absolute constant C, since a contributing left semiprime is n^(1/3)-rough and the right argument is a prime or a proper power. Any fixed positive lower bound P≥bJ/2 would therefore give c=b/(C+b/2)>0 for large targets, followed by a required checked finite bridge. A lower bound for R using the rounded number in (4) would spend part of the leading coefficient on the scale kJ. Below is the correction when testing an estimate on the smaller scale J.

In a divisor-first traversal, write the inner cofactor as j'=m/d. Require (j',d)=1, j',d squarefree, and max(n^σ,D/d)<P⁻(j')≤n^(1/7), P⁻(j')<P⁻(d). This picks out the same least p and every ordered divisor occurrence. At 1000038, D=241, w=3 used in place of n^σ, y=5, Y=199, both traversals gave 14174 occurrences. The negative and positive subtotals at p=5 were −68252.653 and +9129.196; at p=7 they were −39012.751 and +702.208. The ordinary controls on the full issue support remained +1 and −1. For the remaining analytic estimate the modulus pd ranges through (D,pD]. Once pd passes the distribution range, counting v merely as a generic reduced residue loses the sign μ(d). The complementary divisor j=m/(pd) has sign μ(j)=μ(m/p)μ(d); if d and j both lie in (D/p,D], opposite orientations cancel for even ω(m). Otherwise the unmatched orientation has j>D since m>D². This splits off a specific signed correlation to test next without assuming cancellation on unpaired divisors.

**Calibration on the J scale.** For the one-seventh cut, use the true angular integrals. Define T₋(m)=2 on the balanced triples and on the genuine negative five-prime stars above the cut, zero elsewhere. Define T₊(m)=max(6−2b,0) on the five-prime part and zero elsewhere. Here b counts the heavy pairs at the exact cutoff √m. On composite left inputs above the cut this gives H_{√m}=T₊−T₋. Write t₋ for the leading cardinality coefficient of T₋ in units n/Z. It is twice the actual sum of the two negative shape integrals; it satisfies 1−t₋>0.015578 by the upper indicators. Applying the prime-mark calculation to the negative profile gives

    P/J = (1−t₋)k + (R + Σ T₊ C₀)/J + (Σ T₋ Λ)/J + error,               (5)

with total absolute error at most ε for the successive choices of parameters above. Each product in a sum is evaluated at m,n−m with the original units. To see this, apply the prime-only derivation to H−I_P and use (1) for T₋ in place of the left profile, separating its actual reflected prime/power contribution. The duplicate-label upper bound applies since all its inputs are rough above n^(1/7) and have weight at most 2. For the distribution theorem, partition the ordered log-prime factors into fixed meshes, using inside/outside boxes for each linear shape inequality. The boundaries have zero simplex measure. Each disjoint box has the prescribed prime-product distribution. The upper envelopes for their difference can be tested against K≥C₀. For the Λ term in this step one may instead use the identity K=Λ+C₀ plus the same globally bounded power and duplicate errors, or use boxes only for K and keep T₋Λ exact. On m≥n/log⁴n all log m/log n cutoffs approach their angular limits uniformly. Choose each mesh sufficiently fine *after* η is fixed, so its effect is small on the J scale. This uses no distribution assertion about an individual reflected prime in a prescribed box.

In particular it is sufficient to bound (R+Σ T₊ C₀)/J below by −(1−t₋)k plus a fixed positive margin. The term Σ T₋Λ is favorable. Conversely P≪J, T₊C₀≥0 and T₋Λ≥0 in (5) show why the rounded 0.0155 in (4) must not be used as a conjectural sharp coefficient for R alone: R/J≤−(1−t₋)k+O(1), and the difference between 1−t₋ and 0.0155 times k grows without bound as η decreases. Even an arbitrarily small *fixed* rounding of the coefficient can fail on this scale.

There is a simpler option that removes the entire high-least-factor range. Use u=n^(1/5) instead. There are no five-prime inputs and the only high negative rows are balanced triples. Let

    t = (1/6)∫ dx dy/[xy(1−x−y)],  with x,y,1−x−y ∈ [1/5,1/2].
    a = 1−2t.

The domain has area 13/200, and xyz≥(1/5)(3/10)(1/2)=3/100 on it by concavity of log(xyz) and its vertex values. Hence t≤13/36 and a≥5/18. Use the exact integral for a. With R₅ the same signed divisor sum as R using this larger cutoff, and T the actual balanced-triple indicator, the analogue of (5) reads

    P/J = a k + R₅/J + 2 Σ T(m)Λ(n−m)/J + error,     |error|≤ε.        (6)

Thus the single uniform signed estimate R₅/J ≥ −a k+b with one fixed b>ε would suffice, without needing any favorable lower bound for a separate five-prime profile. This is an estimate at every center; it is still open. Both (5) and (6) use the genuine shared Λ at the physical inputs. For the plus control the original prime-left mass vanishes identically, and neither prime-mark replacement applies.

## A part of the surviving divisor band above the square-root level

There is an unconditional estimate for a specified part of R₅ that keeps the *entire* right weight C₀. Fix η sufficiently small, γ=η^(3/2), τ=γ/10, δ<τ/10, and choose the left roughness σ<τ/2 as above. Use n^(τ/2)<p≤n^τ, D/p<d≤D, P⁻(d)>p, d squarefree, (pd,n)=1. Impose the extra condition that every prime of q=pd is ≤n^(1/250). One can further restrict these pairs arbitrarily, for example to q>√n. Let R_sel denote their signed sum with the actual free cofactor j and actual single largest prime on the right. With M_C=Σ_{1<v<n,(v,n)=1} C₀(v) and V_n(p)=∏_{ℓ<p, ℓ∤n}(1−1/(ℓ−1)), on paper

    R_sel = M_C Σ_{p,d selected} μ(d) V_n(p)/φ(pd)
          + O(J (γτ)^(-1) exp(−c/√η)) + o_{η,δ}(J).                    (7)

The pair sum retains its signs. The auxiliary right mass M_C in (7) is a one-variable ordinary total. Endpoint inclusions at p make an o(1) relative difference in the displayed sieve product. The condition on q allows d with many factors; it excludes, for example, d equal to a prime near D. This estimate evaluates a sector with moduli beyond the usual distribution level. The other q and p in (6) still need a signed bound. [Polymath, Definitions 2.1–2.6, Theorem 2.4(i), Theorem 2.8(iv)](https://msp.org/ant/2014/8-9/ant-v8-n9-p03-p.pdf)

Here is the use of the extra factorization and the corrections. Since p is the least prime, the free cofactor j in m=pdj has no prime below p. The bulk conditions (j,pd)=1 and squarefreeness can be restored at O(n^(1−τ/2+o(1))) cost: any violation after the rough sieve involves a square of a prime ≥n^(τ/2). Each physical m has at most divisor-bounded multiplicity through all tests. The parts m≤D² and v<n/log^C n are negligible for a sufficiently large C (on the true left support the multiplicity is bounded in terms of τ). Work dyadically in the remaining v≍x. All x are n divided by at most a fixed log power.

1. Use the exact marked identity to write C₀ as the rough log-minus-short-divisor weight G in K, minus the physical Λ, minus the extra large prime label, up to the squareful and small-argument corrections. Before any analytic estimates these corrections have the signs in the finite replay. Over actual occurrences the corrections cost o_{η,δ}(J) since right nonsquarefree rough v have a square divisor above y² and right omitted prime powers or small bases contribute a power saving. The same bound holds in ordinary totals after multiplying by the divisor-weighted sum of reciprocal moduli. Retaining the extra large label is important here; a previous unweighted bound for duplicates cannot simply be multiplied by the worst number of signed left occurrences.
2. For G open the short prime mark e≤Y, after replacing its powers with the just-accounted negligible terms. Given q, v≡n mod q. Exclude v≡0 mod ℓ for ℓ≤y and exclude j=(n−v)/q≡0 mod ℓ for ℓ<p. At ℓ∤nq below p these are two distinct forbidden classes. At ℓ|n below p they coincide, and the primes of q do not divide v. The possible shared ℓ=p can be handled by omitting it from the j sieve and restoring squarefreeness. Use a single dimension-two fundamental lemma on this residue system, with auxiliary level n^(η/4). Its relative error is O(exp(−cη/γ)); the model product is the ordinary right rough density times (q/φ(q))V_n(p), up to 1+O(n^(−γ+o(1))) for factors of q above y. A right mark y<e≤Y with e|q is impossible; removing these from its main sum costs O(n^(−γ+o(1))). The combined CRT remainders over q,e and the auxiliary sieve moduli are O(n^(1−η+τ+η/4+o(1))). Indeed each local divisor test has at most two classes per prime, marked moduli have divisor-bounded multiplicity, and counting an integer interval in one CRT class has error O(1). Treat the positive log and subtracted marks separately. Replacing log v by log n for v in bulk costs o_{η,δ}(J) using the sieved count. Applying the ordinary one-variable calculation to G as well gives its principal term in the form M_G Σμ(d)V_n(p)/φ(q) with the same allowed sieve error.
3. For the genuine prime Λ apply the Polymath prime-distribution theorem to the left sieve modulus ql, l|∏_{ℓ<p,ℓ∤n}ℓ, l≤n^(η/4). This modulus is squarefree, consists of primes ≤n^(1/250), and is ≤n^(1/2+τ+η/4). Use the theorem at ϖ=Δ=1/200, so 600ϖ+180Δ<7. Smooth squarefree moduli satisfy its fourfold dense divisibility at x^Δ, including at the dyadic x used here; the strict exponent margins absorb log factors. The compatible residue class for all these moduli is n, primitive on the product of primes outside n. Arbitrary log savings still hold with the divisor multiplicities by Cauchy using the trivial individual progression count. The left sieve has relative error O(exp(−cη/τ)) and main factor V_n(p). This gives the same principal expression with the ordinary prime mass.
4. For the extra mark write v=buv' with u,v' distinct primes >Y, b squarefree and y-rough, b≤n^(2η). Its weight is log min(u,v'). Use one half of the ordered two-prime representation. The minimum log equals log Y plus the integral of the two indicators u,v'>s over Y<s≤√n against ds/s. Thus each fixed s gives a convolution of the prime input v' with the input bu, whose two scales are n^(1/2+O(η)) in the bulk. The coprimality exceptions are square divisors already accounted for; repeated large primes in these products likewise have power-saving physical and principal cost. On dyadic boxes the smaller factor has the Siegel–Walfisz property whichever orientation applies. For bu fix b≤n^(2η) and apply Siegel–Walfisz to u, with the usual coprime masks; deletions of prime divisors of an auxiliary integer r cost at most its divisor-function allowance. The condition on b is independent of u,v', since b<Y. Sharp product endpoints can be bracketed by factor boxes of relative width log^(−B)n; the boundary intervals in v cost O_{η,τ}(n log^(1−B)n) in true sums and negligible reciprocal-modulus-weighted mass in the principal totals. At the averaged discrepancy stage boundary progressions also sum to this order times log powers by counting divisors of n−v, or by Cauchy with a fixed divisor moment after increasing B. The number of boxes is a fixed log power, including boxes cutting the two prime intervals. The Polymath Type II theorem with the same ϖ,Δ applies: 68ϖ+14Δ<1, the shorter scale lies between x^(1/2−2ϖ−c) and a constant times √x, and the moduli are smooth as before. It gives the principal expression with M_extra rather than discarding this entire term.
5. Subtract the three principal terms; their ordinary totals recover M_C up to the negligible corrections. Replacing reduced mass at a modulus by ordinary mass for the prime and the duplicate term is harmless after division by φ(ql): the prime divisors actually present on the right exceed y apart from the small genuine primes, and summing over affected moduli gains another reciprocal prime factor. Finally Σ_{p,d}V_n(p)/φ(pd)≪𝔖(n)/(τ log n): the p reciprocal sum on this interval is O(1), and Σ_{D/p<d≤D,P⁻(d)>p}1/d≪1 by the upper sieve on dyadic intervals, since the log width is log p. All involved ordinary positive masses are O(n/γ). These give the absolute errors in (7) and justify applying it to either sign of μ(d). The signed total in (6), including its complementary moduli, has not been evaluated.

At finite thresholds the direct test reconstructs the whole largest-prime weight on each selected q from G, Λ, duplicate labels and the finite repairs before summing signs. The smoothness bound in that test is enlarged to get actual occurrences on both sides of √n. The test does not assert a finite numerical error estimate for (7).

## Complementary orientations and bounded factor counts

For every true low term put e=m/(pd). Since m>D² and d≤D, e>D/p. If e≤D its reverse occurs in the same least-prime band. The signs are related by μ(e)=μ(m/p)μ(d), and d=e is impossible in this bulk since m is squarefree. Opposite signs cancel exactly. Otherwise e>D and the unpaired modulus satisfies D<pd<m/D≤n/D, regardless of the size of p. Also p=P⁻(pd), so q=pd uniquely determines p and d. At n=1000038, D=641, w=2, y=5, Y=113, using the fifth-power cut, 2324 ordered opposite-sign orientations canceled exactly. The two-prime negative pairs contributed −40046.033, the positive pairs +1519.941, and the unpaired rows −18428.524. The direct/reverse loop checked the full total −56954.616 independently. In the separate smooth-modulus replay at that n, 112 true divisor occurrences with q>√n gave +895.734 on the enlarged finite smoothness range, and restoring the duplicate and power terms recovered the exact selected sum.

A fixed bound r₀ on the number of left prime factors permits a better estimate on the difference between D and the exact cutoff √m. It also removes small least primes from this bounded-factor part, even if their pd are outside (7). More precisely, take σ=δ²γ², with δ sufficiently small at fixed η, and fix r₀≥3. On squarefree m with 2≤ω(m)≤r₀ and all factors >n^σ, the total absolute error against C₀ from changing D to √m in H_D is

    O_{r₀}(J k δ (1+log(1/σ))^(r₀−2)) + o_{η,δ,r₀}(J).              (8)

For the new cutoff all even-factor rows vanish exactly. Among the odd-factor rows with least prime ≤n^λ, 0<λ<1/12, the absolute sum even with the divisors counted before cancellation is

    O_{r₀}(J k λ (1+log(1/λ))^(r₀−3)) + o_{η,δ,λ,r₀}(J).             (9)

For clarity the constants in the main allowances also absorb the relative fundamental-lemma error of the positive proxy. The small factor choices in the earlier fixed-power mask remain valid with this σ. Thus, after η and the finite r₀ are fixed, λ and δ can be chosen to make both costs arbitrarily small on the J scale.

To verify the bounds, use C₀≤G on the actual right support and the positive profile estimate in K. The profile on the left now counts the multiplicity of its marked divisors, bounded by 2^r₀. For fixed σ, the interval-restricted prime-product theorem applies on a mesh to every assignment of up to r₀ prime factors, including the marked subset. The reduced-mass corrections use the smallest possible factor n^σ in place of the cube root; they still save a power at fixed σ. All shape-boundary cells have arbitrarily small mass as the mesh is refined after the parameters are fixed. The mean upper bound is proportional to the natural angular mass of the positive profile, including its fundamental-lemma relative error. Endpoints m≤n/log^C n can be removed with a bounded left multiplier.

At total exponent u between 1/3 and 2/3, the j-prime density with each exponent at least x is O_j((1+log(1/x))^(j−1)). Indeed one exponent is ≥u/j; integrate over the others with measure dt/t, and use the largest exponent as the last variable. For (8), a crossed divisor has total exponent within O(δ) of 1/2 in the bulk. Multiply the densities for its i factors and the complementary r−i factors and integrate over that interval; the exponents on the log loss add to r−2. For (9), mark the unique least prime of log proportion x and extract it. Each counted divisor of the other factors has total exponent between 1/2−x and 1/2 in the limiting bulk, and its complement has total exponent between 1/2−x and 1/2 as well. For each split into i and r−1−i factors the two densities cost O_r((1+log(1/x))^(r−3)). The strip length x cancels the factor 1/x from the least prime's measure. Integrate from zero to λ for an upper bound. This calculation retains the two ordered orientations and needs no sign assumption at a single modulus. It gives no uniform bound when r₀ grows with 1/σ.

One remaining arithmetic case in (6) is a matched pair with μ(d)=μ(e)=−1 and neither q=pd nor pe in the available smooth-modulus estimate, together with its positive partners and the unpaired band. For each such pair compare the largest prime of d and of e with the product of their smaller prime factors. If each side has a large prime, write d=d₀s, e=e₀t with s,t the respective largest primes. The true reflection is n−p d₀e₀st, with both factor-order and physical interval constraints. A next estimate should sum the actual signs μ(d₀)μ(s) and their reversed-orientation partners before bounding that reflected single-largest-prime weight. Estimates (8)–(9) cover only fixed factor counts and small log bands, and (7) covers only the specified pd.

## Reproducible finite checks

Run these Python blocks independently from the repository root. Each block uses only the standard library and the existing repository arithmetic routines. The checks assert finite identities. All asymptotic estimates above are paper arguments.

### offset_squares.py

```python
"""Expand the actual common-row square by endpoint offsets, retaining all three marks."""
import sys
from functools import lru_cache
from math import comb,gcd,log,pi,prod
from collections import defaultdict
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n):
    M=iroot(n**3,5); X=n//(4*M); sp=least_factors(n)
    gamma=1/64;delta=1/20;theta=2*gamma+delta
    @lru_cache(None)
    def fac(x):
        if x==1:return ()
        return (sp[x],)+fac(x//sp[x])
    def base(x,k):
        x=x/gamma
        if x<=-2:return 0.
        if x>=2:return float(k==4)
        return sum((-1)**i*comb(4,i)*max(0.,x+2-i)**k for i in range(5))/((6*gamma) if k==3 else 24)
    def kern(x,k):return (base(x,k)-.5*base(x-delta,k)-.5*base(x+delta,k))/2
    cuts=sorted({s+j*gamma for s in (-delta,0.,delta) for j in range(-2,3)})
    primes=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and n%t]
    @lru_cache(None)
    def divs(v):
        return [d for d in range(1,1+v) if v%d==0]
    def mu(x):
        f=fac(x)
        return (-1)**len(f) if len(f)==len(set(f)) else 0
    models=[defaultdict(float) for _ in range(3)]
    for r in range((X+1)//2,3*X//5+1):
        edges=[];rem=[0.]*3; allsum=[0.]*3
        for t in primes:
            a0=n*pow(r,-1,t)%t
            for a in (a0,a0+t,a0+2*t):
                if not M-theta*t<=a<=2*M+theta*t or not mu(a):continue
                z=(n-r*a)//t
                rho=6/pi**2*prod(p/(p+1) for p in set(fac(a)+fac(z)))*t/(t+1)
                w=(1-1/t)*(log(t)*M/(t*log(M))-(.5+(1-log(2))/(2*log(M)))*rho)
                l=(M-a)/t;h=(2*M-a)/t
                split=-kern(l,4)+kern(h,4)
                rest=0.
                for v,u in zip(cuts,cuts[1:]):
                    v=max(l,v);u=min(h,u)
                    if v>=u:continue
                    for i in range(5):
                        b=v+(u-v)*i/4
                        rest+=(u-v)/12*(1 if i in (0,4) else 4 if i%2 else 2)*kern(b,3)*log(1+t*b/a)
                signs=(mu(a),1+mu(a),1-mu(a))
                for i,m in enumerate(signs):
                    rem[i]+=m*w*rest;allsum[i]+=m*w*(rest+log(a)*split)
                if abs(split)<1e-12:continue
                A=M if abs(l)<theta else 2*M;x=a-A
                assert x and (n-r*A-r*x)==t*z
                edges.append((A,x,t,z,[m*w*log(a)*split for m in signs]))
        for i,stats in enumerate(models):
            sig=sum(e[-1][i] for e in edges)
            assert abs(sig+rem[i]-allsum[i])<1e-7
            stats['total']+=allsum[i]**2
            stats['log correction']+=2*sig*rem[i]+rem[i]**2
            accum=defaultdict(float); divsum=defaultdict(float)
            for i1,(A,x,t,z,vv) in enumerate(edges):
                for d in divs(abs(x)):divsum[d]+=vv[i]
                for i2,(C,y,u,w,ww) in enumerate(edges):
                    g=gcd(x,y)
                    assert u*w-t*z==r*(A-C+x-y)
                    if A==C:assert (u*w-t*z)//(r*g)==(x-y)//g
                    val=vv[i]*ww[i];accum[g]+=val
                    stats['diagonal' if i1==i2 else 'off gcd 1' if g==1 else 'off gcd 2 to 7' if g<8 else 'off gcd 8 up']+=val
                    if i1!=i2 and A==C and x==-y:stats['opposite offsets']+=val
            for g in accum:
                by_mobius=sum(mu(d//g)*v*v for d,v in divsum.items() if d%g==0)
                assert abs(accum[g]-by_mobius)<1e-7
            assert abs(sum(accum.values())-sig**2)<1e-7
    lam,kind,controls=arrays(n)
    p=sum(lam[n-m] for m in range(2,n) if kind[m]==1)
    s=sum(lam[n-m] for m in range(2,n) if kind[m]==-1)
    assert controls==[1.,-1.]
    print(n,'original',round((s-p)/(s+p),6),controls)
    for data in models:
        keys=('total','log correction','diagonal','off gcd 1','off gcd 2 to 7','off gcd 8 up','opposite offsets')
        print(' ',[round(data[k],5) for k in keys])
if __name__=='__main__':
    for n in (1048576,960960,4194304):run(n)
```

### mixed_rows.py

```python
"""Check the original prime row, the marked composite sum, and the independent short-divisor side."""
from collections import defaultdict
from functools import lru_cache
from math import comb,gcd,log,pi,prod
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors

def run(n,Y):
    M=iroot(n**3,5);X=n//(4*M);sp=least_factors(n);T=(9*M+4)//5
    gamma=1/64;shift=1/20;theta=2*gamma+shift
    @lru_cache(None)
    def fac(a):
        if a==1:return ()
        return (sp[a],)+fac(a//sp[a])
    @lru_cache(None)
    def divs(a):
        v=[1]
        for p in set(fac(a)):
            b=v.copy();h=p
            while a%h==0:v.extend(h*s for s in b);h*=p
        return tuple(sorted(v))
    def mu(a):
        f=fac(a)
        return (-1)**len(f) if len(f)==len(set(f)) else 0
    def lam(d):
        return log(sp[d]) if d>1 and len(set(fac(d)))==1 else 0.
    def cdf(x):
        x/=gamma
        if x<=-2:return 0.
        if x>=2:return 1.
        return sum((-1)**k*comb(4,k)*max(x+2-k,0)**4 for k in range(5))/24
    def F(x):return (cdf(x)-.5*cdf(x-shift)-.5*cdf(x+shift))/2
    def terms(r,a,t):
        if not T<=t<2*M or gcd(t,n)>1 or not mu(a):return []
        D=n-r*a
        rho=6/pi**2*prod(p/(p+1) for p in set(fac(a)+fac(D)))
        w=mu(a)*log(a)*(1-1/t)*(M/t*log(t)/log(M)-rho*(.5+(1-log(2))/(2*log(M))))
        return [(a-A,sgn*w*F((A-a)/t)) for A,sgn in ((M,-1),(2*M,1))
                if abs(a-A)<theta*t and a!=A]
    lo=int(M-2*M*theta)-1;hi=int(2*M+2*M*theta)+1
    stats=[0.]*5;counts=[0,0,0]; gcdstats=[0.]*3
    for r in range((X+1)//2,3*X//5+1):
        gram=[defaultdict(float) for _ in range(4)]; independent=defaultdict(float)
        prime_hits=set();comp_hits=set()
        for a in range(lo,hi+1):
            if not mu(a):continue
            D=n-r*a
            for t in divs(D):
                marks=terms(r,a,t)
                if not marks:continue
                if sp[t]==t:
                    prime_hits.add(a);counts[0]+=1
                else:comp_hits.add(a)
                pp=0.; large=0.
                for f in divs(t):
                    if f<=Y or not lam(f):continue
                    if sp[f]==f:large+=lam(f)/log(t);counts[1]+=int(f!=t)
                    else:pp+=lam(f)/log(t);counts[2]+=1
                for x,w in marks:
                    gram[0][x]+=w*(sp[t]==t)
                    gram[1][x]+=w*large*(sp[t]!=t)
                    gram[2][x]+=w*pp
                    gram[3][x]+=w*(1-sum(lam(f) for f in divs(t) if f<=Y)/log(t))
        assert not prime_hits & comp_hits
        for f in range(1,Y+1):
            if f!=1 and not lam(f):continue
            for z in range(1,(n-r*lo)//T+1):
                q=z*f;g=gcd(r,q)
                if n%g:continue
                mod=q//g;res=n//g*pow(r//g,-1,mod)%mod
                for a in range(lo+(res-lo)%mod,hi+1,mod):
                    t=(n-r*a)//z
                    for x,w in terms(r,a,t):
                        independent[x]+=w*(1 if f==1 else -lam(f)/log(t))
        keys=set(independent)|set().union(*gram)
        for x in keys:
            assert abs(gram[0][x]+gram[1][x]+gram[2][x]-gram[3][x])<1e-7
            assert abs(independent[x]-gram[3][x])<1e-7
        p,c,pp,short=[sum(col.values()) for col in gram]
        stats=[old+v for old,v in zip(stats,(p*p,-p*c,p*short,-p*pp,short*short))]
        # Include every ordered offset pair, even if the two selected ends differ.
        for x,v in gram[0].items():
            for y in keys:
                k=gcd(x,y)
                idx=0 if k==1 else 1 if k<=7 else 2
                gcdstats[idx]+=v*(-gram[1][y])
                assert abs(v*(gram[0][y]+gram[1][y]+gram[2][y]-independent[y]))<1e-7
    assert abs(stats[0]-sum(stats[1:4]))<1e-7 and abs(sum(gcdstats)-stats[1])<1e-7
    print(n,'Y',Y,'prime/marked composite prime/marked powers',counts,
          'P squared, -PC, P short, -P powers, short squared',[round(x,4) for x in stats],
          'mixed by gcd',[round(x,4) for x in gcdstats])
if __name__=='__main__':
    for n in (65536,1048576,960960,4194304):run(n,3)
```

### largest_mark.py

```python
"""Actual issue weights and nonnegative large-prime weights on rough reflected composites."""
import sys
from math import log,gcd,prod
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n,y,Y):
    lam,kinds,controls=arrays(n);sp=least_factors(n);assert controls==[1.,-1.]
    out=[0.]*7;counts=[0]*4
    for m,k in enumerate(kinds):
        if not k:continue
        v=n-m;A=7 if k==1 else -1
        out[0]+=A*lam[v]
        if v<2:continue
        f=[];j=v
        while j>1:f.append(sp[j]);j//=sp[j]
        if min(f)<=y or len(f)==1 and v<=Y:
            out[5]+=A*lam[v]
            continue
        ps=sorted(set(f));short=0.;long=0.
        for p in ps:
            pk=p
            while v%pk==0:
                if pk<=Y:short+=log(p)
                else:long+=log(p)
                pk*=p
        assert abs(log(v)-short-long)<1e-9
        out[1]+=A*(log(v)-short)
        if len(f)==1:continue
        if len(ps)<len(f):
            out[4]+=A*(long-lam[v]);counts[2]+=1
        elif ps[-1]>Y:
            out[2]+=A*log(ps[-1]);out[3]+=A*(long-log(ps[-1]))
            counts[0]+=1;counts[1]+=sum(p>Y for p in ps)-1;counts[3]+=int(k==1)
    # Independent largest-prime traversal. Each squarefree v has a unique largest p.
    for p in range(Y+1,n):
        if sp[p]!=p:continue
        for b in range(2,(n-2)//p+1):
            m=n-p*b;k=kinds[m]
            if not k or gcd(p,b)>1:continue
            w=b;ps=[]
            while w>1:ps.append(sp[w]);w//=ps[-1]
            if min(ps)<=y or max(ps)>=p or len(ps)!=len(set(ps)):continue
            out[6]+=(7 if k==1 else -1)*log(p)
    assert abs(out[6]-out[2])<1e-6
    assert abs(out[0]-(out[1]-out[2]-out[3]-out[4]+out[5]))<1e-6
    print(n,'y,Y',y,Y,'single traversal/extra labels/nonsquarefree/prime-left',counts,
          'margin, budget, largest, extra large, nonsq correction, omitted powers',
          [round(x,5) for x in out[:6]],'controls',controls)
if __name__=='__main__':
    for pars in [(1006,3,11),(65536,5,47),(135134,5,83)]:run(*pars)
```

### marked_rectangle.py

```python
"""Enumerate true largest-factor strata by two different factorizations."""
from collections import Counter
from itertools import product
from math import fsum, gcd, log
import sys
sys.path.insert(0, 'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n, ys, Ys):
    least = least_factors(n)
    _, kinds, original_controls = arrays(n)
    corner = {(y, Y): [[], []] for y, Y in product(ys, Ys)}
    observed = [[], []]
    controls = [[], []]
    counts = Counter()
    for m, kind in enumerate(kinds):
        if not kind or n-m <= 1:
            continue
        i = int(kind < 0)
        s = n-m
        factors = []
        while s > 1:
            p = least[s]
            factors.append(p)
            s //= p
        if len(factors) < 2 or len(set(factors)) != len(factors):
            continue
        small, large = factors[0], factors[-1]
        for (y, Y), values in corner.items():
            if small > y and large > Y:
                values[i].append(log(large))
        if ys[0] < small <= ys[1] and Ys[0] < large <= Ys[1]:
            counts[i, len(factors)] += 1
            left_primes = {least[m]}
            if i: left_primes.add(m//least[m])
            w = 2*log(large)
            for q in left_primes: w *= (q-1)/(q-2)
            controls[1-i].append(w)
    # Visit each possible largest prime first and generate squarefree cofactors.
    for p in range(Ys[0]+1, Ys[1]+1):
        if least[p] != p or gcd(p, n) > 1: continue
        for b in range(ys[0]+1, (n-2)//p+1):
            m=n-b*p
            if not kinds[m] or not ys[0] < least[b] <= ys[1]: continue
            j=b
            while j>1:
                q=least[j]
                if q>=p or (j//q)%q==0: break
                j//=q
            if j==1: observed[int(kinds[m]<0)].append(log(p))
    for i in (0,1):
        mixed = fsum((-1)**(a+b)*fsum(corner[y,Y][i])
                     for a,y in enumerate(ys) for b,Y in enumerate(Ys))
        assert abs(mixed-fsum(observed[i])) < 1e-7
        assert len(observed[i]) == sum(count for (j,_),count in counts.items() if i==j)
    assert original_controls == [1.,-1.] and all(controls)
    # In each stratum the parity controls use the identical positive right mark.
    physical_controls = [fsum(col if i == 0 else [-w for w in col])/fsum(col)
                         for i,col in enumerate(controls)]
    assert physical_controls == [1.,-1.]
    P,S = map(fsum,observed)
    print(n, ys, Ys, 'prime, semi, signed', *(round(v,5) for v in (P,S,7*P-S)),
          'stratum counts', sorted(counts.items()), 'control ratios', physical_controls)
if __name__=='__main__':
    for pars in [(65536,(3,13),(17,53)),(96096,(5,17),(23,97)),(135134,(5,17),(23,97))]:
        run(*pars)
```

### composite_pair.py

```python
"""Verify the exact correction for a truncated Mobius test on physical pairs."""
from math import fsum,gcd,log,isqrt
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,w,y,Y,D):
    sp=least_factors(n)
    _,kind,controls=arrays(n)
    assert controls==[1.,-1.]
    def factors(j):
        fs=[]
        while j>1:fs.append(sp[j]);j//=fs[-1]
        return fs
    mu=[0]*(D+1)
    for d in range(1,D+1):
        f=factors(d)
        mu[d]=(-1)**len(f) if len(set(f))==len(f) else 0
    hd=[0]*n
    for d in range(1,D+1):
        if mu[d] and gcd(d,n)==1:
            for m in range(d,n,d):hd[m]+=mu[d]
    vals=[[] for _ in range(7)]
    counts={}
    for m in range(2,n):
        if gcd(m,n)>1:continue
        v=n-m
        vf=factors(v)
        if len(vf)<2 or len(set(vf))!=len(vf) or vf[0]<=y or vf[-1]<=Y:continue
        h=factors(m);sf=len(h)==len(set(h)); is_p=int(kind[m]==1)
        # Skip low left primes where the test's prime value differs from the issue.
        phi=hd[m]*int(sf and h[0]>w)
        if sf and h[0]>w:
            div=[(1,1)]
            for p in h:div += [(j*p,-s) for j,s in div]
            assert phi==sum(s for j,s in div if j<=D)
        is_s=int(kind[m]==-1)
        weight=log(vf[-1])
        raw=(7*is_p-is_s)*weight
        residue=(7*(phi-is_p)+is_s)*weight
        vals[0].append(raw);vals[1].append(7*phi*weight);vals[2].append(residue)
        if m>max(D*D,w,D) and residue<0:
            assert sf and len(h)>=3 and h[-1]*D<n and h[1]<=D
            small_product=1
            for p in h:
                if p<=D:small_product*=p
            assert small_product>D
            counts[len(h)]=counts.get(len(h),0)+1
        if m>D and len(h)==1:
            assert phi==is_p and residue==0
        if m>D*D:
            vals[3 if residue<0 else 4].append(residue)
        if is_p: vals[5].append(weight)
        if phi<0: vals[6].append(-phi*weight)
    a,g,r,negative,positive,pc,minus=map(fsum,vals)
    assert abs(a-(g-r))<1e-6
    print(n,'D,w,y,Y',D,w,y,Y,'physical signed, 7H, composite residual',
          *(round(x,3) for x in (a,g,r)), 'bulk signed groups',
          round(negative,3),round(positive,3),'negative left factor counts',counts,
          'prime*C, Hminus*C',round(pc,3),round(minus,3),'controls',controls)
if __name__=='__main__':
    for pars in [(65536,3,5,47,79),(96096,3,5,67,97),(135134,5,5,83,109)]:
        run(*pars)
```

### complementary_divisors.py

```python
"""Two cutoffs and the exact small-prime difference on the same reflected pairs."""
from collections import defaultdict
from itertools import combinations
from math import fsum,gcd,isqrt,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n,D,w,y,Y):
    sp=least_factors(n)
    _,k,controls=arrays(n)
    def fac(j):
        out=[]
        while j>1:out.append(sp[j]);j//=out[-1]
        return out
    def divs(f):
        return [(prod(s),(-1)**r) for r in range(len(f)+1) for s in combinations(f,r)]
    col=defaultdict(list);obs=set()
    for m in range(D*D+1,n):
        if gcd(m,n)>1:continue
        v=fac(n-m)
        if len(v)<2 or len(v)!=len(set(v)) or v[0]<=y or v[-1]<=Y:continue
        f=fac(m)
        if len(f)<2 or len(f)!=len(set(f)) or f[0]<=w: continue
        vals=divs(f)
        t=sum(s for j,s in vals if j<=D)
        p=f[0]; small=sum(s for j,s in divs(f[1:]) if D<p*j and j<=D)
        root=sum(s for j,s in vals if j*j<=m)
        assert t==small
        if len(f)%2==0:assert root==0
        if len(f)==3:assert root==(-2 if f[-1]**2<m else 0)
        if t<0:assert f[-1]*D<m and len(f)>=3
        change=sum(s for j,s in vals if D<j<=isqrt(m))
        assert change==root-t
        key='large least factor' if p**5>n else 'small least factor'
        if p**5>n:assert root in (-2,0)
        col[key].append((t*log(v[-1]),root*log(v[-1])))
        obs.add((len(f),int(t<0)))
    print(n,D,'D and exact sqrt by group', {name:[round(fsum(c),3) for c in zip(*rows)] for name,rows in col.items()},
          'factor-count and negative flag',sorted(obs),'controls',controls)
    assert len(col)==2 and controls==[1.,-1.]
if __name__=='__main__':
    for pars in [(65536,79,3,5,47),(135134,109,5,5,83)]:run(*pars)
```

### seventh_cut.py

```python
"""Integer upper sum on the triple simplex and an actual negative five-prime row."""
from fractions import Fraction
from itertools import combinations
from math import gcd,isqrt,prod

def test():
    L=2800; B=10**12
    low=L//7; high=L//2; accum=0
    for i in range(low,high):
        for j in range(max(low,high-i-2),min(high,L-low-i+1)):
            t=max(low,L-i-j-2)
            denom=6*i*j*t
            accum+=(B*L+denom-1)//denom
    three=Fraction(accum,B)
    five=Fraction(25,8)*7**4*Fraction(19,175)**4/(24*24)
    rem=1-2*(three+five)
    assert rem>Fraction(1,100)
    f=[11,13,17,19,389]
    v=5*20011;m=prod(f);n=m+v
    prime=lambda p: p>1 and all(p%j for j in range(2,isqrt(p)+1))
    assert all(map(prime, f+[5,20011])) and gcd(m,n)==1 and n%2==0
    assert min(f)**7>n
    h=sum((-1)**s for s in range(6) for sub in combinations(f,s) if prod(sub)**2<=m)
    assert h==-2 and sum(prod(sub)**2>m for sub in combinations(f,2))==4
    print('triple upper numerator over 10^12',accum,'five upper',round(float(five),8),
          'remaining coefficient lower',round(float(rem),8),
          'negative-five example n,m,v and signed mark',n,m,v,h)
if __name__=='__main__':test()
```

### least_factor_band.py

```python
"""Enumerate the surviving signed pairs by their least prime, then by their divisor."""
from collections import defaultdict
from itertools import combinations
from math import gcd,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,D,w,y,Y):
    sp=least_factors(n)
    _,_,controls=arrays(n)
    fmax=[0,1]+[0]*(n-1);mu=[0,1]+[0]*(n-1)
    for m in range(2,n+1):
        p=sp[m];b=m//p
        fmax[m]=max(p,fmax[b]);mu[m]=-mu[b] if b%p else 0
    C=[log(fmax[v]) if v>1 and gcd(v,n)==1 and mu[v] and sp[v]!=v and sp[v]>y and fmax[v]>Y else 0. for v in range(n)]
    one=defaultdict(float);two=defaultdict(float);counts=[0,0]
    for m in range(D*D+1,n):
        p=sp[m]
        if not C[n-m] or not mu[m] or p<=w or p**7>n:continue
        f=[];a=m//p
        while a>1:q=sp[a];f.append(q);a//=q
        for s in range(len(f)+1):
            for subset in combinations(f,s):
                d=prod(subset)
                if D<p*d and d<=D:
                    one[p,(-1)**s]+=(-1)**s*C[n-m];counts[0]+=1
    for d in range(2,D+1):
        if not mu[d] or gcd(d,n)>1:continue
        for j in range(D*D//d+1,(n-1)//d+1):
            p=sp[j]
            if p<=w or p*d<=D or p**7>n or p>=sp[d] or not mu[j] or gcd(d,j)>1:continue
            v=n-d*j
            if C[v]:
                two[p,mu[d]]+=mu[d]*C[v];counts[1]+=1
    assert set(one)==set(two) and all(abs(one[t]-two[t])<1e-6 for t in one)
    assert counts[0]==counts[1] and len(one)>=2 and controls==[1.,-1.]
    print(n,'D,w,y,Y',D,w,y,Y,'ordered divisor hits',counts[0],
          'by least prime and Mobius sign',{k:round(v,3) for k,v in sorted(one.items())},
          'sum',round(sum(one.values()),3),'controls',controls)
if __name__=='__main__':
    for pars in [(262144,137,3,5,107),(524288,181,3,5,157),(1000038,241,3,5,199)]:
        run(*pars)
```

### centered_transfer.py

```python
"""Close the finite version of (5) and (6), including all algebraic corrections."""
from math import fsum,gcd,log
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,D,w,y,Y,power):
    sp=least_factors(n); lam,kind,controls=arrays(n)
    mu=[0,1]+[0]*(n-1);largest=[0,1]+[0]*(n-1)
    h=[0]*n;root=[0]*n
    for j in range(2,n+1):
        p=sp[j];s=j//p;mu[j]=-mu[s] if s%p else 0
        largest[j]=max(p,largest[s])
    for d in range(1,int(n**.5)+2):
        if not mu[d]:continue
        for m in range(d,n,d):
            if d<=D:h[m]+=mu[d]
            if d*d<=m:root[m]+=mu[d]
    C=[0.]*n;K=[0.]*n
    for v in range(2,n):
        if gcd(n,v)>1 or sp[v]<=y:continue
        if mu[v] and sp[v]!=v and largest[v]>Y:C[v]=log(largest[v])
        j=v
        while j>1:
            p=sp[j];q=1
            while j%p==0:
                j//=p;q*=p
                if q>Y:K[v]+=log(p)
    totals={k:[] for k in ('P','Kprime-Knegative','low residual','high positive','negative with Lambda',
                            'small range','cutoff correction','minus H*C','profile remainders')}
    seen=set()
    for m in range(2,n):
        if gcd(m,n)>1:continue
        v=n-m;prime=int(kind[m]==1)
        H=h[m]*int(bool(mu[m]) and sp[m]>w)
        Hr=root[m]*int(bool(mu[m]) and sp[m]>w)
        small=m<=D*D
        high=(not small and sp[m]**power>n)
        negative=max(0,prime-Hr) if high else 0
        positive=max(0,Hr-prime) if high else 0
        if high and C[v] and (positive or negative):seen.add((positive,negative))
        vals=(prime*lam[v], (prime-negative)*K[v], 0 if small or high else (H-prime)*C[v],
              positive*C[v],negative*lam[v],(H-prime)*C[v] if small else 0,
              (H-Hr)*C[v] if high else 0,-H*C[v],
              (prime-negative)*(lam[v]-K[v]+C[v]))
        for col,val in zip(totals.values(),vals):
            if val:col.append(val)
    out={k:fsum(col) for k,col in totals.items()}
    assert abs(2*out['P']-fsum(out.values()))<1e-6
    if power==5: assert out['high positive']==0
    assert controls==[1.,-1.]
    print(n,'cut',power,'P',round(out['P'],3),'Kprime-Knegative',round(out['Kprime-Knegative'],3),
          'low, high+, negative*Lambda',*[round(out[k],3) for k in ('low residual','high positive','negative with Lambda')],
          'exact correction total',round(sum(list(out.values())[5:]),3),'nonzero high marks',sorted(seen),'controls',controls)
if __name__=='__main__':
    for params in [(262144,137,3,5,107),(1000038,241,3,5,199)]:
        for cut in (5,7):run(*params,cut)
```

### smooth_modulus.py

```python
"""Compare full largest-prime marks with divisor-class restoration beyond the square root."""
from collections import defaultdict
from math import fsum,gcd,isqrt,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
def run(n,D,ps,smooth,y,Y):
    sp=least_factors(n);lam,_,controls=arrays(n)
    def factors(j):
        f=[]
        while j>1:f.append(sp[j]);j//=f[-1]
        return f
    C={};terms={}; records=defaultdict(list)
    for v in range(n//4,n//2+1):
        if gcd(v,n)>1:continue
        f=factors(v);sqr=len(f)!=len(set(f))
        c=log(f[-1]) if len(f)>=2 and not sqr and f[0]>y and f[-1]>Y else 0.
        C[v]=c
        short=0.
        if f[0]>y:
            for t in set(f):
                h=t
                while v%h==0:
                    if h<=Y:short+=log(t)
                    h*=t
        g=log(v)-short if f[0]>y else 0.
        extra=sum(log(t) for t in f[:-1] if t>Y) if not sqr and f[0]>y else 0.
        if extra: assert len([t for t in f if t>Y])==2 or Y**3<n
        terms[v]=(g,lam[v],extra,g-lam[v]-extra-c)
        m=n-v;mf=factors(m)
        if not c or mf[0] not in ps or len(mf)!=len(set(mf)):continue
        p=mf[0];dv=[(1,1)]
        for t in mf[1:]:
            if t<=smooth:dv+=[(d*t,-a) for d,a in dv]
        for d,sgn in dv:
            if D<p*d and d<=D and p<=smooth:records[p*d,sgn].append(c)
    results=[[] for _ in range(5)];counts=[0,0]; signed=[0.,0.]
    for p in ps:
        for d in range(D//p+1,D+1):
            f=factors(d)
            if not f or f[0]<=p or f[-1]>smooth or len(f)!=len(set(f)) or gcd(n,p*d)>1:continue
            sgn=(-1)**len(f);q=p*d
            entry=[0.]*4;c=0.;num=0
            for v in range(n//4+(n-n//4)%q,n//2+1,q):
                j=(n-v)//q
                if not j or sp[j]<=p or len(set(factors(j)))!=len(factors(j)) or gcd(j,q)>1 or v not in C:continue
                num+=int(C[v]>0);c+=C[v]
                for i,val in enumerate(terms[v]):entry[i]+=val
            assert abs(c-fsum(records[q,sgn]))<1e-7
            assert abs(c-(entry[0]-sum(entry[1:])))<1e-7
            for col,val in zip(results,[c,*entry]):col.append(sgn*val)
            counts[q*q>n]+=num;signed[q*q>n]+=sgn*c
    assert all(counts) and controls==[1.,-1.]
    print(n,'divisor hits below/above sqrt',counts,'signed masses',[round(v,3) for v in signed],
          'full C, log-minus-small, Lambda, extra, finite corrections',[round(fsum(col),3) for col in results],
          'controls',controls)
if __name__=='__main__':
    run(262144,137,(3,5),41,3,67);run(1000038,241,(5,7),67,5,113)
```

### matched_orientation.py

```python
"""Partition the as-yet unestimated low-least-factor sum by complementary ordered lifts."""
from collections import defaultdict
from math import gcd,log
import sys
sys.path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors
def run(n,D,w,y,Y,k):
    sp=least_factors(n);_,_,controls=arrays(n)
    mu=[0,1]+[0]*(n-1);big=[0,1]+[0]*(n-1)
    for z in range(2,n+1):
        p=sp[z];j=z//p;mu[z]=-mu[j] if j%p else 0;big[z]=max(p,big[j])
    totals=defaultdict(float);cnt=defaultdict(int);symmetric=0.;entire=0.
    for m in range(D*D+1,n):
        p=sp[m];v=n-m
        if not mu[m] or p<=w or p**k>n or gcd(m,n)>1:continue
        if v<2 or not mu[v] or sp[v]==v or sp[v]<=y or big[v]<=Y:continue
        f=m//p;ds=[1];z=f
        while z>1:
            r=sp[z];ds+=[a*r for a in ds];z//=r
        weight=log(big[v]);eligible={d for d in ds if D<p*d and d<=D}
        entire+=sum(mu[d] for d in eligible)*weight
        for d in eligible:
            j=f//d;q=p*d
            assert p==sp[q] and (j>D or j in eligible)
            if j>D:
                assert D<q and q*D<m
                label='unpaired'
                symmetric+=mu[d]*weight
            else:
                assert d!=j and mu[j]==mu[f]*mu[d]
                if mu[f]<0:label='paired opposite'
                elif mu[d]<0:label='paired negative primes' if sp[d]==d and sp[j]==j else 'paired negative other'
                else:label='paired positive'
                if d<j:symmetric+=(mu[d]+mu[j])*weight
            totals[label]+=mu[d]*weight;cnt[label]+=1
    assert abs(entire-symmetric)<1e-6 and abs(totals['paired opposite'])<1e-7 and abs(entire-sum(totals.values()))<1e-6
    print(n,'cut',k,'low sum',round(entire,3),'ordered counts and signed mass',
          [(g,cnt[g],round(totals[g],3)) for g in sorted(cnt)],'controls',controls)
if __name__=='__main__':
    for n,D,w,y,Y in [(262144,343,2,3,53),(1000038,641,2,5,113)]:
        run(n,D,w,y,Y,5)
```
