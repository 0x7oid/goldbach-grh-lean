# The rational major arcs for the actual one-sided rough margin

For an even target n, write z=n^(1/3). Count 1<m<n, (m,n)=1, P⁻(m)>z with weight Λ(n−m). Write P for its prime mass and S for its semiprime mass, counting each product once, including a square. Then U=P+S and B=S−P. For the fixed choice c=1/4 the exact margin is 3U−4B=7P−S. This note gives a **paper reduction under Dirichlet ERH** for every even n. A signed minor-arc estimate remains open. [Definition of the detector](B012_BILINEAR_PARITY_ATTACK.md) · [Earlier unconditional almost-all calculation](B012_ROUGH_RATIO_MEAN.md)

On integers t≤n put L_n(t)=Λ(t)1_{(t,n)=1} and

    D_z(t) = 7 · 1_{t>z prime} − 1_{t=rs, z<r≤s both prime}.

The Fourier convention is Â(α)=Σ_{t≤n} A(t)e(tα), e(u)=exp(2πiu). Since (n−m,n)=(m,n), (L_n*D_z)(n)=7P−S exactly. The prime powers in L_n stay in this identity. The sign of this margin is the one required by B≤3U/4.

Fix 0<δ<1/2 and put Q=⌊n^(1/2−δ)⌋. Let the major arcs be the circular intervals |α−a/q|≤Q/(qn), q≤Q, (a,q)=1. They are disjoint for large n. On paper the signed integral on these arcs is

    𝔖(n) ∫_z^n (7−k*(v))/log v dv
      + O_ε(n^ε [√n Q + Q² + n/Q + n^(2/3)]).

Here 𝔖 is the usual binary singular series and k* is defined below. In particular this is (7−log 2+o(1))𝔖(n)n/log n for every sufficiently large even n, assuming Dirichlet ERH. For instance Q=n^(2/5) makes the displayed additive error O_ε(n^(9/10+ε)). For each fixed δ the complementary arcs admit Dirichlet approximants with denominators between Q and ⌈n/Q⌉, up to the harmless rounding of the endpoints (choose the approximating denominator bound ≥n/Q). This locates the unresolved signed integral near the square-root conductor in exponent. The total measure of the chosen major arcs is O(Q²/n).

## Removing the linear prime-counting error from semiprimes

On v>z² let k(v)=log(log v/log z−1), and define

    k*(v) = (log v) Σ_{z<p≤v/z} 1/[p log(v/p)] − k(v).

Both functions vanish on v≤z². The prime number theorem under RH and partial summation give k*−k≪z^(−1/2)log^C n uniformly up to n. Indeed replacing the prime sum by its integral gives 2k(v)/log v, by substitution u=log p/log v; partial summation against the prime-counting error on dyadic intervals starting at z costs O(z^(−1/2)log^C n) after multiplying by log v. Also k* is bounded and has O(1) total variation uniformly in n. Each prime's summand has an upward jump of O(1/p) at pz and then decreases, and Σ_{z<p≤n/z}1/p=O(1). For v≥n/log⁴ n, k*(v)=log 2+O(log log n/log n). An integral over smaller v gives o(n/log n) in the main term.

Write Π=Σ_{p>z}δ_p and I(dt)=1_{t>z}dt/log t, with E=Π−I. Products of measures in this paragraph are multiplicative convolutions, so a pair at r,s contributes at rs. On (0,n], the semiprime measure is (Π*Π+Σ_{p>z}δ_{p²})/2. The density of Π*I−I*I/2 is **exactly** k*(t)/log t almost everywhere, since the density of Π*I is Σ 1/[p log(t/p)] and that of I*I/2 is k(t)/log t. In particular the signed measure corresponding to

    g*(m) = 1_{m=rs, z<r≤s both prime} − k*(m)1_{m prime}

has the identity

    g* = (E*E)/2 − k* E + (1/2) Σ_{p>z} δ_{p²}.

The coefficient k* is an auxiliary centering. It changes neither D_z nor the weight in B or U: D_z=(7−k*)1_{prime>z}−g*. In the preceding mean-square argument, replacing k by k* removes an error linear in the discrepancy of the smaller prime factor.

## Character estimates and nonunit residues

The needed consequence of Dirichlet ERH is, for q≤n, any character χ modulo q, fixed C, |s|≤n^C and an interval J⊂[Y,2Y] with Y≥z,

    | ∑_{p∈J} χ(p)p^(is) − 1_{χ principal} ∫_J v^(is) dv/log v |
        ≪_{C,ε} Y^(1/2) n^ε.

For example apply truncated Perron to −L′/L(w−is,χ), shifting to Re(w)=1/2+ε. The partial fraction formula there bounds the logarithmic derivative away from the principal pole by O_ε(log²(q(2+|Im(w)−s|))) under ERH, using O(log(q(2+|t|))) zeros per unit interval. The pole gives the continuous integral. Equivalently remove 1/(w−is−1) before shifting. Take polynomial height larger than |s|+n³ and half-integer endpoints; rounding the continuous integral costs O(1). Prime powers contribute O(√Y log² n), and partial summation removes the logarithm. This also handles imprimitive characters, as the deleted Euler factors have logarithmic total weight at prime powers in the interval. [Vaughan, character sums, explicit formula and GRH](https://personal.science.psu.edu/rcv4/Bombieri.pdf) · [Montgomery and Vaughan, §18.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

For nonprincipal χ, the truncated semiprime sum twisted by χ(m)m^(is) is O_ε(√n n^ε). In dyadic prime boxes of lengths R,S with RS≤n, multiply the two prime estimates above. The product cutoff rs≤n can be inserted with O(log n) cost: in log(rs) smooth the step across width n^(−3) about log(n+1/2), multiply by a fixed smooth cutoff containing the dyadic box, and take its Fourier transform. Its L¹ norm is O(log n) by integration by parts and its tail past a sufficiently large polynomial height is negligible. Integer products see the exact cutoff. For the continuous pieces in E*E the transition and half-unit shift cost O(log^C n), since Π*I and I*I have bounded densities there. The twisted square term is O(√n), including for a quadratic character. Bounded variation and partial summation give the same estimate for the prime-weight term. For the principal character, the identity using E*E gives the same bound for g* **before removing nonunits**. The same proof is valid for a truncated upper endpoint ≍Y in place of n, with √Y on corresponding dyadic blocks.

To insert e(βm), use a smooth dyadic partition in m and Fourier inversion in log m after the sharp product cutoff. For m≈Y the Fourier transform of the smooth additive twist has L¹ norm O(√(1+Y|β|)): on |s|≲1+Y|β| this follows from Plancherel and Cauchy, and outside this range by integration by parts. The negligible tail can be taken beyond polynomial n. The resulting error size is n^(1/2+ε)√(1+n|β|).

The treatment of nonunits is essential for q>z. Each q≤√n has at most one prime factor p>z, with multiplicity one. Write d=q/p. For the unit part use Π_q and E_q with all primes dividing q omitted. The twisted estimates still hold. Its principal smooth profile differs from k*/log t by exactly −1_{t>pz}/[p log(t/p)] if such p exists, because Π_q*I−Π*I deletes exactly this density. The nonunit part of g* is then the sum over m=ps, z<s≤n/p prime, counted once including s=p. The potential prime m=p contributes zero since p<z². At frequency a/q+β the rational factor on ps is e(as/d). All these s are units modulo d, and the principal contribution is μ(d)/φ(d) times the corresponding prime integral. Combining it with the deleted unit density leaves the coefficient

    [μ(d)/φ(d)−μ(q)/φ(q)]/p = μ(d)/φ(q).

Let V(β)=∫_1^n e(βt)dt, W(β)=∫_z^n (7−k*(t)) e(βt)dt/log t, and V_p(β)=∫_{pz}^n e(βt)dt/log(t/p). If no large factor divides q put V_p=0. Since μ(d)=−μ(q) when p|q as above, we obtain

    L̂_n(a/q+β) = μ(q)V(β)/φ(q) + E₁(a),
    D̂_z(a/q+β) = μ(q)[W(β)+V_p(β)]/φ(q) + E₂(a).

At every fixed q,β the root-mean-square of each Eᵢ over reduced a is O_ε(n^(1/2+ε)√(1+n|β|)). Indeed the coefficients of the unit character expansion of e(a·/q) are character phases times Gauss sums divided by φ(q). The sum of their squared moduli is one. Orthogonality over a bounds the averaged error by the largest squared twisted error. For the nonunit piece the projection of the uniform a to units modulo d is uniform. Omitting primes dividing q or n in L_n, including their powers, costs O(log² n). The single nonunit prime in the 7-weighted prime term costs O(1). These deletions do not change the displayed bound.

## Summing the major arcs and estimating the complement

With u=n|β|, the sizes of V,W,V_p are bounded by O(n/(1+u)), O(n/((1+u)log n)) and O(n/((1+u)log n)), respectively, by bounded variation. In the target integral, sum E₁E₂ absolutely over reduced a using Cauchy, then integrate 0≤u≤Q/q. Summing q gives O_ε(n^ε Q²), after a log factor, from Σ_q φ(q)∫(1+u)du. The two cross terms cost O_ε(n^(1/2+ε)Q) from Σ_q ∫(1+u)^(−1/2)du. These estimates do not require a favorable sign on any individual modulus.

The coherent term sums the target phases to the Ramanujan sum c_q(n). For the extra V_p term or for q>Q use |c_q(n)|≤(q,n) and

    Σ_{q≥Z}|c_q(n)|/φ(q)² ≪_ε n^ε/Z  (1≤Z≤n).

For the range up to n² this follows by writing (q,n)≤Σ_{h|n,h|q}h and using φ(q)≫_ε q n^(−ε) there. The infinite tail also follows from φ(q)≫q/log log(3q), or the divisor majorant with a small power of q. Thus the extra term, restricted to q>z, costs O_ε(n^(2/3+ε)). Extending the remaining β integrals to the line costs O_ε(n^(1+ε)/Q), since their two factors decay and Σ_{q≤Q}(q,n)/q≪τ(n)log n. The full q series is 𝔖(n)=Σ μ(q)²c_q(n)/φ(q)². Fourier inversion gives ∫_z^{n−1}(7−k*(t))dt/log t. Replacing the upper endpoint by n costs O(1). This proves the stated major-arc result.

For c=1/4 the exact missing statement is that the complementary signed integral is at least the negative of the *actual* major-arc integral at every target. A sufficient asymptotic bound is a uniform lower bound −(7−log 2−κ)𝔖(n)n/log n there for some κ>0, with a verified finite bridge if needed. The major-arc result alone allows complete cancellation at a single target.

Taking the absolute integrand on the complement spends order at least n. Over the whole circle the conjugated inner product has value Σ_m L_n(m)D_z(m)=(7+o(1))n: primes give 7 times their log mass and only prime squares give a negative overlap. On the major arcs the error and cross terms in the **absolute** product obey the preceding estimates. For the coherent terms use Cauchy on the full β line: the L² norms of V,W,V_p are at most √n, (7−log 2+o(1))√n/log n and 3√n/log n. Furthermore Σ_{q≤Q}μ(q)²/φ(q)=log Q+O(1), by factoring its Dirichlet series by ζ(1+s), whose absolutely convergent residual Euler product at s=0 equals one. For the extra V_p use Σ_{z<p≤√n}1/(p−1)=log(3/2)+o(1) and Σ_{d≤Q/p}μ(d)²/φ(d)≤log Q+O(1). Since log Q≤(log n)/2, the absolute major contribution is at most

    [(7−log 2)/2 + (3/2)log(3/2) + o(1)] n < 3.77 n.

Consequently the absolute minor integral exceeds 3n for large n, while the positive target main term has order 𝔖(n)n/log n. The estimate is a barrier to taking absolute values, not a lower bound on the target-phased signed minor term. For the actual two issue controls the margin 3U−4B is exactly −U for plus and 7U for minus. The character estimates above use the reflected Mangoldt coefficients with their true prime-power support.

## Consequence for almost all targets

For dyadic x≤n<2x freeze z first at x^(1/3), then at (2x)^(1/3), and truncate the polynomials at 2x. The same centering estimates apply. Dirichlet approximation q≤√(2x), |β|≤1/(q⌊√(2x)⌋) gives a uniform bound |ĝ*(α)|≪_ε x^(3/4+ε): for individual a, Cauchy loses at most √q in the character expansion, and q(1+x|β|)≪√x. The smooth nonunit term occurs only for q>z and costs O(x^(2/3+ε)). Parseval against the actual Λ polynomial yields

    Σ_{x≤n<2x} |(Λ*g*)(n)|² ≪_ε x^(5/2+ε).

Thus an error larger than x/log² x occurs at O_ε(x^(1/2+ε)) targets (rescale ε). The earlier two-cutoff sandwich, the bound k*−k≪x^(−1/6+ε), and the GRH mean square for ψ₂(n) then give the *limiting value*, B/U=(log 2−1)/(log 2+1)+O(log log x/log x), outside O_ε(x^(1/2+ε)) even targets. The earlier estimate O(√x log⁵ x) for possible failures of the looser fixed inequality B≤3U/4 is still the sharper stated count for that particular threshold. Neither count excludes one failure. [Earlier sandwich and coprimality estimates](B012_ROUGH_RATIO_MEAN.md) · [Montgomery and Vaughan, theorem 18.7](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

## Finite checks

```sh
python3 attack/src/check_rough_prime_profile.py
python3 attack/src/check_rough_prime_profile.py --major 128 256 1024 4096 16384
```

The first command reconstructs the semiprime coefficients by ordered and unordered products, verifies the square correction, and checks both frozen convolutions against direct summation. The second integrates the actual 7P−S exactly in the angular variable up to floating arithmetic, using the integrated exponential (sinc), Ramanujan sums and the full convolution coefficients. At 128 and 256 independent Simpson quadrature over every rational center checks the signed result. Each nonunit semiprime list was compared with the explicit p-times-prime list. The examples use Q=⌊√n/2⌋ for numerical comparison; this fixed constant is not the asymptotic power gap in the proof.

| n | Q | 7P−S | Major arcs | Signed complement |
|---:|---:|---:|---:|---:|
| 128 | 5 | 213.749 | 298.381 | −84.632 |
| 256 | 8 | 460.393 | 490.927 | −30.533 |
| 1,024 | 16 | 1,577.963 | 1,548.038 | +29.925 |
| 4,096 | 32 | 4,862.430 | 5,222.180 | −359.750 |
| 16,384 | 64 | 17,158.191 | 17,228.755 | −70.564 |

The complementary contribution has both signs. The original parity-control ratios were +1 and −1 on all five targets. No strict-checker result is claimed.

## A logarithmic width at the critical conductor

One can replace the small power losses in the character estimates by fixed powers of log n. Shift the Perron contour to σ=1/2+1/log n, treating the principal pole separately. In the partial fraction formula every zero within one unit costs O(log n) there, and there are O(log n) such zeros for polynomial conductor and height. The remaining terms cost O(log² n). Perron integration contributes O(log n), and Y^(1/log n) is bounded. Removing higher prime powers, partial summation and lifting to an imprimitive character have logarithmic costs. The product cutoff, its O(log² n) dyadic boxes and the smooth Mellin twist above therefore give a single absolute constant C with

    RMS_a*(Eᵢ) ≪ √n (1+n|β|)^(1/2) log^C n.

The degree of each auxiliary polynomial height can be fixed in advance. Taking more derivatives past that height absorbs the tails. No explicit optimal log exponent is needed here. The q sum of the two errors costs O(Q² log^(2C+1) n + √n Q log^C n). The divisor factors n^ε in the extension of the singular series and the correction for q>z cost only O_ε(n^ε(n/Q+n^(2/3))). Thus for each fixed A>0 one can take Q₀=⌊√n/log^B n⌋ with B sufficiently large in terms of A. The signed major arc formula then has error O_A(n/log^A n), using its exact integral as the main term. This also gives O(√x log^C′ x) exceptional targets for the limiting ratio in the previous section for some absolute C′. No effective numerical threshold for these bounds was computed.

Every remaining α has an approximant Q₀<q≤⌈n/Q₀⌉ and |β|≤Q₀/(qn) by Dirichlet approximation. These q are still <z² for large n; there is at most one large prime divisor, and the same scalar and RMS decompositions apply. On these cells n|β|≤1. The absolute integral on all centers of one such q is at most O(√n log^K n) for a fixed K depending on B: use the two RMS estimates, the scalar bound O(n log log n/q), and the width 2Q₀/(qn). Hence an arbitrary target-dependent family of at most √n/log^(K+A+1) n denominators can be discarded for an O_A(n/log^A n) cost, even if its arcs overlap. The dense signed sum remains.

## A test of negative covariance at critical prime moduli

For p prime, at a fixed offset β aggregate each coefficient sequence into the p residues with weight e(βj). Write the resulting arrays as L(t), D(t), and subtract their respective unit-class means on t≠0, setting the centered arrays U,V to zero at t=0. The constant additive transforms on nonzero centers are then l=L(0)−mean_units L and d=D(0)−mean_units D. Exact finite Fourier orthogonality gives

    Σ_{a≠0 mod p} e(−na/p) L̂_n(a/p+β) D̂_z(a/p+β)
       = c_p(n) l d + p [l V(n)+d U(n)] + p Σ_t U(t)V(n−t).

Residue arguments on the right are reduced modulo p. The last term is the signed reflected covariance; for β≠0 its factors are complex without conjugation. The target integral also carries e(−nβ).

Run `python3 attack/src/check_rough_critical_covariance.py`. It integrates the identity on disjoint cells with ⌈√n⌉/2≤p≤⌈√n⌉ and |β|≤1/(2p⌈√n⌉). The sum of its three components for each p is checked independently by the exact sinc integrals of the full integer convolution. For the actual parity controls it uses the entire reflected coprime sequence on 1<m<n, with its normalization constant omitted from numerator and denominator together. It keeps D_z fixed. At n=16384 the genuine integrated covariance sums to −268.83 over 13 primes, with both signs present; the plus and minus controls give −1327.67 and +1325.77. At n=30030 the genuine value is +429.68 over 17 primes with both signs present; the controls give −1248.59 and +1417.82. These cells are only part of the complementary arcs.

A single-modulus construction explains why a lower bound on every centered covariance from marginal character estimates alone would fail. For p≡3 mod 4, p∤n, let f(t)=(2t−n | p) be the quadratic character, set to zero at 0 and n. Then f(n−t)=−f(t), Σ f=0 and Σ f²=p−3. For every nonprincipal multiplicative character, |Σ χ(t) f(t)|≤√p+1: after scaling t by n/2 the sum before deleting n is a Jacobi sum, of size √p or one by the Gauss sum identity. Additive nonzero twists obey the analogous bound √p+2. These use the genuine target phase n modulo p.

Set g=f/(p−1), let u be uniform probability on the units, and set W=u+εg with ε=√(p log n/n). At p≈√n this is a positive probability table on the units for large n. Use the same W for both prime legs, and its multiplicative convolution W*W for the semiprime profile. Take residue masses nW and n(7W−(log 2)W*W)/log n. These are a local comparison, distinct from the two issue controls. The centered prime fluctuations have individual multiplicative twists O(√(n log n)), within the square-root allowances. Since W*W=u+ε²(g*g), the centered covariance at β=0 satisfies

    p Σ_t U(t)V(n−t) / (np) = −7p(p−3)/(p−1)² + O(ε).

Indeed the leading term is the negative square norm and the correction uses ||g*g||₂≤||g||₁||g||₂≤||g||₂. The program also constructs these tables, checks the twists, and multiplies the two copies of W explicitly. At n=30030 the scaled covariances range from −6.957 to −6.931 over the eligible moduli. Such local tables demonstrate a limitation of an estimate at one modulus. They are not a compatible global sequence of primes and establish no negative bound for the genuine pointwise margin. A cross-modulus argument can still exploit the fact that all genuine residue arrays come from the same integers.

## Unconditional removal of the constant and linear terms on sparse-factor moduli

For each fixed k,B, consider Q₀=⌊√n/log^B n⌋ and critical q in (Q₀,⌈n/Q₀⌉] with Ω(q)≤k, including **all primes** there. Use complete sets of reduced centers at each modulus, with any common half-width at most Q₀/(qn). For the genuine margin the total constant and mixed terms after exact centering at each q,β are o(n/log n), uniformly in even n, without ERH. This concerns sums of complete cells; no equality with a disjoint partition is claimed if the chosen cells overlap. The symmetric widths in the finite test above give disjoint cells in its prime box.

Here is the estimate. For e|q and either b=0 or b=n, the progression m≡b mod e has length O(n/e)=O(Y), where Y=n/e≥n^(1/2−o(1)). Sift it by primes below Y^(1/8) that do not divide e. The elementary dimension-one upper sieve gives O_k(Y/log n) survivors: the initial density is 1/d with O(1) remainder for each squarefree d coprime to e, the level can be Y^(1/2), and omitting primes dividing e costs at most e/φ(e)≤2^k in the Mertens product. The absolute margin entries are ≤7 and already survive this sieve. For Λ, large prime bases survive; all powers with small base cost O(Y^(1/8)log n) even before imposing the progression. Including the log weight therefore gives O_k(Y) for the Mangoldt mass in that class. Neither estimate requires b to be a unit. [Montgomery and Vaughan, §21.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Use |c_q(m−b)|≤(q,m−b)=Σ_{e|q,e|m−b}φ(e) and τ(q)≤2^k. The sums of |L_n(m)c_q(m−b)| and |D_z(m)c_q(m−b)| are O_k(n) and O_k(n/log n). Let l,d be the exact means of the respective transforms over reduced centers at this q,β. The b=0 bounds give |l|≪_k n/q, |d|≪_k n/(q log n). After summing the target phases, the sum of the scalar and mixed terms is exactly

    l Σ_m D_z(m)c_q(m−n)e(βm)
      + d Σ_j L_n(j)c_q(j−n)e(βj) − l d c_q(n).

Hence it costs O_k(n²/(q log n)) at that β, and O_k(n Q₀/(q² log n)) after integration. The sum of 1/q² for q>Q₀ with Ω(q)≤k is O_k((1+log log Q₀)^(k−1)/(Q₀ log Q₀)). Indeed on [Y,2Y] one prime factor is ≥Y^(1/k). Fix the other at most k−1 factors, use the prime-counting upper bound for the largest, and bound the remaining reciprocal-prime sums by O_k((1+log log Y)^(k−1)); then sum the dyadic intervals. Thus the total cost is O_{k,B}(n(1+log log n)^(k−1)/log² n). On these complete cells the product of the two centered transforms is the only term that could offset a main term of order n/log n. The local table above shows the sign of that term is genuinely unconstrained by a one-modulus square-root allowance.

The same removal extends to Ω(q)≤(log log n)/3. In the b=0 estimate, all nonunit Mangoldt contributions come from bases dividing q and cost at most O(q log² n) after the Ramanujan weight. For D_z there is at most one prime p>z dividing q, to exponent one. The nonunit support is just p and products p·s with s>z prime, so its gcd-weighted absolute mass is O(n/log n) as well. Thus l,d have bounds n/φ(q), n/(φ(q)log n) up to absolute constants, with no τ(q). In the b=n estimate the earlier upper sieve is uniform with the additional factor e/φ(e)≪log log n in the local product. Only one τ(q) factor is needed for the mixed terms. Consequently the absolute cost after integration is ≪ nQ₀ τ(q)(log log n)^C/(q² log n).

To sum this over the larger family, take t=1/3. On Ω(q)≤t log log n one has τ(q)≤t^Ω(q) (2/t)^(t log log n). On [Y,2Y], Σ t^Ω(q)≪Y(log Y)^(t−1): insert log q=Σ_{d|q}Λ(d), use complete multiplicativity and the Chebyshev bound for the inner d sum, and bound Σ_{m≤2Y}t^Ω(m)/m by its Euler product O((log Y)^t). Dividing by log Y gives the estimate. Summing the reciprocal squares over dyadic Y in the critical range gives ≪Q₀⁻¹(log n)^(−2/3+(log 6)/3). The exponent is negative, so the log-log factors still leave o(n/log n). This is a bound on the constant and mixed terms only; no smallness of the centered covariance was used.
