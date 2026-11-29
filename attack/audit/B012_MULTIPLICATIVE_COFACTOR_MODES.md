# Multiplicative characters in the dense upper cofactor shell

For the balanced cofactor box in issue 9, a paper deduction removes any choice of up to M^κ multiplicative characters at each denominator, unconditionally for fixed κ<2/15. It includes every real character. Under Dirichlet ERH the removable number in the top shell increases to M^(2/3−δ), for each fixed δ>0. A different estimate removes sparse pairings between characters at *opposite* denominators, even when every character occurs in a pairing. The estimates concern the separated cofactor dispersion. The signed rough detector bound at every even target remains open. [Box, cuts and transfer](B012_SHARP_SHELL_LOCALIZATION.md) · [Target and controls](B012_BILINEAR_PARITY_ATTACK.md)

## Exact row and sharp kernel

Use the previous handoff's M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, M≤H₁≤⌊n^(4/5)⌋, Y=M²/H₁ and I=[M,2M) on the integers. Write w(a)=μ(a)log a. For coprime b,d∈I both outer weights vanish unless b,d are squarefree, in the sense that only pairs with both squarefree contribute. Put Q=bd and let K_Q(r) be the complete kernel with H₁/2<|h|≤H₁ and j=1,…,X from the handoff. On the symmetric representatives |r|≤Q/2,

    |K_Q(r)| ≪ X/(Y+|r|),     |∂K_Q(r)/∂r| ≪ X/Y².

For |r|≲Y bound the defining sum directly. For |r|≫Y sum the geometric progression in h at each j, using X≲Y. The derivative follows by differentiating the finite exponential sum. For each pair choose a unique representative at the possible endpoint.

For b fixed write g=(b,n), l=b/g. The true first row f_b(r) sums w(a) over a∈I with (a,b)=1 and ar≡n mod b. For g∤r put f_b(r)=0. For g|r it is exactly

    f_b(r) = Σ_{χ mod l} c_b(χ) χ(r/g) conjugate(χ(n/g)),
    c_b(χ) = [1/φ(l)] Σ_{a∈I, (a,b)=1} w(a)χ(a).

Here n/g is a unit modulo l. Characters take value zero on nonunits, and the unique character modulo one is identically one. The formula follows by testing ar/g≡n/g mod l with character orthogonality. In particular it includes r=0 and l=1. Denote by E_b the sum on a selected set of characters. Comparing f_b f_d with (f_b−E_b)(f_d−E_d) introduces at most two mixed products and the selected product. Every estimate below includes the outer w(b)w(d), the ordered denominator multiplicities and the sharp sum over h. The determinant and gcd cuts coupling a and c are transferred as a single error on the *original* sum by the preceding handoff.

## Unconditional sparse selections

For any fixed κ<2/15 and any S>0, the replacement with at most M^κ selected characters per b changes the complete separated sum by O_{κ,S}(M²X/log^S M), uniformly in the even target. The characters can be selected after seeing all the true coefficients. This statement uses cancellation in the Möbius Dirichlet series.

Here are details of the analytic input. Choose κ<v₁<v<2/15 and η>0 so small that (5/2)(3+η)v<1. In a dyadic range F≤f<2F of primitive conductors f, take T=F^(1+η). Call a primitive character bad if its L-function has a zero with real part greater than 1−v up to height 2T+10. The number of bad characters is O(F^(1−s)) for a fixed s>0. This follows from the log-free Huxley–Jutila density bound for the product of primitive L-functions up to 2F. Conductors below a log power will be treated separately. [Drappeau, Granville and Shao, Proposition 5.3](https://dms.umontreal.ca/~andrew/PDF/B-V-Sary.v9.pdf)

For a good primitive χ* of conductor f in this range and any ε>0, its reciprocal L-function on Re(s)≥1−v₁, |Im(s)|≤T is O_ε(F^ε). To see the local step, take the analytic logarithm on disks about 2+it strictly inside Re(s)>1−v. Its real part is O(log F) by polynomial growth of L. Borel–Carathéodory gives an O(log F) bound on an intermediate disk. On the disk of radius 1/2 the Euler product bounds the logarithm absolutely. Hadamard's three-circles theorem thus bounds it by O((log F)^θ) on the smaller disk reaching Re(s)=1−v₁, for some θ<1. The conductor-one pole is handled in the small-conductor range. Truncated Perron at a half-integer x≈Z, using height T, now gives

    |Σ_{a≤Z} μ(a)χ*(a)| ≪_ε Z^(1−v₁) F^ε log^C(2M)
                              + Z log^C(2M) F^(−1−η+ε)   (1≤Z≤2M).

The original line is at 1+1/log(2Z). The truncation costs O(1+Z log²(2Z)/T) by summing the reciprocal distances to its half-integer endpoint. The displaced vertical integral has length measured with 1/|s|, costing O(log(2T)). The two horizontal integrals cost O(Z F^ε/T). A bounded endpoint constant is absorbed in the first term. Partial summation inserts log a.

The additional condition (a,b)=1 costs M^o(1) in the first term and O(log log(3M)) in the second. Indeed the Dirichlet series is L(s,χ*)⁻¹ times the product of (1−χ*(p)p^(−s))⁻¹ over p|b. Convolve with this product, whose absolute coefficients are bounded by the indicator of numbers k having all prime factors in b. The sum of 1/k on this support is ≪log log(3M). The sum of k^(−1+v₁) is exp(O((log M)^v₁)) by bounding the sum of p^(−1+v₁) over at most O(log M) distinct primes by the corresponding sum over the first O(log M) integers. Both bounds are uniform in b. The crude bound on the numerator of c_b, also valid for a bad character, is O(M log M).

For f≤log^A M, each numerator is O_{A,D}(M/log^D M) for every D by Möbius Siegel–Walfisz. For the coprimality convolution split at k=√M, applying the twisted bound on the smaller k. The larger k cost o(M/log^D M) for any D. In fact Rankin's inequality bounds the tail of the reciprocal sum by exp(−log M/(2 log log M)) times a power of log M. For the Euler product on the shifted line 1−1/log log M, primes up to log² M cost at most a power of log M by Mertens, and larger prime divisors of b cost O(1) in its logarithm. Summation by parts and taking stronger log savings absorb the log weight. [Fouvry and Tenenbaum, Möbius Siegel–Walfisz estimate](https://tenenb.perso.math.cnrs.fr/PPP/BV.pdf)

Fix g|n at a given r with g|r. There are O(M/g) denominators with this g, and 1/φ(l)≪g log log(3M)/M. For the first good-character term count at most M^κ selected modes per denominator, over all conductors. This costs O(M^(1−v₁+κ+o(1)+O(ε))) in the sum over b of their absolute normalized coefficients. Choose ε sufficiently small. For the second term in one dyadic range, the sum of 1/φ(l) over *all* constituent characters of conductor in [F,2F) and over these b is O(F log log(3M)). Indeed for each f there are at most f primitive characters and O(M/(gf)) denominator multiples, whenever f occurs. Thus the second term costs O(M log^C M/F^(η−ε)). The same counting restricted to the bad primitive characters costs O(M log^C M/F^s) by the crude numerator bound. Choose A sufficiently large before summing dyadic F≥log^A M. Below that threshold count all small conductor characters by the same O(F log log(3M)) and use Siegel–Walfisz with D sufficiently large. This proves, for arbitrary D′,

    Σ_{b∈I} |w(b) E_b(r)| ≪ M τ((n,r))/log^D′ M.

The comparison with an entire unprojected leg needs log accuracy as well. For fixed b with g|r at most 1+M/l=O(g) input integers belong to the chosen unit class. Consequently Σ_b |w(b) f_b(r)| ≪ M log² M τ((n,r)). For nonzero |r|≤R the sum of τ((n,r))² is O(R (log log(3n))^C). One may use τ(k)²≤Σ_{h|k}τ(h)², count multiples of h and bound the product for Σ_{h|n} τ(h)²/h by the local factors 1+O(1/p). At r=0 use τ(n)=n^o(1) separately, gaining 1/Y from the kernel. The kernel envelope, dyadic summation and the row bounds prove the claimed error, including the selected-selected term. They allow restriction to coprime b,d because absolute values were taken *after* summing the first inputs into their modes. Every fixed-order collection, in particular all real characters of a squarefree l, has size l^o(1) for bounded order by the product structure of the unit group.

## A larger family under Dirichlet ERH

For any fixed δ>0 one may select up to K≤min(Y,M) M^(−δ) modes per denominator on this hypothesis. The handoff gives |φ(l)c_b(χ)|≪M^(1/2+ε) uniformly in b,χ. Character orthogonality over one period b gives

    Σ_{r mod b}|E_b(r)|² = φ(l) Σ_{χ selected}|c_b(χ)|² ≪ K g M^ε.

On |r|≤R with R≥Y the left side summed over all b is O(KM^(1+ε)(1+R/M)) since Σ_{b∈I}(n,b)≪Mτ(n). Cauchy over b bounds the square sum of the absolute row totals Σ_b |w(b)E_b(r)| by M^(2+ε)K(1+R/M). The corresponding bound for the full row is M^(2+ε)R, including the zero row. Pair the two estimates by Cauchy and use |K_Q|≪X/R on each shell (X/Y in the central interval). The cost divided by M²X is O(M^ε √(K/Y+K/M)) up to logarithms. This proves the conditional deletion for a mixed product and hence for either selected leg. At the top Y is comparable to M^(2/3). This estimate concerns multiplicative characters at the denominator and the earlier estimate concerns additive conductors of the harmonic. Separate deletions do not in themselves assert a bound on the intersection after an additional coupled cut.

## Sparse pairings across the two denominators

There is a second unconditional deduction on the localized interval |r|≤Y M^η, with η>0 sufficiently small depending on the desired saving. For each fixed ordered coprime b,d allow any bipartite graph on their sets of multiplicative characters, excluding the pair of two principal characters. It may include *every vertex*. Assume each vertex has degree at most M^(1/72−δ). Its total signed contribution there is o(M²X) for fixed δ>0. The graph is fixed for that denominator pair across the r sum. The previous radial bound discards |r|>YM^η for the original separated sum. This does not bound the graph's own discarded tail.

To prove it let G=(b,n)(d,n), so admissible r are Gt. Because b,d are coprime and squarefree, G is coprime to (bd)/G. The row phases at Gt are constant unit factors times (χψ)(t). The product character is nonprincipal: its two primitive conductors are coprime and at least one exceeds one. Its conductor divides the squarefree number bd/G. The Burgess bound with parameter k=6 on every prefix of the positive and negative t intervals gives

    ≪ M^ε (YM^η/G)^(5/6) (M²/G)^(7/144).

The zero input contributes zero for a nonprincipal pair. If the interval contains no positive t it is empty on either side. For induced characters remove the omitted primes by divisor inclusion-exclusion and absorb τ(bd) in M^ε. When a prefix exceeds the primitive conductor, remove complete periods before using the estimate. Partial summation costs O((X/Y)M^η) by the derivative bound on K_Q. As Y≫M^(2/3), each pair's integrated character factor is O(X M^(−1/72+O(η)+ε)), since (2/3)/6−2·7/144=1/72. [Burgess, character sums for cube-free moduli](https://doi.org/10.1112/plms/s3-13.1.524)

The squared norm of the coefficient vector c_b is at most O(g² log² M) by Parseval on its unit rows and the O(g) bound on integers in each class. Cauchy on the graph edges bounds the sum of |c_b c_d| by its maximum degree times the two vector norms. Finally Σ_b (b,n)≪Mτ(n). This proves the asserted power saving with the original two outer log weights. The same proof permits the geometric mean of the two maximum degrees in place of their common bound. Under Dirichlet ERH the prefix estimate for a nonprincipal character improves to O_ε((1+YM^η/G)^(1/2) M^ε) by truncated Perron and the subpower bound for L on Re(s)≥1/2+ε. Hence graphs of degree at most √Y M^(−δ) can be discarded there. Per-vertex estimates do not cover a dense graph.

The localized graph bound also holds for arbitrary bounded inner coefficients times log on the same squarefree denominator box, since its arithmetic input is Burgess on the *product character*. It cannot distinguish the two parity controls. The single-leg deletion instead uses 1/L for the genuine μ coefficient. At every prime b in the box each cofactor control (1±λ(a))log a has principal numerator asymptotic to M log M by the mean of λ. The actual issue controls on rough m are evaluated separately and have B=U and B=−U exactly whenever U>0.

## Reproduction and the remaining term

Run `python3 attack/src/check_cofactor_multiplicative_projection.py`. It builds every character on every squarefree denominator in the tested box by CRT, reconstructs every direct congruence row including nonunit targets, then sums the full two-sided harmonic kernel. It selects every real character plus the largest-coefficient character and its conjugate at each denominator. Both cofactor controls use the same squarefree denominator box as the genuine run. The separate original detector uses the full prescribed m support.

| Target | Unordered coprime denominator pairs | Pairs with (bd,n)>1 | Genuine full / M²X | Genuine both legs outside selection / M²X | Issue control B/U |
|---:|---:|---:|---:|---:|---:|
| 240 | 92 | 77 | 0.467118 | 0.388535 | +1, −1 |
| 510 | 242 | 187 | −0.052206 | 0.047614 | +1, −1 |
| 1024 | 583 | 292 | −0.339015 | −0.216075 | +1, −1 |

These small boxes test identities, signs and multiplicities. The analytic error bounds are asymptotic. At the top shell a prime denominator typically has order M available characters. Even under ERH, dense pairings between the remaining nonprincipal modes can reinforce. The missing result is a signed bound after summing their actual μ-log coefficients and the common sharp kernel, or a direct uniform lower bound on the original prime mass relative to its rough mass. There is no strict verdict on either from this calculation.
