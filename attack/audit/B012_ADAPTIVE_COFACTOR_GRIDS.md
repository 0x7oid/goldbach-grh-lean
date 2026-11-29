# Issue 9. Signed cofactor lists with a variable left divisor

These are paper deductions and finite computations. The target is the original B≤(1−c)U with B=S−P, U=S+P and one copy of Λ(n−m) per rough unit input. Keep the squares in S and the reflected higher powers in both relevant masses. Write Z=log n, H=𝔖(n)n/Z² and J=ZH. The preceding signed even-composite comparison reduces P/J to a sum of products of two bounded compact profiles divided by H, up to an arbitrarily small fixed error. Each profile has an even number of distinct prime factors, all exceeding n^η for fixed η>0, with the true signed half-divisor marks. Both physical arguments are in fixed relative bulk intervals. Choose the two profile truncations successively as in that comparison. [Even-composite comparison and original margin](B012_EVEN_FACTOR_TAIL.md)

## Choosing the divisors and keeping the unit slots

In each actual solution orient the two legs so that q, the least prime on the second leg, is larger than the least prime on the first leg m. Equality is impossible on the unit support. Either original profile can come first. Use the previous endpoint deletion to require q≤n^(1/2−γ) at arbitrarily small fixed cost. Let d be the longest initial product of the increasing primes of m whose product is less than q, and s the next prime of m. The first comparison uses the product, not a cutoff on the individual primes. Then d≥n^η, d<q<ds and a=m/d has at least one prime. Equality at ds=q is impossible on units. The other cofactor b=(n−m)/q has at least one prime.

For fixed compact profiles remove configurations in which any proper nonempty prefix d′ has q n^(−δ)≤d′≤q n^δ. Their absolute mass is O_{profiles,γ}(δH)+o(H) for 0<δ<γ/2. Fix d′,q and count the raw line in the bulk, of length O(n/(d′q)); it has a fixed power of n available. Both remaining nonempty cofactors are n^η-rough. The ordinary two-form upper sieve costs O(𝔖(n)n/(d′qZ²)); the local factors at the fixed number of large primes of d′q are bounded. For each d′ the reciprocal q sum in its logarithmic collar is O_η(δ)+o(1) by the prime number theorem, uniformly on the compact range. The reciprocal sums over all ordered prefix shapes are bounded since their prime exponents are ≥η. If ds is the whole input m, it exceeds q n^δ automatically on the bulk. Otherwise it too is a proper prefix. We can therefore use d≤q n^(−δ) and ds≥q n^δ. The same deletion in the independent angular integrals has size O(δ). Endpoints and other angle boxes can be handled with the positive boundary estimates of the preceding comparison. All scalar shapes, orientation cuts and d-prefix tests can be approximated by finitely many rectangular angle boxes at arbitrary fixed absolute cost. Left and right internal ordering may be kept exact on a single leg. The least-prime and prefix comparisons between legs have negligible collars by the preceding argument, including the comparison before choosing the orientation.

Fix a dyadic Q≤q<2Q. Under Dirichlet ERH use the wheel W of order n/(Q²Z^B), with fixed radical containing the primes through w and a variable power of two. B is sufficiently large. The fixed-wheel version of the marginal comparison is unconditional. The cofactor mean estimate for composite tags applies to d here: on a fixed angle box the list on each side is common when the opposing tag varies. Summing over the actual compact d's only restricts the large-sieve tag family. In the smooth W-class evaluation every compact product of a fixed number of primes has the same O(√Y log^C n) nonprincipal character bound under ERH on a product interval of size Y. Separate the product cutoff by Perron and apply the hybrid prime estimate on each dyadic factor. Removing repeated primes by identification costs at most the square root of the block size for each repeated block; each remaining singleton retains its character estimate. Repeated primes shared with the tag are excluded in the individual cofactor list, or in the scalar term at power-saving cost. Thus the argument applies to either parity of the number of factors remaining after extracting d. On a unit line with d,q fixed the cell is a fixed physical bulk interval and one admissible wheel residue. F,G are the actual signed marginal sums, N the number of unit slots, J₀ the simultaneous sum; take FG/N=0 when N=0. The same scalar angular integral is partitioned by the oriented prefix rule. Consequently E=Σ(J₀−FG/N) on these refined cells has the same sufficient lower bound as in the preceding reduction after readjusting the fixed cuts. [Marginal comparison, composite tags and wheel hypotheses](B012_OPPOSITE_MIDPOINTS.md#marginal-counts-with-the-largest-prime-fixed-on-each-side)

Choose q=q₀+dj and b=b₀+dWk with q₀b₀≡n mod d. These grids exhaust all compatible progressions. In a row the congruence on b is exactly its physical wheel cell. Different rows may have different physical residues. The row and column index widths are O(Q/d) and O(n/(QdW))=O((Q/d)Z^B). Both have polynomial scale; one may enclose the bulk b ranges in a common comparable interval. Each width is strictly less than every remaining prime s on a true first leg, by ds≥q n^δ, and less than every prime on the true second cofactor, by b's least-prime restriction and d≥n^η.

On a genuine left entry a=(n−qb)/d, each prime divisor s of a fixes at most one position in a given row or column. The row difference is −qWv and the column difference is −ub, where u,v are changes in the grid indices. A hit has (s,bqW)=1. For two occurrences at displacements u,v≠0 one has

    s | un+Wv q(q+du).

This integer is nonzero since q is a unit modulo n and 0<|u|<q. For fixed s,u,v this gives at most two starting rows by its quadratic congruence in q mod s (the leading coefficient is a unit), and at most one starting column per row. This restriction uses the actual untagged primes and the two widths. It does not decide how often the two signed lists occupy the same position.

## Four positions at the same target

Write q′=q+du, b′=b+dWv. The four true cofactor arguments are

    [ a          a−qWv             ]
    [ a−ub       a−ub−qWv−dWuv    ],       determinant = −nWuv.       (1)

To state a sufficient signed estimate, work on one fixed box, with its bounded scalar sign kept outside, and rescale bounded marks by constants if needed. Let f_j select the genuine prime q_j and g_k the genuine bounded nonnegative second-cofactor list, with its specified number of prime factors. Their factor and order cuts are separable after the angular box approximation. Keep the exact first-leg weight H_jk and let h_j be its empirical mean on the physical unit slots of that row and bulk interval. Define U_jk=1_slot(H_jk−h_j), zero outside the slots and across padding. The same physical mean h_j is used if a right angular or position box shortens the list g. The residual on the box is exactly Σ f_j g_k U_jk. An absolute estimate for each such signed sum would be sufficient; only the total one-sided bound on E is required by #9.

Partition each grid into blocks of T by T indices with T=⌊Z^D⌋, D>9 fixed. For one block two applications of Cauchy's inequality give

    |Σ f_j g_k U_jk| ≤ ((Σ f_j)(Σ g_k))^(1/2)
        (Σ f_j f_i g_k g_l U_jk U_ik U_jl U_il)^(1/4).

The last sum is nonnegative, being the sum of f_j f_i times the square of Σ_k g_k U_jk U_ik. The sum of the raw grid areas, with edges padded, is O(nZ): at fixed d,Q the sum over reciprocal class pairs is O(n/d); the compact reciprocal d sum is bounded and there are O(Z) dyadic Q. The corresponding total F₀=Σ_blocks(Σ f_j)(Σ g_k) is O_w(n/Z): sum over whole grid ranges, and use a one-form upper sieve separately in j and k, both polynomially long. This product over whole grids bounds the total over their partition blocks (indeed equals it for separable factors). Prime divisors of d are large and bounded in number, and W has fixed radical. Translating the block origins does not change these two upper bounds. Hölder over blocks and averaging the fourth power bound over translations now gives

    |Σ f_j g_k U_jk| ≤ F₀^(1/2) O(nZ)^(1/4) R^(1/4),
    R = T^(−2) Σ_{|u|,|v|<T} (1−|u|/T)(1−|v|/T)
           Σ_{grids,j,k} f_j f_{j+u} g_k g_{k+v} ∏_{four cells} U.     (2)

Zero displacements in R cost O(nZ/T). Therefore R=o(𝔖(n)^4 n/Z^7) on every retained box would suffice at arbitrarily small fixed cutoff error. The signed terms with u,v≠0, including the subtractions h_j, are essential.

There is an upper bound at precisely this order if every summand in (2) is taken in absolute value. Expand the four U factors in absolute majorants. A row mean is O_{η,δ,w}(𝔖(n)/Z): an upper sieve on the single a progression of length ≍n/(qdW)≥n^(δ/2) gives the numerator; the unit denominator is this length times φ(n₀)/n₀ up to O(τ(n)), where n₀ is the product of primes of n outside W. The physical bulk interval has fixed positive relative length. The progression has slope qW; its exceptional prime factors outside the fixed radical are bounded in number. The product n₀/φ(n₀) is O(𝔖(n)).

For 0<|u|,|v|<T fix d,Q,q,q′. Unfold all b classes into b=b_*+dh of length O(n/(Qd)). For the two actual right factors b,b′ and r of the four left factors a at which an actual mark was retained, upper sieve the 2+r affine forms in h at a sufficiently small fixed power of n. All are n^η-rough at the retained entries. Away from ndWuvqq′ their simple roots are distinct except at primes of

    E_q=(n−qdWv)(n+qdWv)(n−q′dWv)(n+q′dWv)
           (un−Wvqq′)(un+Wvqq′).

Every factor is nonzero by q,q′∤n and 0<|u|<min(q,q′). At primes of n outside the other exceptional factors, b and b′ give two distinct roots and at most r new roots are lost. Their cost is O(𝔖(n)^r). The fixed wheel and the finitely many large primes in dqq′ cost a constant. With L_C(x)=∏_{p|x}(1+C/p), at other exceptional primes the cost is at most L_C(uv)L_C(E_q); in the E_q factor omit the primes already charged. Thus the count is O(n 𝔖(n)^r L_C(uv)L_C(E_q)/(Qd Z^(2+r))). The remaining 4−r factors carry their empirical bound.

Average the E_q loss while requiring both q and q+du prime. Expand the product at the unpaid primes into squarefree l with coefficients C^ω(l)/l. Terms l>Q^(1/4) contribute O(Q^(−1/4+o(1))) per q since E_q is a nonzero integer of polynomial size. Outside ndWuv, E_q as a polynomial in q has at most eight roots mod each prime: four linear factors and two quadratics with nonvanishing leading coefficients. For l≤Q^(1/4) upper sieve the two primes in each allowed class mod l; forced nonunit classes give no primes here. The count is O(Q L_C(du)L_C(l)/(l Z²)) per class. The squarefree l sum converges because it has denominator l² and at most 8^ω(l) roots. After including the empirical factors the bound per d,Q,u,v is O(𝔖(n)^4 L_{C′}(uv) n/(d Z^8)). The average of L_{C′}(uv) over the displacement square is bounded by its convergent divisor-mean product. Summing d,Q gives O(𝔖(n)^4 n/Z^7) in (2). This bound gives no small constant or saving.

In all-true rectangles one can discard, at a power saving, any shared prime between the eight inputs q,q′,b,b′ and the four a's. A shared prime ℓ≥n^η between two affine forms must divide their nonzero determinant or, for parallel equal-slope forms, their nonzero difference after normalizing the slopes. These are the exceptional integers just listed, together with ndWuvqq′. For a particular q,d,u,v there are O_η(1) such prime divisors. Each can hit both forms in at most one raw h class: primes of d divide no true b or a on the squarefree units, and q cannot divide a from its own row. Any comparison with the prime atoms q,q′ likewise gives one class or none. Hence there are O_η(1+n/(Qd n^η)) such b's per q,d,u,v. Even summing over all integer q and d≤n^(1/2−γ), and over scales, costs O(n^(1−min(η,2γ)+o(1))) per u,v. When expanding centered products this deletion applies only to overlaps among the factors actually required. A finite all-true square with eight distinct primes is given below.

## What the congruence obstructions predict

At a prime p>w, p∤ndW, sample the four row and column variables q,q′,b,b′ independently in the units mod p. Taking all four variables in this calculation is necessary; two shifts held fixed need not have this distribution. Put K=p−1≥2. After mapping the row variables to n/q,n/q′ the four left nonzero tests are inequalities between colors at adjacent vertices of a square with K colors. On every proper subset of its edges the signs of these tests factor in expectation: the graph is a forest, so expose its leaves one by one. For k edges the survival probability is β_p^k with β_p=(K−1)/K. On the full square it is ((K−1)^4+(K−1))/K^4, either by conditioning on equality of the two row colors or by multiplying the off-diagonal K by K adjacency matrix. This is a direct local computation.

For any finite set of such primes use the Chinese remainder theorem on all four labels. Let β=∏β_p, and let α be a scalar centering probability. The expected product of the four centered survival indicators is exactly

    (β−α)^4 + β^4 (∏_p(1+1/(p−2)^3)−1).                             (3)

The distinction between raw-slot centering α=∏(1−1/p) and unit-column centering β is a relative O(Σ_{p>w}1/p²). The relative cycle excess beyond the wheel is O(Σ_{p>w}1/p³). Formula (3) is a congruence calculation, with no assertion of equidistribution for the eight genuine prime-factor inputs in (2).

## One observed cofactor sieve against the genuine other list

There is also a first-moment comparison on the actual unit slots, independent of any conjectural four-prime correlation. Assume Dirichlet ERH and keep the same bulk, dyadic tag boxes, d≤Q n^(−δ) up to a constant, q≤n^(1/2−γ), and the genuine right list of q times a specified compact product of primes. Work first on separable positive boxes with bounded scalar weights. In this calculation the left tags d are candidate ordered prefix products. Replace the whole left cofactor shape, including its final least-prime test, by the indicator L_z of no prime divisor of a≤z=n^σ. Here σ is fixed and sufficiently small relative to η,δ,γ. The right list, its unit restrictions and the true number N of physical slots are retained. On admissible wheel cells the p≤w test is already imposed and primes of n cannot divide a. Put

    α = ∏_{w<p≤z, p∤n}(1−1/p),   β = ∏_{w<p≤z, p∤n}(1−1/(p−1)),
    D_w = β/α = ∏_{w<p≤z, p∤n}(1−1/(p−1)^2).

For the left marginal F_z and the joint sum J_z after this substitution, one has the following estimate with κ₀>0 fixed sufficiently small in terms of the tag gaps:

    |Σ (J_z−D_w F_z G/N)| ≪ (ε(κ₀/σ)/σ) H + o_{w,σ}(H),             (4)

where ε(s)≪exp(−c s log s) for sufficiently large s. A bounded multiplier depending on d and the fixed boxes is allowed. The constant in the leading term may depend on the compact profiles and the tag gaps. Without the factor D_w there is an additional O(H/(wσ)) error. This estimates the left small-prime test on the real right prime products at a single even target. The exact issue controls on the original rough set still have B=±U.

For the row marginal, apply the dimension-one fundamental lemma at level n^κ₀ to a in its long wheel progression. Count unit slots by excluding primes of n outside W by Möbius inversion. For any squarefree e formed of the tested primes, the count of unit slots with e|a equals N/e+O(τ(n)) by the Chinese remainder theorem. The interval length is ≫n^(δ/2); summing remainders through the level saves a fixed power relative to N, uniformly across the coarse physical bulk intervals. Consequently F_z/N=α(1+O(ε))+O(n^(−c′)).

For the joint test sum over all admissible wheel cells before applying the sieve. At fixed d and right box write qb for the actual right product; there is the exact condition qb≡n mod d. Enforce coprimality to n on its primes before counting, and keep its product in the required physical bulk interval. Requiring a unit left input at the wheel excludes qb≡n mod p at each p|W not dividing n. These finitely many tests use only the fixed radical, even when the power of two in W grows. For a squarefree tested e, divisibility e|a is precisely qb≡n mod de, with (d,e)=1. All primes of the right product exceed z. The principal character therefore changes the pre-sieve mass at e=1 by exactly 1/φ(e), also after the fixed wheel inclusion-exclusion. For the remaining characters each prime-product sum at one modulus costs O(√n log^C n) under Dirichlet ERH. This is the product of the hybrid square-root bounds on its genuine prime variables after separating dyadic product and interval conditions; the character average cancels the count of characters. Removing repeated primes uses ordinary inclusion-exclusion on their fixed number of labels, with trivial square-root bounds on repeated blocks. Exclude the primes of d and n at the start; deleting their O(log n) labels per prime polynomial is harmless. The smaller-prime tag q and the other right primes may be kept ordered by the angular boxes, with equalities on a single leg handled as in the marginal comparison. In this argument it suffices to take boxes with disjoint factor intervals or independent specifications counted with their symmetry factors. The comparison then extends by fixed mesh limits, charging the boundary first. The O(Z^C) dyadic subdivisions are absorbed in the exponent. The total accumulated character error across d≤n^(1/2−γ), e≤n^κ₀ is power-saving compared with H if κ₀<γ. A fixed wheel costs a fixed constant in this remainder.

Use the dimension-one fundamental lemma for density 1/(p−1) outside nW. Its dimension constant is uniform since it differs from 1/p by a summable reciprocal-square correction away from 2. Thus if T₀ is the genuine right trial mass before the L_z test, the joint mass is β T₀(1+O(ε))+o(H), with the analogous absolute-error form for bounded signed box combinations. The raw-slot comparison above gives α T₀ with the same relative accuracy. Finally β T₀≪H/σ uniformly in the small-prime wheel: the joint mass is comparable to it by the lower sieve, and the joint upper bound follows by counting b and a on the raw d,q progression with roughness cutoffs n^η and n^σ. At its polynomial length a two-form upper sieve gives O(𝔖(n)n/(dq σ Z²)), with bounded losses at the large factors of dq. The compact reciprocal sums over d and actual prime q are bounded. This proves (4). [Upper and lower fundamental lemma, chapters 18–19](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

In particular a bounded multiple of L_z can be subtracted from the true left profile in the signed covariance at arbitrarily small normalized cost, by taking σ sufficiently small and then w sufficiently large. The left profile itself selects the exact number and sizes of its remaining factors above n^σ. The signal on those survivors is the missing first moment. A useful next comparison is to separate the first additional genuine divisor above z for which the accumulated left modulus crosses the available level. Testing (4) only below that level leaves both parities possible. The stronger signed four-corner criterion (2) retains the same missing information.

## Continuing the prefix on both legs

One can repeat the tag change through all available prefix products on both sides. On each actual input choose the longest prefix d of the ordered prime factors of m with d≤√n, and independently the longest such prefix q of n−m. Write their first untagged primes as s,t. Every input in the fixed relative bulk is larger than √n eventually. For an even number 2k of factors, the product of the k smallest is ≤√m≤√n, so at most half of either leg's factors remain untagged. The same statement holds on the other leg.

Remove inputs where any proper prefix lies in [n^(1/2−γ),n^(1/2+γ)] at absolute cost O_profiles(γH)+o(H). To see this, fix the prefix d′, leave the opposite leg untagged, and upper sieve the remaining cofactor a′ and n−d′a′ in a polynomial interval of length O(n/d′). Their n^η-roughness gives O(𝔖(n)n/(d′Z²)) per prefix. The reciprocal sum of all prefix products in the collar is O_profiles(γ)+o(1), by fixing all but one of their prime factors. The same collar estimate holds in the marginal angular integrals. The new tags now obey

    n^η < d,q ≤ n^(1/2−γ),      ds, qt ≥ n^(1/2+γ).

If needed remove |log(q/d)|≤δZ at fixed arbitrarily small cost and orient d<q, counting both original profile orders. Both tags are already below √n by a power, so the two-form sieve on a,b can be used at fixed d,q; in the reciprocal q sum fix all but one prime of the compact q tuple. This costs O_profiles,γ(δH)+o(H). Every prime and composite tag has its actual ordered weight. The mean estimate for two composite tags now applies on the same finite angle boxes. This gives the original sufficient E bound on a comparison where the *next prime crosses √n on both sides*. It retains both the singleton and multiple-prime remaining cofactors.

The first-leg matching estimates and (1) still hold after this change. In particular ds≥n^(1/2+γ) gives the required width separation. In (2) f_j now selects a genuine compact prime product, whose number of realizations per integer is bounded on the fixed box. It is n^η-rough, as are q′,b,b′, so the same upper sieve on q,q′ still applies. The nonvanishing argument uses (q,n)=1 and 0<|u|<q, which suffice also for composite q: q cannot divide un. The number of large prime factors of dqq′ is uniformly bounded. If p|q and p|q′, then p|du, impossible on these unit grids at 0<|u|<T since (q,d)=1 and p>n^η. Thus the shared-prime deletion still applies, with the prime factors of each tag used instead of a single prime atom. For the large-modulus marginal errors and the actual right trial in (4), q is again a fixed product of large primes with its order conditions and the same Dirichlet ERH character estimate. Formula (3) remains only the local unit-residue calculation. The terminal condition does not guarantee simultaneous occupancy in a unit cell.

### The two prime terminal cofactors

On the retained bulk a singleton remaining cofactor a=m/d is >√n for large n, since d≤n^(1/2−γ). Every divisor of m below √m then divides d. The half-divisor weight C(m) vanishes if d has at least two primes: both Σ_{e|d}μ(e) and Σ_{e|d}μ(e)log e vanish. Therefore both terminal cofactors singleton in a nonzero contribution means two actual semiprimes, with prime tags d,q and primes a,b>√n. Their weights are 2log d/log(da) and 2log q/log(qb). On the fixed relative bulk these can be replaced by 2log d/Z and 2log q/Z at total cost o(H), by the positive joint two-form bound and the marginal comparison. The higher even factor counts on the other sectors retain their signs. [Half-divisor coefficients on unbalanced shapes](B012_OPPOSITE_MIDPOINTS.md#exact-signed-mass-at-every-even-factor-count)

For actual a,b from different slots of the same cell, set K=hW=(da+qb−n)/(dq)≠0. With x,y the cofactors on the two opposite slots, there is the exact identity

    x=a−Kq=(n−qb)/d,    y=b−Kd=(n−da)/q,     xy=ab−Kn.              (5)

Both factors are positive and ≍n/d,n/q. For fixed a,b,K the admissible tags can be read from the positive ordered divisor pairs x y of ab−Kn using q=(a−x)/K and d=(b−y)/K. Impose integral positive tags, the original masks, primality, and their bulk and wheel cell. Conversely each retained such pair reconstructs the original slots uniquely. Throughout the offset range |K|≪n/(dq)<min(a,b) for large n, so the units give (ab,xy)=1. This switch is valid for every allowed h. It requires no assumption about the size of its prime factors.

For any prescribed product ab, the total absolute 1/N-weighted off-center contribution is O_ε(n^ε), for every ε>0. There are at most two prime orders. Within fixed dyadic tag ranges D,Q and their chosen W, the number of h values is O(n/(DQW)), each offering n^o(1) factor pairs by (5). The lower bound for N cancels this h count up to n^o(1); there are only O(Z²) tag scales. At h=0 the actual joint term also has bounded multiplicity per ab: for distinct primes a,b>√n there is at most one pair d,q<√n with da+qb=n per order, and equality of the primes would contradict the unit restriction. Thus any family of O(n^(1−ε₀)) large-prime products may be discarded here at power saving. In particular a=b on different slots is negligible since a≪n^(1−η). This estimate gives no saving for a dense family of products.

The one-sided sign can be kept in this sector. With the scalar semiprime marks frozen as above, write N_ij for the cell counts with first and second cofactor primality flags i,j. Then the signed cell covariance divided by its positive scalar weight is

    (N_11 N_00 − N_10 N_01)/N.                                        (6)

An adverse pair uses true primes a,b on different slots and both x,y composite in (5). A favorable pair uses two primes on one slot and two composites on the other. On either part one may further require each of the latter two arguments to have a prime divisor ≤z₀, at absolute cost o(H), where log z₀=exp(√(log Z)). To verify this upper bound, fix d,q,h≠0 and unfold the W classes to the raw progression of length ≍n/(dq). Require the two true affine forms to be prime and one more affine form to be z₀-rough. Their roots are distinct apart from primes of dqW h n(n+hWdq)(n−hWdq). The latter two integers are nonzero since q is a unit mod n. On parallel equal-slope forms the separation is a nonzero qWh or dWh. A two-range upper sieve at a fixed small power for the two prime forms and through z₀ for the third gives O(n(log Z)^C/(dq Z² log z₀)) candidates, with a uniform power of log Z bounding the local factors of these nonzero polynomial-size integers. The polynomial raw length absorbs the progression errors. The ratio of the number of h values to the least allowed N costs at most another power of log Z. The true prime d,q have bounded reciprocal sums on the compact ranges. This proves the deletion since log z₀ dominates every fixed power of log Z. It applies equally with either choice of third form. Thus an adverse offset may be labeled by the least primes of x and y, with each witness ≤z₀, using their true multiplicities. The remaining estimate must compare adverse and favorable terms, and must include the other terminal sectors. Existence of small composite witnesses alone does not do this.

One finite check at n=16010 inverted the divisor table in (5) for 24 ordered (a,b,h) keys. The diagonal correction in the singleton covariance was 83.476912 and the full off-center sum was 88.813676. With the illustrative terminal cuts at n=1048576, 72 of 26662 hits used two composite tags. The residuals for one/one, one/multiple, multiple/one and multiple/multiple remaining primes were −745.475299, +15.680270, +15.680270, and −0.651167. The finite calculation keeps the collar and the varying true C weights; it does not assert an asymptotic sign.

## Finite diagnostics

At n=1048576 the adaptive tag change reconstructs joint weight 6110.97212, of which 6807 of the 56329 contributing factorizations use a composite d. The sum of products of empirical means is 7321.08163. At n=30030 the residual instead equals +1.00487. These wheels are chosen to test the finite width inequalities. Their magnitudes do not establish the asymptotic choice of cutoffs. A finite sieve replacement on the actual second semiprimes at n=1048576 and W=6 gave 730.59673, compared with a raw product of means 794.77641 and the product after the exact finite local correction 724.40558. The inclusion-exclusion reconstruction was evaluated separately.

At n=16010, d=3, q,q′=37,43 and b,b′=101,173 give the four prime cofactors 4091,3203,3889,2857 in the order in (1). All eight prime labels are distinct; the determinant is −768480. This exhibits simultaneous true entries after the shared-prime deletion. In the centered box test there are contributions of both signs from the nonzero displacements across targets. The congruence enumeration gives the exact relative cycle excess 176183/72772425 for p=11,13,17. At n=16010 a separate rational calculation on the original support gives control ratios +1 and −1 exactly. Of the plus and minus masses, respectively .783311 and .790197 occur where the reflected integer has at least two distinct prime divisors; genuine Λ vanishes at every one of those inputs. There are six positive-weight left squares and twenty positive reflected higher powers, all retained. This demonstrates the support difference used by the genuine prime-product comparison.

Run the following blocks separately from the repository root with Python 3. No strict-checker verdict is claimed for these calculations.

### grid.py

```python
"""Check the adaptive tags, signed slot means and repeated prime labels."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, log, prod
import sys
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n):
    sp=least_factors(n)
    lo,hi=n//8,n-n//8
    def factors(m):
        out=[]
        while m>1:
            p=sp[m];out.append(p);m//=p
        return tuple(out)
    def profile(bound,eta):
        out={}
        for m in range(lo,hi+1):
            if gcd(m,n)>1:continue
            fs=factors(m)
            if len(fs)%2 or len(fs)>bound or fs[0]<=n**eta or fs[0]>n**.49 or len(set(fs))<len(fs):continue
            ds=[(1,1)]
            for p in fs:ds += [(d*p,-s) for d,s in ds]
            w=sum(s*(1-2*log(d)/log(m)) for d,s in ds if d*d<m)
            if abs(w)>1.e-10:out[m]=(w,fs)
        return out
    left,right=profile(4,.05),profile(6,.035)
    wanted=sum(x[0]*right[n-m][0] for m,x in left.items() if n-m in right)
    joint=mean=0.;refined=hits=points=repeats=largest=0
    for L,R in ((left,right),(right,left)):
        tags=sorted({fs[0] for _,fs in R.values()})
        if not tags:continue
        ls=defaultdict(dict)
        for m,(weight,fs) in L.items():
            d=1
            for i,p in enumerate(fs[:-1]):
                d*=p
                if d>=tags[-1]:break
                ls[d][m]=(weight,fs[i+1:])
        for d,leftmarks in ls.items():
            grids=defaultdict(lambda:defaultdict(list))
            for q in tags:
                if q<=d or gcd(q,d)>1:continue
                Q=1<<(q.bit_length()-1)
                W=1
                while W*Q*Q<2*n: W*=2
                cells=defaultdict(lambda:[0,0.,0.])
                m0=d*(n*pow(d,-1,q)%q)
                for m in range(lo+(m0-lo)%(d*q),hi+1,d*q):
                    if gcd(m,n)>1:continue
                    b=(n-m)//q
                    cell=cells[b%(d*W)];cell[0]+=1
                    le=leftmarks.get(m);ri=R.get(n-m)
                    F=0.;G=0.
                    if le and d*le[1][0]>q:
                        F,fs=le
                        j=q//d;k=b//(d*W)
                        grid=grids[(Q,q%d,b%(d*W))]
                        for s in fs:
                            assert gcd(s,d*q*W*b*n)==1 and s*d>q
                            grid[s].append((j,k,q,b))
                        points+=1
                    if ri and ri[1][0]==q:G=ri[0]
                    cell[1]+=F;cell[2]+=G;joint+=F*G
                    if F and G:
                        hits+=1
                        refined+=int(sp[d]!=d)
                mean+=sum(F*G/N for N,F,G in cells.values())
            for (Q,q0,b0),grid in grids.items():
                W=1
                while W*Q*Q<2*n:W*=2
                for s,edges in grid.items():
                    assert len({j for j,k,q,b in edges})==len(edges)
                    assert len({k for j,k,q,b in edges})==len(edges)
                    dirs=Counter()
                    for a,e in combinations(sorted(edges),2):
                        j,k,q,b=a;j1,k1,q1,b1=e
                        u=j1-j;v=k1-k
                        assert 0<u<s and 0<abs(v)<s
                        assert q1-q==d*u and b1-b==d*W*v
                        assert (W*v*q*q1+u*n)%s==0
                        assert W*v*q*q1+u*n!=0
                        dirs[u,v]+=1
                        repeats+=1
                    assert max(dirs.values(),default=0)<=2
                    largest=max(largest,len(edges))
    assert abs(wanted-joint)<1.e-6
    assert arrays(n)[2]==[1.,-1.]
    print(n,"target, means, residual",*[round(v,5) for v in (joint,mean,joint-mean)],
          "hits, composite tags, left entries, repeated pairs, largest matching",
          hits,refined,points,repeats,largest)
for target in (10006,30030,65536,135134,262144,1048576):
    run(target)
```

### rectangle.py

```python
"""Prime-row and prime-column rectangle contraction on one angular family."""
from collections import defaultdict
from itertools import combinations
from math import gcd,log
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,d,Q,block=8):
    sp=least_factors(n);W=2
    while 4*W*Q**2<n:W*=2
    B=n//(5*Q)
    assert B>2*Q and sp[d]==d
    def fs(m):
        v=[]
        while m>1:p=sp[m];v.append(p);m//=p
        return v
    def weight(m,q):
        f=fs(m)
        if len(f) not in (2,4,6) or len(set(f))!=len(f) or f[0]!=d or d*f[1]<=q:return 0
        ds=[(1,1)]
        for p in f:ds += [(j*p,-s) for j,s in ds]
        a=sum(s*(1-2*log(j)/log(m)) for j,s in ds if j*j<m)
        return a if abs(a)>1.e-10 else 0
    cells=defaultdict(list)
    direct=central=means=bound=var=off=diag=0.;rect=col=0
    for q in range(Q,2*Q):
        if sp[q]!=q or n%q==0 or q==d:continue
        for b in range(B+(n*pow(q,-1,d)-B)%d,2*B,d):
            m=n-q*b
            if m<=1 or gcd(m,n)>1:continue
            H=weight(m,q)
            if H and b==sp[b]:central+=H
            cells[q,b%(d*W)].append((b,H))
    grids=defaultdict(dict)
    for (q,b0),edges in cells.items():
        Hbar=sum(w for _,w in edges)/len(edges)
        for b,w in edges:
            if sp[b]!=b:continue
            j=q//d;k=b//(d*W)
            g=grids[q%d,b0,j//block,k//block]
            g[q,b]=(w-Hbar,w)
            direct+=w-Hbar;means+=Hbar
    assert abs(central-means-direct)<1.e-8
    for edges in grids.values():
        qs=sorted({q for q,b in edges});bs=sorted({b for q,b in edges})
        T=D=S=0.
        for q in qs:
            for b in bs:S+=edges.get((q,b),(0,0))[0]
        for q in qs:
            for t in qs:
                inner=squares=0.
                for b in bs:
                    z=edges.get((q,b),(0,0))[0]*edges.get((t,b),(0,0))[0]
                    inner+=z;squares+=z*z
                T+=inner*inner
                D+=inner*inner if q==t else squares
        Bnd=(len(qs)*len(bs))**.5*max(T,0.)**.25
        assert abs(S)<=Bnd+1.e-8
        bound+=Bnd;var+=T;diag+=D;off+=T-D
        for q,t in combinations(qs,2):
            for b,c in combinations(bs,2):
                es=((q,b),(t,b),(q,c),(t,c))
                if not all(abs(edges.get(e,(0,0))[1])>0 for e in es):continue
                A=[(n-f*h)//d for f,h in es];u=(t-q)//d;v=(c-b)//(d*W)
                assert A[0]*A[3]-A[1]*A[2]==-n*W*u*v
                assert all(x!=0 for x in (u*n+W*v*q*t,u*n-W*v*q*t))
                vs=[q,t,b,c,*A]
                rect+=1;col+=any(gcd(x,y)>1 for x,y in combinations(vs,2))
    assert abs(var-diag-off)<1.e-7 and abs(direct)<=bound+1.e-7
    assert arrays(n)[2]==[1.,-1.]
    print(n,d,Q,W,"central,means,residual,box bound",*[round(x,5) for x in (central,means,direct,bound)],
          "diagonal,off",round(diag,5),round(off,5),"rectangles, overlap",rect,col)
for item in ((16010,3,32),(65536,3,32),(262144,3,64),(1048576,3,128),(1048576,7,128),(1051058,5,128)):
    run(*item)
```

### local.py

```python
"""Enumerate the residue masks, and verify a genuine four-corner example."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
from sys import path
path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def local(p):
    K=p-1
    hist=[0]*16
    for q,r,b,c in product(range(1,p),repeat=4):
        flags=[(x*y)%p!=1 for x,y in ((q,b),(q,c),(r,b),(r,c))]
        hist[sum((1<<i)*ok for i,ok in enumerate(flags))]+=1
    beta=F(K-1,K)
    ans=[]
    for s in range(16):
        actual=F(sum(count for h,count in enumerate(hist) if h&s==s),K**4)
        pred=beta**s.bit_count()+(F(K-1,K**4) if s==15 else 0)
        assert actual==pred
        ans.append(actual)
    return ans


def product_check(ps):
    tables=[local(p) for p in ps]
    beta=prod(F(p-2,p-1) for p in ps)
    alpha=prod(F(p-1,p) for p in ps)
    corr=prod(1+F(1,(p-2)**3) for p in ps)-1
    for center in (beta,alpha):
        actual=sum((-center)**(4-s.bit_count())*prod(t[s] for t in tables) for s in range(16))
        assert actual==(beta-center)**4+beta**4*corr
    print("local primes",ps,"relative cycle excess",corr)


def witness():
    sp=least_factors(200000)
    d,Q=3,32
    for n in range(16000,62000,2):
        if n%d==0:continue
        W=2
        while 4*W*Q**2<n:W*=2
        low=n//(5*Q)
        if low<=2*Q:continue
        qs=[q for q in range(Q,2*Q) if sp[q]==q and n%q]
        for q,r in combinations(qs,2):
            if (r-q)%d or q//d//8!=r//d//8:continue
            bs=[b for b in range(low,2*low) if sp[b]==b and (n-q*b)%d==0 and n%b]
            for b,c in combinations(bs,2):
                if (c-b)%(d*W) or b//(d*W)//8!=c//(d*W)//8:continue
                a=[(n-x*y)//d for x,y in ((q,b),(q,c),(r,b),(r,c))]
                if not all(k>2*Q and sp[k]==k and n%k for k in a):continue
                u=(r-q)//d;v=(c-b)//(d*W)
                assert a[0]*a[3]-a[1]*a[2]==-n*W*u*v
                if len(set([q,r,b,c]+a))<8:continue
                assert arrays(n)[2]==[1.,-1.]
                print("actual rectangle",n,d,Q,W,(q,r),(b,c),a,"det",a[0]*a[3]-a[1]*a[2])
                return (n,d,Q)
    raise AssertionError("no true rectangle")


product_check((3,5,7))
product_check((11,13,17))
witness()

def original_controls(n):
    from fractions import Fraction
    from math import gcd,log
    from sys import path
    path.insert(0,"attack/src")
    from check_cofactor_switch_matching import least_factors
    sp=least_factors(n)
    B=[Fraction(0),Fraction(0)];U=B.copy();off=B.copy()
    genuine=[0.,0.];by_mass=[0.,0.];squares=powers=0
    for m in range(2,n):
        if gcd(m,n)>1 or sp[m]**3<=n:continue
        p=sp[m];q=m//p
        assert q==1 or sp[q]==q
        sign=-1 if q==1 else 1
        base=Fraction(p-1,p-2)
        if q!=1 and q!=p:base*=Fraction(q-1,q-2)
        v=n-m
        t=sp[v] if v>1 else 1;rest=v
        while t>1 and rest%t==0:rest//=t
        mangoldt=log(t) if t>1 and rest==1 else 0.
        squares+=int(q==p and mangoldt>0)
        powers+=int(v!=t and mangoldt>0)
        by_mass[0 if sign<0 else 1]+=mangoldt
        genuine[0]+=sign*mangoldt;genuine[1]+=mangoldt
        for i,control_sign in enumerate((1,-1)):
            weight=base*(1+control_sign*sign)
            U[i]+=weight;B[i]+=sign*weight
            if v>1 and rest>1:off[i]+=weight
    assert B[0]==U[0]>0 and B[1]==-U[1]<0 and min(off)>0
    P,S=by_mass
    assert abs(genuine[0]-(S-P))<1.e-7 and abs(genuine[1]-(S+P))<1.e-7
    print(n,"physical ratios genuine,plus,minus",round(genuine[0]/genuine[1],6),B[0]/U[0],B[1]/U[1],
          "positive squares/powers",squares,powers,"off-prime-power control fractions",
          *[round(float(a/b),6) for a,b in zip(off,U)])
for n in (16010,65536,100010):original_controls(n)
```

### sift.py

```python
"""Sift the actual first cofactor against the genuine second semiprime list."""
from collections import defaultdict
from itertools import combinations
from math import gcd, log, prod
from sys import path
path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,W):
    sp=least_factors(n)
    ps=[p for p in (2,3,5,7) if n%p and W%p]
    alpha=prod(1-1/p for p in ps)
    beta=prod(1-1/(p-1) for p in ps)
    ratio=prod(1-1/(p-1)**2 for p in ps)
    assert abs(beta/alpha-ratio)<1.e-12
    bulk_lo=n//5;bulk_hi=n-bulk_lo
    total=joint=means=alternate=0.
    for d in (11,13,17):
        if n%d==0:continue
        for q in range(31,81):
            if sp[q]!=q or n%q==0:continue
            cells=defaultdict(lambda:[0,0,0.])
            divisors=defaultdict(float)
            m0=d*((n*pow(d,-1,q))%q)
            for m in range(bulk_lo+(m0-bulk_lo)%(d*q),bulk_hi+1,d*q):
                a=m//d;b=(n-m)//q
                if gcd(m,n)!=1 or gcd(m*(n-m),W)!=1:continue
                N,F,G=cells[b%(d*W)]
                ok=int(all(a%p for p in ps))
                weight=2*log(q)/log(q*b) if b>q and sp[b]==b else 0.
                cells[b%(d*W)]=[N+1,F+ok,G+weight]
                total+=weight;joint+=ok*weight
                if weight:
                    for k in range(len(ps)+1):
                        for pp in combinations(ps,k):
                            e=prod(pp)
                            if (n-q*b)%(d*e)==0:divisors[e]+=weight
            means+=sum(F*G/N for N,F,G in cells.values())
            alternate+=sum((-1)**k*divisors[prod(pp)] for k in range(len(ps)+1) for pp in combinations(ps,k))
    assert abs(joint-alternate)<1.e-7 and abs((joint-means)-(joint-ratio*means+(ratio-1)*means))<1.e-8
    assert arrays(n)[2]==[1.,-1.]
    print(n,W,ps,"actual, product of means, corrected product, local prediction",
          *[round(v,5) for v in (joint,means,ratio*means,beta*total)])
for args in ((65536,2),(65536,6),(100010,6),(1048576,6),(1048576,12)):run(*args)
```

### terminal.py

```python
"""Two maximal prefixes through sqrt(n), at the true physical input."""
from collections import defaultdict
from math import gcd,isqrt,log
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,W=6):
    sp=least_factors(n);lo,hi=n//8,n-n//8
    def profile(kmax,eta):
        rows=defaultdict(dict);physical={}
        for m in range(lo,hi+1):
            if gcd(m,n*W)>1:continue
            f=[];a=m
            while a>1:p=sp[a];f.append(p);a//=p
            if len(f)%2 or len(f)>kmax or len(f)!=len(set(f)) or f[0]<=n**eta:continue
            d=1;i=0
            while i<len(f) and d*f[i]<=isqrt(n):d*=f[i];i+=1
            if i==len(f):continue
            assert i>=len(f)//2 and (d*f[i])**2>n and d*d<=n
            ds=[(1,1)]
            for p in f:ds += [(e*p,-s) for e,s in ds]
            weight=sum(s*(1-2*log(e)/log(m)) for e,s in ds if e*e<m)
            if abs(weight)<1.e-10:continue
            rows[d][m]=weight;physical[m]=(weight,d,len(f)-i)
        return rows,physical
    left,A=profile(4,.05);right,D=profile(6,.035)
    wanted=sum(A[m][0]*D[n-m][0] for m in A if n-m in D)
    joint=means=0.;both=mono=hits=0
    pieces=[0.]*4
    selected=defaultdict(set);diagonal=shifted=0.
    for d,le in left.items():
        for q,ri in right.items():
            if gcd(d,q)>1:continue
            m0=d*(n*pow(d,-1,q)%q);cells=defaultdict(lambda:[0,[0.,0.],[0.,0.]])
            prime_lists=defaultdict(lambda:[[],[]])
            for m in range(lo+(m0-lo)%(d*q),hi+1,d*q):
                if gcd(m,n)>1 or gcd(m*(n-m),W)>1:continue
                w=le.get(m,0.);v=ri.get(n-m,0.)
                cell=cells[m%W];cell[0]+=1
                i=int(bool(w) and A[m][2]>1);j=int(bool(v) and D[n-m][2]>1)
                cell[1][i]+=w;cell[2][j]+=v;pieces[2*i+j]+=w*v
                joint+=w*v
                if n==16010:
                    lists=prime_lists[m%W]
                    if w and i==0:lists[0].append((m//d,w))
                    if v and j==0:lists[1].append(((n-m)//q,v))
                if w and v:
                    hits+=1;both+=sp[d]!=d and sp[q]!=q
                    mono+=A[m][2]==1 and D[n-m][2]==1
            for res,(ll,rr) in prime_lists.items():
                N=cells[res][0]
                for a,w in ll:
                    for b,v in rr:
                        delta=d*a+q*b-n
                        if delta==0:
                            diagonal+=(1-1/N)*w*v;continue
                        assert delta%(d*q*W)==0
                        h=delta//(d*q*W);K=h*W;x=a-K*q;y=b-K*d
                        assert x>0 and y>0 and x*y==a*b-K*n
                        if abs(K)<min(a,b):assert gcd(a*b,x*y)==1
                        key=(a,b,h)
                        if key in selected or len(selected)<24:selected[key].add((d,q))
                        shifted+=w*v/N
            for N,F,G in cells.values():
                for i in range(2):
                    for j in range(2):
                        term=F[i]*G[j]/N;means+=term;pieces[2*i+j]-=term
    if n==16010:
        for (a,b,h),seen in selected.items():
            K=h*W;V=a*b-K*n;back=set()
            for j in range(1,isqrt(V)+1):
                if V%j:continue
                for x,y in ((j,V//j),(V//j,j)):
                    if (a-x)%K or (b-y)%K:continue
                    q=(a-x)//K;d=(b-y)//K
                    if d not in left or q not in right or gcd(d,q)!=1:continue
                    m=d*a;v=q*b
                    if m not in left[d] or v not in right[q]:continue
                    if not (lo<=n-v<=hi and lo<=n-m<=hi):continue
                    if gcd(m*(n-m)*v*(n-v),W*n)>1:continue
                    back.add((d,q))
            assert back==seen
        assert abs(diagonal-shifted-pieces[0])<1.e-6
        print("reversed factor tables, diagonal correction, off-center",len(selected),round(diagonal,6),round(shifted,6))
    assert abs(joint-means-sum(pieces))<1.e-6 and abs(joint-wanted)<1.e-7 and arrays(n)[2]==[1.,-1.]
    print(n,"joint, product, residual",round(joint,6),round(means,6),round(joint-means,6),
          "total/both composite tags/both terminal cofactors prime",hits,both,mono)
    print("residual by single/multiple terminal cofactors",*[round(x,6) for x in pieces])
for n in (16010,65536,30030,262144,1048576):run(n)
```
