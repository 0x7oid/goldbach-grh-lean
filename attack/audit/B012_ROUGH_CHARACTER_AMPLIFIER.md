# An exact character amplifier on the cube-root-rough support

Issue #9 requires one fixed c>0 with B≤(1−c)U at every required even n. Each rough unit m with 1<m<n and P⁻(m)³>n receives Λ(n−m) once. Let P and S denote the prime and semiprime portions, counting squares once. Then B=S−P, U=S+P and c=1/4 asks for M=7P−S≥0. The reductions below are on paper. The exact inequality has no strict-checker verdict.

## The character identity and its principal term

Write F(m)=7 on the prime part, −1 on the semiprime part and zero elsewhere. Put G(v)=Λ(v) on ordinary prime powers with (v,n)=1 and 1<n−v<n, and zero elsewhere on the integers. These exclusions preserve the original convolution exactly. Take a power of two D with D³≤n, let q=nD and let l be the smallest prime not dividing n. Use the set of multipliers

    A = {a : D/l < a ≤ D, gcd(a,n)=1},     L = |A| > 0.

Every multiplier is a unit modulo q. Two distinct members cannot divide one another, since a proper quotient would have a prime factor at least l. For a Dirichlet character χ modulo q define

    Wχ = |Σ_{a∈A} χ(a)|² / L,     Fχ = Σ_m F(m)χ(m),
    Tχ = Σ_v G(v)χ(n−v),           Vχ = Σ_v G(v)χ(v).

Their exact signed identity is

    M = (1/φ(q)) Σχ Wχ Fχ conjugate(Tχ).                                  (1)

Indeed the character average retains precisely am≡b(n−v) mod q. Both sides are positive and smaller than q. If a≠b, b/gcd(a,b)>1 divides m, contrary to roughness since b≤D. If a=b then m+v=n. Every physical summand occurs exactly L times with its original coefficient. This also proves the identity with each of the matched parity controls, and with arbitrary bounded right coefficients. The amplifier introduces no assumption on the sign.

Take D between a fixed positive constant times n^δ and n^δ for 0<δ<1/3. Inclusion-exclusion counts L=(1−1/l)Dφ(n)/n+O(τ(n)). Since φ(q)=Dφ(n), the principal character contributes

    M₀ = ((1−1/l)(7−log 2)+o(1)) n/log n.                                (2)

Here the ordinary prime number theorem gives ΣG=(1+o(1))n. Counting balanced semiprimes by their smaller prime gives ΣF=(7−log 2+o(1))n/log n. Both estimates are uniform in the unit exclusion as in the preceding [density calculation](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md#what-neighboring-affine-determinants-test). In particular 1−1/l≥2/3. The positive term (2) leaves the obligation to bound the signed nonprincipal sum below by −M₀. Taking absolute values or keeping only the principal term does not establish (1)'s sign.

At n=1006, D=8, A={3,5,7}, direct integer counts and all 4016 characters agreed. The genuine principal term was 791.837967 and the remaining characters contributed 547.838246. For the plus control the corresponding values were 600.546805 and −742.859720. Its total was −142.312915. The minus control gave a positive total of 2297.254137. The synthetic calculations omit the common positive normalization, as it cancels from B/U. They use the full repository control on coprime inputs and verify B=U and B=−U on the original rough support. Thus a positive principal term occurs even for a control that fails strict domination.

## The exact short character twists of the genuine prime sum

For s|D define K_s={1+nsj modulo q}. This is the kernel of reduction from units mod q to units mod ns. Given χ let s be the smallest such divisor for which χ is trivial on K_s. For odd u modulo D set

    Hχ(u) = χ(1−n/u mod q),

where an inverse modulo D suffices. Write Hχ=Ση cχ,η η in the ordinary characters modulo D. Then

    Tχ = χ(−1) Ση cχ,η Vχη.                                                (3)

This follows from n−v=−v(1−n/v) on units. For s≤2 the short function is constant. For s≥4 its coefficients are supported on exactly the primitive characters modulo s, lifted to D. All those coefficients have modulus 1/√(s/4).

To verify the last assertion, average Hχ(tu) conjugate(Hχ(u)) over odd u mod D. The argument of χ in the product equals 1+n(1−1/t)/(u−n). As u varies, 1/(u−n) permutes the odd residues. If 2^j exactly divides t−1 with j<log₂ D, the arguments run uniformly over K_{2^j} outside K_{2^{j+1}}. The average of χ there is 1 for 2^j≥s, −1 for 2^j=s/2 and zero below. At t=1 the average is 1. For s≥4 this is also the average of the primitive characters modulo s at t, by subtracting the two complete character sums at s and s/2. Multiplicative Fourier inversion identifies the squared magnitudes. The computation works also when n has only one factor of two. Testing triviality on one guessed generator of K₁ would fail in that case.

The arithmetic input for the following estimates is Dirichlet ERH. On nonprincipal ordinary twists, |Fχ| and |Vχ| are O(√n log^C n) at these polynomial moduli. For the prime term use the Dirichlet explicit formula. For semiprimes use the two nonprincipal prime sums on dyadic factor ranges with a separated product cutoff, half the ordered count and the square correction. Removing the bases dividing n and the endpoint costs at most log powers on the prime leg. These estimates concern the true primes in the two arrays. Applying the bound for Vχ directly to Tχ would discard the shift. [Derivation of the uniform prime and semiprime twist estimates](B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md)

Two families make a negligible contribution to (1).

1. For every fixed sufficiently large K, discard all nonprincipal characters induced from h=ns₀, where s₀ is the largest power of two at most D/(log n)^K. Their contribution is O(n log^C n √(s₀/D)) for an absolute C. Indeed W averages to 1 over those characters including the principal, since the multipliers are distinct modulo h. Orthogonality bounds their mean W|T|² by (1+D/s₀)/L times the sum over j≤q of |Σ_{a t=j}G(n−t)|². Each such coefficient is bounded by τ(j)log n. The bound Σ_{j≤q}τ(j)²≪q log³(2q) follows from τ²≤d₄ and the elementary divisor sum. Use L≫D/log log n, Cauchy, the nonprincipal bound on F, and the normalization φ(h)/φ(q)=s₀/D. The principal term (2) is retained separately.
2. In every remaining row χ of depth s one may discard any set of at most √s/(log n)^K primitive neighbors η, even if chosen using the row data. Each ordinary twist χη is nonprincipal because χ is nontrivial on K_{s/2} and has 2-part conductor 2^{v₂(n)}s, strictly greater than s. Now (3), the two ordinary twist bounds, and the mean 1 of W give total cost O(n log^{2C−K}n). This argument uses the actual equal coefficient magnitudes. The coefficient phases still enter the retained sum.

After these deletions a sufficient missing estimate is that the real part of the retained sum in (1), with (3) inserted, is ≥−M₀+ε n/log n for every sufficiently large even n and some fixed ε>0. A finite bridge would then be needed. At n=1006 the two primitive neighbors of depth 8 contributed +229.1878 and +163.1022 after summing full rows. Within the first of them individual real terms ranged from −7.7567 to +13.0159. The expansion was replayed against the original shifted sum at every character.

## A physical check on the last conductor level

The contribution to (1) from characters induced modulo q/2 is (M+E₊+E₋)/2, where E₊ and E₋ sum F(m)G(v)/L on the ordered rows

    am − b(n−v) = ± q/2,     a,b∈A.                                       (4)

All these rows have a≠b and gcd(a,b)=1. A common divisor would divide nD/2 and be coprime to nD. If a=b then a must be 1 or divide nD/2, and equivalently the original congruence modulo n forces m=n−v, giving no nonzero lift. The zero lift is the exact diagonal proved above. Hence the top-level contribution is (M−E₊−E₋)/2. At n=548 and D=8 the ordered multiplier pair (5,7) contributed −2.077483 at the positive lift and +86.424811 at the negative lift. Each value includes the actual prime-power weight, all admissible m, and division by L.

## Grouping equal phases and counting the actual target quotients

The proposed grouping after (4) can be done exactly. Fix a depth s≥4 and a primitive short character η modulo s. Sum its contribution to (1) over all χ at that depth, including their actual coefficients from (3). The result is

    (2/(D L)) Σ_{a,b∈A} Σ_{am+bv=k n, k odd} F(m) G(v) η(b/k).             (6)

Here b/k is taken on units mod s. This formula includes every admissible target quotient k, with its multiplicity. In particular a=b, k=b contributes 2M/D to every primitive neighbor.

To derive (6), fix the restriction ω of χ to K₁. The remaining characters in the group differ by ordinary characters modulo n. Orthogonality among them forces am+bv=kn and leaves ω(1−nk/(bv)). In conjugate(cχ,η), use the average of conjugate(ω(1−n/u))η(u) over odd u modulo D. The normalized average over the ω of exact depth s is 1 when the ratio of the two arguments lies in K_s, −1 on K_{s/2} outside K_s, and zero otherwise, by subtraction of the two subgroup character sums. The test at K_s is exactly ku≡bv mod s. For k even both congruences fail. For odd k the term averaged on the class modulo s/2 vanishes by primitivity of η. The remaining average is 2η(bv/k)/φ(s). The factor conjugate(η(v)) cancels v, and the fraction of the ω at depth s is s/(2D). These factors give (6).

One may now divide a,b,k by g=gcd(a,b), since g is coprime to n. The quotient equations are um+wv=tn with (u,w)=1. The phase is η(w/t), independent of g. The exact multiplier for this reduced pair counts the g with gu,gw∈A. Summing all primitive η at depth s assigns a positive weight at k=b mod s and a negative weight at k=b+s/2 mod s. Equivalently use k=b+j s/2, coefficient (s/(2DL))(−1)^j, and |j|<2D/s. For j≠0 one must have g|j, so all contributing common factors in the high levels are at most polylogarithmic. None of these cancellations changes the original mass. For n=4096 and D=16 the two short characters indexed (0,1) and (0,3) in the replay give 507.6713±173.0867i from (6). Combining the four primitive neighbors reproduces the independently computed real top level.

There is also a density comparison that can be evaluated within the required error scale. In the following comparison restrict G to ordinary primes v>2D. This changes the **physical** full margin by O(D log n+√n log²n); make this truncation before applying (1), rather than discarding powers independently from arbitrary quotient sums. Each remaining row has (t,uw)=1. Indeed m is rough and v is a prime larger than u, and both u and w are units mod n.

For fixed u,w,t let I be the interval of candidate m coming from 1<m<n and 2D<(tn−um)/w<n−1. Choose y a small fixed positive constant times log n so the product of all primes ≤y is ≤n^κ, with δ+κ<1/2. Form W from primes ≤y not dividing nu and J as the product of all distinct prime divisors of nuW. On m≡tn/u mod w replace G((tn−um)/w) by (J/φ(J)) times the indicator that the integer v=(tn−um)/w is coprime to J. Since (t,u)=1 and m is a unit mod n, v is already a unit at nu. Under Dirichlet ERH its frozen row sum equals

    (nu/φ(nu)) (Σ_{m∈I} F(m))/φ(w)
      × ∏_{p≤y, p∤nuw} [p/(p−1)] [1 − 1_{p∤t}/(p−1)]
      + O(W √n log^C n).                                                   (7)

Every F input is a unit modulo wW by the cube-root cutoff. To check the factors, enumerate reduced residues of m modulo wW subject to the one class mod w. At a prime p|W dividing w, lifting from w to pw makes exactly 1/p of the possible v divisible by p. This cancels the density factor p/(p−1). At p∤w there is one excluded unit residue when p∤t and none when p|t. The number of possible residue lifts is at most W. The stated subinterval estimate for F in each such class gives (7). The factors in J/φ(J) cost at most log powers. Across a full retained depth there are L² choices of a,b and O(1+D/s) choices of j with their true weight s/(2DL), so the total error over all high depths is O(D n^κ √n log^C n)=o(n/log n).

Equation (7) evaluates the chosen comparison. Replacing the true reflected primes by it in (6) needs a separate estimate. With y=5 at n=4096 the actual-minus-frozen contributions were +20.730491 at j=−1 and −41.460494 at j=1 at the last level. The corresponding full signed half-difference was 1609.031968 for the truncated genuine primes, 1823.700000 for the frozen weight and 1768.670651 for its residue-density expression. The exact number of admissible unit classes in (7) was also checked independently.

## Summing the density comparison over all high levels

For y a small fixed positive constant times log n, the full frozen contribution over the high levels **can** be evaluated. Let J₀ be the product of all distinct primes dividing n or at most y. Use the single array Gᵧ(v)=(J₀/φ(J₀))1_{(v,J₀)=1} on 2D<v<n−1. In the full transfer this array can replace the row-dependent frozen weights in (7) up to o(n/log n).

At j=0, roughness forces a=b and u=w=1, so there is no change. For j≠0 write g=gcd(a,b), a=gu, b=gw, g|j and t=w+(j/g)s/2. The difference between the row-specific and global frozen weights is bounded in absolute value by

    (log log n)^C Σ_{p|u, p>y} (1/p + 1_{p|t}).

Indeed the new density factors are p/(p−1), and a forbidden v divisible by such a p is equivalent to p|t. The total density multipliers cost only powers of log log n at this choice of y. At T≤max(u,w)<2T the number of rough m in the row is O(n(log log n)^C/(T log n)), uniformly. The progression for m has step w and lies in a segment with O(n/T) positions. If (t,w)>1 it contains no rough input. Otherwise a one-dimensional upper sieve on the progression removes one residue per prime not dividing w; use any sufficiently small fixed power of n for the sieve limit since n/T≫n^(2/3). Primes dividing w cost at most w/φ(w).

For p|u there are O(T/p) choices for u. There are O(T) possible w for the 1/p term. For p|t there are only O(T/p) such w, since w lies in one class modulo p and p≤2T. Summing these bounds over p>y costs O(T²/y). Sum the resulting geometric dyadic bound up to T≤D/g; sum 1/g over g|j at a cost of (log log n)^C. There are O(D/s) nonzero j with normalization O(s/(DL)). Summing the O(log log n) high depths gives total error O(n(log log n)^C/(y log n)).

For the global array, summing all depths is once again the exact integer identity (1). Its physical value is

    (n/φ(n)) F₀ ∏_{p≤y, p∤n} p(p−2)/(p−1)² + o(n/log n)
      = 𝔖(n) F₀ + o(n/log n),                                               (8)

where F₀=ΣF and 𝔖(n) is the binary Goldbach singular series. Every left input is a unit at the small primes; at p∤n the fraction of units also avoiding n is (p−2)/(p−1). Apply the conditional residue estimate for F to the at most n^κ small-modulus classes. The restriction v>2D costs O(D(log log n)^C). Extending the product costs O((log log n)^C/y) in its coefficient. Similarly ΣGᵧ=n+o(n): inclusion-exclusion costs at most 2^ω(n) times the product of primes ≤y in the integer count, before the logarithmic density multiplier. Its principal term thus agrees with (2) to o(n/log n). Its low nonprincipal term is negligible by the same divisor second-moment bound following (3), since Gᵧ is logarithmically bounded. This evaluates all the high frozen levels together as 𝔖(n)F₀−M₀+o(n/log n), without imposing an independent sign on a row.

Consequently the unproved estimate here is a lower bound of −𝔖(n)F₀+ε n/log n for the sum over s>s₀ of the signed row discrepancies between the true primes and the row-specific frozen weights in (7), with coefficients (s/(2DL))(−1)^j. This would suffice at large n together with an exact finite bridge. At 4096 the global and row-specific frozen top levels at the diagnostic cutoff y=5 were 1803.375000 and 1823.700000. No asymptotic error size is inferred from this example.

The comparison also reaches a fixed small power of n. For Y=n^(1/(log log n)²), (8) still holds with absolute error o(n/log n). To see this, sieve the two nonnegative left profiles separately. At every squarefree r≤n^(1/4) composed of primes ≤Y outside n, the class m≡n mod r has main term ΣFᵢ/φ(r) and ERH remainder O(√n log^C n). Its local density is 1/(p−1), bounded in sieve dimension one uniformly after omitting primes dividing n. The fundamental lemma of the linear sieve at level n^(1/4) now has parameter (log log n)²/4; its relative error beats any fixed power of 1/log n, and the summed progression remainders are O(n^(3/4+o(1))). Multiplying by J₀/φ(J₀) costs log powers. For the unweighted v count use local density 1/p; prime divisors of n above Y exclude at most O(n log n/Y) candidate integers. The row-dependent versus global difference still tends to zero after inserting the extra factor O(log Y) in its numerator. This argument evaluates the total without enumerating the product of all primes up to Y. [Linear sieve input and conventions](B012_W5_LICHTMAN_SEMIPRIME_STRIKE.md)

More generally, given any fixed tolerance θ>0, choose 0<γ<δ sufficiently small and take Y=n^γ. The same global argument at sieve parameter 1/(4γ) gives an error bounded by θ 𝔖(n)n/log n at large n: apply the relative upper and lower sieve errors to Σ1_prime and Σ1_semiprime before taking their signed combination. The ordinary global v count has relative error of the same adjustable order. The low nonprincipal estimate and the global versus row-specific comparison still have o(n/log n) errors because the weights cost only log powers and Y is a positive power. This is a fixed-tolerance estimate for the **sum** of frozen levels; it does not assert an arbitrarily small relative error for a fixed γ on each row. It removes the need to test the small primes one at a time. Every remaining nonprime v with nonzero frozen weight has all prime factors above n^γ and at most ⌊1/γ⌋ factors counted with multiplicity.

**Next untested estimate.** Split the true-minus-frozen signed rows at Y=n^γ by the number of prime factors of the reflected v. Start with v a product of two distinct primes above Y. For each reduced u,w and quotient t=w+h s/2 retain the interval for the smaller factor, the constraint um+wv=tn, and the signed weight (−1)^h. Compare this contribution with the true-prime contribution across the same h and the same common-multiplier counts. Check where the opposite h signs sample genuinely different local densities before taking absolute values. All higher factor counts and the physical h=0 must ultimately be included.

## The fourth-moment obstruction in the preceding handoff

For the real sign test in [the handoff](B012_REFLECTION_SIGNATURES.md), the fourth cumulant with two semiprimes is −2S_H plus a nonnegative contribution from connected square products. For four mean-zero sign characters the index cumulant is −2 when all labels coincide, +1 for four different labels whose product is a square, and zero otherwise. A giant prime label can coincide with a distinct rough input only at its physical reflection, so the all-equal terms give exactly −2S_H.

There is an actual extra term at n=117710, H=6. Take semiprimes 57521=97·593 and 26093=97·269, and primes 20063 and 30539. Their four squarefree labels have supports {3,97,593,20063}, {3,97,269,30539}, {3,269,20063}, {3,593,30539}. Their product is a square although no two coincide. This falsifies exact equality with −2S_H.

Here is a paper bound for the extra contribution with H polylogarithmic. For a connected tuple of two distinct primes larger than n/H and two distinct squarefree semiprimes above n/H, both large primes must occur in reflected slots. Each occupied slot has one such prime and multiplier k<H. Four occupied slots would leave nowhere to put a prime factor occurring once among the two semiprimes, since those factors exceed n^(1/3). Thus precisely two slots are occupied. A large-prime cycle forces all its multipliers to be 1 by the previous cycle argument, which would give equal labels. The two paths starting at the semiprimes have lengths 0,1 or 2 and total length 2. For the path from s write its last reflected integer as b. Successively substituting n−x=k p gives s=Tn+d b. For path lengths 0,1,2 the values of T are 1, 1−k₁, 1−k₁+k₁k₂; d has magnitude the product of the multipliers and sign (−1)^(length+1). Connectedness forces every k>1. In particular 0<|T|<n^(1/3) for large n, so a prime factor of s cannot divide its own b.

If the semiprime factors are all distinct, the two residual slots must each contain two of them, since three would exceed n. The preceding exclusion forces each residual to be a multiple of the opposite semiprime. Closing the cycle again forces every multiplier to be 1 by H⁴<n−1. If the semiprimes instead share g, write s₁=gu, s₂=gv. The two residuals must be vA and uB. If K is the product of the two large-edge multipliers, the square condition gives KAB=Z². The two path congruences imply g²≡Z² mod n, since d₁d₂=K. Equality over the integers is impossible since K>1 has a prime divisor below g. Also A,B<n^(2/3), K<H², g<n^(2/3). Thus g²−Z²=kn with 0<|k|≪H²n^(1/3). Each k gives at most a divisor factor of choices for g,Z. Given the path multipliers, Z gives a divisor factor of choices for A,B. The linear equations for u,v have nonzero determinant g²−Z² and at most one solution. Including the log weight and the polylogarithmic path choices costs O_ε(n^(1/3+ε)) overall. This upper bound for extra fourth-moment terms still provides no lower bound for the prime-pair mass.

A different exact moment uses independent uniform complex phases on primes, extended multiplicatively to positive rationals. Set Zₓ=ε(x/(n−x)). Then E[ZₓZᵧ]=1 exactly at x+y=n and zero elsewhere, by cross multiplication. In a product whose numerators are all cube-root rough, expectation 1 requires the integer numerator and denominator products to agree. Each denominator must therefore also be rough. A prime input above n^(2/3) can occur in a denominator only as the whole physical reflection, with equal total multiplicity. Removing those pairs leaves only semiprime factors or other unused inputs. This explains why preserving the orientation of the factors removes the spurious four-sign witness. Equation (1) uses the corresponding integer divisibility directly.

## A signed projection in the dense upper cofactor band

In the balanced separated shell of Waves 53, 57, 62 and 64, take M₁=⌊n^(3/5)⌋, X=⌊n/(4M₁)⌋, H=⌊n^(4/5)⌋. Here M₁ is a length, distinct from the margin M. Fix distinct prime b,c∈[M₁,2M₁) not dividing n. Keep (d,bc)=(h,bc)=1 and a≠0,c modulo b. For every signed harmonic H/2<|h|≤H, reciprocity gives the exact phase

    e_b(nh/(ad)) e_d(nh/(bc))
      = e_bc(nh(c ā−1)/d) e(nh/(bcd)),                                   (5)

where the first three divisions are modular, ā is inverse modulo b, and the final exponential uses real division and e(x)=exp(2πix). In the new modulus bc the numerator cā−1 is −1 modulo c. On expanding the two unit groups in characters χ mod b and ψ mod c, the a sum has weight μ(a)log a χ((c−a)/a), the d sum has μ(d)log d conjugate(χψ)(d), and the h sum has (χψ)(h). The constant phases come from n, the two CRT inverses and −1 modulo c. Each Gauss coefficient is at most O(M₁^(−1/2)). The remaining e(nh/(bcd)) and the original sharp kernel (bd)⁻¹Σ_{j≤X}e(−hj/(bd)) have mixed variation O(X/M₁²) together on each signed (d,h) box. This follows by differentiating in the two log coordinates, since nH/M₁³ and HX/M₁² are bounded. Two partial summations therefore permit sharp partial sums on d and h, with the original logarithms.

Under Dirichlet ERH these partial sums for nonprincipal χψ are O_ε(M₁^(1/2+ε)) and O_ε(H^(1/2) M₁^ε). This uses Perron and the usual conditional subpower bounds for both L and its reciprocal to the right of 1/2. For χ nonprincipal the a sum is O_ε(M₁^(1−1/48+ε)). The rational function has a simple zero at the nonzero residue c, so its Kummer sheaf cannot be exceptional, for any order of χ. Partial summation restores log a. [Fouvry, Kowalski and Michel, Theorem 1.7 and the nonexceptionality test in Corollary 1.12](https://people.math.ethz.ch/~kowalski/weights-over-primes.pdf)

Consequently an arbitrary chosen set of ≤M₁^(41/48−δ) such character pairs per b,c costs o(M₁²X) in total for any fixed δ>0. Before counting the selected pairs, each costs O_ε((X/M₁²) M₁^(7/6−1/48+ε)). There is another option for families spread over χ. The map a↦(c−a)/a is injective on the admitted residues mod b, with bounded interval multiplicity. The squared a sums total O(M₁² log² n) over χ by orthogonality. Hence at most M₁^(1/3−δ) choices of ψ **per χ** cost o(M₁²X) in total. Both estimates include O(M₁²) possible prime pairs b,c, and apply to the separated shell in the stated sector. There is no per-harmonic conclusion after additional coupled cuts. [Sharp shell and cut transfer](B012_SHARP_SHELL_LOCALIZATION.md)

At n=1006 the complete signed unit-sector total was +3.145521 at (b,c)=(67,71) and −28.627041 at (71,67). In both cases the program checked the exact CRT numerator identity on all admitted a,d, then used all 244 signed unit harmonics and the original sharp cutoff. Neither estimate treats the full dense character family. The Möbius theorem is specific to the signed coefficients, and the original parity controls remain the independent check recorded above.

## Replay

From the repository root, extract the six programs into one fresh temporary directory and run them.

```sh
rep=$(mktemp -d)
python3 - "$rep" <<'PYTHON'
from pathlib import Path
import re, sys
source = Path('attack/audit/B012_ROUGH_CHARACTER_AMPLIFIER.md').read_text()
for name, code in re.findall(r'^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^```$', source, re.M | re.S):
    (Path(sys.argv[1]) / name).write_text(code)
PYTHON
python3 "$rep/b012_fourth_witness.py"
python3 "$rep/b012_rough_amplifier.py"
python3 "$rep/b012_final_lifts.py"
python3 "$rep/b012_switched_top.py"
python3 "$rep/b012_quotient_neighbors.py"
python3 "$rep/b012_frozen_quotients.py"
```

#### b012_fourth_witness.py

```python
"""Verify the four different squareclasses, their relation, and the oriented comparison."""
from math import prod,isqrt,gcd
from fractions import Fraction

def factors(x):
    out=[];p=2
    while p*p<=x:
        while x%p==0:out.append(p);x//=p
        p+=1
    return out+([x] if x!=1 else [])

n,H=117710,6
xs=[97*593,97*269,20063,30539]
sigs=[];phases=[]
for x in xs:
    assert H*x>n and gcd(x,n)==1 and min(factors(x))**3>n
    fs=factors(x*(n-x))
    sigs.append(frozenset(p for p in fs if fs.count(p)%2))
    phases.append(Fraction(x,n-x))
assert len(set(sigs))==4 and not(sigs[0]^sigs[1]^sigs[2]^sigs[3])
assert factors(xs[2])==[xs[2]] and factors(xs[3])==[xs[3]]
assert prod(phases)!=1 and all(x+y!=n for x in xs for y in xs)
assert (1+H**2)**3<n and H**4<n-1
print('connected tuple',xs,'labels',[sorted(s) for s in sigs],'oriented product',prod(phases))
```

#### b012_rough_amplifier.py

```python
"""Integer lifts, true character multiplicities and short Fourier support at q=nD."""
from collections import Counter,defaultdict
from cmath import exp,pi
from functools import cache
from itertools import product
from math import gcd,log,prod,fsum
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def local_units(p,e):
    q=p**e
    if p==2:
        if e==1:return [],{1:()}
        if e==2:return [2],{1:(0,),3:(1,)}
        order=2**(e-2)
        return [2,order],{(-1)**s*pow(5,j,q)%q:(s,j)
                          for s in range(2) for j in range(order)}
    order=(p-1)*p**(e-1)
    for g in range(2,q):
        j=0;a=1;v={}
        while a not in v and gcd(a,q)==1:v[a]=(j,);a=a*g%q;j+=1
        if len(v)==order:return [order],v
    raise ValueError(q)


def coords(q):
    least=least_factors(q);x=q;f=[];dims=[]
    while x>1:
        p=least[x];t=1;e=0
        while x%p==0:x//=p;t*=p;e+=1
        local,logtab=local_units(p,e)
        dims+=local;f.append((t,logtab))
    keys={u:tuple(j for t,logtab in f for j in logtab[u%t]) for u in range(1,q) if gcd(u,q)==1}
    return tuple(dims),keys


@cache
def roots(n):return [exp(2j*pi*k/n) for k in range(n)]


def fft(xs):
    n=len(xs);z=roots(n)
    if n%2 or n<=8:return [sum(v*z[h*k%n] for k,v in enumerate(xs)) for h in range(n)]
    a,b=fft(xs[::2]),fft(xs[1::2])
    return [a[h%(n//2)]+z[h]*b[h%(n//2)] for h in range(n)]


def transform(weights,dims,keys):
    arr={a:weights.get(u,0) for u,a in keys.items()}
    for i,k in enumerate(dims):
        buckets=defaultdict(list)
        for a,v in arr.items():buckets[a[:i]+a[i+1:]].append((a[i],v))
        for a,line in buckets.items():
            for j,v in enumerate(fft([w for _,w in sorted(line)])):arr[a[:i]+(j,)+a[i:]]=v
    return arr


def star(n,d):
    least=least_factors(n)
    z=next(p for p in range(2,n) if least[p]==p and n%p)
    return [a for a in range(1,d+1) if gcd(a,n)==1 and a*z>d]


def run(n,d):
    assert n%2==0 and d & (d-1)==0 and d**3<=n
    q=n*d;A=star(n,d);L=len(A)
    la,k,ctrl=arrays(n);least=least_factors(n);dims,ct=coords(q);N=len(ct)
    assert ctrl==[1.,-1.]
    left={m:7 if j==1 else -1 for m,j in enumerate(k) if j}
    right={n-v:w for v,w in enumerate(la) if w and n-v>1}
    models=[{},{}]
    for m in range(2,n):
        if gcd(m,n)>1:continue
        x=m;sign=1;w=1
        while x!=1:
            p=least[x];w*=(p-1)/(p-2)
            while x%p==0:x//=p;sign=-sign
        models[int(sign==-1)][m]=2*w
    ap=transform({a:1 for a in A},dims,ct);ff=transform(left,dims,ct)
    z=(0,)*len(dims)
    def char(i,u):return prod(roots(sz)[a*b%sz] for sz,a,b in zip(dims,i,ct[u%q]))
    for name,G in [('Lambda',right),('plus',models[0]),('minus',models[1])]:
        M=fsum(f*G.get(m,0) for m,f in left.items())
        if name!='Lambda':
            U=fsum(G.get(m,0) for m in left);B=fsum(-k[m]*G.get(m,0) for m in left)
            assert U>0 and B==(U if name=='plus' else -U)
        gg=transform(G,dims,ct)
        summands={i:abs(ap[i])**2/L*ff[i]*gg[i].conjugate()/N for i in ff}
        assert abs(sum(summands.values())-M)<1e-6
        E=Counter();integer_lifts=defaultdict(list)
        for a in A:
            for m,f in left.items():integer_lifts[a*m%(q//2)].append((a,m,f))
        for b in A:
            for t,g in G.items():
                for a,m,f in integer_lifts[b*t%(q//2)]:
                    delta=a*m-b*t
                    if delta:
                        assert gcd(a,b)==1 and abs(delta)==q//2
                        E[1 if delta>0 else -1]+=f*g/L
                    else:
                        assert a==b and m==t
        parent=fsum(v.real for i,v in summands.items() if char(i,1+q//2).real>0)
        final=M-parent
        assert abs(2*parent-M-E[1]-E[-1])<1e-6
        if name=='Lambda':final_Lambda=final
        print('amplifier',n,d,A,name,'margin,principal,rest,final level,positive/negative lift',
              *(round(x,6) for x in (M,summands[z].real,M-summands[z].real,final,E[1],E[-1])))
    # Decompose the signed true sum into ordinary prime twists. All d in this replay are >=8.
    sd,sk=coords(d)
    LL=transform({n-t:w for t,w in right.items()},dims,ct)
    TG=transform(right,dims,ct);cache_h={};top=Counter();rows=defaultdict(list)
    for i in ff:
        key=(i[0],i[1]%d)
        if key not in cache_h:
            H={u:char(i,1-n*pow(u,-1,d)) for u in sk}
            raw=transform(H,sd,sk)
            coeff={tuple(-j[k]%sd[k] for k in range(len(sd))):w/len(sk)
                   for j,w in raw.items() if abs(w)>1e-7}
            cache_h[key]=coeff
        check=0j
        for j,c in cache_h[key].items():
            ij=((i[0]+j[0])%dims[0],(i[1]+j[1]*(dims[1]//sd[1]))%dims[1],*i[2:])
            value=char(i,-1)*c*LL[ij]
            check+=value
            if j[1]%2==1:
                term=(abs(ap[i])**2/L*ff[i]*value.conjugate()/N).real
                top[j]+=term;rows[j].append(term)
        assert abs(check-TG[i])<1e-6
    assert abs(sum(top.values())-final_Lambda)<1e-6
    print('true finest primitive neighbors',[(j,round(top[j],4),round(min(rows[j]),4),round(max(rows[j]),4)) for j in sorted(top)])
    sd,sk=coords(d);tested=Counter()
    for i in dict.fromkeys([*list(ff)[:min(24,len(ff))],*sorted(ff)[::max(1,len(ff)//35)],*[(0,k,*([0]*(len(dims)-2))) for k in range(min(16,dims[1]))]]):
        s=1
        while s<d and any(abs(char(i,1+n*j)-1)>1e-8 for j in range(0,d,s)):s*=2
        H={u:char(i,1-n*pow(u,-1,d)) for u in sk}
        for v in range(1,min(n,80)):
            if gcd(v,n)==1:
                assert abs(char(i,n-v)-char(i,-1)*char(i,v)*H[v%d])<1e-7
        hats=transform(H,sd,sk);P=sum(abs(a)>1e-6 for a in hats.values())
        assert P==(1 if s<=2 else s//4)
        for j,w in hats.items():
            def eta(u):return prod(roots(sz)[a*b%sz] for sz,a,b in zip(sd,j,sk[u%d]))
            cond=next(h for h in [1]+[2**l for l in range(1,d.bit_length())]
                      if all(abs(eta(u)-1)<1e-8 for u in sk if (u-1)%h==0))
            assert (abs(w)>1e-6)==(cond==(1 if s<=2 else s))
            if abs(w)>1e-6:assert abs(abs(w)/len(sk)-1/P**.5)<1e-7
        tested[(s,P)]+=1
    print('short Fourier depths and support sizes',dict(tested))


if __name__=='__main__':
    for n,d in ((1006,8),(2048,8),(4096,16)):run(n,d)
```

#### b012_final_lifts.py

```python
"""Resolve the last two residue lifts by ordered coprime multiplier pair and sign."""
import sys
from math import gcd,log
from collections import Counter
sys.path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from b012_rough_amplifier import star


def rows(n,d):
    g,k,_=arrays(n);A=star(n,d);z=n*d//2
    f={x:7 if typ==1 else -1 for x,typ in enumerate(k) if typ}
    m=sum(h*g[n-x] for x,h in f.items())
    w=Counter();pp=Counter();ss=Counter()
    for a in A:
        for b in A:
            if gcd(a,b)>1 or a==b:continue
            for sign in (-1,1):
                u=(sign*z*pow(a,-1,b))%b if b>1 else 0
                key=(a,b,sign)
                for x in range(u,n,b):
                    if x not in f:continue
                    t=(a*x-sign*z)//b
                    if 1<t<n and g[n-t]:
                        v=g[n-t]/len(A);w[key]+=f[x]*v
                        (pp if f[x]==7 else ss)[key]+=v
    return m,w,pp,ss


if __name__=='__main__':
    got=0
    for n,d in [(1006,8),(2048,8),(4096,16)]+[(n,8) for n in range(514,1500,2)]:
        m,w,pp,ss=rows(n,d);neg=[j for j,x in w.items() if x<0]
        if neg and max(w.values())>0:
            a=min(w,key=w.get);b=max(w,key=w.get)
            print(n,d,'negative',a,round(w[a],6),'positive',b,round(w[b],6),'full level',round((m-sum(w.values()))/2,6));got+=1
            if got==4:break
    assert got
```

#### b012_switched_top.py

```python
"""Retain every coprime top harmonic and its sharp cutoff at a fixed prime pair (b,c)."""
from cmath import exp,pi
from math import gcd,log
import sys
sys.path.insert(0,'attack/src')
from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot
def primitive(p):
    for t in range(2,p):
        x=1;logs={}
        while x not in logs:
            logs[x]=len(logs);x=x*t%p
        if len(logs)==p-1:return t,logs
    raise ValueError(p)


def check(n,b,c):
    M=iroot(n**3,5);H=iroot(n**4,5);X=n//(4*M)
    assert M<=b<2*M and M<=c<2*M and b!=c and gcd(n,b*c)==1
    mu,*_=coefficients(2*M)
    aa=[a for a in range(M,2*M) if a%b and (a-c)%b and mu[a]]
    dd=[d for d in range(M,2*M) if gcd(d,b*c)==1 and mu[d]]
    hh=[h for h in range(-H,H+1) if 2*abs(h)>H and gcd(h,b*c)==1]
    def e(x,m):return exp(2j*pi*(x%m)/m)
    def harmonic(h,d):
        return sum(e(-h*j,b*d) for j in range(1,X+1))/(b*d)
    switched=0j;direct=0j;subset=0j
    _,lb=primitive(b);_,lc=primitive(c)
    def ch(j,x,p,logs):return e(j*logs[x%p],p-1)
    def co(j,p,logs):
        return sum(e(x,p)*ch(j,x,p,logs).conjugate() for x in logs)/(p-1)
    js=[(1,1),(2,3),(-1,-1),(-2,-3)]
    R={}
    for i,j in js:
        R[i,j]=co(i,b,lb)*co(j,c,lc)*ch(i,n*pow(c,-1,b),b,lb)*ch(j,-n*pow(b,-1,c),c,lc)*sum(
            mu[a]*log(a)*ch(i,(c-a)*pow(a,-1,b),b,lb) for a in aa)
    for d in dd:
        inv=pow(d,-1,b*c);Q=b*c*d
        phases=[]
        for a in aa:
            left=c*d*pow(a*d,-1,b)+b*c*pow(b*c,-1,d)
            right=(c*pow(a,-1,b)-1)*inv*d+1
            assert (left-right)%Q==0
            phases.append((mu[a]*log(a),left,right))
        for h in hh:
            w=mu[b]*mu[c]*mu[d]*log(b)*log(c)*log(d)*harmonic(h,d)
            direct+=w*sum(a*e(n*h*u,Q) for a,u,v in phases)
            switched+=w*sum(a*e(n*h*v,Q) for a,u,v in phases)
            subset+=w*e(n*h,Q)*sum(R[i,j]*ch(i,h*inv,b,lb)*ch(j,h*inv,c,lc) for i,j in js)
    assert abs(direct-switched)<1e-6
    print('switched',n,b,c,'a,d,h',len(aa),len(dd),len(hh),'full and selected',
          round(direct.real,6),round(subset.real,6))
    assert abs(direct.imag)+abs(subset.imag)<1e-6


if __name__=='__main__':
    for args in [(360,37,41),(1006,67,71),(1006,71,67)]:check(*args)
```

#### b012_quotient_neighbors.py

```python
"""Count the primitive-neighbor contribution through the integer target quotient."""
from collections import Counter
from math import gcd,prod
from b012_rough_amplifier import arrays,coords,roots,star,transform


def quotient_neighbors(n,d):
    G,k,ctrl=arrays(n);A=star(n,d);L=len(A);F={x:7 if a==1 else -1 for x,a in enumerate(k) if a}
    dims,units=coords(d)
    values=Counter();reduced=Counter()
    M=sum(w*G[n-x] for x,w in F.items())
    gs=Counter((a//gcd(a,b),b//gcd(a,b)) for a in A for b in A)
    for reduced_version,wt in ((False,values),(True,reduced)):
        ab=gs.items() if reduced_version else [((a,b),1) for a in A for b in A]
        for (a,b),multiplicity in ab:
            inv=pow(b,-1,n)
            for x,f in F.items():
                v=-a*x*inv%n
                if not (1<n-v<n) or not G[v]:continue
                ell=(a*x+b*v)//n
                assert ell*n==a*x+b*v
                if ell%2:
                    wt[b*pow(ell,-1,d)%d]+=multiplicity*f*G[v]
    assert all(abs(values[k]-reduced[k])<1e-5 for k in values.keys()|reduced.keys())
    vec=transform(values,dims,units)
    actual={j:z*2/(d*L) for j,z in vec.items() if j[1]%2}
    # Independent sum over the last two congruences.
    from b012_final_lifts import rows
    m,es,_,_=rows(n,d)
    expected=(m-sum(es.values()))/2
    assert abs(sum(actual.values())-expected)<1e-6
    print('quotients',n,d,'finest neighbors',[(j,complex(round(z.real,4),round(z.imag,4))) for j,z in actual.items()])
    return actual


if __name__=='__main__':
    for n,d in ((1006,8),(2048,8),(4096,16)):quotient_neighbors(n,d)
```

#### b012_frozen_quotients.py

```python
"""Finite prime-density comparison on the reduced affine rows at the last level."""
from collections import Counter
from fractions import Fraction
from math import gcd,prod
from b012_rough_amplifier import arrays,least_factors,star


def run(n,d,y):
    least=least_factors(n);G,k,_=arrays(n);A=star(n,d);L=len(A)
    F={x:7 if j==1 else -1 for x,j in enumerate(k) if j}
    def ps(k):
        out=[]
        while k>1:
            p=least[k];out.append(p)
            while k%p==0:k//=p
        return out
    curve=Counter();factors={p for p in range(2,y+1) if least[p]==p}
    global_base=set(ps(n))|factors
    global_density=prod(Fraction(p,p-1) for p in global_base)
    for a in A:
        for b in A:
            g=gcd(a,b);u,w=a//g,b//g
            for j in (-1,0,1):
                if j%g and j:continue
                if not j and a!=b:continue
                t=w+j*(d//2)//g
                if t<=0 or gcd(t,w)!=1:continue
                pp=sorted(p for p in factors if n%p and u%p);W=prod(pp)
                den=Fraction(1)
                for p in set(ps(n)+ps(u)+pp):den*=Fraction(p,p-1)
                M=w*W;good=sum(gcd(x,M)==1 and (u*x-t*n)%w==0 and gcd((t*n-u*x)//w,W)==1 for x in range(M))
                phi=M
                for p in set(ps(w)+pp):phi=phi//p*(p-1)
                pred=Fraction(1,1);phiw=w
                for p in ps(w):phiw=phiw//p*(p-1)
                pred/=phiw
                for p in pp:
                    if w%p==0:pred*=Fraction(p-1,p)
                    elif t%p:pred*=Fraction(p-2,p-1)
                assert pred==Fraction(good,phi)
                for x,f in F.items():
                    num=t*n-u*x
                    if not (2*d*w<num<(n-1)*w):continue
                    if gcd(t,u)==1:curve['density',j]+=float(den*pred)*f/L
                    if num%w:continue
                    v=num//w
                    if all(v%p for p in global_base):curve['global',j]+=float(global_density)*f/L
                    if gcd(t,u)!=1:continue
                    if least[v]==v:curve['true',j]+=f*G[v]/L
                    if gcd(v,W)==1:curve['frozen',j]+=float(den)*f/L
    print('last signed half-difference',n,d,y,
          [(z,round((curve[z,0]-curve[z,-1]-curve[z,1])/2,6)) for z in ['true','frozen','density','global']])
    m0=sum(f*float(global_density) for x,f in F.items() if 2*d<n-x<n-1 and all((n-x)%p for p in global_base))
    assert abs(curve['global',0]-m0)<1e-6
    print('global physical, global-minus-row-frozen last level',round(m0,5),round((curve['global',0]-curve['global',1]-curve['global',-1]-curve['frozen',0]+curve['frozen',1]+curve['frozen',-1])/2,5))
    print('two true-minus-frozen lifts',*[round(curve['true',j]-curve['frozen',j],6) for j in (-1,1)])


if __name__=='__main__':
    for n,d in [(548,8),(1006,8),(4096,16)]:run(n,d,5)
```
