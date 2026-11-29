# Affine determinant rows and the last binary digits of the genuine margin

Issue #9 asks for a fixed c>0 with B(n)≤(1−c)U(n) at every required even n. On 1<m<n, (m,n)=1 and P⁻(m)³>n, each m receives Λ(n−m) once. Write P,S for the weighted prime and semiprime masses, including squares in S. Then B=S−P, U=S+P and c=1/4 is equivalent to 7P−S≥0. This note records a finite test of the last handoff and a separate, conditional reduction directly on the original coefficients. The uniform sign is open. [Previous handoff, especially equations (20)–(23)](B012_CUBE_COMPOSITE_CORRELATION.md#complete-numerators-at-the-critical-moduli)

## What neighboring affine determinants test

Use the previous note's A=7E+Aₛ and E, both supported on rough composites. Fix the even target t=n and a top prime l coprime to t. In each unit class distribute the subtracted class mean uniformly on the integers of the fixed bulk that are coprime to n and have P⁻>y. This recovers the same centered residue sum provided the class has a supporter. Asymptotically there are such supporters: in a progression of length of order √n, the dimension-one lower sieve at level n^a gives a positive lower bound for sufficiently small fixed γ in y=n^γ. Primes >y dividing n remove O((n/l)log n/y+log n) points. In the finite examples every class used was checked separately. This choice of centering makes both m and v odd. Consequently k=(m+v−t)/l is even and h=(bv−am)/l has the parity of a+b for a canonical slope a/b. The next admissible determinant has spacing at least two.

For the comparison the program uses the genuine prime-factor lists in both weights. For an integer candidate modulus d it keeps the canonical reduced slope, the coprimality conditions, both actual input quotients, the local class means, and the constant top weight dK_d(0). Put u=bk−h, C=|a+b|/(u,|a+b|) and W=30t. The integrality condition puts d in one class mod C. The diagnostic sums over d coprime to W in that class, assigning each its model prime density lcm(C,W)/(φ(lcm(C,W))log d). For composite d only slopes obtained from a pair of units with a unit denominator and a+b a unit are included. This extension specifies precisely what the diagnostic compares. There is no theorem replacing primality by that density with the joint ordinate weights. Top primes in this test have Q/2<l<2Q.

At n=1006 there were 25,601 surviving (a,b,k,h) rows at the finite determinant cutoff 5. At fixed (a,b,k)=(−2,3,2), the actual-minus-model values at h=31 and 33 were both negative, −0.010322 and −0.148134. At (−5,2,−2), the two values at h=25 and 27 were both positive, +0.067969 and +0.018510. All four sign patterns occurred at both 1006 and 2048 on neighboring eligible rows with at least two prime visits and three candidate visits per row. Direct enumeration of the input residue pairs agreed with summing the selected affine fibers over the candidate moduli. The comparison of whole surviving sums was −6.673792 against −4.160466 at 1006 and −8.904172 against −9.952839 at 2048. This rules out a fixed comparison sign or systematic opposite signs on nearest neighbors in these finite examples. Cancellation over larger sets remains possible. A separate large-sieve result for prime moduli assumes input length N≤Q²(log Q)^(−8). The full arrays in this top band have length comparable to Q², so that theorem does not give the needed estimate. [Iwaniec, Theorem 2](https://ems.press/journals/rmi/articles/8736477)

## A different grid for the exact issue inequality

Work under Dirichlet ERH, including ordinary RH. Put Z=log n, B₀=Z exp(−√log Z), and take W as the product of all odd primes ≤B₀. For large n let T=exp(√Z), choose J so that n/(2T)<2^J W≤n/T, and take j₀ to be the least odd integer ≥n/(2^J W). Define

    D=2^J W j₀,    V=Wj₀ odd,    n≤D≤n(1+2/T),    V=n^o(1).                  (1)

All prime factors of D are <n^(1/3). Indeed log W=O(B₀)=o(Z) and j₀≤2T+2. For d|D write c_d(t) for the Ramanujan sum on its reduced additive numerators. Define arrays supported on 1≤m<n by

    F(m)=1_{(m,n)=1}[7·1_{m prime, m³>n}−1_{m=rs, r≤s primes, r³>n}],
    G(v)=1_{(v,nD)=1} Λ(v).

The input F is automatically a unit modulo D wherever it is nonzero. In the issue detector the G mask at the primes dividing D can be restored with absolute error ≤7ω(D)log n: for a given omitted base p the sum of log p over all its powers below n is ≤log n. Neither that error nor the sign of 7P−S may be dropped in an exact finite verdict. The comparison here uses that G is genuinely the prime-power weight and that the semiprime count uses the same primes as the prime count. For example, at n=1006 opposite m=121 and m=13 the genuine coefficient is zero at v=885 and v=993. The plus control gives weight on the former semiprime and the minus control on the latter prime. Both reflected arguments have at least two distinct prime factors, including 3. Assigning the prime-power support property to the controls would invalidate the comparison. Their signed ratios on the unchanged original support are +1 and −1.

Let F₀=ΣF and G₀=ΣG. Then F₀=(7−log 2+o(1))n/Z and G₀=(1+o(1))n. For F the ordinary density of semiprimes with both primes above z=n^(1/3), at x>z², is log(log x/log z−1)/log x. It follows by the prime number theorem for the smaller prime and then the larger prime; the ordering counts a square once. Removing a prime p|n above z costs O(n/p+1) left inputs, summed over O(log n) such p. The G estimate follows from the prime number theorem and omission of the indicated bases. For every q|D and every nonprincipal character χ mod q,

    |Σ F(m)χ(m)| + |Σ G(m)χ(m)| ≪ √n Z^C                                  (2)

for an absolute C. The same bound holds on subintervals. For G use the Dirichlet ERH bound and subtract the omitted prime powers. On the semiprime term use half the ordered sum over prime pairs, plus half the square diagonal. Dyadic boxes and the sharp product cutoff separated in log coordinates have polylogarithmic cost. Both prime sums have the same nonprincipal χ, even after separation by polynomial-height Mellin twists. Omit primes dividing n in each prime factor. The square diagonal costs O(√n), including for quadratic χ. See the local proof for the uniform hybrid prime estimate and its log losses. [Hybrid estimates and the product cutoff](B012_ROUGH_MAJOR_ARCS.md#character-estimates-and-nonunit-residues)

Let C_d(n) be the sum of F(m)G(v) over m+v≡n mod d. Since D≥n and the inputs are in [1,n), C_D(n) is the single physical convolution at n. Fix a desired A>0. Choose a sufficiently large fixed K in terms of A and C, take R=ceil(K log₂ Z), H=2^R, and d=D/H. Then d retains all the prime factors of D. With 𝔖(n) the binary singular series, the coarse signed margin satisfies

    (d/D) C_d(n) = (F₀G₀/D) 𝔖_rad(D)(n) + O_A(n/Z^A)
                  = (7−log 2+o(1)) 𝔖(n)n/Z.                                   (3)

Here 𝔖_rad(D) is the product of the local factors at primes dividing D: p/(p−1) for p|n and 1−1/(p−1)² otherwise. Its ratio to 𝔖(n) tends to one uniformly. For primes p|n not already in W or equal to 2 the reciprocal sum on B₀<p≤Z is o(1) by Mertens, and the sum above Z is O(1/log Z) by counting prime divisors. At p∤n the omitted quadratic tail is summable. Including extra prime factors of j₀ preserves this estimate.

In fact (3) is a total-variation estimate over the coarse residue classes. For a unit x write F_d(x)=Σ_{m≡x(d)}F(m) and similarly for G. Character Parseval and (2) give Σ_x |F_d(x)−F₀/φ(d)|²≪nZ^(2C), and the same for G. Put I={x mod d: (x(n−x),d)=1}. Expand the difference of the products, use Cauchy on the two centered terms, and use Σ_x |error(x)|≤√(φ(d)n) Z^C for each linear term. Thus

    (d/D) Σ_{x∈I} |F_d(x)G_d(n−x)−F₀G₀/φ(d)²|
       ≪ (d/D)[nZ^(2C)+( |F₀|+|G₀| )√(n/φ(d))Z^C] ≪_A n/Z^A.                 (4)

The last estimate uses d/φ(d)≪log log n and H≥Z^K. The identity d|I|/φ(d)²=𝔖_rad(D)(n) gives (3). This proves the coarse estimate even after selecting arbitrary admissible classes, including selections depending on the arrays.

Put d_j=2^j V. What remains for the original inequality is the signed sum of the final R details

    L_j(n) = [d_j C_{d_j}(n)−d_{j−1} C_{d_{j−1}}(n)]/D,
    7P−S = (d/D)C_d(n) + Σ_{J−R<j≤J} L_j(n) + e(n),
    |e(n)| ≤ 7ω(D)log n.                                                       (5)

For instance, for any fixed 0<η<7−log 2 a bound ΣL_j≥−(7−log 2−η)𝔖(n)n/Z uniformly at large even n would suffice there. This is an unproved lower bound. Equation (4) cannot simply be applied at finer and finer resolution: at d=D there are ≫D/(log log D)² admissible classes, while at most O(n/Z) contain an F entry. Most have exact product zero, although their scalar comparison is strictly positive. The same obstruction holds at D/H if H=o(Z/(log log n)²). The numerical replay reports that discrepancy separately from the signed sum.

## The two-adic character pairs left in each detail

For j in (5) put q₂=2^j. Each additive frequency in the difference has dyadic denominator exactly q₂, and an odd component aₒ/s where s|V and aₒ ranges over units mod s (including s=1). This gives a grid with one specified large dyadic factor and an odd factor n^o(1). At a fixed odd frequency absorb e(aₒm/s) into F and G and retain the exterior e(−aₒn/s), where e(x)=exp(2πix). For either resulting array X define Xχ=Σ X(m)χ(m). All its entries lie on odd integers. The contribution for that odd numerator is

    e(−aₒn/s) q₂/[D φ(q₂)²] Σ_{χ,ψ primitive mod q₂} Fχ Gψ J_n(conjugate χ,conjugate ψ),
    J_n(conjugate χ,conjugate ψ)=Σ_{u odd mod q₂} conjugate(χ(u)ψ(n−u)).         (6)

The twists in (6) include the odd frequency. Expand both reduced additive phases in multiplicative characters with coefficients τ(conjugate χ)/φ(q₂). For j≥2, the Gauss coefficient of every imprimitive character is zero, by pairing a with a+q₂/2. Fourier inversion of the product of the two primitive Gauss transforms yields q₂ times the displayed Jacobi sum. This is a product at the actual even target.

Let ν=v₂(n). If j>ν+1, the product ξ=χψ must have primitive conductor exactly 2^(j−ν), and every such pair has |J_n|=2^((j+ν)/2). In fact summing ξ(a)e(−an/q₂) over odd a factors through its primitive conductor f, giving zero unless v₂(n)=j−log₂ f when f≥4. In that case its modulus is (q₂/f)√f. Both input Gauss factors have modulus √q₂. When j≤ν+1, the additive target phase on odd a is constant, and only ξ principal occurs, with |J_n|=φ(q₂). Both cases retain complex signs in (6). [Long, Pigno and Pinner, prime-power Gauss and Jacobi sums](https://arxiv.org/abs/1410.6179)

The local phase has a short exact evaluation. Write P₂=2^ceil(j/2), M₂=2^floor(j/2). For each primitive input χ define cχ modulo M₂ by χ(1+P₂s)=e(cχ s/M₂). This is a homomorphism since P₂² is divisible by q₂; cχ is odd by primitivity. In the Jacobi sum group u=u₀+P₂s. The sum on s vanishes unless (cχ+cψ)u₀≡cχ n mod M₂. Thus

    J_n(conjugate χ,conjugate ψ)
       = M₂ Σ_{u₀ odd mod P₂, (cχ+cψ)u₀≡cχ n (M₂)}
                    conjugate(χ(u₀)ψ(n−u₀)).                                   (7)

If ν<log₂ M₂ then nonzero terms require v₂(cχ+cψ)=ν as a residue mod M₂. The roots form one class modulo B=M₂/2^ν. There are (P₂/M₂)2^ν representatives. With n≡2 mod 4 there are two roots for even j and four for odd j. For even j the two unit phases differ by a factor ±i, since their sum has magnitude √2. The finite test compares (7) to all q₂/2 odd arguments for every primitive input pair.

Low-conductor twists give an exact interpretation of a selected set of these roots. Choose any b dividing B, or b=1 when ν≥log₂ M₂. Replace χ by χη and ψ by ψω with η,ω characters mod b, lifted to q₂. The stationary residues stay fixed and (7) is multiplied by conjugate(η(u₀)ω(n−u₀)). Summing over η,ω assigns the physical inputs of each such group to m≡u₀ and v≡n−u₀ mod b by character orthogonality. In particular selecting all groups with u₀ mod b in a set U gives exactly the same signed value as replacing F(m) by F(m)1_{m mod b∈U} in that detail. For common b across all final j one may take b=max(1,2^(floor((J−R+1)/2)−ν)), interpreted as an integer power of two. The equality holds with every odd component and with all signs.

No o(1) fraction of these common residue classes can account for a fixed proportion of the needed one-sided saving. For any b|d that is a power of two with b≤√D, the combined final detail on F restricted to U has absolute value

    ≪ (|U|/b) 𝔖(n)n/Z + O(√n Z²+n^(1/10)Z).                                   (8)

Use the exact telescoping (5), so only the physical and the coarse convolution enter. At each t≡n mod d with 2≤t<2n one has 𝔖(t)≪𝔖(n) by the same small-prime argument as in (3). For a fixed odd u mod b put m=u+bj. Both m and t−m avoid primes below n^e for fixed sufficiently small e>0 if they contribute, after excluding proper reflected prime powers and small reflected primes. A dimension-two upper sieve on an ambient interval of order n/b, at least order √n, gives O(𝔖(t)n/(b Z²)) such j. At an odd small prime the excluded residues coincide exactly when it divides t. The modulus b has only prime factor 2. For b=1, handle parity first. Multiply by O(Z) for the actual weights. Proper powers and small primes cost O(√n Z²+n^(1/10)Z) per shifted target before any restriction on U. There are O(D/d) targets and the coarse prefactor is d/D. This proves (8). If (5) fails at large n, the aggregate negative detail must therefore occur on a positive proportion of the common classes, whenever their number tends to infinity. Bounding the remaining aggregate on this family is still necessary. [Upper sieve](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Genuine margins on a sparse progression of targets

A related consequence of (4) concerns the moving issue detector. Fix A>0, set X=n/Z^A and take the coarse d above with K sufficiently large depending on A. For t=n+hd in [n,n+X], define the genuine P(t),S(t) with t's own cube-root cutoff, unit mask and Λ weights. Uniformly in large even n, their means over this progression are

    mean P(t) = (1+o(1))𝔖(n)n/Z,
    mean S(t) = (log 2+o(1))𝔖(n)n/Z.                                           (9)

This progression through n has order Z^(K−A) targets with spacing of order n/Z^K. A positive proportion satisfies 7P(t)−S(t)≥((7−log 2)/2)𝔖(n)n/Z. This conclusion leaves the value at the specified member t=n undetermined.

For details sandwich P and S separately by the fixed cutoffs z=n^(1/3) and (n+X)^(1/3) and sum over pairs with n≤m+v≤n+X and m+v≡n mod d. The target-dependent gcd mask discards at most O(log² n) weighted terms per t because a nonzero excluded reflected prime power has base dividing t. Omit primes with bases dividing D at the same cost. Now both legs are units mod d. The subinterval character bound (2) applies to each unsigned left profile and to the reflected weight separately, with the same absolute log exponent for all endpoints ≤2n. Partition [1,2n] on each leg into intervals of length at most n/Z^U, for a fixed U>A+4. Use rectangles wholly inside the sum strip for the lower sum and those meeting it for the upper sum; positivity permits both comparisons. With the factor d/n as in (4), the total rectangle error is O_B(n/Z^B) for any prescribed B if K is sufficiently large after U,B are fixed; there are O(Z^(2U)) rectangles. In the scalar main terms the prime counting measure is replaced by dx/log x, the semiprime measure by k_z(x)dx/log x, and the Mangoldt measure by dx. Cumulative replacement errors are O_M(n/Z^M) for every fixed M, by the prime number theorem over fixed-power prime ranges and partial summation. Here k_z(x)=log(log x/log z−1) on x>z² and zero below. On x≥n/Z^U these two left densities are respectively (1+o(1))/Z and (log 2+o(1))/Z; smaller left x cost o(nX/Z). The two boundaries have area O(n²/Z^U) which is o(nX/Z) even at unit density. The strip area is (1+o(1))nX. The local factor |I|/φ(d)²=𝔖_rad(D)(n)/d and the number of targets is (1+o(1))X/d. This proves (9). Each margin is bounded above by O(𝔖(n)n/Z) by the same two-form upper sieve used in (8), now with the true t. A positive fraction above half the limiting mean follows.

## Which pairs matter in the finest binary digits

Write h=D/2 for the last split. A unit residue r mod h has two child positions r,r+h. In the class paired with it write s=(n−r) mod h. At this stage the signed detail is one half the sum over r of

    (−1)^((n−r−s)/h) [F(r)−F(r+h)] [G(s)−G(s+h)],                            (10)

where the original arrays are extended by zero. This expression retains the carry in the sum of the low digits. Separate Cauchy bounds on these two arrays of differences already spend too much at this one level. To see this, keep even the compatibility conditions (r(n−r),h)=1 and put δ=𝔖_rad(D)(n)φ(D)/D. A proportion δ of the unit classes mod V satisfies (n−r,V)=1. Prime equidistribution under ERH on V=n^o(1), summing the O(√n Z^C) individual class errors, gives ≫δ n/Z genuine prime inputs on this subdomain for F and weighted square mass ≫δ nZ for G. Removing primes dividing nD costs only polylogarithms. The cross overlap of two F entries at separation h costs O(n(log log n)^C/Z²) in absolute value by a two-form upper sieve; the analogous G overlap costs O(n(log log n)^C) plus prime-power errors. All these overlap bounds are negligible against the respective diagonal masses since δ≫1/log log n. Thus the product of the two norms is ≫δ n, exceeding 𝔖(n)n/Z by a factor ≫Z/log log n. This calculation concerns the separate norms; it gives no lower bound on their signed inner product.

There is also an arithmetic simplification for the last several details together. Take any dyadic H≤Z^(1−η), η>0 fixed, and let h=D/H. In each compatible pair of classes mod h count nonzero entries of F in the first and G in the second. A *singleton pair* means that each class has exactly one nonzero input. On such a pair denote by m,v these unique integers. Then uniformly in large even n

    C_D(n)−C_h(n)/H
       = Σ_singleton pairs F(m)G(v) [1_{m+v=n}−1/H]
          + O_η(H n (log log n)^C/Z² + H√n Z^C).                              (11)

In particular the error is o(𝔖(n)n/Z). This estimate is unconditional. It does not require that the coarse mean (3) hold at these very small H.

For a non-singleton occupied pair, at least one contributing input has a second nonzero lift at distance ih, 0<|i|<H. For the physical term at n and the coarse term at each t≡n mod h in (0,2n), bound the absolute weighted contribution of triples of this type. On the F side the three arguments are m,m+ih,t−m; on the G side they are m,t−m,t−m+ih. After excluding small reflected primes and proper powers, all three arguments avoid the primes below n^e for fixed small e>0. The linear forms at any actual positive triple are pairwise nonproportional over the rationals: proportional forms with opposite slopes and zero sum cannot both be positive, and ih≠0. Away from the primes dividing the nonzero pairwise determinants there are three distinct forbidden residues. A dimension-three upper sieve on an ambient interval of order n gives O(n(log log n)^C/Z³) survivors, since the determinants have polynomial size. Multiply by O(Z) for the single weight in the sum. Small reflected primes and proper powers, whether in the counted pair or its second lift, have O(√n Z^C) possible first arguments per t,i. There are O(H) shifts i. For the coarse term there are O(H) choices of t and a prefactor 1/H. This proves (11), with multiplicity bounded by a union over the possible second lifts.

The exact singleton comparison at n=65536, D=69120 and H=2 had 888 singleton pairs. They contributed −1461.655772 to the final detail, while the 782 multiply occupied pairs contributed −17.994622. At n=131074 and H=2 the corresponding contributions were +1129.888483 and +565.182133. The experiment checks each split against both direct physical counts and the independently reconstructed dyadic detail.

### A test of what the coarse estimates detect

For a fixed n remove just Zₙ(v)=G(v)1_{n−v a rough unit prime} from the reflected array. Its prime mass at n becomes zero and its masked semiprime mass is unchanged. This comparison is distinct from the two specified controls. Uniformly at every other even t in [2,2n), the change in the frozen signed margin has absolute value

    |Σ_v F(t−v) Zₙ(v)| ≪ n(log log n)^C/Z² + √n Z^C.                           (12)

Outside proper prime powers and small reflected primes the three positive arguments v, n−v and t−v have no prime below n^e. They are distinct linear forms with determinant factors nt(t−n)≠0. The three-form upper sieve in the proof of (11), and the single factor log n from Λ, give (12). The same bound holds when absolute values are taken inside the sum. At t=n the cost can be of the full order 𝔖(n)n/Z. Accordingly at a coarse modulus d=D/H with H→∞ the alteration costs o(𝔖(n)n/Z) in the leading comparison, even with an arbitrary selection of residue classes. The central term there has weight 1/H, and the other O(H) terms satisfy (12). This conclusion concerns leading accuracy; it does not preserve the arbitrary-power error (4).

The erased input can be distinguished arithmetically. Take the least odd prime p not dividing n. Then p≪log n by the prime number theorem, and p<n^(1/3) for large n. The erased mass has no entries at v≡n mod p because the rough prime n−v cannot be divisible by p. The mass on multiples of p is at most log n. Multiplicative orthogonality at the missing reduced class implies that some nonprincipal character mod p has an erased twist of absolute value at least (ΣZₙ−log n)/(p−2). Thus when the genuine prime mass has its scale n/Z or larger, this deletion cannot preserve the genuine square-root bounds on reflected character twists. It tests the limits of inference from nearby margins alone. At n=30030 the center changed by 118116.883133; the largest absolute frozen change elsewhere in the tested range was 50910.410175 at t=31920. Direct convolution independently reproduced both entries. [Earlier deletion comparison](B012_ROUGH_LOCAL_WINDOWS.md#a-single-target-deletion-that-survives-the-short-variance-input)

## Finite checks and exact remaining statement

At n=1006 and D=1152 the actual issue margin was 1339.676212. Removing prime powers whose base divides D changed it by +13.183347 (actual minus masked). The coarse value at D/8 was 1355.439037. The last three signed details were +33.073574, +117.789050 and −179.808796, recovering the masked margin. At q₂=64 and odd denominator 3, precisely 128 primitive character pairs survived, all of product conductor 32 and with two stationary roots each. Their total, including all odd numerators, was −19.824033. After summing the genuine input twists, the two stationary branches gave −19.252388 and −0.571645. Thus the phase relation within a Jacobi coefficient does not force opposite signs for the two aggregated arithmetic contributions. The single root class 1 mod 4 accounted for −2.255363. At n=430 with exactly the same D and n mod 192, the same local target phases yielded +21.242495. A sign prediction from the local Jacobi multipliers alone would fail. With the same D at n=1000 the local total was +21.854877 and the product conductor was 8. At n=2048 and q₂=128 all surviving products were principal. The class projections were checked independently by direct additive residue sums. The last three details at 131074 had both signs. Every tested target in each of the two finite sparse progressions had its moving P,S independently recomputed and bracketed between the two frozen rough cutoffs. At n=30030, d=1680 and nine targets the ratio of the total signed to unsigned mass was −0.381345. The examples use small diagnostic moduli; (3)–(9) are asymptotic paper deductions.

The exact target remains B≤(1−c)U for one fixed c>0 at every required target. The lower bound following (5) is sufficient for the large-target part when c=1/4. The positive comparison, finite identities and progression mean supply no accepting strict-checker run. The next analytic question is the signed covariance of the two prime-derived sums within the same root class in (7), including both branches and all odd numerators. Separate square-root bounds for the two factors still allow a negative total of issue size.


## Reproduction

Run the following commands from the repository root. The affine test uses the two previous cube-root replay helpers. All three tests use the existing repository sieve and Fourier helpers.

```bash
audit_replay_dir=$(mktemp -d)
python3 - "$audit_replay_dir" <<'PYFILES'
from pathlib import Path
import re, sys
root=Path('attack/audit')
wanted={'b012_cube_rows.py','b012_complete_cells.py','b012_affine_audit.py','b012_dyadic_margin.py','b012_ap_test.py'}
for note in ('B012_CUBE_COMPOSITE_CORRELATION.md','B012_AFFINE_ROWS_AND_DYADIC_MARGIN.md'):
    for name,body in re.findall(r"^#### (b012_[a-z_]+\.py)\n\n```python\n(.*?)^```$", (root/note).read_text(),re.M|re.S):
        if name in wanted:
            (Path(sys.argv[1])/name).write_text(body)
            wanted.remove(name)
assert not wanted
PYFILES
python3 "$audit_replay_dir/b012_affine_audit.py" 1006 2048
python3 "$audit_replay_dir/b012_dyadic_margin.py"
python3 "$audit_replay_dir/b012_ap_test.py"
```

<details>
<summary>b012_affine_audit.py</summary>

#### b012_affine_audit.py

```python
"""Compare the affine rows with direct residue enumeration at one even target."""
from collections import defaultdict
from math import fsum, gcd, isqrt, log
from b012_complete_cells import rows
from sys import path
path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors

def density_modulus(c):
    f=1.
    p=2
    while p*p<=c:
        if c%p==0:
            f*=p/(p-1)
            while c%p==0:c//=p
        p+=1
    if c>1:f*=c/(c-1)
    return f

def run(n):
    t=n
    y=2
    Q=isqrt(4*n-1)+1
    cut=isqrt(isqrt(n))
    def bump(x):return ((x-1)*(2-x))**6 if 1<x<2 else 0.
    norm=fsum(bump(d/Q) for d in range(Q+1,2*Q))
    def kern(d):return fsum(bump(j/Q)/j for j in range(d,2*Q,d))/norm
    wheel=30*t
    lp=least_factors(n)
    def prime(x):return x>1 and lp[x]==x
    L,R=rows(n,y)
    A=[fsum(L.get(m,{}).values()) for m in range(n)]
    E=[fsum(R.get(m,{}).values()) for m in range(n)]
    # The reference in each unit class is distributed only over rough unit integers.
    support=[m for m in range(max(2,n//10),n) if lp[m]>y and gcd(m,n)==1]
    lam,kind,ctl=arrays(n)
    assert ctl==[1.,-1.]
    P=fsum(lam[n-m] for m,k in enumerate(kind) if k==1)
    S=fsum(lam[n-m] for m,k in enumerate(kind) if k==-1)
    rowsums=defaultdict(lambda:[0.,0.,0,0])
    mod_data={}
    totals=[0.,0.]
    for d in range(Q//2+1,2*Q):
        if gcd(d,wheel)!=1 or not kern(d):continue
        H=isqrt(d-1)+1
        best={}
        for b in range(1,H+1):
            if gcd(b,d)>1:continue
            for a in range(-H,H+1):
                if gcd(a,b)!=1 or gcd(a,d)!=1:continue
                z=a*pow(b,-1,d)%d
                choice=(max(abs(a),b),b,a)
                if z not in best or choice<best[z]:best[z]=choice
        units=[j for j in range(d) if gcd(j,d)==1]
        cells=defaultdict(list)
        for m in support:
            if gcd(m,d)==1:cells[m%d].append(m)
        assert all(cells[j] for j in units)
        means=[fsum(Z[m] for u in units for m in cells[u])/len(units) for Z in (A,E)]
        def center(m,j):
            return (A if j==0 else E)[m]-means[j]/len(cells[m%d])
        wd=d*kern(d); raw=direct=0.
        for x in units:
            v=(t-x)%d
            if gcd(v,d)>1:continue
            z=v*pow(x,-1,d)%d
            if z not in best:
                assert not prime(d);continue
            _,b,a=best[z]
            if gcd(a+b,d)>1:continue
            direct+=wd*sum(center(m,0) for m in cells[x])*sum(center(s,1) for s in cells[v])
            for m in cells[x]:
                M=center(m,0)
                for s in cells[v]:
                    k=(m+s-t)//d; h=(b*s-a*m)//d
                    u=b*k-h; v1=a*k+h; D=abs(a+b)
                    assert k%2==0 and h%2==D%2
                    assert (a+b)*m==b*t+d*u and (a+b)*s==a*t+d*v1
                    w=wd*M*center(s,1); raw+=w
                    if min(abs(u),abs(v1),abs(h))<=cut:continue
                    C=D//gcd(u,D)
                    assert gcd(d,C)==1
                    idx=(a,b,k,h)
                    q=rowsums[idx]
                    q[3]+=1
                    if prime(d):q[0]+=w;q[2]+=1
                    q[1]+=w*density_modulus(wheel*C//gcd(wheel,C))/log(d)
                    if prime(d):totals[0]+=w
        assert abs(direct-raw)<1e-8
        if prime(d):totals[1]+=raw
        mod_data[d]=(cells,means,best,wd)
    # Re-enumerate chosen fibers from the affine formula across all candidate d.
    def switched(idx):
        a,b,k,h=idx
        vals=[0.,0.,0,0]
        for d,(cells,means,best,wd) in mod_data.items():
            num=b*t+d*(b*k-h); den=a+b
            if num%den:continue
            m=num//den;s=t+d*k-m
            if m not in cells.get(m%d,[]) or s not in cells.get(s%d,[]):continue
            if gcd(b,d)!=1 or gcd(den,d)!=1:continue
            z=a*pow(b,-1,d)%d
            if best.get(z)!=(max(abs(a),b),b,a):continue
            w=wd*(A[m]-means[0]/len(cells[m%d]))*(E[s]-means[1]/len(cells[s%d]))
            C=abs(den)//gcd(b*k-h,abs(den))
            vals[3]+=1
            if prime(d):vals[0]+=w;vals[2]+=1
            vals[1]+=w*density_modulus(wheel*C//gcd(wheel,C))/log(d)
        assert all(abs(x-y)<1e-9 for x,y in zip(vals,rowsums[idx]))
        return vals
    found={}
    counts=defaultdict(int)
    for idx,q in rowsums.items():
        a,b,k,h=idx
        idx2=a,b,k,h+2
        if idx2 not in rowsums:continue
        z=rowsums[idx2]
        if min(q[2],z[2])<2 or min(q[3],z[3])<3:continue
        v,w=q[0]-q[1],z[0]-z[1]
        if min(abs(v),abs(w))<1e-9:continue
        signs=('+' if v>0 else '-')+('+' if w>0 else '-')
        counts[signs]+=1
        score=min(abs(v),abs(w))
        if signs not in found or score>found[signs][0]:found[signs]=(score,idx,idx2)
    print('n, original, controls, full prime covariance, surviving, density comparison, fibers',n,(S-P)/(S+P),ctl,totals[1],totals[0],fsum(q[1] for q in rowsums.values()),len(rowsums),dict(counts))
    for signs,(_,idx,idx2) in sorted(found.items()):
        print(signs,idx,'h+2',[(round(q[0],8),round(q[1],8),q[2],q[3]) for q in (switched(idx),switched(idx2))])
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:] or ['1006']):run(n)
```

</details>

<details>
<summary>b012_dyadic_margin.py</summary>

#### b012_dyadic_margin.py

```python
"""Reconstruct the exact signed rough margin from Dyadic layers and local Jacobi sums."""
from cmath import exp
from math import fsum, gcd, isqrt, pi
from sys import path
path.insert(0,'attack/src')
from check_rough_unit_rotations import arrays
from check_rough_balanced_convolution import transform

def divs(q):
    sm=[d for d in range(1,isqrt(q)+1) if q%d==0]
    return sorted(set(sm+[q//d for d in sm]))
def mob(q):
    k=0
    for p in range(2,isqrt(q)+1):
        if q%p:continue
        q//=p;k+=1
        if q%p==0:return 0
    return (-1)**(k+(q>1))
def phi(q):
    return sum(d*mob(q//d) for d in divs(q))
def val2(t):return (t&-t).bit_length()-1
def root(x,q):return exp(2j*pi*(x%q)/q)

def audit(n,D,rtest=None,odd=1):
    lam,kind,control=arrays(n)
    assert control==[1.,-1.] and D>=n and D%2==0
    F=[7 if v==1 else -1 if v==-1 else 0 for v in kind]
    assert not any(x for i,x in enumerate(F) if gcd(i,D)>1)
    G=[v if gcd(i,D)==1 else 0. for i,v in enumerate(lam)]
    margin=fsum(x*lam[n-m] for m,x in enumerate(F) if x)
    clean=fsum(x*G[n-m] for m,x in enumerate(F) if x)
    P=fsum(lam[n-m] for m in range(1,n) if kind[m]==1)
    S=fsum(lam[n-m] for m in range(1,n) if kind[m]==-1)
    assert abs(margin-(7*P-S))<1e-9
    fftlen=1<<(2*n-1).bit_length()
    a=transform(F+[0]*(fftlen-n));b=transform(G+[0]*(fftlen-n))
    conv=transform([x*y for x,y in zip(a,b)],inverse=True)
    assert abs(conv[n]-clean)<1e-7*n
    if n in (1006,30030):
        removed=[G[v] if v and kind[n-v]==1 else 0. for v in range(n)]
        hz=transform(removed+[0.]*(fftlen-n))
        erased=transform([x*y for x,y in zip(a,hz)],inverse=True)
        ps=fsum(G[n-m] for m in range(1,n) if kind[m]==-1)
        assert abs(clean-erased[n]+ps)<1e-7*n and ps>0
        other=max((abs(erased[t].real),t) for t in range(2,2*n-1) if t!=n)
        assert abs(erased[other[1]]-fsum(F[other[1]-v]*w for v,w in enumerate(removed) if 0<other[1]-v<n))<1e-7*n
        print('deletion n, central change, maximum other absolute change and its target',n,round(erased[n].real,6),round(other[0],6),other[1])
    C={};blocks={};smain=smix=0.;lay={};f0=sum(F);g0=fsum(G)
    for q in divs(D):
        fa=[0.]*q;ga=[0.]*q
        for m,(x,y) in enumerate(zip(F,G)):
            if x:fa[m%q]+=x
            if y:ga[m%q]+=y
        C[q]=fsum(x*ga[(n-u)%q] for u,x in enumerate(fa))
        assert abs(C[q]-sum(conv[j].real for j in range(n%q,2*n-1,q)))<1e-7*n
        ds=[(d,d*mob(q//d)) for d in divs(q) if mob(q//d)]
        raw=fsum(w*C[d] for d,w in ds)/D
        blocks[q]=raw
        layer=val2(q)
        lay[layer]=lay.get(layer,0.)+raw
        s=mob(q)/phi(q)
        if s:
            def ram(t):return sum(w for d,w in ds if t%d==0)
            pp=ram(n)*s*s*f0*g0/D
            mx=s*(f0*fsum(ga[u]*ram(u-n) for u in range(q))+g0*fsum(fa[u]*ram(u-n) for u in range(q)))/D-2*pp
            smain+=pp;smix+=mx
    assert abs(clean-sum(blocks.values()))<1e-8*n
    sig=1.
    for p in divs(D):
        if p>1 and len(divs(p))==2:
            sig*=p/(p-1) if n%p==0 else (1-1/(p-1)**2)
    assert abs(smain-f0*g0*sig/D)<1e-8*n
    K=val2(D)
    coarseM=D//(2**min(3,K))
    coarse=coarseM*C[coarseM]/D
    assert abs(coarse-sum(lay[i] for i in range(val2(coarseM)+1)))<1e-8*n
    print(n,D,'issue',round((S-P)/(S+P),7),control,'margin,deleted,scalar,mixed,coarse',*[round(x,6) for x in (margin,margin-clean,smain,smix,coarse)],'three final layers',*[round(lay[i],6) for i in range(max(0,K-2),K+1)])
    def class_test(mod):
        ff=[0.]*mod;gg=[0.]*mod
        for i in range(n):
            ff[i%mod]+=F[i];gg[i%mod]+=G[i]
        unit=[r for r in range(mod) if gcd(r,mod)==gcd(n-r,mod)==1]
        model=f0*g0/phi(mod)**2
        mass=[ff[r]*gg[(n-r)%mod] for r in unit]
        return (len(unit),sum(v==0 for v in mass),round(fsum(abs(v-model) for v in mass)/(model*len(unit)),5))
    print('admissible, empty, relative absolute error at coarse and full modulus',class_test(coarseM),class_test(D))
    for hh in (2,8):
        dd=D//hh
        ff=[[] for _ in range(dd)];gg=[[] for _ in range(dd)]
        for m,(x,y) in enumerate(zip(F,G)):
            if x:ff[m%dd].append((m,x))
            if y:gg[m%dd].append((m,y))
        hits=[0,0];single=overlap=physical=average=0.
        for r,xs in enumerate(ff):
            ys=gg[(n-r)%dd]
            if not xs or not ys:continue
            alone=len(xs)==len(ys)==1;hits[int(alone)]+=1
            av=fsum(x for _,x in xs)*fsum(y for _,y in ys)/hh
            at=fsum(x*y for m,x in xs for v,y in ys if m+v==n)
            physical+=at;average+=av
            if alone:single+=at-av
            else:overlap+=at-av
        assert abs(physical-clean)<1e-8*n and abs(average-C[dd]/hh)<1e-8*n
        assert abs(single+overlap-(clean-C[dd]/hh))<1e-8*n
        print('lifts, multiply & singly occupied, singleton & overlap corrections',hh,hits,round(single,6),round(overlap,6))
    if n==1006:
        assert kind[121]==-1 and kind[13]==1 and lam[885]==lam[993]==0
    if not rtest:return
    q2=2**rtest
    q=q2*odd
    assert D%q==0 and odd%2==1 and rtest>=3
    M=q2//4;P2=2**((rtest+1)//2);U=q2//P2
    logs={};code={}
    for h in range(M):
        v=pow(5,h,q2)
        logs[v]=(h,0);logs[(-v)%q2]=(h,1)
    chars=[(s,k) for s in range(2) for k in range(1,M,2)]
    phases={c:[(root(c[1]*logs[x][0],M)*(-1)**(c[0]*logs[x][1]) if x%2 else 0j) for x in range(q2)] for c in chars}
    for c in chars:
        code[c]=round((c[1]*logs[(1+P2)%q2][0]%M)*U/M)%U
        assert abs(phases[c][(1+P2)%q2]-root(code[c],U))<1e-9
    jac={}; cnt={};nr={};station={};branches={}
    B=max(1,U//(1<<val2(n)))
    for x in chars:
        for y in chars:
            table=phases[x];tbl=phases[y]
            direct=sum((table[m]*tbl[(n-m)%q2]).conjugate() for m in range(1,q2,2))
            roots=[m for m in range(1,P2,2) if ((code[x]+code[y])*m-code[x]*n)%U==0]
            short=U*sum((table[m]*tbl[(n-m)%q2]).conjugate() for m in roots)
            assert abs(direct-short)<1e-8
            k=(x[1]+y[1])%M; sign=(x[0]+y[0])%2
            f=(2**(rtest-val2(k)) if k else 4 if sign else 1)
            required=q2//(1<<val2(n)) if val2(n)<rtest-1 else 1
            if f!=required: assert abs(direct)<1e-8
            if f==required:
                expected=phi(q2) if f==1 else (q2*(1<<val2(n)))**.5
                assert abs(abs(direct)-expected)<1e-8
                nr[len(roots)]=nr.get(len(roots),0)+1
                assert len({m%B for m in roots})==1
                station[x,y]=roots[0]%B
                jac[x,y]=short
                cnt[f]=cnt.get(f,0)+1
            if val2(n)==1 and roots and rtest>=6:
                branches[x,y]=[(m//B,U*(table[m]*tbl[(n-m)%q2]).conjugate()) for m in roots]
    assert sum(cnt.values())==len(jac)==sum(nr.values())
    result=0j;chosen=0j;pieces=[0j]*(P2//B)
    keep={k for k in range(B) if B<4 or k%4==1}
    for ao in range(odd):
        if gcd(ao,odd)>1:continue
        fa=[0j]*q2;ga=[0j]*q2
        for m,(xx,yy) in enumerate(zip(F,G)):
            z=root(ao*m,odd)
            fa[m%q2]+=xx*z;ga[m%q2]+=yy*z
        X={c:sum(v*z for v,z in zip(fa,phases[c])) for c in chars}
        Y={c:sum(v*z for v,z in zip(ga,phases[c])) for c in chars}
        scale=root(-ao*n,odd)*q2/(D*phi(q2)**2)
        for (x,y),parts in branches.items():
            for i,value in parts:pieces[i]+=scale*X[x]*Y[y]*value
        result+=scale*sum(X[x]*Y[y]*v for (x,y),v in jac.items())
        chosen+=scale*sum(X[x]*Y[y]*v for (x,y),v in jac.items() if station[x,y] in keep)
    assert abs(result-blocks[q])<1e-7*n
    partial={}
    for d in divs(q):
        ga=[0.]*d
        for m,x in enumerate(G):ga[m%d]+=x
        partial[d]=fsum(F[m]*ga[(n-m)%d] for m in range(n) if m%B in keep)
    phys=fsum(d*mob(q//d)*v for d,v in partial.items())/D
    assert abs(chosen-phys)<1e-7*n
    print('packet modulus, selected, physical signed part',B,len(keep),round(phys,7))
    if branches:
        for j,value in enumerate(pieces):
            subs={}
            for d in divs(q):
                ga=[0.]*d
                for m,x in enumerate(G):ga[m%d]+=x
                subs[d]=fsum(F[m]*ga[(n-m)%d] for m in range(n) if (m%P2)//B==j)
            exact=fsum(d*mob(q//d)*v for d,v in subs.items())/D
            assert abs(value-exact)<1e-7*n
        assert abs(sum(pieces)-result)<1e-7*n
        print('stationary branches',*[round(z.real,7) for z in pieces])
    print('local',q2,odd,'conductors/pairs',cnt,'stationary root counts',nr,'signed',round(result.real,7))
if __name__=='__main__':
    audit(430,1152,6,3)
    audit(1006,1152,6,3)
    audit(1000,1152,6,3)
    audit(2048,3072,7,3)
    audit(30030,30720,7,5)
    audit(65536,69120)
    audit(131074,138240)
```

</details>

<details>
<summary>b012_ap_test.py</summary>

#### b012_ap_test.py

```python
"""Check the moving-cutoff masses on a sparse progression against two frozen cutoffs."""
from math import fsum,gcd,log
from sys import path
path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,d,J):
    end=n+J*d
    lp=least_factors(end+1)
    lam=[0.]*(end+1)
    for p in range(2,end+1):
        if lp[p]!=p:continue
        a=p
        while a<=end:lam[a]=log(p);a*=p
    ans=[]
    for t in range(n,end+1,d):
        def mass(cut):
            p=[];s=[]
            for m in range(2,t):
                v=t-m;base=lp[m]
                if gcd(m,t)!=1 or base**3<=cut or not lam[v]:continue
                if base==m:p.append(lam[v])
                elif lp[m//base]==m//base:s.append(lam[v])
            return fsum(p),fsum(s)
        lo=mass(end); ps=mass(t);hi=mass(n)
        assert all(a<=b+1e-9<=c+2e-9 for a,b,c in zip(lo,ps,hi))
        orig,kind,controls=arrays(t)
        check=[fsum(orig[t-m] for m in range(1,t) if kind[m]==j) for j in (1,-1)]
        assert max(abs(x-y) for x,y in zip(ps,check))<1e-8 and controls==[1.,-1.]
        ans.append(ps)
    P=fsum(p for p,s in ans);S=fsum(s for p,s in ans)
    print('sparse progression',n,d,J+1,'ratio of total masses',(S-P)/(S+P),'margin min/mean/max',*[round(x,6) for x in (min(7*p-s for p,s in ans),(7*P-S)/len(ans),max(7*p-s for p,s in ans))])
if __name__=='__main__':
    run(1006,120,6);run(30030,1680,8)
```

</details>
