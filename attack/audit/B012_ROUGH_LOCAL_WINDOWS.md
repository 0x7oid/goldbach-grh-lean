# The signed rough ratio in short target intervals

The issue requires a pointwise inequality. On each even n count each integer 1<m<n with (m,n)=1 and P⁻(m)³>n once, weighted by Λ(n−m). Write P for its prime mass and S for its semiprime mass. A square counts once. Then U=P+S, B=S−P. For fixed c the signed margin is 2P−cU. For c=1/4 a positive multiple of it is 7P−S. The genuine input used below is the distribution of the same sequence Λ in moving intervals and residue classes, shared between target sums. The issue controls w(m)(1±λ(m))/K on identical support have respectively B=U and B=−U termwise. They do not provide this common reflected convolution. The results here are paper deductions and finite tests.

## Almost all targets in each polylogarithmic interval, under Dirichlet ERH

For each fixed ε>0 and large x, take H=⌈(log x)^(6+ε)⌉. Uniformly in x, outside o(H) even n in [x,x+H],

    P(n)>0,     S(n)/P(n) = log 2 + o(1),
    B(n)/U(n) = (log 2−1)/(log 2+1) + o(1).

In particular, each fixed c<2/(1+log 2) works on the retained targets. The estimate needs Dirichlet ERH, including ordinary RH. This strengthens the location of the exceptional set in the earlier dyadic calculation. A single exceptional target is still allowed. The derivation below uses local Fourier mean squares as in Grimmelt's circle-method argument, with the actual reflected Λ and the two issue-specific left inputs. Grimmelt's theorem 1.1 itself concerns representability in polynomial-length intervals. [Dyadic mean and rough progression counts](B012_ROUGH_RATIO_MEAN.md) · [Grimmelt, Proposition 2.1 and §3](https://arxiv.org/pdf/1910.05187)

Set L=⌈2x⌉, Q=⌊log x⌋. On 1≤j≤L define T_Q(j)=Σ_{v≤Q}μ(v)c_v(j)/φ(v), where c_v is the ordinary Ramanujan sum, and E(j)=Λ(j)−T_Q(j). Set both arrays to zero outside that interval. For arbitrary α the following estimate holds when H is as above, with Fourier transforms of the zero-extended arrays:

    ∫_{||β−α||≤1/H} |Ê(β)|² dβ
       ≪ x [log²x/√H + Q⁴/H + (log log x)²/Q²] + log^C x.                 (1)

Choose a reduced a/q with q≤⌈√H⌉ and ||α−a/q||≤1/(q⌈√H⌉). Put h=⌊q√H/16⌋. The frequency interval on the left lies within 1/(2h) of a/q for large x. A length-h rectangular kernel has Fourier magnitude ≫h on that arc. Plancherel therefore bounds the left side by O(1/h²) times the sum over integer y of the squared absolute short sums of E(j)e(aj/q), y<j≤y+h. Using a continuous y integral gives the same window sums up to null endpoints for integer h.

For the Λ part subtract the unit-class main terms h/φ(q), whose combined additive main term is h μ(q)/φ(q). Under Dirichlet ERH, the integral over [0,L] of the sum over all reduced residues of their squared errors is O(xh log²x). This is the total progression variance, *before* adding an extra factor q by Cauchy for this one additive character. Goldston and Yıldırım give the bound on [x,2x]. Sum dyadic ranges down to height 2(h+q), then use the elementary estimate O((h+q)³ log²x) at the bottom. Truncated-window endpoints cost log^C x here. Nonunit terms are powers of primes dividing q, with total weight O(ω(q)log x); their integrated squared window mass is at most h times the square of this weight. Dividing by h² gives the first term of (1), since q/h≪1/√H. [Goldston and Yıldırım, equations (1.1)–(1.4)](https://doi.org/10.4153/CJM-1998-031-9)

For T_Q, expand every Ramanujan sum into reduced additive characters. At the selected center its resonant term equals h μ(q)/φ(q) if q≤Q. Any other character of denominator v is at distance at least 1/(qv), so its interval sum is O(qv). The total, after the factors 1/φ(v), is O(qQ²). For q>Q the unmatched Λ main term divided by h is O(log log x/Q). The two endpoint regions, where h is clipped, have polylogarithmic cost for the specified parameters. Squaring, integrating and dividing by h² proves (1).

For either cutoff z=x^(1/3) or z=(x+H)^(1/3), take A to be either the indicator of primes >z or the indicator of rs with z<r≤s prime, supported up to L. Then ||A||₂²≪x/log x. A nonnegative smooth majorant of the target interval of width H with Fourier support in [−1/H,1/H] gives

    Σ_{x≤n≤x+H} |(A*E)(n)|² ≪ H ||A||₂² sup_α ∫_{||β−α||≤1/H}|Ê(β)|² dβ.   (2)

Indeed its discrete Fourier kernel is O(H) on those differences and zero elsewhere. Bound the resulting product |Â(α)Ê(α)Â(β)Ê(β)| by the arithmetic mean of |Â(α)Ê(β)|² and |Â(β)Ê(α)|². One can use a scaled squared sinc as the majorant, centered on the target interval, with bandwidth chosen so that its first zero lies outside the interval. For Q=⌊log x⌋ and the stated H the mean square in (2), divided by H(x/log x)², is

    ≪ (log x)^(−ε/2) + (log x)^(−1−ε) + (log log x)²/log x = o(1).

Consequently the errors are o(x/log x) except on o(H) targets, simultaneously for the four frozen inputs. This last use of Chebyshev can take a threshold equal to the fourth root of the displayed bound in normalized units.

The convolution A*T_Q at n has main term I_A(n) 𝔖_Q(n) with additive error O_D(x/log^D x) for each fixed D. Here I_A(n) is the corresponding prime density integral or semiprime density integral from the dyadic calculation, and 𝔖_Q(n)=Σ_{q≤Q}μ²(q)c_q(n)/φ(q)². Indeed every reduced class has cumulative A-mass I_A(n)/φ(q)+O_D(x/log^D x), with extra log powers available before summing the polylogarithmic moduli and classes. The nonunit classes are empty since Q<z. The restriction j≥1 replaces the endpoint n by n−1 at negligible cost.

For even n the truncated series is uniformly positive. Split q=dv with d|rad(n) and (v,n)=1. Its inner sum is Σ_{v≤Q/d,(v,n)=1}μ(v)/φ(v)². This is at least 1−Σ_{v>1, odd}μ²(v)/φ(v)²>0, since ∏_{p>2}(1+1/(p−1)²)≤exp(Σ_{k≥1}1/(2k)²)<2. The outer weights μ²(d)/φ(d) are positive. Thus the model prime mass is ≫x/log x uniformly and the same factor 𝔖_Q(n) occurs for both inputs. The integral ratio is log 2+O(log log x/log x), since k_z(t)=log(log t/log z−1) in the contributing upper range, with the integral below x/log⁴x negligible. Removing (m,n)>1 costs O(ω(n)log n) in genuine mass, as each base of a contributing reflected prime power then divides n. Sandwich the moving cutoff between the two frozen indicators separately for P and S. These steps prove the ratios without completing the truncated singular series or assuming its tail is uniformly negligible.

The norm argument alone cannot settle the last exceptional target. In (2), H times the supremum of the arc energy is at least a constant times ||E||₂², of order x log x. In fact ||T_Q||₂²≪x log Q+Q⁴ by separating matching fractions and applying the same spacing bound to the others, and Σ_{j≤L}Λ(j)² is asymptotic to L log L. For the actual signed left input ||7A_prime−A_semi||₂² is of order x/log x. Even an optimal estimate for the right side of (2) therefore leaves a second-moment allowance of order at least x². A single discrepancy of order x/log x costs only order x²/log²x. This diagnoses the loss in this sufficient bound, not the size of the actual error at any target.

## Positive density at the shorter square-logarithmic scale

There is a complementary first-moment result, also in progressions of even targets. Fix K>0, an even W≤log^K x, and b even modulo W. Write s(W)=W/φ(W), J=H/W, with H≤x^(1/4), and put

    ρ= W #{u mod W : (u,W)=(b−u,W)=1}/φ(W)²
     = 2 ∏_{p|W, p>2} p(p−2)/(p−1)² · ∏_{p|(W,b),p>2}(p−1)/(p−2).

In particular ρ≫1 and ρ≪s(W). Under Dirichlet ERH, when Jρ²/(s(W)log²x) tends to infinity, the sums of P and S on n≡b mod W in (x,x+H] are asymptotic to Jρ x/log x and (log 2)Jρ x/log x. For each fixed c<2/(1+log 2), J≥C_c s(W)log²x/ρ² suffices for a positive proportion of the targets to satisfy 2P−cU≫_c ρx/log x. The constants can be taken uniformly for fixed K and sufficiently large x. With W=2, ordinary RH suffices, since the only missing terms in the odd prime-power class are powers of 2. The aggregate asymptotics with W=2 hold unconditionally if H≥x^(1/6+ε), within the designated upper range.

Here are the window estimates giving the constants. Freeze the rough cutoff as before. Let A_u(y,a) count the selected prime or semiprime input in (y,y+a] in class u modulo W. For a second length h=ηH with small fixed η>0 form

    (1/h) ∫ Σ_u A_u(y,a) [ψ(t−y+h;W,b−u)−ψ(t−y;W,b−u)] dy,

where both classes are units and ψ is the genuine Mangoldt progression sum. The weight on n≡b is a trapezoid, between zero and one, supported on [t,t+a+h] and one on [t+h,t+a]. The choices (t,a)=(x,H−h) and (x−h,H+h) bound the desired nonnegative sum from below and above. The unit-class mean h/φ(W) and the cumulative counts give (a/W)ρ d x/log x times 1+o(1), with d=1 or log 2. Truncated integration endpoints cost O_η(H² log x), negligible here. Omitted reflected powers with bases dividing W or the target cost O(J log²x) over the progression.

The squared A-window integral summed over u is

    ≪ x a/log x + x a² s(W)/(W log²x).

The diagonal uses the total rough count O(x/log x). For a nonzero difference kW the two left entries both avoid primes below x^δ for fixed small δ. The dimension-two upper sieve bounds the number of such pairs by O(x s(kW)/log²x). Indeed there are two forbidden residues at each prime except when it divides kW, when there is one. The product of the resulting correction factors is O(s(kW)), since (p−1)/(p−2) differs from p/(p−1) by a convergent product over odd p. Summing k≤a/W uses s(kW)≤s(k)s(W) and Σ_{k≤v}s(k)≪v. Multiply by the window overlap length ≤a. These elementary upper sieve bounds can use Selberg weights of support d≤x^(1/30) with top prime a sufficiently small fixed power of x. The standard product lower bound for the sieve denominator follows by treating its Euler weights as probabilities; the expected log divisor is ≤2Σ_{p≤x^δ}log p/p, less than half the log of the support if δ is sufficiently small. The quadratic sieve remainders are a power saving at that level. [Montgomery and Vaughan, §21 on Selberg's sieve](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Cauchy with the total progression variance O(xh log²x) above yields a relative error

    O(η+o_K(1) + log^(3/2)x/(√η Jρ) + (log x/ρ)√(s(W)/(ηJ))).

One can first fix η small, then take x large. For the unconditional W=2 result the ordinary variance is o(x h²) in the specified power range; its contribution is o(Hx/log x). Dyadic truncation at y near 0 can also be handled by first using the unconditional bound up to x in Goldston's definition. [Goldston, equation (4) and the discussion following Corollary 2](https://doi.org/10.1017/S001708950000937X)

To convert the mean to a positive proportion, the same two-form upper sieve on m,n−m gives U(n)≪(x/log x)s(n); complementary powers with base below x^δ cost O(x^δ log x). Moreover Σ_{n≡b, x<n≤x+H} s(n)²≪Jρ² in the range claimed. The primes dividing W contribute s((n,W))²≪ρ². Primes outside W larger than log²x have bounded product since there are O(log x) factors. Expand the product for smaller primes in squarefree d coprime to W: coefficients are multiplicative, h(p)=(p/(p−1))²−1=O(1/p), each divisor has at most J/d+1 multiples, Σ h(d)/d=O(1) and Σ h(d)≪(log log x)^C. The latter is o(J) here. Comparing the mean of 2P−cU to this second moment by Cauchy proves the positive-proportion claim. In the ordinary interval the total P and S are asymptotic to Hx/log x and (log 2)Hx/log x, where the sum counts the even targets only.

## The exact pointwise remainder

Freeze z=n^(1/3), D(m)=7 times its prime indicator minus its semiprime indicator, and L_n(j)=Λ(j)1_{(j,n)=1}. Use finite support extending at least as far as n+SW for the following shifts, with zero for nonpositive arguments. Thus F=D*L_n satisfies F(n)=7P(n)−S(n). Define

    A_s(y)=s⁻¹ Σ_{0≤i<s} D(y+iW),       C_s(y)=s⁻¹ Σ_{0≤i<s} L_n(n−y−iW),
    F_s=Σ_y A_s(y)C_s(y) = s⁻² Σ_{|k|<s}(s−|k|)F(n+kW).
    F_s−F_{2s} = (1/4) Σ_y [A_s(y)−A_s(y+sW)] [C_s(y)−C_s(y+sW)].        (3)

The last equality follows by expanding the two halves of each doubled window and translating y in their matching right halves. All four terms retain the same input arrays. In particular only the center uses exactly the moving issue data. For a fixed target choose S a power of two, comparable to a sufficiently large constant times s(W)log²n/ρ_W(n)². Then F_S≫ρ_W(n)n/log n under Dirichlet ERH. To apply the preceding integral calculation exactly, take both of its window lengths equal to SW and t=n−SW. The trapezoid becomes triangular; on the class of n its weight is (1−|k|/S) at n+kW, so this integral equals S F_S after reinstating the negligible reflected-base masks. The cumulative main term for its signed left input is (7−log 2+o(1))Sρ_W(n)n/log n. There is no endpoint smoothing loss from a box sandwich in this case. The fixed gcd mask drops only prime powers with base dividing n, at cost O(S log²n). This is compatible with the moving-mask first-moment calculation.

For c=1/4 the exact remaining inequality is the one-sided lower bound on the sum of (3) over s=1,2,...,S/2 in powers of two by −F_S. There are O(log log n) terms when W is polylogarithmic. The pointwise sign of these jointly reflected differences still needs proof.

## A single-target deletion that survives the short variance input

For each even N delete from Λ(j) exactly those coprime j=N−p>0 where p>N^(1/3) is prime. Let Z(j) be the nonnegative mass removed. The changed coefficient Λ−Z retains its values on every other prime power. Its left rough prime mass at N is zero and its semiprime mass is unchanged. Infinitely many N have strictly positive surviving mass: take N=r²+3 for odd prime r>3 and use m=r², j=3. Thus B=U>0 there for this comparison. This is a changed sequence, distinct from both issue controls.

For fixed ε,K>0, W≤log^K N and h/W≤log^(4−ε)N, h≥1, the unconditional estimate below holds, uniformly in N:

    Σ_{u mod W} ∫ |Σ_{y<j≤y+h, j≡u mod W} Z(j)|²dy ≪_{ε,K} N h log²N.        (4)

There is no centering in (4). For exponent ≥2 in the reflected prime power j the diagonal has total O(√N log^C N) and an unrestricted length-h window costs at most O(h²√N log^C N) in integrated squared mass, negligible here. For j prime the diagonal costs O(hN log N), even without sifting N−j. For positive differences k≤h, W|k, count the four simultaneous primes j,N−j,j+k,N−j−k. For j in the relevant range all four forms are distinct as functions for k<N. When a prime p>5 does not divide N k (N−k)(N+k) they exclude four residues. Otherwise the product loss is at most O((log log N)^C), by the Euler product over primes dividing these polynomial-size integers. The elementary upper sieve gives O(N(log log N)^C/log⁴N) such j. Forms themselves equal to a small sifting prime add O(N^δ) per difference; take fixed δ small. The same Selberg-denominator argument works with four forbidden residues and a correspondingly smaller top prime. Each pair costs at most h log²N in the squared integral. There are ≤h/W positive differences, so the total off-diagonal is O(Nh(h/W)(log log N)^C/log²N). This proves (4). Under Dirichlet ERH, by the triangle inequality the changed reflected coefficients still satisfy the genuine order O(Nh log²N) of the progression variance on the ambient scale N throughout this range of window lengths. This construction targets a single N at a time and claims no prime number theorem for the modified weights at other scales. The deletion demonstrates why using the small-window variance alone loses the sign needed in (3).

## Numerical replay

    python3 attack/src/check_rough_local_windows.py 1024 --steps 8
    python3 attack/src/check_rough_local_windows.py 30030 32768 65536 --stride 2 --steps 32
    python3 attack/src/check_rough_local_windows.py 32768 65536 66052 --stride 30 --steps 32

The program computes (3) both by overlapping left and reflected input arrays and by independent shifted convolutions. Moving-cutoff windows are counted separately. The original controls give +1 and −1 throughout. At 65536, with stride 2 and 32 steps, F_S and F(n) were 14.34556 and 9.62158 in units n/log n. The five signed details were −3.29043, −1.05841, +0.02835, −0.45284 and +0.04934. With stride 30 the same center had coarse value 10.19579. At 66052=257²+3 the mass retained by the target deletion was 5057.23236, entirely semiprime. Its stride-30 coarse margin remained positive at 5.60020, while its normalized central margin was −0.84973. The genuine margins were 10.17830 and 11.67757 respectively. The 1024 run also checks the rolling AP variance by enumerating every starting point and class directly. All results in this note remain outside the strict-checker ledger.

The separate check `python3 attack/src/check_rough_local_windows.py 4096 12012 32768 --ramanujan 9` reconstructs the model, residual and actual moving-center signed margin. It compares the residual at three targets in each test window by a padded FFT and direct sums. The signed difference from the model was −470.15297 at 4096 and +7131.90810 at 12012. The Q=9 truncated series was positive on all 65 tested even targets in each window.

## Rotating the reflected argument at one fixed target

Keep n even and let G be the multiplicative unit group mod n. Let L(x)=Λ([x]ₙ) on its least positive representatives and keep D=7Aₚ−Aₛ on the original rough support. For v∈G define F(v)=Σ_m D(m)L(vm). Then F(−1)=7P−S exactly. Its mean over v is F₀=(ΣD)(ΣL)/φ(n)∼(7−log 2)n²/(φ(n)log n). Under Dirichlet ERH the nonprincipal transforms of L are O(√n log²n). With unnormalized character transforms, group Parseval gives

    Σ_{v∈G}|F(v)−F₀|² ≤ max_{χ≠1}|L̂(χ)|² · Σ_m|D(m)|² ≪ n² log³n.

Hence at this fixed target at most O((φ(n)/n)² log⁵n) rotations can have F(v)≤0. This count still allows the distinguished rotation −1. Restricting both input characters to even/odd characters recovers the sign χ(−1) at that rotation. Replacing it by an absolute value loses the comparison. An independently sufficient pointwise criterion would be Σ_v max(0,1−F(v)/F₀)⁴<1. The genuine estimate for that sum has no proof here. At 65536 the second and fourth negative moments were 8.298881 and 0.044661; at 131074 they were 9.578226 and 0.027623. The original B/U values at 65536 were −0.342883, +1 and −1. These finite checks use all unit multipliers, verify selected entries by direct convolution and reproduce the mean independently.

    python3 attack/src/check_rough_unit_rotations.py 120 1024 2310 8192 65536 131074

The true divisor identity on reflected arguments gives an alternative pointwise reduction exploiting the special value −1. [Divisor budget and reflection](B012_COFACTOR_DIVISOR_BUDGET.md)
