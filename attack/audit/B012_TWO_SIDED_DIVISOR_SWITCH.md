# Issue 9. Two divisor decompositions on the same incidence rows

The pointwise inequality is open. For the rough integers \(1<m<n\), \((m,n)=1\), \(P^-(m)^3>n\), give each \(m\) weight \(\Lambda(n-m)\) once. If \(P_n,S_n\) are the masses of primes and semiprimes, including squares in the second class, then \(U=P_n+S_n\), \(B=S_n-P_n\). A margin \(c=1/4\) requires \(7P_n-S_n\ge0\) at every required even target. The following are paper estimates and finite arithmetic tests on one part of the dense upper cofactor-frequency range. None has a Lean verdict for the issue theorem. [Original parity obstruction](B003_PARITY_ANALYSIS.md#4-the-bilinear-verdict)

## What survives squaring a right divisor sum

Use the weighted prime-divisor probe (7). Write \(M=\lfloor n^{3/5}\rfloor,\ X=\lfloor n/(4M)\rfloor,\ I=[M,2M),\ T=[9M/5,2M)\), \(X/2\le r\le3X/5\). Good rows have \((r,n)\le G=M^{o(1)}\). The relation is \(ar+tz=n,\ a\in I,t\in T,z\asymp X\). The right Type II piece has \(t=ef,\ e>V,\ f>U\) and coefficient \(\Lambda(e)b_U(f)\), \(b_U(f)=\sum_{h\mid f,\ h>U}\mu(h)\). The common weight retains \(\mu(a)\log a\), \(1-1/t\), the two marks in (7), and the division by \(\log t\) when extending the prime indicator. [Probe, parameters and earlier Type I estimate](B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md#a-type-i-saving-for-the-actual-weighted-incidence-probes)

For \(e\asymp E\) with \(E\) a fixed positive power of \(M\), remove proper prime powers \(e\) and base primes dividing \(n\) before squaring. Each \(e\) gives \(O(1+GM/E)\) admissible \(a\)'s per good row and each has \(M^{o(1)}\) lifts. There are \(O(\sqrt E\log M+\log n)\) such \(e\)'s. For the remaining primes \(e\), write \(w=fz\) and \(H_{r,e}(w)\) for the sum over **all** its admissible \(f\), each with its signed coefficient and true mark. Cauchy's inequality over \(e\) costs \(\sum_{e\asymp E}\Lambda(e)\ll E\). In its ordered square,
\[
 w'=w+rk,\qquad a'=a-ek,\qquad aw'-a'w=kn .
\]
The diagonal \(w=w'\) includes distinct factorizations of \(w\). After the Cauchy factor it costs \(O(X E M^{1+o(1)})\). Indeed each \(r,a\) has at most \(\tau(n-ar)^3\) choices of \(e,f,f'\). Since \(E\ll M/U\), this saves a power for polynomial \(U\). Nonzero \(|k|\le (M/E)M^{-\kappa}\) likewise cost \(O(M^{2-\kappa+o(1)}X)\), since each fixed \(r,a,e,k\) determines \(a',w'\). For unrestricted \(k\) this argument spends the entire allowed scale.

At \(n=1{,}048{,}576,\ U=V=2\), the original extension of (7) had 1,077 signed lifts in 1,056 occupied \((r,e,w)\) positions. In \(4\le e<8\) the repeated-position part was 58.96 versus 56.92 from retaining only identical factorizations. The off-diagonal was \(+29.07\) there and \(-2.24\) for \(16\le e<32\), before the Cauchy factor. At \(960{,}960\) the latter band gave \(+24.25\). There is no fixed sign in these tests. On the original issue support the genuine ratios at the two targets were \(-0.304892\) and \(-0.309634\). Both original parity controls gave exactly \(+1,-1\) at each target. The diagonal count uses only divisibility. The savings below use the actual Möbius convolution and, where specified, twists of the genuine Mangoldt sequence.

## Exposing a free factor on each side

On a prime hit \(t\nmid n\), \(t\nmid az\) and \(t>\ell\). Thus \(\sigma_\ell(a(n-ar))=t/(t+1)\,\sigma_\ell(az)\), where \(\sigma_\ell(w)=(6/\pi^2)1_{(\ell,w)=1}\prod_{p\mid w}p/(p+1)\prod_{p\mid\ell}1/(p+1)\). Use this expression, \(1_{(t,n)=1}\) and \(\Lambda(t)/\log t\) for a second extension away from primes. Proper powers \(t\asymp M\) cost \(M^{1/2+o(1)}\) per row since each \(t\) has at most one \(a\). The new extension agrees on every original prime hit. For the new right Type I sum, a divisibility test \(v\mid t,\ v\mid n\) changes the switched modulus \(dz\) to \([d,v]z\). It is still at least order \(X\). The previous complete-residue Möbius estimate (8) therefore applies with the same power saving. A density test \(m_1\mid a,m_2\mid z\) just restricts \(z\) and the left input in that estimate.

For \(a>Y\) put
\[
 L_s(a)=\sum_{i,s\le Y,\ is\mid a}\mu(i)\mu(s),\quad
 L_b(a)=\sum_{i,s>Y,\ is\mid a}\mu(i)\mu(s),\qquad \mu(a)=L_b(a)-L_s(a).
 \tag{1}
\]
The ordered-factor identity follows by expanding \((\mu-\mu_{\le Y})*(\mu-\mu_{\le Y})*1\). With right coefficients \(R_s+R_b=\Lambda\) from Vaughan's identity, \(R_b\) has \(t=ehu,\ e>V,\ h>U\), coefficient \(\Lambda(e)\mu(h)\) for each ordered lift. Row sums are linear in the product of the two inputs, even at nonsquarefree \(a\). Consequently
\[
 L_bR_b=\mu\Lambda-\mu R_s+L_s\Lambda-L_sR_s.                    \tag{2}
\]
Here \(j=is,\ d=eh\) in the large-factor term. Throughout, powers implicit in \(M^{o(1)}\) may be made smaller than any fixed slack in an exponent. The positive cutoffs \(Y,U,V\) are fixed powers with \(Y^2,UV\le M^{1/6-\epsilon}\). For example take all three equal to \(M^{1/12-\epsilon}\) for small fixed \(\epsilon>0\).

Here are details of the two short-left estimates needed by (2). The density may be expanded in elementary tests \(m_1\mid a,m_2\mid z\). Expand \(\prod_{p\mid az}(1-1/(p+1))\) and \(1_{(\ell,az)=1}\) by inclusion and exclusion at each prime. Truncate the former expansion to squarefree indices at most \(M^\eta\), with \(\eta>0\) arbitrarily small and fixed. The discarded absolute weight per actual hit is at most \(\tau(az)M^{-\eta}\). There are \(M^{1+o(1)}\) weighted lifts on each row, from first fixing \(a\) and factoring \(n-ar\). The retained multipliers satisfy \(m_1,m_2\le M^{\eta+o(1)}\) and their total absolute coefficient is \(M^{o(1)}\). The remaining smooth mark has variation bounded by logarithmic powers in either coordinate. This includes \(\log a\) and all the indices \(k,\ell\) admitted in (7).

* For \(L_s\Lambda\), fix \(j=is\), put \(Q=r[j,m_1],\ C=(n,Q),\ g=(m_2,Q),\ P=Q/C\). There are no hits if \(g\nmid n\). Otherwise \(z=m_2(C/g)y\), \((y,P)=1\), and \(t\) occupies the reduced class \((n/C)\overline{(m_2/g)y}\pmod P\). A fixed \(y\) class occurs \(O(1)\) times since \(Xg/(m_2 Q)=O(1)\). Under Dirichlet ERH the sum over reduced classes of their squared maximal prime-count errors on subintervals of \(T\) is \(O(M^{1+o(1)})\), using Mangoldt weights. To see this, use a common truncated Perron integral for the prefixes at half integers, subtract the principal pole, shift to \(\Re s=1/2+\delta\), and apply character Parseval inside the integral. On polynomial heights the logarithmic derivatives there are bounded by log powers for fixed \(\delta\), with imprimitive Euler factors included. The class-dependent endpoint phases have modulus one in the row norm. Proper powers or the finitely many primes dividing \(nQ\) may also be removed with total error \(M^{1/2+o(1)}\) in that norm. Partial summation handles the mark. Cauchy on \(O(X)\) values of \(y\) gives per-row error \(M^{1/2+o(1)}\sqrt X\) per \(j\) and density test.
* In the main term integrate \(t\) first, then count \(y\) coprime to \(P\) on its actual interval with error \(O(\tau(P))\). The second error is \(M^{1+o(1)}/P\ll M^{1+o(1)}G/X\). The main intensity against \(dt\,dz\) is \(1_{g\mid n}g/(m_2Q)\) for Mangoldt weights. The division by \(\log t\) stays in the smooth mark. It is independent of \(j\) except for \(1/j\) and local factors at \(p\mid m_1m_2\).
* In the intersection \(L_sR_s\) the right variable is \(t=du\), \(d\le UV\), with the right smooth weight either one or \(\log(t/d)\) before division by \(\log t\). Require \((d,nQ)=1\). With the same \(y,P\), impose the remaining unit condition by \(v\mid n,(v,P)=1,\mu(v)\) and put \(u=vL\). With \(A=(n/C)\overline{m_2/g}\), the exact congruence becomes
\[
                 L y\equiv A\overline{dv}\pmod P .                 \tag{3}
\]
For fixed \(z,v\), counting \(L\) costs \(M^{o(1)}\) error per interval. Replacing the coprime \(y\) count in the continuous part costs \(M^{1+o(1)}/(d vP)\). Thus the total error per \(j,d\) is \(M^{o(1)}(X+MG/X)\). Against \(dt\,dz\) the main intensity is
\[
 1_{g\mid n,\ (d,nQ)=1}\frac{g}{d\,m_2 Q}
                 \prod_{p\mid nQ}(1-1/p).                          \tag{4}
\]
Indeed the unit-residue density is \(\varphi(P)/P\) and the \(v\) sum supplies the missing prime factors of \(n\). Since \({\rm rad}(nP)={\rm rad}(nQ)\), this also covers imprimitive moduli and \(P=1\).

For both main terms the signed \(s\) sum saves a power. Fix \(i,d\) and the two tests. Remove a scalar of size \(M^{O(\eta)}/(r i d)\) (take \(d=1\) for prime counts). The remaining weights on \(\mu(s)/s\) are a coprimality condition and a product over primes dividing \(s\). The ordinary factors are one or \(1-1/p\); at primes of \(m_1m_2\) they depend on presence alone since the tests are squarefree. This follows directly from \(g/Q=(m_2,r[j,m_1])(j,m_1)/(rjm_1)\). Expand the exceptional subset into divisibility and coprimality tests at cost \(M^{O(\eta)}\), including any forced factor of \(s\). Equivalently the Dirichlet series is \(\zeta(w)^{-1}\) times a series of absolute norm \(M^{O(\eta)+o(1)}\) on \(\Re w=3/4\). The unrestricted correcting Euler factors differ from one by \(O(p^{-1-3/4})\). The missing factors at primes of a polynomial-size integer cost \(M^{o(1)}\). Ordinary RH gives \(\sum_{h\le W}\mu(h)/h\ll W^{-1/4}\) for \(W\ge1\). Convolution gives that same decay with the indicated absolute norm, also for an interval whose lower endpoint is \(Y\). The integrated smooth mark is independent of \(s\). The harmonic sums over the other factors cost \(M^{o(1)}\).

Hence the \(L_s\Lambda\) errors sum to \(Y^2 M^{5/6+o(1)}\), and the intersection errors to \(Y^2 UV M^{2/3+o(1)}\). Both main terms are \(O(M^{1+O(\eta)+o(1)}Y^{-1/4})\) per row. Choose \(\eta\) small relative to the slack and to \(\log_M Y\). Combining with the row-norm bound on \(\mu R_s\), (2) leaves just the simultaneous large-factor sum, up to a power saving in the good-row norm under Dirichlet ERH.

The same argument removes each strip \(j\le M^{1/6-\epsilon}\) or \(d\le M^{1/6-\epsilon}\) from the simultaneous sum, with the original lower cuts \(i,s>Y,e>V,h>U\). For the first strip use the full right prime input minus \(R_s\); the signed \(s\) interval now starts above \(Y\) and ends at the product cutoff divided by \(i\). For the second use \(L_b=\mu+L_s\), then (8) for the full \(\mu\) against the free final right factor, followed by (4) for \(L_s\). The intersection of the strips has the same short-divisor count with the signed tail on the left. All four-factor sums here preserve order and multiplicities.

## A range controlled by counting the two free variables

Fix \(j\asymp J,\ d\asymp D\). In (3) the two free coordinates have lengths \(O(M/(dv))\) and \(O(Xg/(m_2 C))\). For a rectangle of real side lengths \(L,Z\) and a unit right side, its count is
\[
 \frac{\varphi(P)}{P^2}LZ+
 O\!\left(M^{o(1)}[\sqrt P+(L+Z+1)/P]\right).
\]
For intervals within one period this follows by additive completion. On the two nonzero frequencies the complete sum is bounded by \(\tau(P)\sqrt{P(s,k,P)}\). In the normalized interval Fourier bounds use \(\sum_{b\mid P} b^{1/2}(\log P/b)^2\ll\log^2 P\); the axes are Ramanujan sums. Extracting whole periods on longer intervals costs the displayed length term by elementary coprime counting. \(P=1\) follows by counting integers in each interval. [Composite-modulus Weil bound used in the completion](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8E4EE07BDAA6D41CCD8C5455D81CD7A/S0010437X2500747Xa.pdf/smooth_numbers_in_arithmetic_progressions_to_large_moduli.pdf)

Partition the physical \(t,z\) ranges into a grid of side fractions \(1/K,\ K=\lceil M^\eta\rceil\). In these coordinates \(a=(n-tz)/r\) divided by \(M\) has bounded derivatives. Both curved boundaries \(a=M,2M\) cross \(O(K)\) cells. Bound these cells above by their positive rectangle counts. The smooth-weight variation on every interior cell is \(M^{o(1)}/K\). The sum of the positive main volumes over boundary cells, or of that variation over the interior, is \(O(M^{1+o(1)}/K)\) after summing \(j,d\) and the density expansion. For this bound use \(g/m_2\le1,\ Q\ge rj\) before summing the harmonic weights \(1/(jdv)\). For each cell \(P\ge r/(r,n)\) and \(P\le rjm_1\). There are at most \(M^{o(1)}JD\) ordered factor choices. Thus the total rectangle error is
\[
             O\!\left(M^{O(\eta)+o(1)}JD\sqrt{XJ}\right).
\]
The signed continuous main is (4); sum \(\mu(s)/s\) first. This works on dyadic boxes and on the region \(j^{3/2}d\le M^{2/3-\delta}\), since fixing \(i,e,h\) leaves an interval in \(s>Y\). Choosing \(\eta\) sufficiently small in terms of \(\delta\) gives a power saving per row on that region. For example \(J,D\asymp M^{1/4}\) is included, although \(JD\asymp M^{1/2}\) exceeds the elementary floor-count range. For rectangular subboxes in \(i,s,e,h\) the proof also applies. An additional sharp lower or upper cut on the free \(u=t/d\) would make the integrated main depend on \(d\); it still does not depend on \(s\).

## What the low inverse frequencies see inside the large-product range

For each elementary mask keep \(t=ehu\) discrete, with \((t,nQ)=1\). The variable \(y=z g/(m_2 C)\) lies in one residue class \(A\bar t\bmod P\), \(A=(n/C)\overline{m_2/g}\). The contribution of a finite set \(\mathcal K\) of second-coordinate frequencies to the row is
\[
 \sum_{i,s,e,h,u}
 \frac{\mu(i)\mu(s)\Lambda(e)\mu(h)}{P}
 \int \Phi(t,m_2 C y/g)
       \sum_{\nu\in\mathcal K} e_P\!\left(\nu(A\bar t-y)\right)\,dy ,
 \qquad e_P(x)=\exp(2\pi i x/P).                                    \tag{5}
\]
Here \(\Phi\) includes the original sharp intervals and the smooth part of the mark. All first-coordinate frequencies are included. This identity for a selected finite projection follows by Fourier expansion of the shifted period-\(P\) counting measure. Its complement can equivalently be defined by subtracting (5) from the actual sharp count, including every boundary atom with its original convention. Equation (5) makes no assumption about convergence of a pointwise Fourier series at a boundary. The zero frequency integrated at fixed \(t\) has intensity \(1_{(t,nQ)=1,\ g\mid n}g/(m_2 Q)\) in \(dz\). Fix \(t\), sum \(\mu(s)/s\) with the same elementary local factors as above, then sum the absolute factor multiplicities of \(t\). This makes the zero frequency \(O(M^{1+O(\eta)+o(1)}Y^{-1/4})\) on product boxes even if \(d\) is large. In particular taking its sign does not control the physical row.

There is also a version centering the other coordinate. In (3), for fixed admissible \(z\) replace the progression in \(t\) by its continuous density
\[
 \frac{1_{(d,nQ)=1}}{dP}\prod_{p\mid n,\ p\nmid P}(1-1/p),
 \quad z=m_2(C/g)y,\quad (y,P)=1.
\]
Now sum \(\mu(h)/h\) on its true interval above \(U\), for fixed \(e,j,z\); the coprime mask is polynomial-size. On boxes specified in \(i,s,e,h\) and their products, with no independent final-\(u\) cut, the integrand at fixed \(z\) is independent of \(h\). The total is \(O(M^{1+o(1)}U^{-1/4})\) before negligible mask tails, since \(\sum_{z\ {\rm admissible}}1/P\ll X/(rj)\). Indeed an occupied positive progression needs \(m_2 C/g\ll X\). Subtract these two single-coordinate averages and add back (4). All three are power-saving in the signed sum in this setting. An independent final-\(u\) cut can be dyadically localized using product partial summation for oscillatory estimates, but it is not covered by this last \(h\)-tail argument. The one-coordinate expansion (5) still applies to it.

Two different estimates restrict (5).

1. Under Dirichlet ERH, uniformly in the sizes of the three right factors, put \(0<|\nu|\le F\), with \(FJ\le M^{1/3-\delta}\). The projection is power-saving per good row. For fixed \(y,j\) the function on units \(w\bmod P\) is \(\sum_{0<|\nu|\le F}e_P(\nu(A\bar w-y))\). The sum of the absolute normalized multiplicative Fourier coefficients is \(O(\sqrt{PF})\), by character Parseval, additive Parseval on all residues and the permutation of units by inversion. Here \(2F<P\) for large \(M\). The principal coefficient is \(O(F\tau(P)/\varphi(P))\) by summing \((\nu,P)\) over \(1\le\nu\le F\). The principal contribution over \(j\) costs \(O(M^{1+o(1)} F G/X)\). For each nonprincipal character, separate the three factors \(e,h,u\) in dyadic intervals. Dirichlet ERH bounds their ordinary twisted sums by \(M^{o(1)}\sqrt{E},\,M^{o(1)}\sqrt H,\,M^{o(1)}\sqrt{M/(EH)}\) respectively. These follow from the logarithmic derivative, reciprocal, and the Dirichlet \(L\)-function to the right of \(1/2\); missing Euler factors for the unit masks cost \(M^{o(1)}\). They hold for polynomial-height multiplicative twists by the same Perron argument. Cutoffs on the product \(ehu=t\) and any dyadic cut on \(eh\) separate by common truncated Perron integration at half integers. For fixed \(y\) the remaining smooth mark is handled by partial summation. Integrating \(y\), dividing by \(P\) and summing \(j\asymp J\) now costs
\[
   O\!\left(M^{1/2+o(1)}\sqrt{XJF}\right).
\]
Use \((Xg/(m_2 C))/\sqrt{P}\le X/\sqrt{rj}\). This estimate applies to the union of the indicated frequencies while retaining their relative phases.
2. A central box extends past the point where the first estimate covers even one frequency. Take \(J\asymp M^{1/2}\) and \(e,h,u\asymp M^{1/3}\). On this box, \(0<|\nu|\le M^{1/1000}\) contributes \(O(M^{1-\kappa})\) per good row for some fixed \(\kappa>0\). This bound on the nonzero modes uses the factorization of the right input and a bilinear inverse exponential sum estimate. It does not require ERH. The previous signed reductions still carry their stated hypotheses.

For the second assertion, put \(q=P/(P,\nu)\). For fixed \(y,j,\nu\), group \(e\) and \(w=hu\). The latter coefficient is the sum of \(\mu(h)\) over **every** admissible ordered factorization, so it is bounded by \(\tau(w)\). The former is \(\Lambda(e)\). The unit masks split between them. A product cutoff in \(ew\), including the \(y\)-dependent interval for \(a\), can again be separated at half integers. Absorbing the resulting unit-modulus twists into the two coefficients preserves their sup norms. Alternatively one can use a dyadic interval partition of the product boundary with arbitrarily small fixed power loss. Apply Theorem 3 of Bourgain and Garaev with \(k_1=2,k_2=1\) to the reduced unit phase \(e_q(c\bar e\,\bar w)\). Its relative bound, up to \(M^{o(1)}\), is
\[
 \left[\left(\frac{N_1}{\sqrt q}+\frac{\sqrt q}{N_1^2}\right)
       \left(\frac{1}{\sqrt q}+\frac{\sqrt q}{N_2}\right)\right]^{1/4},
 \qquad N_1\asymp M^{1/3},\quad N_2\asymp M^{2/3}.                 \tag{6}
\]
The cited theorem allows arbitrary bounded coefficients and composite moduli. Dyadic intervals and the extra unit masks can be imposed by zero extension. [Bourgain and Garaev, *Kloosterman sums in residue rings*, Theorem 3](https://arxiv.org/pdf/1309.1124)

The terms with \((j,n)>M^{1/100}\) cost \(O(M^{1-1/100+1/1000+o(1)})\) in (5) by absolute values. The factor from the \(y\) integral is \(O(1/j)\); sum \(1/j\) by divisors of \(n\) above the cutoff. Else \(Q=r[j,m_1]\), \(C\le (r,n)(j,n)m_1\), and \(m_1\le M^{\eta+o(1)}\). In particular \(\log_M q\) is within \(1/100+1/1000+2\eta+o(1)\) of \(7/6\). At \(7/6\) both brackets in (6) are \(O(M^{-1/12})\), giving the relative gain \(M^{-1/24}\). For \(\eta<1/1000\) the displayed perturbation leaves a saving exceeding \(M^{-1/40}\) for large \(M\). Summing \(M^{1/1000}\) frequencies still saves a power. No bound on a prime modulus has been substituted for the actual reduced modulus.

The required frequencies are considerably more numerous. For typical units and small masks, the length in \(y\) is order \(X\) and \(P\asymp XJ\), so frequencies of order \(J\) still vary by only order one across that interval. In the central box \(J\asymp M^{1/2}\). Summing (6) by absolute values to that scale loses its saving. The remaining sum in (5) has the **same** \(A\bar t\) across frequencies for each ordered lift. Its concentration near the actual admissible \(y\) requires a joint estimate in the frequency and the left signed factors \(i,s\), or another genuine pointwise input.

## Frequencies at the physical scale and reciprocity in the left factors

In the same central box, Dirichlet ERH allows **any** set of at most \(M^{1/100}\) frequencies in (5), even if its center is of order \(J\). The set can be chosen separately for each \(r,j\), mask and integration point \(y\), before summing \(e,h,u\). Indeed \(q\le P\le M^{7/6+\eta+o(1)}\) without any coprimality exceptions. For \(q\ge M^{24/25}\), both brackets of (6) are \(O(M^{-0.08+o(1)})\) for \(\eta<1/1000\), so each mode saves more than \(M^{1/30}\). For smaller \(q\), expand the unit function \(w\mapsto e_q(c\bar w)\) into multiplicative characters modulo \(q\). Its normalized coefficient norm in absolute sum is at most \(\sqrt q\). The nonprincipal part costs \(M^{1/2+o(1)}\sqrt q\le M^{49/50+o(1)}\) as in the proof of (5). Include \(1_{(t,nQ)=1}\) as separate multiplicative masks. The principal part, including \(q=1\), costs \(M^{5/6+o(1)}\): count \(e,u\) trivially and use the genuine restricted Möbius sum on \(h\asymp M^{1/3}\). The physical interval and its mark are separated as before. Multiplying by \(Xg/(m_2Q)\ll1/j\) and summing \(j\) and the selected frequencies gives \(O(M^{99/100+o(1)})\) in each row of the truncated expansion. This also handles frequencies exactly proportional to \(j\) for which the effective conductor can drop sharply.

There is an estimate in the opposite direction that allows all sizes of the right factors. For an elementary mask put \(m'=m_1/(j,m_1)\), \(b_0=m_2/g,\ T_0=b_0t\). Since \(m_2\) is squarefree, \((b_0,Q)=1\); also \((t,Q)=1\). Define
\[
 \beta=(n/C)\overline P\bmod T_0=n\overline Q\bmod T_0,\qquad
 b_*=(n/C-T_0 y)/P=a/(jm').
\]
Even when \(n\) and \(Q\) share a prime, the exact reciprocal phase is
\[
 e_P(\nu(A\bar t-y))=e_{T_0}(\nu(b_*-\beta)).                       \tag{7}
\]
Indeed \(T_0(A\bar t\bmod P)-n/C+P\beta\) is divisible by both coprime integers \(P,T_0\). For each \(t,j\) the corresponding projection of the sharp mark is therefore
\[
 \frac1{b_0 t j m'}\int_I \Phi(t,(n-ra)/t)
 e\!\left(\frac{\nu a}{b_0t j m'}\right)
 e_{b_0t}\!\left(-\nu n\overline{r m'}\,\bar i\,\bar s\right)\,da.    \tag{8}
\]
Here \(e(x)=\exp(2\pi i x)\). On a physical hit \(\beta\) is precisely the residue of the free left factor \(b_*\). Formula (8) retains the true logarithms and the ordered multiplicity of \(is\) and \(ehu\). It transfers the reciprocal phase to a modulus independent of the left factors once their elementary gcd data are fixed.

For example take \(i\asymp M^{1/5},\,s\asymp M^{3/10}\), so \(J\asymp M^{1/2}\), and keep all the allowed \(e,h,u\). Let the band be any fixed set of at most \(M^{1/1000}\) nonzero integers with \(|\nu|\ll J\), permitted to depend on \(r\). Its contribution in (8) is \(O(M^{1-\kappa})\) for a fixed \(\kappa>0\), per good row. For each \(\nu\) discard \(t\) with \((\nu,t)>M^{1/100}\): their number is \(O(M^{1-1/100+o(1)})\) by summing over divisors of \(|\nu|\). The total absolute right coefficient for any \(t\) is \(M^{o(1)}\). The integral in (8), summed absolutely over the indicated \(i,s\), costs \(M^{o(1)}\) per \(t\). On the other \(t\)'s, split \(i,s\) by their individual gcds with \(m_1m_2\); these determine \(m',b_0\), all separable masks and whether \(g\mid n\). The effective modulus \(q'=b_0t/(\nu n,b_0t)\) lies between \(M^{1-1/100+o(1)}\) and \(M^{1+\eta+o(1)}\), since \(t\) is a unit to \(n\). The smooth exponential in (8) and \(J/(is)\) have bounded variation as functions of \(is\), uniformly for \(|\nu|\ll J\). A product endpoint separates at logarithmic cost by Perron. Apply the same bilinear theorem on \(i,s\) with \(k_1=3,k_2=2\). At \(q'=M\) the two brackets have sizes \(O(M^{-1/10})\) and \(O(M^{-1/10})\), giving a relative saving \(M^{-1/60}\). The stated perturbations still save more than \(M^{-1/80}\) for large \(M\). All absolute right weights over \(t\in T\) sum to \(M^{1+o(1)}\). This proves the estimate, including the union over the selected band. It uses bounded factorable left weights. The Möbius signs are essential in the earlier removal of the continuous main. This partial estimate alone therefore gives no strict inequality on the plus model.

A direct triangle bound in (8) over \(J\) frequencies still falls short. At \(\nu\asymp J\) and \(b_*-\beta=O(t/J)\) the phase is order one; on an actual hit it equals one at the corresponding integer \(b_*\). The next section groups nearby lifts of \(\beta\) before summing \(\nu\) and compares their integrated weights with the off-hit intervals. Neither the single-frequency savings nor the identity (7) controls that discrepancy.

## Summing a whole band at the physical width

There is an exact way to retain the correlations between frequencies in (8). Let \(w=\widehat\psi\), with Fourier convention \(\widehat\psi(\xi)=\int\psi(x)e(-\xi x)\,dx\). Use an even smooth compactly supported \(\psi\), or a compact cubic spline with absolutely summable transform. Set \(s_0=[j,m_1]\) and weight each frequency by \(w(\nu/(s_0 b_0))\). Poisson summation in \(\nu\) gives the following identity for the kernel inside the \(a\) integral:
\[
 \frac1{s_0 b_0t}\sum_{\nu\in\mathbb Z}
 w\!\left(\frac{\nu}{s_0 b_0}\right)
 e\!\left(\frac{\nu(a/s_0-\beta)}{b_0t}\right)
 =
 \frac1t\sum_{\substack{a'\in\mathbb Z,\ s_0\mid a'\\
                         t m_2\mid n-r a'}}\psi((a-a')/t).           \tag{9}
\]
For the equivalence of supports, write \(a'=s_0 b'\). The congruence \(Qb'\equiv n\bmod t m_2\) reduces to \(b'\equiv\beta\bmod t b_0\) since \((t,nQ)=1\), \(g=(Q,m_2)\mid n\), and \(m_2\) is squarefree. The physical kernel on the right of (9) is independent of \(j\) and of both mask divisors. Thus the signed ordered factors and the density expansion can be summed at the **integer** \(a',z'=(n-ra')/t\), while the smooth \(\log a\) stays under the integral. This works with the finite density truncation, or with the exact finite divisor expansion on compact positive support. The scaling on the left is part of the assertion; using the identical integer frequency cutoff for different masks would give a different kernel.

One consequence applies directly to the full prime probe before the right divisor decomposition. Take \(\int\psi=0\), support in \([-\theta,\theta]\), \(0<\theta<1/8\), and \(\|\psi\|_1\le1\). On interior lifts at distance at least \(\theta t\) from the ends of \(I\), the constant \(\log a'\) integrates to zero. For even \(\psi\), Taylor's formula leaves \(O(\theta^2)\). For either boundary, split off the explicit term
\(\log a'\int_{(M-a')/t}^{(2M-a')/t}\psi(u)\,du\); the rest is \(O(\theta)\). All admissible \(a'\) lie in an interval of length \(M+2\theta t<t\), so each prime \(t\in T\) contributes at most one on a row. The smooth marks depending only on \(t,k,\ell\) and the density at \((a',z')\) are uniformly bounded. Thus the interior contributes \(O(\theta^2 M/\log M)\) in absolute value after restoring genuine \(\mu(a')\) and prime \(t\). This assertion uses the packet with its common physical kernel and full left Möbius input. For fixed \(\theta\) it still leaves the boundary term and does not supply the little-oh estimate required in (7) of the preceding audit.

A different truncation retains the whole sharp row to a power-saving error. Smooth just the two ends of \(I\) over widths \(M^{1-\delta}\), matching the indicator away from those strips. The difference costs \(M^{1-\delta+o(1)}\) at fixed \(r\), even on a composite-factor box: first fix \(a\) in the strips, factor \(n-ra\ne0\), and retain all ordered choices. For the truncated masks, integrating (8) by parts \(A\) times then gives a factor \(O_A((M^{-\delta}M|\nu|/(s_0b_0t))^{-A})\) relative to the trivial smooth integral. For each fixed \(\delta>0\), by taking \(A\) sufficiently large, the sum of all smoothed frequencies beyond \(JM^{2\delta+3\eta}\) is power-saving on \(j\asymp J\). For this bound the sum of absolute unsmoothed prefactors over \(j,t\) is \(M^{1+o(1)}\), and the remaining summable Fourier tail can cost at most a polynomial in \(M\) before choosing \(A\). This justifies a finite dense band. Its physical-width core in (9) is still present.

At \(n=4{,}194{,}304\), the finite central box tests grouped the sharp band \(j\le|\nu|<2j\) according to the distance of the lifted \(\beta\bmod t\) from \(I/j\). They used the smooth first mark of the \(k=0,\ell=1\) probe and kept the signed coefficients on both sides. For \(r=57\) the on-hit, off-hit within \(t/j\), and farther contributions were approximately \(+0.10013,-2.10611,+1.07987\). At \(r=58\) the same groups gave \(0,+7.22695,+2.96678\). Dropping the nearest misses has no fixed sign, even at a single target. These are numerical integrals. The two quadrature resolutions agreed to within \(0.0001(1+|\text{entry}|)\) on these rows. An independent compact-kernel test evaluated both sides of (9) at 153 integration nodes, including nonunit masks. It enumerated the integer lifts using divisibility in \(a'\). The largest observed discrepancy after scaling by \(M\) was below \(0.000044\) using the frequency cutoff \(48s_0b_0\).

On the actual prime probe the compact mean-zero kernel with width 0.08125 gave signed lower and upper endpoint terms (+0.39899,+2.17499) at row 58 and (−0.41234,−2.00525) at row 59 of 4,194,304. The remaining log-weight terms were +0.01529 and −0.01073. Substituting each auxiliary parity weight on identical squarefree prime hits preserved the expected difference identity at every tested row. An endpoint inequality with a fixed sign already fails in this example.

The next pointwise estimate concerns the signed mass of these nearby lifts. For instance, with the above mean-zero compact kernel, compare the true Möbius-weighted counts in the lower and upper boundary intervals as the prime \(t\) varies at fixed \(r\). Their local density masks depend on the actual lift. The unsigned near counts and the sign of one neighboring row do not control the signed sum. Other physical-width windows, denominator families, and the final reflected inequality also remain open.

## Reproducing the finite tests

The tests cover ordered arithmetic identities and finite projections. At \(n=1{,}048{,}576\) (2) held row by row on 1,030 admissible extended pairs. Its full squared norm was 1,314.4938, versus 1,317.5966 before inserting proper powers. On the same squarefree prime hits the auxiliary weights \(1+\lambda(a),1-\lambda(a)\) gave squared norms 47,659.9519 and 59,419.0864. Their difference before squaring was twice the genuine signed probe on every row. In the original inequality the two controls still give \(B_+=U_+\), \(B_-=-U_-\); they cannot be substituted into the genuine identities (1) and (2). The local-density program tested 216 prime-power configurations by exact integer counting. The two-coordinate program verified the signs of (7) with a frequency near \(j/2\) on 4,109 weighted integration-window entries, and verified an entire finite Fourier reconstruction at each tested \(z\). The larger central-box replay counted 169 ordered hits at \(n=4{,}194{,}304\) by independent traversals.

From the repository root, the following command extracts the embedded diagnostics into a temporary directory and executes them.

```sh
python3 - <<'PY'
from pathlib import Path
import re, subprocess, sys, tempfile
s = Path('attack/audit/B012_TWO_SIDED_DIVISOR_SWITCH.md').read_text()
with tempfile.TemporaryDirectory() as folder:
    programs = re.findall(r'#### (\w+\.py)\n\n`{3}python\n(.*?)\n`{3}', s, re.S)
    assert len(programs) == 8
    for name, body in programs:
        path = Path(folder, name)
        path.write_text(body + '\n')
        subprocess.run([sys.executable, str(path)], check=True)
PY
```

<details>
<summary>cauchy_rows.py</summary>

#### cauchy_rows.py

```python
"""Dyadic Type II with its signed multiplicities. Run from the repository root."""
from collections import defaultdict
from functools import lru_cache
from math import gcd,log,pi,prod
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,U,V):
    sp=least_factors(n)
    @lru_cache(None)
    def factors(x):
        out=[]
        while x>1:
            p=sp[x];x//=p;out.append(p)
        return out
    @lru_cache(None)
    def divs(x):
        out=[1]
        for p in set(factors(x)):
            prev=out.copy();h=p
            while x%h==0:out.extend(j*h for j in prev);h*=p
        return out
    def mu(x):
        ps=factors(x);return (-1)**len(ps) if len(set(ps))==len(ps) else 0
    @lru_cache(None)
    def b(f):return sum(mu(d) for d in divs(f) if d>U)
    M=iroot(n**3,5);X=n//(4*M);lo=(9*M+4)//5
    gint=.5+(1-log(2))/(2*log(M))
    def mark(a,r,t):
        rho=6/pi**2*prod(p/(p+1) for p in set(factors(a)+factors(n-a*r)))
        return mu(a)*log(a)*(1-1/t)*(M/t/log(M)-rho*gint/log(t))
    # Keys (r,e,w) keep different f,z lifts. Only ordinary primes e outside n.
    slots=defaultdict(dict);reverse=defaultdict(dict)
    for r in range((X+1)//2,3*X//5+1):
        for a in range(M,2*M):
            if not mu(a):continue
            q=n-a*r
            for t in divs(q):
                if not lo<=t<2*M:continue
                for e in set(factors(t)):
                    f=t//e
                    if e<=V or n%e==0 or f<=U or not b(f):continue
                    slots[r,e,q//e][f]=b(f)*mark(a,r,t)
    for r in range((X+1)//2,3*X//5+1):
        for e in range(V+1,(2*M-1)//(U+1)+1):
            if sp[e]!=e or gcd(e,n*r)>1:continue
            start=max(U+1,(lo+e-1)//e);end=(2*M-1)//e
            for f in range(start,end+1):
                if not b(f):continue
                t=e*f;g=gcd(t,r)
                if n%g:continue
                mod=t//g;res=n//g*pow(r//g,-1,mod)%mod
                for a in range(M+(res-M)%mod,2*M,mod):
                    if mu(a):reverse[r,e,(n-a*r)//e][f]=b(f)*mark(a,r,t)
    assert slots==reverse
    groups=defaultdict(list)
    for (r,e,w),block in slots.items():groups[r,e].append((w,sum(block.values())))
    stats=defaultdict(lambda:[0.,0.,0.,0.,0.])
    rtotal=defaultdict(float);boxes=defaultdict(set)
    for r,e in groups:boxes[e.bit_length()-1].add(e)
    for (r,e),items in groups.items():
        m=e.bit_length()-1;p=log(e);z=stats[m]
        H=sum(value for _,value in items);rtotal[r,m]+=p*H
        z[0]+=p*H**2
        z[1]+=p*sum(val*val for _,val in items)
        z[2]+=p*sum(sum(val*val for val in slots[r,e,w].values()) for w,_ in items)
        off=0.;short=0.
        for w,v1 in items:
            for w2,v2 in items:
                if w==w2:continue
                assert (w2-w)%r==0
                k=(w2-w)//r;a=(n-e*w)//r;a2=(n-e*w2)//r
                assert a2==a-e*k and a*w2-a2*w==n*k
                off+=p*v1*v2
                if abs(k)<=2:short+=p*v1*v2
        assert abs(p*H**2-(p*sum(v*v for _,v in items)+off))<1e-6
        z[3]+=off;z[4]+=short
    original=0.
    for m,z in sorted(stats.items()):
        L=sum(log(e) for e in boxes[m])
        T=sum(v*v for (r,k),v in rtotal.items() if k==m)
        assert T<=L*z[0]+1e-6;original+=T
        if m in [2,4,6]:
            print(n,2**m,'sum Lambda active',round(L,2),'probe-square',round(T,2),
                  'Cauchy pre-factor total/repeated/single lifts/off/short off',*[round(y,2) for y in z])
    nslots=sum(map(len,slots.values())); mult=max(map(len,slots.values()))
    lam,kinds,controls=arrays(n);P=sum(lam[n-m] for m in range(2,n) if kinds[m]==1)
    S=sum(lam[n-m] for m in range(2,n) if kinds[m]==-1)
    assert controls==[1.,-1.]
    print(n,'lifts,slots,max multiplicity',nslots,len(slots),mult,'rough ratios',round((S-P)/(S+P),6),controls)

if __name__=='__main__':
    for n in (65536,1048576,960960):run(n,2,2)
```

</details>

<details>
<summary>two_switches.py</summary>

#### two_switches.py

```python
"""Replay signed factor identities and an independent count on the true incidence rows."""
from collections import Counter
from functools import lru_cache
from math import gcd, log, pi, prod
import sys
sys.path.insert(0, 'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors

def run(n, Y, U, V):
    M = iroot(n**3,5)
    X, lo = n//(4*M), (9*M+4)//5
    least = least_factors(n)
    @lru_cache(None)
    def divisors(x):
        if x==1: return (1,)
        p,k = least[x],1
        while x%p==0: k*=p; x//=p
        out = list(divisors(x)); base = tuple(out)
        while k>1: out.extend(k*v for v in base); k//=p
        return tuple(sorted(out))
    @lru_cache(None)
    def primes(x):
        return tuple(d for d in divisors(x) if d>1 and least[d]==d)
    def mu(x):
        ps = primes(x)
        return (-1)**len(ps) if prod(ps)==x else 0
    def lam(x):
        ps = primes(x)
        return log(ps[0]) if len(ps)==1 else 0.
    def left(a,large):
        return sum(mu(i)*mu(j) for i in divisors(a) for j in divisors(a//i)
                   if ((i>Y and j>Y) if large else (i<=Y and j<=Y)))
    c = Counter()
    for i in range(1,U+1):
        for e in range(2,V+1): c[i*e]-=mu(i)*lam(e)
    def short(d,t):
        return (mu(d)*log(t//d) if d<=U else 0.)+c[d]
    def right(t,large):
        if not large: return sum(short(d,t) for d in divisors(t) if d<=U*V)
        return sum(lam(e)*mu(h) for e in divisors(t) if e>V
                   for h in divisors(t//e) if h>U)
    left_table = {}
    for a in range(M,2*M):
        A,B = left(a,False),left(a,True)
        assert B-A==mu(a)
        left_table[a] = (A,B)
    right_table = {}
    for t in range(lo,2*M):
        I,II = right(t,False),right(t,True)
        assert abs(I+II-lam(t))<1e-9
        right_table[t] = (I,II)
    integ = .5+(1-log(2))/(2*log(M))
    def weight(a,t,z):
        rho = (6/pi**2)*prod(p/(p+1) for p in set(primes(a))|set(primes(z)))
        return log(a)*(1-1/t)*(M/t/log(M)-t/(t+1)*rho*integ/log(t))
    stats = [0.]*6
    nb = 0
    controls = [0.]*3
    sf_counts = [0,0]
    for r in range((X+1)//2,3*X//5+1):
        vals = [0.]*6
        positive = negative = unsigned = 0.
        for a,(A,B) in left_table.items():
            N = n-a*r
            for t in divisors(N):
                if not (lo<=t<2*M and gcd(t,n)==1):continue
                z = N//t; w = weight(a,t,z); I,II = right_table[t]
                vals[0]+=w*mu(a)*lam(t)
                vals[1]+=w*B*II
                vals[2]+=w*mu(a)*I
                vals[3]+=w*A*lam(t)
                vals[4]+=w*A*I
                if least[t]==t:
                    rho0 = (6/pi**2)*prod(p/(p+1) for p in set(primes(a))|set(primes(N)))
                    val = mu(a)*log(a)*(1-1/t)*(log(t)/log(M)*M/t-rho0*integ)
                    assert abs(val-w*mu(a)*log(t))<1e-9
                    vals[5]+=val
                    if mu(a):
                        base=w*log(t)
                        unsigned+=base
                        positive+=(1+mu(a))*base
                        negative+=(1-mu(a))*base
                        sf_counts[int(mu(a)<0)]+=1
                nb+=1
        assert abs(positive+negative-2*unsigned)<1e-7
        assert abs(positive-negative-2*vals[5])<1e-7
        for i,num in enumerate((positive,negative,unsigned)):controls[i]+=num*num
        assert abs(vals[0]-(vals[1]+vals[2]-vals[3]+vals[4]))<1e-7
        # Independently enumerate the actual two short-factor progressions.
        cross = 0.
        for i in range(1,Y+1):
            for j in range(1,Y+1):
                q=r*i*j
                for d in range(1,U*V+1):
                    if gcd(d,n*q)>1:continue
                    for z in range(1,(n-M*r)//lo+1):
                        g=gcd(d*z,q)
                        if n%g:continue
                        mod=q//g
                        res=(n//g)*pow(d*z//g,-1,mod)%mod
                        low=max((lo+d-1)//d,(n-(2*M-1)*r+d*z-1)//(d*z))
                        high=min((2*M-1)//d,(n-M*r)//(d*z))
                        for v in range(low+(res-low)%mod,high+1,mod):
                            t=d*v
                            if gcd(t,n)>1:continue
                            a=(n-t*z)//r
                            cross+=mu(i)*mu(j)*short(d,t)*weight(a,t,z)
        assert abs(cross-vals[4])<1e-7
        for i,v in enumerate(vals): stats[i]+=v*v
    print(n, 'YUV',(Y,U,V),'rows/lifts',3*X//5-(X+1)//2+1,nb,
          'squared norms full,both long,left times RI,LI times right,intersection,original',
          [round(s,4) for s in stats])
    print('same squarefree prime-hit support:',sf_counts,'auxiliary plus,minus,unsigned squares',
          [round(s,4) for s in controls])

if __name__=='__main__':
    for settings in [(65536,2,2,2),(1048576,2,2,2),(960960,3,3,2)]:
        run(*settings)
```

</details>

<details>
<summary>local_factors.py</summary>

#### local_factors.py

```python
"""Exact local densities for two short-factor progressions, including nonunits."""
from fractions import Fraction
from itertools import product
from math import gcd

def run():
    cases=0; forced=0
    for p in (2,3,5):
        ip=Fraction(1,p)
        # t,z modulo p^(v(rj)+1) determine whether p|a once rj|n-tz.
        for R,J,D,N,prime in product(range(3),range(3),range(2),range(3),range(2)):
            if R+J>3 or (D and prime):continue
            r,j,d,n=p**R,p**J,p**D,(p**N)*(p+1)
            q=p*r*j
            denom=0; hits=0; marked=0
            for t in range(q):
                if prime and t%p==0:continue
                if t%d:continue
                for z in range(q):
                    denom+=1
                    if (N and t%p==0) or (n-t*z)%(r*j):continue
                    hits+=1
                    if ((n-t*z)//r*z)%p==0:marked+=1
            base=Fraction(1,r*j)
            if not prime:
                if D and (R or J or N):base=0
                elif R or J or N:base*=1-ip
            assert Fraction(hits,denom)==base, (p,R,J,D,N,prime,'base',hits,denom,base)
            if hits:
                if J or (N and R):theta=1
                elif N or R or D:theta=ip
                else:theta=2*ip if prime else 2*ip-ip*ip
                assert Fraction(marked,hits)==theta,(p,R,J,D,N,prime,'theta')
                forced+=int(theta==1)
            cases+=1
    print(cases,'local mass and marking tests;',forced,'nonempty forced-mark cases')

if __name__=='__main__':run()
```

</details>

<details>
<summary>inverse_packet.py</summary>

#### inverse_packet.py

```python
"""Compare the two-variable congruence, inverse-frequency expansion and unit-character packet."""
import sys
from collections import defaultdict
from functools import lru_cache
from math import gcd, lcm, log, prod
from cmath import exp
from math import pi
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors
from check_cofactor_multiplicative_projection import character_table

def run(n, specs):
    M=iroot(n**3,5); X=n//(4*M); lo=(9*M+4)//5; sp=least_factors(n)
    @lru_cache(None)
    def fact(a):
        if a==1:return ()
        return (sp[a],)+fact(a//sp[a])
    @lru_cache(None)
    def div(a):
        out=[1]
        for p in sorted(set(fact(a))):
            base=out.copy(); k=p
            while a%k==0:out.extend(k*v for v in base);k*=p
        return out
    def mu(a):
        v=fact(a)
        return (-1)**len(v) if len(v)==len(set(v)) else 0
    def left(j):return sum(mu(i)*mu(j//i) for i in div(j) if min(i,j//i)>2)
    def lifts(t):
        return [log(fact(e)[0])*mu(h) for e in div(t) if e>2 and len(set(fact(e)))==1
                for h in div(t//e) if h>2 and mu(h)]
    for r,j,m1,m2 in specs:
        Q=r*lcm(j,m1); C=gcd(n,Q); g=gcd(m2,Q); P=Q//C
        assert left(j)
        if n%g:
            assert all((n-t*z)%Q for t in range(lo,2*M) if gcd(t,n)==1
                       for z in range(m2,(n-M*r)//lo+1,m2))
            print(n,(r,j,m1,m2),'incompatible mask, verified empty')
            continue
        step=m2*(C//g); A=(n//C)*pow(m2//g,-1,P)%P
        table={t:lifts(t) for t in range(lo,2*M) if gcd(t,n*Q)==1}
        inv={t:A*pow(t,-1,P)%P for t in table}
        total=0.; band=0.; aliases=0; count=0; compares=0; reciprocity_checks=0
        units=[v for v in range(P) if gcd(v,P)==1]
        ks=sorted({k%P for k in (-2,-1,1,2)}-{0})
        roots=[exp(2j*pi*k/P) for k in range(P)]
        for z in range(1,(n-M*r)//lo+1):
            direct=0.
            for t,ls in table.items():
                if z%m2 or (n-t*z)%Q or not M*r<=n-t*z<2*M*r:continue
                a=(n-t*z)//r
                assert a%j==a%m1==0
                direct+=left(j)*log(a)*(1-1/t)*M/(t*log(M))*sum(ls)
                count+=len(ls)
            if z%step:
                assert abs(direct)<1e-8
                continue
            y=z//step
            bins=defaultdict(float); weighted=defaultdict(float); swapped=0j
            for t,ls in table.items():
                if not M*r<=n-t*z<2*M*r:continue
                w=left(j)*log((n-t*z)/r)*(1-1/t)*M/(t*log(M))*sum(ls)
                bins[inv[t]]+=w;weighted[t%P]+=w
                mod=(m2//g)*t
                beta=(n//C)*pow(P,-1,mod)%mod
                assert beta==n*pow(Q,-1,mod)%mod
                assert (mod*inv[t]-(n//C)+P*beta)%(P*mod)==0
                # Moving physical coordinates y and b*, with a rational b* allowed.
                bstar_num=n//C-mod*y
                high=j//2+1
                swapped+=w*exp(2j*pi*high*(bstar_num-P*beta)/(P*mod))
                reciprocity_checks+=1
            spectrum=[sum(w*roots[k*u%P] for u,w in bins.items()) for k in range(P)]
            reconstructed=sum(w*roots[-k*y%P] for k,w in enumerate(spectrum))/P
            packet=sum(spectrum[k]*roots[-k*y%P] for k in ks)/P
            high=j//2+1
            assert abs(swapped-spectrum[high%P]*roots[-high*y%P])<1e-7
            assert abs(reconstructed-direct)<1e-7
            assert abs(reconstructed.imag)+abs(packet.imag)<1e-7
            total+=direct; band+=packet.real; aliases+=int(gcd(y,P)>1 and bool(weighted))
            if (len(fact(P))==len(set(fact(P))) and compares==0 and
                sum(abs(w) for w in weighted.values())>1e-6 and P<400):
                field={u:sum(roots[k*(A*pow(u,-1,P)-y)%P] for k in ks) for u in units}
                msum=0j; l1=0.
                for chi in character_table(P,sp):
                    c=sum(chi[u].conjugate()*field[u] for u in units)/len(units)
                    msum+=c*sum(v*chi[u] for u,v in weighted.items())
                    l1+=abs(c)
                assert abs(msum-P*packet)<1e-7
                assert l1<=(P*len(ks))**.5+1e-8
                compares+=1
        print(n,(r,j,m1,m2),'q,gcd,reduced',Q,C,P,'lifts',count,'nonunit y windows',aliases,
              'full, four-mode projection',round(total,5),round(band,5),'character matches',compares,'reciprocity',reciprocity_checks)
        assert count>0 or abs(total)<1e-8
if __name__=='__main__':
    run(1048576,[(34,15,1,1),(35,21,1,2),(36,15,2,4),(37,15,1,3),(32,15,1,8)])
    run(960960,[(33,15,1,2),(34,15,1,2),(32,15,3,8),(34,21,1,1)])
```

</details>

<details>
<summary>central_box.py</summary>

#### central_box.py

```python
"""Finite central four-large-factor box and three signed frequency projections."""
from collections import defaultdict
from cmath import exp
from functools import lru_cache
from math import gcd,isqrt,log,pi
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors

def run(n):
    M=iroot(n**3,5);X=n//(4*M);B=iroot(M,3);A=isqrt(M)
    T=(9*M+4)//5
    sp=least_factors(2*M)
    def mu(a):
        u=a;c=0
        while u>1:
            p=sp[u];u//=p;c+=1
            if u%p==0:return 0
        return (-1)**c
    def lam(e):
        p=sp[e]
        while e%p==0:e//=p
        return log(p) if e==1 else 0.
    js=defaultdict(list)
    for i in range(3,2*A//3+1):
        for s in range(3,(2*A-1)//i+1):
            if A<=i*s<2*A and mu(i)*mu(s):
                js[i*s].append(mu(i)*mu(s))
    ts=defaultdict(list)
    for e in range(max(3,B//2),2*B):
        if not lam(e):continue
        for h in range(max(3,B//2),2*B):
            if not mu(h):continue
            for u in range(max(1,B//2),2*B):
                t=e*h*u
                if T<=t<2*M and gcd(t,n)==1:
                    ts[t].append(lam(e)*mu(h))
    full=0.; low=[0j]*3;hits=0;max_error=0.; bands=(0,1,2)
    for r in range((X+1)//2,3*X//5+1):
        for j,left in js.items():
            Q=r*j;C=gcd(n,Q);P=Q//C
            if P<=4:continue
            # For this test m1=m2=1, so physical z is C*y.
            A0=n//C
            roots=[exp(2j*pi*k/P) for k in range(P)]
            L=sum(left)
            for t,right in ts.items():
                if gcd(t,Q)>1:continue
                b=A0*pow(t,-1,P)%P;R=sum(right)
                for y in range(max(1,(n-(2*M-1)*r+C*t-1)//(C*t)),(n-M*r)//(C*t)+1):
                    z=C*y;w=log((n-t*z)/r)*(1-1/t)*M/(log(M)*t)
                    if (n-t*z)%(r*j)==0:
                        full+=w*L*R;hits+=len(left)*len(right)
                    assert ((n-t*z)%Q==0)==((b-y)%P==0)
                    for idx,k in enumerate(bands):
                        val=roots[(b-y)*k%P]
                        low[idx]+=w*L*R*(val if k==0 else 2*val.real)/P
    physical=0.; hits2=0
    for r in range((X+1)//2,3*X//5+1):
        for a in range(M,2*M):
            for t,right in ts.items():
                if (n-a*r)%t:continue
                for j,left in js.items():
                    if a%j or r*j//gcd(n,r*j)<=4:continue
                    w=log(a)*(1-1/t)*M/(log(M)*t)
                    physical+=w*sum(left)*sum(right)
                    hits2+=len(left)*len(right)
    assert hits2==hits and abs(physical-full)<1e-7
    print(n,'M,X, sqrt, cube root',M,X,A,B,'ordered lifts',hits,
          'signed full',round(full,6),'zero and the next two conjugate pairs',
          [round(v.real,6) for v in low])
if __name__=='__main__':
    for n in (1048576,960960,4194304):run(n)
```

</details>

<details>
<summary>neighboring_lifts.py</summary>

#### neighboring_lifts.py

```python
"""The full physical-width inverse-frequency band on and off the true left lift."""
from collections import defaultdict
from math import cos,gcd,isqrt,log,pi,sin
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors

def run(n,r):
    M=iroot(n**3,5);J=isqrt(M);B=iroot(M,3);sp=least_factors(2*M)
    def mu(x):
        sign=1
        while x>1:
            p=sp[x];x//=p;sign=-sign
            if x%p==0:return 0
        return sign
    js=defaultdict(list)
    for i in range(3,2*J//3+1):
        for s in range(3,(2*J-1)//i+1):
            if i*s>=J and mu(i)*mu(s):js[i*s].append(mu(i)*mu(s))
    rights=defaultdict(list)
    for e in range(max(3,B//2),2*B):
        w=e;p=sp[w]
        while w%p==0:w//=p
        if w>1:continue
        for h in range(max(3,B//2),2*B):
            if not mu(h):continue
            for u in range(max(1,B//2),2*B):
                t=e*h*u
                if (9*M+4)//5<=t<2*M and gcd(t,n*r)==1:
                    rights[t].append(log(p)*mu(h))
    def kernel(x,j):
        x-=round(x)
        if abs(x)<1e-13:return 2*j
        return 2*cos(pi*(3*j-1)*x)*sin(pi*j*x)/sin(pi*x)
    def replay(N):
        a=[M*(1+l/N) for l in range(N+1)]
        weights=[(1 if l in (0,N) else 2 if l%2==0 else 4)*log(x) for l,x in enumerate(a)]
        totals=[[0.]*3 for _ in range(3)];hits=[0]*3
        for t,rr in rights.items():
            for j,left in js.items():
                if gcd(j,t)>1:continue
                beta=n*pow(r*j,-1,t)%t
                dist=min(max(M/j-(beta+k*t),0.,beta+k*t-2*M/j) for k in (-1,0,1))
                category=0 if M<=j*beta<2*M else 1 if dist<=t/j else 2
                K=sum(w*kernel((x/j-beta)/t,j) for x,w in zip(a,weights))*M/(3*N*t*j)
                K*=sum(rr)*(1-1/t)*M/(log(M)*t)
                for model,scale in enumerate((sum(left),sum(1+m for m in left),sum(1-m for m in left))):
                    totals[model][category]+=scale*K
                hits[category]+=len(left)*len(rr)
        return totals,hits
    coarse,_=replay(16);fine,hits=replay(32)
    rel=max(abs(a-b)/(1+abs(b)) for rc,rf in zip(coarse,fine) for a,b in zip(rc,rf))
    assert rel<.003
    for k in range(3): assert abs(fine[1][k]-fine[2][k]-2*fine[0][k])<1e-7
    print(n,r,'ordered lifts on/near/outside',hits,'genuine and parity factor controls',
          [[round(v,5) for v in row] for row in fine],'quadrature difference',round(rel,7))
if __name__=='__main__':
    for n,r in [(1048576,33),(1048576,35),(960960,31),(4194304,57),(4194304,58),(4194304,59)]:run(n,r)
```

</details>

<details>
<summary>grouped_kernel.py</summary>

#### grouped_kernel.py

```python
"""Poisson reassembly of the whole scaled band at selected actual and neighboring lifts."""
from math import comb,cos,gcd,lcm,log,pi,sin
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot

def run(n,r,j,m1,m2):
    M=iroot(n**3,5);s0=lcm(j,m1);Q=r*s0;C=gcd(n,Q);g=gcd(m2,Q)
    if n%g:return
    b0=m2//g;scale=s0*b0
    gamma=.13; displacement=.21
    def b(x):
        x=x/gamma
        if abs(x)>=2:return 0.
        return sum((-1)**k*comb(4,k)*max(x+2-k,0.)**3 for k in range(5))/(6*gamma)
    def psi(x):return b(x)-.5*(b(x-displacement)+b(x+displacement))
    def spectral(s):
        arg=pi*gamma*s
        return (sin(arg)/arg)**4*(1-cos(2*pi*displacement*s))
    weights=[2*spectral(k/scale) for k in range(1,48*scale+1)]
    best=[];errors=[]
    for t in range((9*M+4)//5,2*M):
        if gcd(t,n*Q)>1:continue
        beta=n*pow(Q,-1,b0*t)%(b0*t)
        lift=[a for a in range(s0,3*M+1,s0) if (n-r*a)%(t*m2)==0]
        if not any(M-.47*t<=a<=2*M+.47*t for a in lift):continue
        assert all((a//s0-beta)%(b0*t)==0 for a in lift)
        integ=0.
        for l in range(17):
            a=M*(1+l/16)
            x=(a/s0-beta)/(b0*t)
            raw=sum(w*cos(2*pi*(k+1)*x) for k,w in enumerate(weights))/(t*scale)
            phys=sum(psi((a-aa)/t) for aa in lift)/t
            errors.append(M*abs(raw-phys))
            integ+=log(a)*phys*(1 if l in (0,16) else 4 if l%2 else 2)*M/48
        best.append((t,lift,round(integ,6)))
        if len(best)==3:break
    assert best and max(errors)<.0004
    print(n,(r,j,m1,m2),'sample (t,integer lifts,integral)',best,'max scaled error',round(max(errors),8))
if __name__=='__main__':
    for a in [(1048576,34,15,1,1),(1048576,36,15,2,2),(4194304,59,35,3,1)]:run(*a)
```

</details>

<details>
<summary>prime_edges.py</summary>

#### prime_edges.py

```python
"""Endpoint contributions after (9) on genuine prime hits, and the two parity controls."""
from functools import lru_cache
from math import comb,gcd,log,pi,prod
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot
from check_cofactor_switch_matching import least_factors
def run(n):
    M=iroot(n**3,5);X=n//(4*M);sp=least_factors(n)
    gamma=1/64;delta=1/20;theta=2*gamma+delta
    @lru_cache(None)
    def fac(x):
        if x==1:return ()
        return (sp[x],)+fac(x//sp[x])
    def base(x,power):
        v=x/gamma
        if v<=-2:return 0.
        if v>=2:return float(power==4)
        den=24 if power==4 else 6*gamma
        return sum((-1)**k*comb(4,k)*max(0.,v+2-k)**power for k in range(5))/den
    def interp(x,k):return (base(x,k)-.5*base(x-delta,k)-.5*base(x+delta,k))/2
    lo=(9*M+4)//5;marks=.5+(1-log(2))/(2*log(M))
    ts=[t for t in range(lo,2*M) if sp[t]==t and n%t]
    knots=sorted({b+u*gamma for b in (-delta,0,delta) for u in range(-2,3)})
    for r in range((X+1)//2,3*X//5+1):
        results=[[0.]*4 for _ in range(3)];counts=[0,0,0]
        for t in ts:
            a0=n*pow(r,-1,t)%t
            for a in (a0,a0+t,a0+2*t):
                if not M-theta*t<=a<=2*M+theta*t:continue
                ps=fac(a);mu=(-1)**len(ps) if len(set(ps))==len(ps) else 0
                if not mu:continue
                z=(n-r*a)//t
                rho=6/pi**2*prod(p/(p+1) for p in set(ps+fac(z)))*t/(t+1)
                wt=(1-1/t)*(log(t)/log(M)*M/t-rho*marks)
                l=(M-a)/t;h=(2*M-a)/t
                boundary=[-log(a)*interp(l,4),log(a)*interp(h,4)]
                rem=0.;direct=0.
                for x,y in zip(knots,knots[1:]):
                    x=max(l,x);y=min(h,y)
                    if x>=y:continue
                    for k in range(5):
                        u=x+(y-x)*k/4
                        mass=(y-x)/12*(1 if k in (0,4) else 4 if k%2 else 2)*interp(u,3)
                        rem+=mass*log(1+t*u/a);direct+=mass*log(a+t*u)
                assert abs(direct-sum(boundary)-rem)<1e-8
                idx=0 if abs(l)<theta else 1 if abs(h)<theta else 2
                counts[idx]+=1
                if idx==2:assert abs(rem)<2*theta**2
                for model,w in enumerate((mu,1+mu,1-mu)):
                    for k,v in enumerate([*boundary,rem,direct]):results[model][k]+=w*wt*v
        for k in range(4):assert abs(results[1][k]-results[2][k]-2*results[0][k])<1e-7
        if r in (33,34,35,57,58,59,60,61):
            print(n,r,'lower/upper/interior counts',counts,'genuine lower,upper,remainder,total',
                  [round(v,5) for v in results[0]],'parity totals',*[round(row[-1],5) for row in results[1:]])
if __name__=='__main__':
    for n in (1048576,960960,4194304):run(n)
```

</details>
