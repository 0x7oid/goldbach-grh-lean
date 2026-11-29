# Shared factors of the sharp harmonics and the reflected two-prime comparison

Issue #9 assigns the single weight $\Lambda(n-m)$ to each $1<m<n$ with $(m,n)=1$ and $P^-(m)^3>n$. If $P,S$ are the prime and semiprime masses, including squares, then $B=S-P,\ U=S+P$. The sufficient choice $c=1/4$ requires $7P-S\ge0$ on every required even target. The results below are paper deductions and finite tests. The pointwise inequality remains open.

## Adjacent lifts with the true multiplicities

Use the [character amplifier and its cutoff conventions](B012_ROUGH_CHARACTER_AMPLIFIER.md). Let $F$ equal 7 on the prime part of the support and −1 on the semiprime part. Take dyadic $D\asymp n^\delta$, $0<\delta<1/3$, let $l$ be the least prime outside $n$, and take $A=(D/l,D]\cap\{a:(a,n)=1\}$, $L=|A|$. At depth $s\mid D$, $s\ge4$, reduce each ordered $(a,b)$ to coprime $(u,w)$. The row is $um+wv=tn$, $t=w+hs/2$. Its weight is $s(-1)^h/(2DL)$ times the number of $g$ with $gu,gw\in A$. At $h=0$ only $u=w=1$ contributes. Truncating the reflected leg to ordinary primes $2D<v<n-1$ costs $O(D\log n+\sqrt n\log^2n)$ in the physical margin before projection.

On the same interval use $G_Y(v)=R1_{(v,J)=1}$, where $J$ contains each prime dividing $n$ or at most $Y$ exactly once and $R=J/\varphi(J)$. For $Y<2D$, the four parts of genuine minus frozen are the prime difference $\log v-R$, and weight $-R$ on each of the three composite shapes below. Enumerating ordered primes $Y<p<q$ and solving for $m$ exactly reproduced the direct factorization count on every row. Two independent residue counts on the original ordered multipliers reproduced the signed totals.

| $n,D,Y,s$ | Prime difference | Two distinct primes | Prime squares | At least three factors |
|---|---:|---:|---:|---:|
| 4096, 16, 5, 8 | 254.2337 | −260.4375 | 12.7500 | −54.1875 |
| 4096, 16, 5, 16 | 802.0320 | −869.6250 | 12.3750 | −139.1250 |
| 32768, 32, 7, 16 | 1477.1014 | −1158.3807 | −105.2983 | −245.0994 |

At $n=4096,s=8$, combine the prime difference and the distinct-semiprime term, then compare lifts $-2,-1$ with their signs. Before the common positive factor $s/(2DL)$, pairs $(u,w)=(7,15),(11,15)$ gave $-730.206,+921.766$. Both have multiplicity one. A termwise lower bound of zero for these adjacent pairs fails. A switch preserving $bP=b'v'$ with prime $P>2D$ and $b,b'\in A$ is rigid. It forces $P\mid v'$, then $b'\mid b$. The antichain gives $b=b'$, $v'=P$. The original genuine, plus and minus ratios at 4096 were $-0.392062,+1,-1$, including prime powers in the genuine ratio. Both parity identities were tested at all three targets. At 4096 the plus weight is positive on $m=289,v=3807$, and the minus weight on $m=19,v=4077$. Both reflected integers have least prime 3 and genuine weight zero. At 30030 all primes through the diagnostic $Y=7$ already divide the target, so that particular small-prime exclusion is automatic on the common unit support.

There is a size obstruction to a nearby matching. Let $Y=n^\gamma$, $0<\gamma<\delta$. On adjacent nonphysical lifts for the same reduced pair, put $|\Delta|=|m'-m|\le Kw$, $K=(\log n)^{2-\epsilon}$, $0<\epsilon<2$. At depths $s>s_0\asymp D/(\log n)^C$, even the total absolute weight of all such admissible pairs is $o(n/\log n)$ when a pair is charged at most a constant times the sum of its entry weights. The arithmetic input is roughness of both left entries and both right entries. The right entries can be true primes above $2D$ or comparison entries with least prime above $Y$.

Indeed $u\Delta+w\Delta'=ns/2$ leaves $O(K)$ shifts. The antichain gives $u,w>1$ off the physical row. The odd unit $w$ cannot divide $ns/2$, so $\Delta\ne0$. Also $u|\Delta|<n$ eventually, whence $\Delta'\ne0$. In $m=m_0+wx$ the forms $m,m+\Delta,v,v+\Delta'$ have distinct rational roots. The four cross resultants, up to sign, are $tn,(t+s/2)n,tn+u\Delta,(t+s/2)n-u\Delta$. All are nonzero on the specified rows. With $T\le\max(u,w)<2T$, extend the $x$ interval to length comparable to $n/T$. Apart from primes dividing the slopes, differences and resultants, there are four excluded classes. These exceptional primes divide a nonzero integer of polynomial size and cost $(\log\log n)^{O(1)}$ in the upper sieve. Sifting to a sufficiently small fixed power below $Y$ gives $O_{\gamma,\delta}((n/T)(\log\log n)^C/\log^4n)$ pairs per shift. Each pair costs $O(\log n)$. There are $O(T^2)$ reduced pairs, at most $D/T$ common multipliers and $O(T/s)$ relevant neighboring lifts since a nonzero lift requires $\max(u,w)>s/2$. Sum geometrically over $T$, use $s/(2DL)$ and $L\gg D/\log\log n$, and sum the $O(\log\log n)$ depths. The result is $O_{\gamma,\delta}(Kn(\log\log n)^{C'}/\log^3 n)$. Comparisons between more distant entries remain possible. [Four-form upper sieve argument](B012_ROUGH_LOCAL_WINDOWS.md)

## Factor counts in the frozen weight

First fix $\gamma$ and let $n$ increase. Write $A_0=\log(1/\gamma)$ and let $X_0$ have Poisson distribution of mean $A_0$. Write $G_{Y,k}$ for the frozen weight on squarefree $v$ with exactly $k$ factors. With the binary singular series $\mathfrak S(n)$, uniformly in the even target,

$$
 \sum_m |F(m)| G_{Y,k}(n-m)
 \ll k^2\Pr(X_0=k-1)\mathfrak S(n)n/\log n
       +o_\gamma(\mathfrak S(n)n/\log n). \tag{1}
$$

The leading constant is absolute for $1\le k\le1/\gamma$. Nonsquarefree $Y$-rough $v$ cost $O(Rn/Y)$ by summing $n/p^2$. Values $v\le\sqrt n$ cost $O(R\sqrt n)$. Mark the largest prime $p$ in every remaining $v=dp$. Then $p>n^{1/(2k)}$, $X=n/d\ge p$, $(d,n)=1$. Sieve $p,n-dp$ on the integers up to $X$ to $z=n^{1/(Ck)}$ with a sufficiently large absolute $C$. Both forms avoid all primes through $z$. The two-dimensional upper sieve gives $O(k^2\mathfrak S(n) X/\log^2 n)$. At odd primes outside $nd$ there are two excluded classes, and at primes of $nd$ one. The factors from $n$ cost at most a constant times its singular series. The extra factors from $d$ cost $\prod_{p'|d}(p'-1)/(p'-2)\le2$ eventually, since $p'>Y$. Taking $C$ absolute works since $z\le X^{2/C}$. For instance the Selberg denominator on a fixed small power of $X$ captures a fixed fraction of its Euler product by the first moment of its log divisor. Its quadratic-weight remainder saves a power of $X$. [Montgomery and Vaughan, chapter 21](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

The possible products of $k-1$ distinct smaller primes have reciprocal sum at most $(A_0+o(1))^{k-1}/(k-1)!$ by Mertens' theorem. Also $R=(e^{\gamma_E}+o(1))\gamma\log n$, since primes of $n$ above $Y$ have reciprocal sum $O(\log n/Y)$. This gives (1). Dropping the second sieve form gives $\sum_v G_{Y,k}(v)\ll k\Pr(X_0=k-1)n+o_\gamma(n)$.

Assume Dirichlet ERH for transfer to the high character levels. Their signed sum for any global right array is its physical sum minus the principal and low nonprincipal terms. The principal coefficient multiplying $\sum_v G_{Y,k}(v)$ is $L F_0/(D\varphi(n))\ll1/\log n$. The low-level estimate applies to any logarithmically bounded right array. The whole frozen distinct-semiprime sector across those levels therefore costs $O(\gamma\log(1/\gamma)\mathfrak S(n)n/\log n)+o_\gamma(\mathfrak S(n)n/\log n)$. More generally, for fixed $B_0>0$ keep only $|k-1-A_0|\le C_{B_0}\sqrt{A_0\log(2+A_0)}$. The remaining frozen counts combined cost $O_{B_0}(A_0^{-B_0})$ on the same relative scale as $\gamma$ becomes small. Use the Poisson exponential moment bound on both tails, then Cauchy with its fourth moment to absorb $k^2$. There are finitely many $k$ at fixed $\gamma$. The independent lower bound on the genuine prime leg is still missing. [Low character levels and the physical comparison](B012_ROUGH_CHARACTER_AMPLIFIER.md)

## An unconditional restriction on the original sharp frequencies

Use the balanced separated cofactor sum of Waves 53, 57, 62 and 64. Here $M=\lfloor n^{3/5}\rfloor$, $X=\lfloor n/(4M)\rfloor$, $I=[M,2M)$, and $M\le H\le\lfloor n^{4/5}\rfloor$. Sum over the signed band $H/2<|h|\le H$, all ordered $a,b,c,d\in I$ with $(a,b)=(c,d)=(b,d)=1$, and the four actual weights $w(j)=\mu(j)\log j$. Put $Y_H=M^2/H$, $L_1=\log\log(10M)$ and $E=\exp(L_1^5)$. For any fixed $A_1>0$ the part of this **full separated shell** with
$$
       (h,b)>E\quad\hbox{or}\quad(h,d)>E                                \tag{2}
$$
is $O_{A_1}(M^2X/\log^{A_1}M)$ uniformly in $n,H$. The earlier lower cutoff on the two reduced additive denominators reached $\sqrt{M Y_H}\,n^{-\eta}$ under Dirichlet ERH. At the top (2) reaches $M/E$ on both, unconditionally. It selects a family according to the actual harmonic $h$. The existing determinant and gcd cut transfer applies to the total before this restriction. The estimate for a cut sum on each individual harmonic would require a separate argument. [Original shell and cut transfer](B012_SHARP_SHELL_LOCALIZATION.md) · [Related multiplicative character restriction on truncated rows](B012_JOINT_SLACK_PROJECTIONS.md)

The sharp kernel is $K_Q(r)=Q^{-1}\sum_{H/2<|h|\le H}\sum_{1\le j\le X}e(h(r-j)/Q)$, $Q=bd$. The physical one-leg row is $f_b(r)=\sum_{a\in I,(a,b)=1}w(a)1_{ar\equiv n\bmod b}$. Projecting to the additive frequencies of reduced denominator $i\mid b$ gives
$$
 P_{b,i}f_b(r)=b^{-1}\sum_{a\in I,(a,b)=1}w(a)c_i(ar-n).
$$
Here $c_i(z)=\sum_{t\mid(i,z)}t\mu(i/t)$ is the Ramanujan sum. Multiplication by the unit $a$ permutes its reduced numerators. Complete summation in $r\bmod bd$ enforces $i=b/(h,b)$, and the same holds on the other leg. At the level of individual dilations put $v=(h,b),g=(h,d)$, $b=vi,d=gk,h=vgj$. Then $(j,ik)=1$ and the two phases become $e_i(nj/(ak))$ and $e_k(nj/(ci))$, with inverses inside the subscripts. The sharp interval factor is $(vgik)^{-1}\sum_{x\le X}e(-jx/(ik))$. The replay enumerates primitive triples and restores all eligible $v,g$, including the original logarithms, coprimalities and sign of $h$. At $n=1006$ the slice $2\le v,g\le7$ had 8,396 ordered signed rows in 7,072 groups; one group had six lifts. Direct and reconstructed complex sums agreed for every group.

Three estimates justify the global selection (2).

1. **Projecting before localizing.** Let $P_b$ select any subset of the divisors $i\mid b$, independently of the other leg. From the Ramanujan formula,
   $$
     |P_bf_b(r)|\ll \log M\,\tau(b)^2 (b,r,n).
   $$
   For $t\mid i$, the congruence $ar\equiv n\bmod t$ is insoluble unless $(r,t)\mid n$ and has $O(M(r,t)/t)$ candidates otherwise; here $t\le2M$. Consequently $\sum_{b\in I}|w(b)P_b f_b(r)|\ll M\log^C M\,\tau((r,n))^C$. To see this, expand the gcd over its divisors $t\mid(r,n)$ and bound $\sum_{t\mid b,\ b\in I}\tau(b)^2\ll (M/t)\tau(t)^2\log^C M$ for $t\le2M$. At the $O(\tau(n))$ exceptional $r$ with $n=ar$ for some $a\in I$, and at zero, the cruder $M^{1+o(1)}$ one-leg bound suffices. Their combined cost is $O(M^{2+o(1)}X/Y_H)$. This includes either leg.

   Take $G=\exp(C_{A_1}L_1^2)$, with a sufficiently large constant. On $0<|r|\le 2R$ the sum of any fixed power of $\tau((r,n))$ is $O(R\log^C M)$, by summing divisor multiples. The count with $(r,n)>G$ is $O(R\log^C M\,G^{-1/L_1})$ by the divisor Rankin bound. Thus Cauchy and the sharp envelope $|K|\ll X/(Y_H+|r|)$ make these bad rows negligible, including the sum over the dyadic ranges. On the good rows the sum of $\tau(b)|w(b)P_b f_b(r)|^2$ over $|r|\asymp R,\ b\in I$ is $O(G^2RM\log^C M)$. The bound holds for arbitrary selected additive denominators. Apply the sharp kernel's Mellin estimate in $\log(bd/M^2)$ on the smooth periodic partition of representatives. Its small-frequency bound is $(X/R)(R/Y_H)^{-1/2}$, with rapid decay beyond a constant times $R/Y_H$. The separated-frequency mean value for the $b$ polynomials, after inserting $\sum_{v\mid(b,d)}\mu(v)$ and Cauchy on two possibly different legs, bounds the radial block divided by $M^2X$ by
   $$
      G^2\log^C M\,\big[(R/Y_H)^{-1/2}+\sqrt{R/Y_H}/M\big].
   $$
   Here $R\ll M^2$. Summing beyond $Y_H G^8$ saves any fixed logarithmic power. Thus one may first select harmonic conductors in the complete period, then localize to $|r|\le Y_H G^8$ for these selections. [Kernel transform, dyadic proof and representative partition](B012_SHARP_SHELL_LOCALIZATION.md) · [Uniform divisor moments and Rankin bound](B012_JOINT_SLACK_PROJECTIONS.md)

2. **Cancellation in the shared factor.** To discard $v=(b,h)>E$, fix $a,c,r,d,i$ and write $b=iv$. Since $w(b)$ vanishes on squares, the variable factor is $\mu(v)/v$ on $(v,aid)=1$. The Ramanujan factor $c_i(ar-n)/i$ is independent of $v$. For $W\le M^C$ and any subinterval of $[V,2V]$,
   $$
    \left|\sum_{v\ {\rm in\ interval},(v,W)=1}\frac{\mu(v)}v\right|
    \ll\log^C M\big(e^{-c\sqrt{\log V}}+e^{-\log V/(2L_1)}\big).
   $$
   For the mask, convolve $\mu$ with the Euler factors $(1-p^{-s})^{-1}$ for $p\mid W$; their absolute product at $1-1/L_1$ is $\ll\log^C M$. Split the convolution at $\sqrt V$, apply the unconditional Mertens bound on the first part and the shifted Euler product on the other. Partial summation supplies the reciprocal. Since $V\ge E/2$ on intersecting dyadic ranges, the saving beats every fixed power of $G$. On the retained rows $\log b\,K_{bd}(r)$ has size plus log-coordinate variation $O(\log^C M(1+G^8)X/Y_H)$, by differentiation of the original finite sum. Both the sharp endpoints and the opposite $d$ remain inside this calculation. The sign change of the true Möbius weight in $v$ is essential here. [Lee and Leong, unconditional Mertens bound](https://arxiv.org/abs/2208.06141)

3. **Summing the remaining indices.** For $D_a=n-ar\ne0$,
   $\sum_{i\le2M}|c_i(D_a)|/i\ll\tau(|D_a|)\log M$ by summing the multiples of divisors of $D_a$. The absolute sum of the coefficients of the opposite leg over $d$ and any selected $k\mid d$ costs $\ll\tau(|n-cr|)\log^C M$ before the $c$ weight. For $R=Y_H G^8$ the sum over $a\in I,|r|\le R$ with $n-ar\ne0$ of $\tau(|n-ar|)^2$ is $O(MR\log^C M)$, treating $r=0$ separately. Group by $|ar|$ with multiplicity at most $\tau(|ar|)$ and use Cauchy and the ordinary divisor moments; $MR\gg n$. A further Cauchy in $a,c$ suffices for the divisor product. These factors and the length of the retained interval fit inside the saving in step 2. Remove $v>E$ with the other leg full, then remove $g>E$ with the first leg already selected. This proves (2).

The original plus and minus controls on the issue support still have their exact ratios. In the auxiliary dispersion sum their cofactor analogues $(1\pm\lambda(j))\log j$ do not give the same signed reciprocal sum in $v$. For example with squarefree $i$ of fixed sign and $(i,v)=1$, one gets $1\pm\lambda(i)\lambda(v)$ in place of $\mu(i)\mu(v)$. The constant coefficient survives. The test in (2) retains all harmonics coprime to $bd$, including the dense prime-denominator case.

## Complementary divisors in the surviving dense part

There is a further restriction on what can contribute when $(h,b)$ is small, including the case $(h,bd)=1$ in the combined sum. Work on the localized representatives of the preceding proof. Keep one opposite denominator $d$ fixed and sum the entire first leg over $b$ after imposing $(b,d)=1$. For $v=(h,b)\le E$, put $q=|n-ar|>0$ and $t=(b/v,q)$, $s=b/(vt)$. Here $s$ is a positive factor, distinct from the affine depth used above. For squarefree $b$ the exact signed coefficient is
$$
 \frac{\mu(b)c_{b/v}(n-ar)}b
  =\frac{\mu(v)}{v}\frac{\mu(t)\varphi(t)}t\,\frac{\mu^2(s)}s.
$$
Take $(v,ad)=1$, squarefree $t\mid q$ with $(t,avd)=1$, and $(s,qavd)=1$, with $M\le vts<2M$. Because $t\mid q$, the mask on $s$ is independent of $t$. Its remaining weight is $\log(vts)K_{vtsd}(r)$. This identity uses the sign of the true denominator, including on residues where $b$ fails to divide $n-ar$.

Set $Z=E$. Define $\rho(W)=\zeta(2)^{-1}\prod_{p\mid W}p/(p+1)$ and $J_d(r)=\int_M^{2M}\log x\,K_{xd}(r)\,dx/x$ using the original finite exponential expression at real $x$. When $vt\le M/Z$ the complete sum over $s$ of the remaining weight times $\mu^2(s)/s$ can be replaced by $\rho(qavd)J_d(r)$. The saving is logarithmic to any fixed power on the scale $M^2X$ after the full weighted summation. Indeed for $W\le M^C$ and $V\ge Z$ the sup norm of the counting error for squarefrees coprime to $W$ on subintervals of $[V,2V]$ is $O(V^{1-1/L_1}\log^C M)$. Its Dirichlet series is $\zeta(s)H_W(s)$ with $H_W(s)=\zeta(2s)^{-1}\prod_{p\mid W}(1+p^{-s})^{-1}$. The absolute series for $H_W$ is $\ll\log^C M$ at $1-1/L_1$. Convolve with the constant function one, estimate the integer-part error up to $V$ and the coefficient tail beyond $V$ there. Partial summation and the variation estimate in step 2 give the stated replacement. Summation of the remaining divisors of $q$ and the opposite row uses step 3.

The complete sum over all eligible $t$ of $\mu(t)\varphi(t)/t$ is $1/R_q$, where $R_q$ is the product of the distinct primes of $q$ outside $avd$. After inserting this full sum the retained leg can be written as
$$
 \sum_{\substack{v\le E\\(v,ad)=1}}\frac{\mu(v)}v
 \left[
 \frac{\rho(qavd)J_d(r)}{R_q}
 +\sum_{\substack{t\mid q,\ (t,avd)=1\\vt>M/Z}}
  \frac{\mu(t)\varphi(t)}t
    \left(\sum_{\substack{M\le vts<2M\\(s,qavd)=1}}
           \frac{\mu^2(s)}s\log(vts)K_{vtsd}(r)-\rho(qavd)J_d(r)\right)
 \right] .                                                            \tag{3}
$$
The error here refers to the summed shell as just proved. Each $s$ in the discrete part of the tail is below $2Z$.

Two apparent long ranges in (3) can be removed.

* The complete-product term is negligible on the summed scale. Write $R_0=Y_HG^8$, so $MR_0\gg n$. Apart from $M^{-\kappa+o(1)}$ of the $O(MR_0)$ pairs $(a,r)$, one has $(a,n)\le M^{1/16}$ and $\operatorname{rad}(q)>M^{5/4}$, for some absolute $\kappa>0$. The first count follows by summing multiples of divisors of $n$ above $M^{1/16}$. For the second, each $q$ has at most $O(M^{o(1)})$ nonzero product representations $ar=n\pm q$. Writing $q=jk^2$ with squarefree $j\le\operatorname{rad}(q)$ gives $O(\sqrt{(n+2MR_0)M^{5/4}})$ candidate integers, a power saving since $MR_0\gg M^{5/3}$. Zero $r$ was handled separately. On the generic set, $R_q\ge\operatorname{rad}(q)/((a,n)vd)\gg M^{3/16}/E$. For the exceptions use the absolute divisor bounds for the opposite leg and $M^{o(1)}$ per fixed $c$; the power saving absorbs these and the radial length.
* All $t>2M$ have an empty discrete part. Their density terms cancel to logarithmic precision **after summing over $v$**. For fixed $t\mid q$, $(t,ad)=1$, the variable sum is the full prefix to $E$ of $\mu(v)/v$ on $(v,adt)=1$, times $\rho(qavd)$. Relative to $\rho(qad)$ the extra factor is $\prod_{p\mid v,\ p\nmid qad}p/(p+1)$. Its Dirichlet series before division by $v$ factors as $\zeta(s)^{-1}$ times a series of absolute norm $\ll\log^C M$ at $1-1/L_1$. Outside the mask the local correction to the Möbius factor is $O(p^{-1-\sigma}/(1-p^{-\sigma}))$. Inside the mask use the same product bound as in step 2. The prefix $\sum_{u\le x}\mu(u)/u$ decays like $O(e^{-c'\sqrt{\log x}})$ by the ordinary Mertens estimate and its limiting value zero. Splitting the convolution at $\sqrt E$ gives a saving beyond every fixed power of $G$ for the masked prefix. This argument also removes the subtracted density part alone whenever $t>M/Z$, since the condition $vt>M/Z$ is then automatic. The divisor moments in step 3 justify summing the error.

Thus in the remaining discrete term and its boundary correction one need only treat
$$
  M/(EZ)<t\le 2M,\qquad
  |n-ar|/(2M)\le z=|n-ar|/t < |n-ar|EZ/M.                              \tag{4}
$$
The density correction is restricted further to $t\le M/Z$. On $X/2\le r\le X$ one has $|n-ar|\asymp n$, so (4) confines the complementary divisor to scale $X$ up to the displayed subpower factors. Formula (3) concerns one leg against the actual opposite denominator. A sign bound on the two resulting legs is still needed.

Large common factors of the two actual residual integers can also be removed before estimating that sign. On the localized good rows with $D_a=n-ar,D_c=n-cr$ nonzero and $(r,n)\le G$, set $T=G^{40}$. If $(D_a,D_c)>T$, some $e\mid |D_a|$, $e>T$, divides $(c-a)r$. Then $(e,r)\le G$, and $c$ lies in one class mod $e/(e,r)$. For fixed $a,r$ there are at most $\tau(|D_a|)(1+MG/T)$ such $c$. The divisor moments in step 3 bound their fraction among the triples by $O(\log^C M(1/M+G/T))$. Applying Cauchy with the fourth divisor moments bounds even the total $\tau(|D_a|)\tau(|D_c|)$-weighted count by the square root of that fraction times $O(M^2R_0\log^C M)$. This absorbs $R_0/Y_H=G^8$. It applies on either original projected leg before the density replacement, including misses. Thus shared large primes of the two complements cannot explain cancellation of the remaining order of magnitude. The coprime or nearly coprime case still has a common $r$ and the true Möbius signs on the long divisors.

## Both complementary divisors with their joint coprimality density

The switch can be made on **both** legs at once. Let $q'=|n-cr|$, $d=guy$ with $(h,d)=g\le E$, $u\mid q'$ squarefree. In addition to the first-leg conditions, take $(g,c)=(u,cg)=1$ and $(vt,gu)=1$. The candidate short factors now have masks
$$
 W_1=qavgu,\qquad W_2=q'cgvt,\qquad (s,W_1)=(y,W_2)=(s,y)=1 .
$$
The remaining signed coefficient outside the short lists is
$$
 C(v,g,t,u)=\frac{\mu(v)\mu(g)}{vg}
       \frac{\mu(t)\varphi(t)}{t}\frac{\mu(u)\varphi(u)}{u}.
$$
The original inner weights $w(a)w(c)$ stay in place. Let $J(b,d)=\log b\log d\,K_{bd}(r)$. Define four quantities at fixed $a,c,r,v,g,t,u$:

* $T_{11}$ sums $J(vts,guy)\mu^2(s)\mu^2(y)/(sy)$ over the two discrete lists, with the masks above and both denominators in $I$.
* $T_{10}$ keeps the actual first list and integrates $d\in[M,2M]$ with measure $\rho(W_2s)\,dd/d$. More explicitly it sums $\mu^2(s)/s$ times that integral of $J(vts,d)$. $T_{01}$ interchanges the roles.
* $T_{00}$ integrates both denominators against $db/b$ and $dd/d$, with the joint multiplier
  $$
   \rho(W_1)\rho(W_2)
     \prod_{p\nmid W_1W_2}\left(1-\frac1{(p+1)^2}\right).
  $$
  If $p$ divides neither mask, conditional on squarefreeness the chance of divisibility by $p$ in either variable is $1/(p+1)$. Simultaneous divisibility is excluded. If $p$ divides either mask the corresponding shared-prime correction is one. This gives the displayed Euler product and is also verified by direct counting modulo $p^2$ on both variables.

In the localized full signed sum, one may replace $T_{11}$ by
$$
        T_{11}-T_{10}-T_{01}+T_{00}                                     \tag{5}
$$
and keep only $M/(EZ)<t,u\le2M$ with $vt,gu>M/Z$. The error is $O_{A_1}(M^2X/\log^{A_1}M)$, for the chosen $G,E,Z$ and sufficiently large $n$. In proving this version first discard the rare triples with $(q,q')>G^{40}$ as above. All unrestricted divisor sums below have at worst $\tau(q)\tau(q')\log^C M$ in absolute normalized multiplicity, including when one or both lists are integrated.

To prove the replacement, first let $t,u$ range over all eligible divisors. The full signed sum of $T_{01}$ over $t$ at fixed actual $d$ has the factor $1/R_q$ from (3). This makes it negligible. The same argument works for $T_{10}$. For $T_{00}$ the second density factor inserts $p/(p+1)$ for each prime $p\mid t$ outside $q'cgv$. The final product in $T_{00}$ is independent of $t,u$, since $t\mid q,u\mid q'$. The absolute complete $t$ sum is at most $2^{\omega(q)}/\operatorname{rad}_{(avgu)'}(q)$, where the denominator denotes the product of the primes of $q$ outside $avgu$. Indeed each eligible prime gives a local factor either $1/p$ or $2/(p+1)$. On the generic triples this denominator is $\gg M^{5/4}/(M^{1/16}E^2 G^{40})$ since $(q,u)\le(q,q')$. Exceptional pairs and the opposite divisor multiplicity again cost a power less by the preceding counting estimates. This proves the replacement by (5) when summed.

When $vt\le M/Z$, $T_{11}-T_{01}$ is negligible after the sum by long squarefree averaging on $s$ at each fixed $y$. Also $T_{10}-T_{00}$ is negligible there. For the latter average, the $s$ weight has the extra factor $\prod_{p\mid s,\ p\nmid W_2}p/(p+1)$ relative to $\rho(W_2)$. Its Euler mean is precisely the joint multiplier displayed above after restoring $\rho(W_2)$. Its counting series still has the form $\zeta(s)H(s)$ with the absolute norm used after (3), since the extra correction outside the masks costs $O(p^{-1-\sigma})$. The sharp kernel's variation bound holds uniformly in either integration variable. The same reasoning removes $gu\le M/Z$. Finally when $t>2M$ both terms with a discrete first list vanish. In each of the others sum the entire prefix $v\le E$ as in (3). All new local factors outside the finite coprimality mask change the Möbius coefficient by multipliers $1+O(1/p)$, uniformly. For example at a prime outside both base masks the two factors $p/(p+1)$ and removal of the joint correction give $p/(p+2)$. The prefix argument therefore removes that overshoot, and likewise $u>2M$. Cutoffs on the opposite long index can be imposed independently of this prefix. This gives (4) on both legs.

At $n=1006$, with finite diagnostic $Z=4$, the full sharp one-leg complement including its explicit short-interval error and both density tails reconstructed the selected first leg against the actual opposite row at each $r=1,2,3$. Its discrete long part was $+62.8355,-520.2035,-67.1546$ respectively. In the two-leg replay at $(a,c,r,v,g)=(66,70,1,1,1)$ the retained double difference before the outer $w(a)w(c)$ was $-0.023202$; at $(65,67,2,1,1)$ it was $+1.085917$. The finite decomposition reinstates **all** its other terms. A rational identity test also checked 3,388 single-leg cases independently of numerical quadrature. The examples verify the algebra; the negligible-error statements are asymptotic paper deductions.

The remaining test in this shell is a signed estimate for (5) with the true $w(a)w(c)C(v,g,t,u)$. In the positive bulk $tz=n-ar$ and $uz'=n-cr$; both complements have scale $X$ up to subpower factors, and $(z,z')\le G^{40}$ on the retained triples. The still unestimated case includes $v=g=1$ and nearly coprime complements. In this case the sign $\mu((n-ar)/z)\mu((n-cr)/z')$ is attached to the actual long factors. Substituting independent average signs would remove the correlation sought. Outside this dispersion box and on the physical affine zero lift the original pointwise inequality still requires proof.

## Short factors on the positive part of the top shell

On the hard positive interval $X/2\le r\le X$ at the top shell, (5) admits shorter lists. For any fixed logarithmic accuracy $A_1$, one can use $Z=(\log M)^B$ in the squarefree averaging, with sufficiently large fixed $B=B(A_1)$, unconditionally. If ordinary RH is assumed, one may also use $E=(\log M)^B$ in the shared-factor restriction and in the full prefixes used to remove the overshoot. These are bounds for the localized row expression. A sharp cut in $r$ and an independent sharp cut in $h$ do not commute. In particular these statements do not replace (2) by a global polylogarithmic harmonic cutoff.

For the proof, at $\sigma=3/4$ the absolute norm of the residual Euler factor $H_W$ for the squarefree count is $\ll\tau(W)^C$ for a fixed $C$. This follows by bounding each local mask factor by $(1-p^{-3/4})^{-1}$; any fixed power of these factors is at most two per sufficiently large prime. The analogous statement holds for the extra factor $p/(p+1)$ in the joint density. Consequently the relative, unnormalized discrepancy on an interval $[V,2V]$ is $O(V^{-1/4}\tau(W)^C)$ after reciprocal weighting, without dividing by the density. Under ordinary RH the unmasked bound $\sum_{j\le x}\mu(j)\ll x^{5/8}$ similarly gives $O(V^{-1/4}\tau(W)^C)$ for the signed reciprocal intervals and full-prefix errors. For the prefix convolve the ordinary decaying $\sum_{j\le x}\mu(j)/j$ with the residual Euler series at $3/4$, including its tail. All mask factors here are principal local factors.

These arithmetic costs can be averaged on this interval. For instance $\sum_{i\le2M}\tau(i)^C |c_i(q)|/i\ll\tau(q)^{C'}\log^{C'}M$ by the divisor proof in step 3. Factors from a candidate opposite $d$, a discrete $s$ or $y$, or multipliers $v,g$ are summed with reciprocal weights using ordinary divisor moments. Divisors $t,u$ cost powers of $\tau(q),\tau(q')$. The mean over $a,c,r$ of any fixed product of divisor powers of $a,c,q,q'$ is $\ll\log^{C'}M$, by Hölder and the same product count for $ar,cr$ with $MX\asymp n$. On $r\in[X/2,X]$ the kernel and its first log derivatives are $O(X/Y_H)$, up to the explicit input logs. Thus $V^{-1/4}$ dominates all summed losses for $V\ge(\log M)^B$. The same complete-product argument applies on generic triples. For a single common choice of cutoff, take $B$ larger than all the required exponents; the divisor moment losses are bounded independently of $B$ by summing reciprocal weights up to $2M$ when needed.

There is an exact separation of the short-list discrepancy. For squarefree $\ell$, let $\sigma_\ell(W)=\rho(W)1_{(\ell,W)=1}\prod_{p\mid\ell}(p+1)^{-1}$. Make a signed measure in $b$ by taking the squarefree first short list with $\ell\mid s$ and subtracting $\sigma_\ell(W_1)\,db/b$ on $I$. Define its counterpart on $d$ in the same way. Then (5) equals the sum over $\ell$ of $\mu(\ell)$ times the product of these two signed measures integrated against $J(b,d)$. Möbius inversion imposes $(s,y)=1$ in the discrete product. On a fixed discrete $s$, the other main density becomes $\rho(W_2s)$, and the two main densities multiply to the joint Euler factor after summation. Each measure has total variation $O(1/\ell)$ because a dyadic reciprocal interval of multiples of $\ell$ has that bound. The tail $\ell>L'$ consequently costs $O(1/L')$ before the two logarithms and the sharp kernel envelope. The same divisor moment bounds permit $L'=(\log M)^{C_{A_1}}$. The two long coefficients $\mu(t),\mu(u)$ still multiply the separated short measures.

## A positive centered kernel and the signed incidence sum that remains

Take the top shell, $X/2\le r\le 3X/5$, $v=g=1$ and $t,u\in I$ on actual divisors of $n-ar,n-cr$. Then $s=y=1$ are the only discrete short factors. Uniformly in the two masks, (5) is at least
$$
 0.005\,\frac{2(H-\lfloor H/2\rfloor)X\log^2 M}{tu}
$$
for all sufficiently large $n$. Thus centering both short lists still leaves a positive kernel on a whole box of genuine divisors.

To see this write $x=t/M,y=u/M$. The average of $\cos(2\pi h(r-j)/(tu))$ over positive shell $h$ and $1\le j\le X$ lies between $1-A/(x^2y^2)$ and one with $A=0.12$, eventually. Use $\cos w\ge1-w^2/2$, $HX/M^2\to1/4$, and $\sum_j(r-j)^2/X^3\le1/12+0.1^2+o(1)$. The logarithms are $\log M(1+O(1/\log M))$ uniformly. In the two integrated terms $\int_M^{2M}db/b^2=1/(2M)$. Both individual densities are at most $p_0=0.61$. The joint product correction is at least $C_0=0.72$ since $\sum_p(p+1)^{-2}\le1/9+\sum_{k\ge2}(2k)^{-2}<0.28$. On dividing by the positive normalization above without 0.005, the lower bound decreases in both individual densities. It is at least
$$
 1-\frac A{x^2y^2}-\frac{p_0}2(x+y)
   +\frac{p_0^2 C_0(1-A)}4xy-o(1).
$$
It is separately concave on $[1,2]^2$. The least of its four corner values before the $o(1)$ term is 0.00826256. A direct sharp-kernel calculation at $n=2^{20}$ gave values above 0.093 on the sampled grid with the stated conservative densities.

For every sufficiently large even $n$, the positive same-sign sub-sum alone in (5) is $\gg M^2 X\log^2 M$ on this box. Indeed require $t,u$ to be distinct primes in $[1.8M,2M)$ outside $n$, and $a,c$ squarefree. The number of hits $(a,t,r)$ is $\gg MX/\log M$. The [squarefree modular hyperbola count](B012_SHARP_SHELL_LOCALIZATION.md#unsigned-mass-inside-the-remaining-physical-interval) applies on $[X/2,3X/5]$ since its length is still a fixed multiple of $X$. For each prime the square-divisor truncation up to $\log^3 M$ costs $O(\sqrt M\log^5 M)=o(X)$ from completed rectangles. For its tail each positive $n-ar<n<M^2$ has at most one such prime divisor, so sum in $a,r$ first. The main squarefree density is positive. Split the hits at each $r$ by $\mu(a)=\pm1$. The two squared class sizes add to at least half the square of the total. Cauchy in $r$ gives $\gg M^2 X/\log^2 M$ ordered same-sign pairs. The equal-prime diagonal costs $O(MX)$ since at most one $a$ fits each $(r,t)$. Each remaining pair has $\varphi(t)/t,\varphi(u)/u\gg1$, the two outer logarithms, and the positive lower bound just proved. The exceptional radial and shared-slack omissions above have negligible absolute cost on these hits. The conclusion is a lower bound for a sub-sum; other signs still enter the original sum. [Modular hyperbola completion using Kloosterman sums](https://www.impan.pl/shop/en/publication/transaction/download/product/83339)

The complete ordered prime-divisor box has substantial cancellation in the finite examples. The two signed columns use (5), both external Möbius signs, the actual interval, and both logarithms. Its continuous integrals use Simpson quadrature and the joint infinite product uses primes through 10,000. These columns are numerical approximations; the incidence counts are exact.

| $n$ | Same-sign ordered pairs | Opposite-sign ordered pairs | Same-sign weight | Opposite-sign weight | Signed / absolute |
|---|---:|---:|---:|---:|---:|
| 65,536 | 18 | 24 | 1,378.933 | −1,939.822 | −0.169006 |
| 1,048,576 | 2,262 | 2,312 | 418,304.690 | −427,010.360 | −0.010299 |
| 960,960 | 4,340 | 4,370 | 684,297.508 | −689,832.918 | −0.004028 |

Here is a one-variable test for this cancellation that keeps the signed harmonics. For each $r$ take the list $\mathcal I_r$ of $(a,t)$ just counted, with no sign restriction. The dependence of $\rho(a|n-ar|u)$ on the opposite prime $u$ changes its value by $O(1/M)$ at most. The joint product already excludes $t,u$, which divide their respective residuals. Their simultaneous removal from the *opposite* masks in the short-measure expansion changes the full sum by $O(MX\log^C M)$ after reassembling the joint product. Diagonal pairs may be inserted at the same error cost. Define
$$
 G_k(b)=\frac{\log b}{\log M}(M/b)^{2k+1},\qquad
 A_{r,k}=\frac{(-1)^k}{(2k)!}\operatorname{mean}_{h,j}
           (2\pi h(r-j)/M^2)^{2k},
$$
where $H/2<h\le H$ and $1\le j\le X$. Write
$$
 V_{r,k,\ell}=\sum_{(a,t)\in\mathcal I_r}
   \mu(a)\log a\,(1-1/t)
   \left[1_{\ell=1}G_k(t)
   -\sigma_\ell(a|n-ar|)\int_M^{2M}G_k(x)\,\frac{dx}x\right].
$$
Up to $O_A(M^2X/\log^A M)$ the signed box is
$$
 \frac{2(H-\lfloor H/2\rfloor)X\log^2 M}{M^2}
 \sum_r\sum_{k\le K} A_{r,k}
       \sum_{\ell\le(\log M)^{C_A}}\mu(\ell)\,V_{r,k,\ell}^2,           \tag{7}
$$
with $K=\lceil C_A\log\log M/\log\log\log M\rceil$ for sufficiently large $n$. Expand the cosine in its even Taylor series. Its argument in scaled coordinates is bounded by one on this box. The factorial tail beats any prescribed logarithmic power even with the original logarithmic weights and all ordered pairs. The short-list measure identity then gives (7) because the only discrete short factor is one. The two prime denominator signs multiply to $+1$. For example a sufficient new estimate would be $\sum_r V_{r,k,\ell}^2\ll M^2X/(\ell^2\log^{2+\epsilon}M)$, uniformly in the displayed range. The alternating $A_{r,k}$ and the Möbius signs in (7) also permit a signed bound without this sufficient estimate. In particular the unresolved $k=0,\ell=1$ probe measures the Möbius-sign imbalance of the actual squarefree inverses $a\equiv n/r\bmod t$ among prime divisors $t$, at each common row. This does not assume independent signs for the two entries. At 1048576 the measured first-probe square sum was 1317.593. The finite-prime analogue of (7), including its diagonal, agreed with the independently evaluated signed pair sum at every tested $r$ on all three targets.

## A Type I saving for the actual weighted incidence probes

Under Dirichlet ERH, the Type I part of each prime probe in (7) can be removed with a power saving. Here $r\in[X/2,3X/5]$ and the good rows have $(r,n)\le G=M^{o(1)}$. Fix $0<\epsilon<1/6$. Choose $U,V>1$ with $UV\le M^{1/6-\epsilon}$. In the sum defining $V_{r,k,\ell}$ replace the prime indicator of $t\in[1.8M,2M)$ outside $n$ by $\Lambda(t)/\log t$, using the same smooth factor $1-1/t$. The extension allows all $a\in I$ with $t\mid n-ar$ and the same squarefree input weight. Each $t$ has $O(G)$ admissible $a$ on a good row since $(r,t)$ must divide $n$. The proper powers in the interval number $O(\sqrt M\log M)$ and there are $O(\log n)$ primes dividing $n$. The difference costs $M^{1/2+o(1)}$ per row. The appearance of $1-1/t$ at composite $t$ is a choice of extension for this calculation.

Use the exact convolution identity
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*1*\Lambda_{\le V}
                +\Lambda_{\le V}+(\mu_{>U}*1)*\Lambda_{>V}.
$$
The third term vanishes in the prime interval. Each of the first two has $t=de$, $d\le UV$ with a divisor-bounded outer coefficient and inner weight either $\log e$ or one. Put $z=(n-ar)/t$. Its interval has $O(X)$ candidates, each comparable to $X$. For fixed $d,z$ the congruence is **exactly** $dz\mid n-ar$ with $t=(n-ar)/z$ in its original interval. This is where the long unconstrained factor $e$ is used. The logarithms, reciprocal log and $G_k(t)$ have bounded-by-log-powers variation in $a$ on this interval, uniformly for the stated $k$. The endpoints may depend on $r$.

For clarity, the needed complete-residue bound for any polynomial-size $q\gg X$ and fixed divisor mask $j\mid a$ is
$$
 \sum_{r\in[X/2,3X/5]}
   \max_{I'\subset I\ {\rm interval}}
   \left|\sum_{\substack{a\in I',\ j\mid a\\ar\equiv n\bmod q}}\mu(a)\right|^2
       \ll_\eta M^{1+\eta}.                                             \tag{8}
$$
Split $a$ by $g_0=(a,q)\mid n$. Before taking maxima, complete the $r$ sum to $O(1)$ full periods. For $a=g_0a'$ each occupied $r\bmod q/g_0$ has $g_0$ lifts. Collisions of two unit values $a'$ group them by equality modulo $(q/g_0)/(q/g_0,n/g_0)$. Parseval on those reduced classes gives a mean of squared ordinary twisted Möbius sums. The masks $(a',q/g_0)=(a',g_0)=1$ remain, and the divisor $j/(j,g_0)$ can be extracted on the squarefree support, or the sum is zero. Under Dirichlet ERH each such twist, including a polynomial-height $a^{i\tau}$, is $O_\eta((M/g_0)^{1/2}M^\eta)$ for $g_0\le2M$. Use the usual uniform reciprocal $L$ estimate to the right of $1/2$, including the principal twist. The lift count cancels the $1/g_0$ in the squared bound; the divisor count and Cauchy over $g_0$ cost $M^\eta$ after adjusting exponents. For the varying interval endpoints choose a maximizing prefix for each $r$, truncate Perron at a polynomial height at half-integer endpoints, and use Minkowski in the common twist height. The endpoint phase has unit modulus, the integral costs a logarithm, and the truncation error is negligible at sufficiently large polynomial height. Two prefixes give (8). [Hybrid Möbius estimate and input masks](B012_SHARP_SHELL_LOCALIZATION.md#which-harmonic-conductors-remain-under-dirichlet-erh)

The prime probes also contain the genuine density mask. Write $D_a=n-ar$ and expand $\rho(aD_a)=(6/\pi^2)\sum_{b\mid aD_a}\mu(b)/\prod_{p\mid b}(p+1)$. At each $p\mid b$ expand $1_{p\mid aD_a}$ into the sum of its two individual divisibility tests minus their intersection. Expand $1_{(\ell,aD_a)=1}$ likewise. Every term restricts $j\mid a$ and $j'\mid D_a$; the actual combined modulus is $\operatorname{lcm}(dz,j')$, still $\gg X$. The sum of absolute coefficients for $b\le O(Mn)$ is at most $\sum 3^{\omega(b)}/b\ll\log^C M$. The $\ell$ expansion costs at most $4^{\omega(\ell)}=M^{o(1)}$. The constant and the factor $\prod_{p\mid\ell}(p+1)^{-1}$ cause no loss. Partial summation now applies (8) with the true masks to both terms of the probe.

The row $\ell^2$ norm for each $d,z$ is therefore $O_\eta(M^{1/2+\eta})$. Summing over $z$ and over $d\le UV$ bounds the norm of both Type I terms together by
$$
   O_\eta(X\,UV\,M^{1/2+\eta})
      \ll M\sqrt X\,M^{-\epsilon/2}
$$
for sufficiently small $\eta$, since $X\asymp M^{2/3}$. The full Type II norm is trivially $O_\eta(M^{1+\eta}\sqrt X)$ by fixing $a,r$ and counting divisors and their ordered factorizations. Thus also the cross term with Type I is negligible in the normalized square (7), including the polylogarithmic lists. The Dirichlet ERH cancellation in the genuine left Möbius input of (8) is essential. Applying just an unsigned interval count there would not give this saving.

With $U=V=2$ in the finite replay, the prime first-probe square at $n=1048576$ was 1317.5966 using its exact continuous moment. The extension including powers gave 1314.4951. The two separate squared norms were 3763.8032 and 5614.4335, so the cross term matters at this size. Direct divisor expansion and the switched $dz\mid n-ar$ enumeration agreed at every tested $r$. The difference from 1317.593 above is the quadrature used in that replay.

**Next untested estimate.** Choose $U=V=M^{1/12-\eta_0}$ for small fixed $\eta_0>0$. The remaining coefficient is $t=ef$, $e>V$, $f>U$, weighted by $\Lambda(e)\sum_{j\mid f,\ j>U}\mu(j)$. With $z=(n-ar)/(ef)$ keep the prime-probe short weights and the exact $ef$ interval. In a dyadic box apply Cauchy in the $e$ sum before expanding both large factors into divisors. Compare the two $fz$ progression conditions on the shared $r$ after retaining the two $\Lambda(e)$ phases or divisibility conditions. Estimate the off-diagonal with its actual number of $(e,f,z)$ lifts; simply treating $f$ as an unrestricted inner variable would apply (8) outside its hypotheses. Even a bound for this double-large-factor contribution would concern the prime-denominator subbox. The full shell and the physical reflected margin must still be proved.

## A pointwise test for the information retained by small reflected factors

There is an unconditional comparison on the physical input itself. Put $L_2=\log\log n$, $Y=(\log n)^4$, $Z=n^{1/L_2^2}$ in this section. For a reflected unit $v=n-m$ with $2D<v<n-1$, record the full set of its prime divisors in $(Y,Z]$ by their squarefree product $d(v)$. On each left profile $i$ (primes or rough semiprimes, counted once), let $N_i$ denote its size with the interval and unit masks in place. For every function $|f|\le1$ of this complete pattern, including functions depending on $n$ or on the left profile,
$$
 \sum_{m\in i}G_Y(n-m) f(d(n-m))
 = \mathfrak S_Y(n)N_i\,\mathbb E[f(d_*)]+O_A(n/\log^A n) .           \tag{6}
$$
Here $\mathfrak S_Y(n)=(n/\varphi(n))\prod_{p\le Y,\ p\nmid n}p(p-2)/(p-1)^2$ is the finite product, and $d_*$ includes each $Y<p\le Z$ outside $n$ independently with probability $1/(p-1)$. The implied constant may depend on $A$. Replacing the finite product by the infinite one in (6) incurs the additional relative $O(1/Y)$ error. The statement is a paper deduction.

For a squarefree test modulus $b$ composed of primes through $Z$ outside $n$, the class $m\equiv n\bmod b$ has main term $N_i/\varphi(b)$. The sum of the absolute remainders through $b\le n^{1/8}$ is $O_A(n/\log^A n)$ by Bombieri–Vinogradov. For the semiprime profile, fix the smaller prime $n^{1/3}<p\le\sqrt n$ and count the other prime on $[p,n/p]$, with the required interval endpoints from $m$. Its class is $n/p\bmod b$, using the modular inverse; $p>Z$. The maximal endpoint version of Bombieri–Vinogradov applies since $n/p\ge\sqrt n$ and $n^{1/8}$ is below its modulus range. Sum its error using $\sum_{n^{1/3}<p\le\sqrt n}1/p=O(1)$. The nonunit large-prime factors of $n$ remove at most $O(n^{2/3}\log n)$ entries over the entire unmasked input, so even charging this to every modulus is negligible. The ordinary prime count replaces the integral main terms by the actual profile size to the required precision. This also handles an included square at the lower endpoint. The summed error still saves arbitrary logarithmic powers with an extra $\tau(b)$ weight: use Cauchy, the trivial individual bound $O(n/b)$, and $\sum_{b\le n}\tau(b)^2/b\ll\log^4 n$. [Montgomery and Vaughan, theorem 20.2 and the maximal prime-count version in §20.2](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

For prescribed squarefree $d\le n^{1/16}$ in the window, require $d\mid v$ and exclude all other primes through $Z$ outside $nd$ by consecutive upper and lower Bonferroni truncations at $K=\lceil C_A L_2\rceil$ and $K+1$. All resulting moduli $de$ are at most $n^{1/8}$ eventually. Multiplicity when summing remainders over $d$ is at most $\tau(de)$. In the Euler model the one omitted elementary symmetric sum is bounded by $(\sum_{p\le Z,\ p\nmid n}1/(p-1))^{K+1}/(K+1)!$. The prime sum is $O(L_2)$; taking $C_A$ sufficiently large absorbs any required log power, including the sum of $1/\varphi(d)$ and the factor $R$. This proves a summed **absolute** error over the small patterns, so any bounded $f$ is allowed. The same Bonferroni calculation at $Y$ gives the total mass. In the model $\mathbb E[d_*^{1/\log Z}]\ll1$ since $\sum_{p\le Z}\log p/p\ll\log Z$. The probability of $d_*>n^{1/16}$ is $O(\exp(-L_2^2/16))$. Subtracting the small-pattern sum from the total on each nonnegative profile bounds the actual large-pattern tail. The local product for the small excluded primes times $R$ equals $\mathfrak S_Y(n)$ exactly. This proves (6).

In particular take $f(d)=1-(-1)^{\omega(d)}$, allowing bound two by rescaling (6). This new right weight vanishes at **every** genuine prime $v>2D$, since $Z<2D$ eventually. Nevertheless its physical margin agrees with the frozen one to $o(n/\log n)$: the omitted signed mean is $\prod_{Y<p\le Z,\ p\nmid n}(1-2/(p-1))\ll(\log Y/\log Z)^2$ by Mertens, with a factor $1+o(1)$ from primes of $n$ above $Y$. The ordinary right count has the same assertion with probabilities $1/p$ (integer progression remainders and the omission of primes of $n$ above $Y$ suffice at this precision). Under Dirichlet ERH its total over the high amplifier levels consequently also agrees, by the principal and low-level arguments. This is a different comparison from the original plus and minus issue controls. At 65536 with $Y=5,Z=23$, all 64 pattern counts were reproduced by exact inclusion-exclusion on each genuine left profile. The marked-to-unmarked ratios were 0.671545 and 0.691091, against the finite model's 0.685746. Both original controls retained their exact ratios.

At the same moving $Y$ the frozen counts in (1) can be narrowed on the absolute scale. In (1) use the actual mean $A_*=\sum_{Y<p\le n}1/p=\log(\log n/\log Y)+o(1)$ before summing powers of it. All $k\le\log n/\log Y$ now satisfy $\prod_{p'|d}(p'-1)/(p'-2)\le\exp(O(k/Y))=1+o(1)$, and the sieve cutoff $n^{1/(Ck)}$ still grows uniformly. Also $R e^{A_*}\ll\log n$. The two-form argument thus gives the same $O(k^2\Pr(X_*=k-1))$ bound with absolute constant, for $X_*$ Poisson of mean $A_*$. Handle $v\le\sqrt n$ and squareful $v$ once in the aggregate. At a sufficiently large fixed $C_0$, the frozen weight outside
$$
       |k-1-A_*|\le C_0\sqrt{A_*\log(2+A_*)}
$$
is $o(n/\log n)$ even at targets with $\mathfrak S(n)\asymp\log\log n$. Use the fourth moment and the exponential tail as in (1). The conclusion holds for the physical unsigned profiles unconditionally and for the combined signed high levels under Dirichlet ERH. Indistinguishability of many small-factor patterns therefore persists even after separating the two left populations. The needed arithmetic input must control actual primality of the unfactored cofactor.



## Reproduce the finite tests

Run from the repository root. The programs use the existing coefficient and support routines. The first enumerates the affine rows by two independent methods. The next four check the harmonic grouping, divisor identities and joint densities. The next three check the small-prime pattern counts, the positive kernel and the complete ordered prime incidence box. The ninth checks the Type I switch against the prime probe. The codes use floating point only where logarithms, phases, integrals or numerical model values are reported.

```sh
python3 - <<'PYTHON'
from pathlib import Path
import re, subprocess, sys, tempfile
source = Path('attack/audit/B012_PRIMITIVE_HARMONICS_AND_REFLECTED_FACTORS.md').read_text()
programs = re.findall(r'^#### ([a-z_]+[.]py)\n\n```python\n(.*?)^```$', source, re.M | re.S)
assert len(programs) == 9
with tempfile.TemporaryDirectory() as work:
    for name, code in programs:
        path = Path(work, name)
        path.write_text(code)
        subprocess.run([sys.executable, str(path)], check=True)
PYTHON
```

<details>
<summary>factor_rows.py</summary>

#### factor_rows.py

```python
"""Replay from the repository root. Counts each ordered multiplier and each factor pair."""
from collections import Counter, defaultdict
from math import fsum, gcd, isclose, isqrt, prod
import sys
sys.path.insert(0, "attack/src")
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors


def run(n, D, Y, levels):
    least = least_factors(n)
    lam, kinds, controls = arrays(n)
    F = [7 if k == 1 else -1 if k == -1 else 0 for k in kinds]
    left = [m for m in range(2,n) if F[m]]
    primes = [p for p in range(2,n) if least[p] == p]
    l = next(p for p in primes if n%p)
    A = [a for a in range(1,D+1) if a*l > D and gcd(n,a)==1]
    L = len(A)
    base = [p for p in primes if p <= Y or n%p==0]
    R = prod(p/(p-1) for p in base)
    shapes = ['']*n
    small_primes = [p for p in primes if Y<p<=isqrt(n) and n%p]
    semi = []
    for p in small_primes:
        for q in primes:
            if q <= p: continue
            v = p*q
            if v >= n-1: break
            if v>2*D and n%q: semi.append(v)
    for v in range(2*D+1, n-1):
        if gcd(n,v)>1 or least[v]<=Y: continue
        p, q = least[v], v//least[v]
        shapes[v] = 'p' if q==1 else ('pq' if p!=q else 'sq') if least[q]==q else 'more'
    assert sorted(semi)==[v for v in range(n) if shapes[v]=='pq']
    co = Counter((a//gcd(a,b), b//gcd(a,b)) for a in A for b in A)
    assert sum(co.values())==L*L
    phys = Counter()
    for m in left:
        v=n-m
        if shapes[v]:
            phys[shapes[v]]+=F[m]
            if shapes[v]=='p': phys['prime-log']+=F[m]*lam[v]
    prime = fsum(lam[n-m] for m in left if kinds[m]==1)
    sem = fsum(lam[n-m] for m in left if kinds[m]==-1)
    assert controls==[1.,-1.]
    print('target',n,'D,Y,L',D,Y,L,'ratios',round((sem-prime)/(sem+prime),6),*controls)
    witnesses=[]
    for label,kind in [('plus',-1),('minus',1)]:
        candidates=[m for m in left if kinds[m]==kind and 2*D<n-m<n-1 and lam[n-m]==0]
        m=min(candidates,key=lambda m:(least[n-m]>Y,m))
        assert gcd(m,n)==1 and least[m]**3>n
        witnesses.append((label,m,n-m,least[n-m]))
    print('original control positive at vanished genuine weight (label,m,v,least(v))',witnesses)
    for s in levels:
        acc = Counter()
        parts = {}
        for (u,w), multiplicity in co.items():
            H = (2*max(u,w)-1)//s
            for h in range(-H,H+1):
                t=w+h*(s//2)
                if t<=0: continue
                row = Counter()
                m0 = (t*n*pow(u,-1,w))%w if w>1 else 0
                low=max(2,(t*n-w*(n-1))//u+1)
                high=min(n-1,(t*n-w*(2*D)-1)//u)
                start=low+(m0-low)%w
                for m in range(start,high+1,w):
                    if not F[m]: continue
                    v=(t*n-u*m)//w
                    if shapes[v]:
                        row[shapes[v]]+=F[m]
                        if shapes[v]=='p':row['prime-log']+=F[m]*lam[v]
                # Reconstruct the ordered two-factor interval through the reflected leg.
                invsum=0
                for v in semi:
                    j=t*n-w*v
                    if 1*u<j<n*u and j%u==0: invsum+=F[j//u]
                assert row['pq']==invsum
                if h==0:
                    assert u==w==1 or all(value==0 for value in row.values())
                if row:
                    parts[u,w,h]=row
                for key, z in row.items():
                    acc[key]+= (1 if h%2==0 else -1)*multiplicity*z
        # Independent calculation using the two nested divisibility conditions on original a,b.
        # Count residues by hashing b(n-v), then query am; aggregation keeps ordered multiplicity.
        def projected(mod):
            buckets=defaultdict(Counter)
            for b in A:
                for v,shape in enumerate(shapes):
                    if shape:
                        bucket=buckets[b*(n-v)%mod];bucket[shape]+=1
                        if shape=='p':bucket['prime-log']+=lam[v]
            out=Counter()
            for a in A:
                for m in left:
                    for key,val in buckets.get(a*m%mod,{}).items():
                        out[key]+=F[m]*val
            return out
        full,half=projected(n*s),projected(n*s//2)
        for key in set(acc)|set(full)|set(half):
            assert isclose(acc[key],2*full[key]-half[key],abs_tol=2e-7)
        z=s/(2*D*L)
        true=z*acc['prime-log']
        diffs=[z*(acc['prime-log']-R*acc['p']), *[-z*R*acc[k] for k in ['pq','sq','more']]]
        print('level',s,'prime-log',round(true,4),'delta by p,pq,sq,more',*[round(v,4) for v in diffs])
        edges=[]
        for (u,w,h),one in sorted(parts.items()):
            two=parts.get((u,w,h+1))
            if not two or h in (-1,0):continue
            def delta(row):return row['prime-log']-R*(row['p']+row['pq'])
            value=(delta(one)-delta(two))*(1 if h%2==0 else -1)
            edges.append((value,(u,w,h),co[u,w]))
        if edges:
            print('adjacent prime+p q signed extremes before s/(2DL)',
                  [(key,g,round(v*g,3)) for v,key,g in (min(edges),max(edges))])
    expected=fsum(F[m]*lam[n-m] for m in left if shapes[n-m]=='p')
    assert isclose(expected,phys['prime-log'],abs_tol=1e-7)


if __name__=='__main__':
    run(4096,16,5,[4,8,16])
    run(32768,32,7,[8,16,32])
    run(30030,16,7,[4,8,16])
```

</details>

<details>
<summary>primitive_harmonics.py</summary>

#### primitive_harmonics.py

```python
"""Compute one full shell twice. The second pass sums joint dilations of its primitive rows."""
from collections import Counter, defaultdict
from functools import lru_cache
from cmath import exp, pi
from math import gcd, log, fsum
import sys
sys.path.insert(0,'attack/src')
from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def run(n):
    M=iroot(n**3,5); H=iroot(n**4,5); X=n//(4*M)
    mu=coefficients(2*M)[0]; I=range(M,2*M)
    weights={a:mu[a]*log(a) for a in I if mu[a]}
    def phase(k,q):return exp(2j*pi*(k%q)/q)
    @lru_cache(None)
    def original_leg(b,r):
        return sum(z*phase(n*r*pow(a,-1,b),b) for a,z in weights.items() if gcd(a,b)==1)
    @lru_cache(None)
    def window(q,j):
        return sum(phase(-j*t,q) for t in range(1,X+1))/q
    direct=defaultdict(complex); counts=Counter()
    # This slice has both common divisors >1 and includes more than one dilation.
    Vs,Gs=range(2,8),range(2,8)
    for b,wb in weights.items():
        for d,wd in weights.items():
            if gcd(b,d)!=1:continue
            for h in range(-H,H+1):
                if 2*abs(h)<=H:continue
                v,g=gcd(h,b),gcd(h,d)
                if v not in Vs or g not in Gs:continue
                i,k,j=b//v,d//g,h//(v*g)
                key=(i,k,j)
                direct[key]+=wb*wd*window(b*d,h)*original_leg(b,h*pow(d,-1,b)%b)*original_leg(d,h*pow(b,-1,d)%d)
                counts[key]+=1
    @lru_cache(None)
    def reduced_leg(i,r,v):
        return sum(wa*phase(n*r*pow(a,-1,i),i) for a,wa in weights.items()
                   if gcd(a,i*v)==1)
    reduced=defaultdict(complex); new_counts=Counter()
    for i in range(1,M):
        if not mu[i]:continue
        vv=[v for v in Vs if M<=v*i<2*M and mu[v] and gcd(v,i)==1]
        if not vv:continue
        for k in range(1,M):
            if not mu[k] or gcd(i,k)>1:continue
            gg=[g for g in Gs if M<=g*k<2*M and mu[g] and gcd(g,k*i)==1]
            if not gg:continue
            for j in range(-H//4,H//4+1):
                if not j or gcd(j,i*k)>1:continue
                key=(i,k,j)
                for v in vv:
                    if gcd(v,k)>1:continue
                    for g in gg:
                        if gcd(g,v)>1 or not(H<2*abs(v*g*j)<=2*H):continue
                        factor=mu[v]*mu[g]*log(i*v)*log(k*g)/(v*g)
                        reduced[key]+=factor*mu[i]*mu[k]*window(i*k,j)*reduced_leg(i,j*pow(k,-1,i)%i,v)*reduced_leg(k,j*pow(i,-1,k)%k,g)
                        new_counts[key]+=1
    assert counts==new_counts and max(abs(direct[key]-reduced[key]) for key in counts)<2e-8
    print(n,'M,X,H',M,X,H,'primitive groups, ordered signed rows, maximum multiplicity',
          len(counts),sum(counts.values()),max(counts.values()),'signed total',round(fsum(z.real for z in direct.values()),6))
    best=max(counts,key=counts.get)
    print('sample reduced row',best,counts[best],round(direct[best].real,6))
    assert abs(sum(z.imag for z in reduced.values()))<2e-7


if __name__=='__main__':
    for n in (360,1006):run(n)
```

</details>

<details>
<summary>ramanujan_tail.py</summary>

#### ramanujan_tail.py

```python
"""Exact integer and rational checks of the projected row and its divisor complement."""
from fractions import Fraction
from math import gcd, prod
import sys
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors


def run(n,M):
    least=least_factors(max(4*n,4*M*M))
    def factors(x):
        ps=[]
        while x>1:
            p=least[x];ps.append(p)
            while x%p==0:x//=p
        return ps
    def divisors_sf(x):
        ds=[1]
        for p in factors(x):ds+= [d*p for d in ds]
        return ds
    def mu(x):
        ps=factors(x)
        return (-1)**len(ps) if prod(ps)==x else 0
    def phi(x):
        return prod(p-1 for p in factors(x))
    def ram(i,D):
        return prod(p-1 if D%p==0 else -1 for p in factors(i))
    def phase_weight(b,d,r):
        # Exact rational test with coupled outer weight; b is the original denominator.
        return Fraction((r+b*d)%17-8,b+d)
    hits=0; mixed=0; example={}
    for r in [-5,-1,0,1,2,5,7]:
        for a in range(M,2*M):
            N=abs(n-a*r)
            if not N or not mu(a):continue
            for d in (M+1,M+3):
                for v in (1,2,3,5):
                    if gcd(v,a*d)>1:continue
                    direct=Fraction(0)
                    for b in range(M,2*M):
                        if b%v or gcd(b,a*d)>1 or not mu(b):continue
                        i=b//v
                        direct+=Fraction(mu(b)*ram(i,N),b)*phase_weight(b,d,r)
                    # Independently split by t=(i,N) and enumerate possible s.
                    # An arbitrary scalar C is legal in the finite identity.
                    C=Fraction(3,11)
                    short=Fraction(0);tail=Fraction(0);whole=Fraction(0)
                    H=N*a*v*d
                    for t in divisors_sf(N):
                        if gcd(t,a*v*d)>1:continue
                        W=Fraction(mu(t)*phi(t),t)
                        inner=Fraction(0)
                        for s in range((M+v*t-1)//(v*t),(2*M-1)//(v*t)+1):
                            if gcd(s,H)==1 and mu(s):
                                inner+=phase_weight(v*t*s,d,r)/s
                        if 4*v*t<=M: short+=W*(inner-C)
                        else: tail+=W*(inner-C)
                        whole+=W
                    R=prod(p for p in factors(N) if (a*v*d)%p)
                    assert whole==Fraction(1,R)
                    assert direct==Fraction(mu(v),v)*(short+tail+C/R)
                    hits+=1
                    if v==1 and tail and short and R>1:
                        mixed+=1
                        if len(example)<2 and (1 if tail>0 else -1) not in example:
                            example[1 if tail>0 else -1]=(r,a,d,R,str(tail))
            # Recombining every additive conductor gives the original integer hit.
            for b in range(M,2*M):
                if mu(b) and gcd(a,b)==1:
                    assert sum(ram(i,N) for i in divisors_sf(b))==(b if N%b==0 else 0)
    print('target',n,'M',M,'exact projected rows',hits,'mixed',mixed,'signed tail examples',example)

if __name__=='__main__':
    run(1006,63)
    run(4096,147)
```

</details>

<details>
<summary>sharp_complement.py</summary>

#### sharp_complement.py

```python
"""Check every term of the finite complement split with the actual signed sharp kernel."""
from math import cos, pi, gcd, log, prod
from functools import lru_cache
from collections import defaultdict
import sys
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def run(n):
    M=iroot(n**3,5);X=n//(4*M);H=iroot(n**4,5)
    least=least_factors(max(2*n,4*M*M))
    @lru_cache(None)
    def factors(x):
        out=[]
        while x>1:
            p=least[x];out.append(p)
            while x%p==0:x//=p
        return tuple(out)
    def mu(x):
        ps=factors(x);return (-1)**len(ps) if prod(ps)==x else 0
    def phi(x):return prod(p-1 for p in factors(x))
    def ram(i,q):return prod(p-1 if q%p==0 else -1 for p in factors(i))
    def sf(q):
        terms=[1]
        for p in factors(q):terms += [p*t for t in terms]
        return terms
    @lru_cache(None)
    def weight(b,d,r):
        Q=b*d
        return log(b)*sum(2*cos(2*pi*h*(r-j)/Q)/Q
                          for h in range(H//2+1,H+1) for j in range(1,X+1))
    def integral(d,r,steps):
        def f(b):return weight(b,d,r)/b
        step=M/steps
        return step/3*sum((1 if j in (0,steps) else 2 if j%2==0 else 4)*f(M+j*step)
                           for j in range(steps+1))
    data=defaultdict(float)
    vcap,Z=5,4
    for r in range(1,X+1):
        for d in range(M,2*M):
            if not mu(d):continue
            # The opposite denominator is kept genuine on each hit, with its actual multiplicity.
            opp=mu(d)*log(d)*sum(mu(c)*log(c) for c in range(M,2*M)
                                 if gcd(c,d)==1 and (n-c*r)%d==0)
            if not opp:continue
            J=integral(d,r,32)
            assert abs(J-integral(d,r,64))<1e-6
            for a in range(M,2*M):
                if not mu(a):continue
                q=abs(n-a*r);af=opp*mu(a)*log(a)
                if not q:continue
                left=sum(mu(b)*weight(b,d,r)/b*sum(ram(b//v,q) for v in sf(b) if v<=vcap)
                         for b in range(M,2*M) if mu(b) and gcd(b,a*d)==1)
                cols=defaultdict(float)
                for v in range(1,vcap+1):
                    if not mu(v) or gcd(v,a*d)>1:continue
                    mask=set(factors(q)+factors(a)+factors(v)+factors(d))
                    rho=6/pi**2*prod(p/(p+1) for p in mask)
                    R=prod(p for p in factors(q) if (a*v*d)%p)
                    cols['whole']+=mu(v)/v*rho*J/R
                    for t in sf(q):
                        if gcd(t,a*v*d)>1:continue
                        kappa=mu(v)/v*mu(t)*phi(t)/t
                        inner=sum(weight(v*t*s,d,r)/s for s in
                                  range((M+v*t-1)//(v*t),(2*M-1)//(v*t)+1)
                                  if mu(s) and all(s%p for p in mask))
                        if v*t*Z<=M:cols['short error']+=kappa*(inner-rho*J)
                        else:
                            cols['long discrete']+=kappa*inner
                            key=('boundary' if t*Z<=M else 'interior density' if t<=2*M else 'overshoot')
                            cols[key]-=kappa*rho*J
                assert abs(left-sum(cols.values()))<2e-8
                data[r,'direct']+=left*af
                for key,val in cols.items():data[r,key]+=val*af
    labels=['direct','whole','short error','long discrete','boundary','interior density','overshoot']
    for r in range(1,X+1):
        print(n,'r',r,[(k,round(data[r,k],4)) for k in labels])
    assert any(data[r,'long discrete'] for r in range(1,X+1))

if __name__=='__main__':run(1006)
```

</details>

<details>
<summary>double_complement.py</summary>

#### double_complement.py

```python
"""Double complement with two actual Möbius weights and a common sharp kernel."""
from collections import Counter
from math import cos, pi, gcd, log, prod
from functools import lru_cache
import sys
sys.path.insert(0, "attack/src")
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def run(n,a,c,r,v,g):
    M=iroot(n**3,5);X=n//(4*M);H=iroot(n**4,5);Z=4
    sieve=least_factors(max(n,10000))
    @lru_cache(None)
    def factors(x):
        out=[]
        while x>1:
            p=sieve[x];out.append(p)
            while x%p==0:x//=p
        return frozenset(out)
    def mu(x):
        s=factors(x);return (-1)**len(s) if prod(s)==x else 0
    def divisors(x):
        ds=[1]
        for p in factors(x):ds+= [p*j for j in ds]
        return ds
    def phi(x):return prod(p-1 for p in factors(x))
    def ram(i,q):return prod(p-1 if q%p==0 else -1 for p in factors(i))
    def rho(W):return (6/pi**2)*prod(p/(p+1) for p in W)
    def norm(p):return 1-1/(p+1)**2
    primes=[p for p in range(2,10001) if sieve[p]==p]
    corr=prod(norm(p) for p in primes)  # omitted tail in [1-1/10000,1]
    for p in (2,3,5,7):
        for mask1 in (False,True):
            for mask2 in (False,True):
                q2=p*p
                count=sum(x!=0 and y!=0 and (x%p!=0 or y%p!=0)
                          and (not mask1 or x%p!=0) and (not mask2 or y%p!=0)
                          for x in range(q2) for y in range(q2))
                local=(1-1/(p if mask1 else q2))*(1-1/(p if mask2 else q2))
                if not mask1 and not mask2:local*=norm(p)
                assert abs(local-count/(q2*q2))<1e-14
    @lru_cache(None)
    def K(b,d):
        Q=b*d
        return log(b)*log(d)*sum(2*cos(2*pi*h*(r-j)/Q)/Q
                                 for h in range(H//2+1,H+1) for j in range(1,X+1))
    pts=[(M+M*j/16,M/48*(1 if j in (0,16) else 2 if j%2==0 else 4)/(M+M*j/16)) for j in range(17)]
    @lru_cache(None)
    def integral(d):return sum(weight*K(x,d) for x,weight in pts)
    J2=sum(weight*integral(x) for x,weight in pts)
    q=abs(n-a*r);qc=abs(n-c*r)
    assert q and qc and gcd(v,g)==gcd(v,a)==gcd(g,c)==1
    raw=0.
    for b in range(M,2*M):
        if b%v or not mu(b) or gcd(b,a)>1:continue
        for d in range(M,2*M):
            if d%g or not mu(d) or gcd(d,b*c)>1:continue
            raw+=mu(b)*mu(d)*ram(b//v,q)*ram(d//g,qc)*K(b,d)/(b*d)
    sums=Counter()
    for t in divisors(q):
        if gcd(t,v*a)>1:continue
        for u in divisors(qc):
            if gcd(u,g*c)>1 or gcd(v*t,g*u)>1:continue
            A=factors(q)|factors(a)|factors(v)|factors(g)|factors(u)
            B=factors(qc)|factors(c)|factors(g)|factors(v)|factors(t)
            sd=[s for s in range((M+v*t-1)//(v*t),(2*M-1)//(v*t)+1) if mu(s) and not factors(s)&A]
            yd=[y for y in range((M+g*u-1)//(g*u),(2*M-1)//(g*u)+1) if mu(y) and not factors(y)&B]
            K11=sum(K(v*t*s,g*u*y)/(s*y) for s in sd for y in yd if gcd(s,y)==1)
            K10=sum(rho(B|factors(s))*integral(v*t*s)/s for s in sd)
            K01=sum(rho(A|factors(y))*integral(g*u*y)/y for y in yd)
            K00=J2*rho(A)*rho(B)*corr/prod(norm(p) for p in A|B)
            if sd and yd and v*t*Z>M and g*u*Z>M:
                small=frozenset((2,3,5,7,11))
                restricted=sum(K(v*t*s,g*u*y)/(s*y) for s in sd for y in yd
                               if not (factors(s)&factors(y)&small))
                restricted-=sum(rho(B|(factors(s)&small))*integral(v*t*s)/s for s in sd)
                restricted-=sum(rho(A|(factors(y)&small))*integral(g*u*y)/y for y in yd)
                restricted+=J2*rho(A)*rho(B)*prod(norm(p) for p in small-A-B)
                separated=0.
                for ell in divisors(2*3*5*7*11):
                    primes_ell=factors(ell)
                    sag=rho(A)*int(not (A&primes_ell))/prod(p+1 for p in primes_ell)
                    sbg=rho(B)*int(not (B&primes_ell))/prod(p+1 for p in primes_ell)
                    es=[s for s in sd if s%ell==0];ey=[y for y in yd if y%ell==0]
                    measure=sum(K(v*t*s,g*u*y)/(s*y) for s in es for y in ey)
                    measure-=sbg*sum(integral(v*t*s)/s for s in es)
                    measure-=sag*sum(integral(g*u*y)/y for y in ey)
                    separated+=mu(ell)*(measure+sag*sbg*J2)
                assert abs(restricted-separated)<1e-9
            w=mu(v)*mu(g)*mu(t)*mu(u)*phi(t)*phi(u)/(v*g*t*u)
            cat='small' if v*t*Z<=M or g*u*Z<=M else 'over' if max(t,u)>2*M else 'retained'
            sums[cat]+=w*(K11-K10-K01+K00)
            sums['b integral']+=w*K01;sums['d integral']+=w*K10;sums['both integrals']-=w*K00
    assert abs(raw-sum(sums.values()))<3e-10
    print(n,(a,c,r,v,g),'direct',round(raw,6),'retained double difference',round(sums['retained'],6),
          'remaining finite terms',round(sum(sums.values())-sums['retained'],6))

if __name__=='__main__':
    for args in [(66,70,1,1,1),(65,67,2,1,1),(65,73,2,2,3),(67,71,3,2,3)]:run(1006,*args)
```

</details>

<details>
<summary>window_patterns.py</summary>

#### window_patterns.py

```python
"""Check the exact small-pattern count and the prime-free window mark on both left types."""
from collections import Counter
from fractions import Fraction
from math import gcd, prod
import sys
sys.path.insert(0,"attack/src")
from check_rough_unit_rotations import arrays
from check_cofactor_switch_matching import least_factors


def run(n,D,Y,Z):
    least=least_factors(n)
    lam,kind,controls=arrays(n)
    window=[p for p in range(Y+1,Z+1) if least[p]==p and n%p]
    tiny=[p for p in range(2,Y+1) if least[p]==p and n%p]
    sizes=1<<len(window)
    def mask(v):return sum(1<<j for j,p in enumerate(window) if v%p==0)
    def factors(k,ps):return [p for j,p in enumerate(ps) if k>>j&1]
    counts={i:Counter() for i in [-1,1]}
    divisibility={i:Counter() for i in [-1,1]}
    for m,i in enumerate(kind):
        v=n-m
        if not i or not 2*D<v<n-1:continue
        if all(v%p for p in tiny):counts[i][mask(v)]+=1
        hits=[p for p in tiny+window if v%p==0]
        for j in range(1<<len(hits)):divisibility[i][prod(factors(j,hits))]+=1
    for k in range(sizes):
        chosen=factors(k,window);d=prod(chosen)
        left=tiny+[p for p in window if p not in chosen]
        for i in (-1,1):
            exact=sum((-1)**j.bit_count()*divisibility[i][d*prod(factors(j,left))]
                      for j in range(1<<len(left)))
            assert counts[i][k]==exact
    P0=prod(1-Fraction(1,p-1) for p in window)
    Ptilt=1-prod(1-Fraction(2,p-1) for p in window)
    ratios=[2*sum(x for k,x in counts[i].items() if k.bit_count()%2)/sum(counts[i].values()) for i in (1,-1)]
    assert all(mask(v)==0 for v in range(2*D+1,n-1) if least[v]==v)
    print(n,'pattern count',sizes,'frozen odd-mark ratios on prime,semiprime left',
          *[round(x,6) for x in ratios],'model',round(float(Ptilt),6),'empty-model',round(float(P0),6),
          'original controls',controls)
if __name__=='__main__':
    run(4096,16,5,17)
    run(65536,32,5,23)
```

</details>

<details>
<summary>positive_kernel.py</summary>

#### positive_kernel.py

```python
"""Check rational lower-bound constants and sample the sharp doubly centered positive box."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import pi, sin, log
import sys
sys.path.insert(0,'attack/src')
from check_parity_core_switch import iroot

p,A,C=F(61,100),F(3,25),F(18,25)
def lower(t,u):
    return 1-A/(t*u)**2-p*(t+u)/2+p*p*C*(1-A)*t*u/4
corners=[lower(F(t),F(u)) for t,u in product([1,2],repeat=2)]
assert min(corners)>F(7,1000)
print('lower bound at four corners',*[float(v) for v in corners])

def run(n):
    M=iroot(n**3,5);H=iroot(n**4,5);X=n//(4*M);low=H//2;K=2*(H-low)*X
    ts=[M,5*M//4,3*M//2,7*M//4,2*M-1]
    N=32
    pts=[(M+M*j/N,M/(3*N)*(1 if j in (0,N) else 4 if j%2 else 2)/(M+M*j/N)) for j in range(N+1)]
    for r in [X//2,3*X//5]:
        @lru_cache(None)
        def kernel(b,d):
            Q=b*d; total=0.
            for j in range(1,X+1):
                x=pi*(r-j)/Q
                total+=(sin((2*H+1)*x)-sin((2*low+1)*x))/sin(x) if x else 2*(H-low)
            return log(b)*log(d)*total/Q
        @lru_cache(None)
        def integ(t):return sum(w*kernel(t,y) for y,w in pts)
        full=sum(w*integ(y) for y,w in pts)
        vals=[(kernel(t,u)-.61*(integ(t)+integ(u))+.61**2*.72*full)*t*u/(K*log(M)**2)
              for t,u in product(ts,repeat=2)]
        print(n,r,'sampled conservative normalized minimum',round(min(vals),6))
        assert min(vals)>0
if __name__=='__main__':run(2**20)
```

</details>

<details>
<summary>prime_incidence.py</summary>

#### prime_incidence.py

```python
"""Both ordered orientations in the prime-divisor box of the doubly centered top shell."""
from functools import lru_cache
from math import gcd,prod,pi,log,sin,factorial
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def run(n):
    M=iroot(n**3,5);H=iroot(n**4,5);X=n//(4*M);low=H//2
    least=least_factors(max(n,10000)); primes=[p for p in range(2,10001) if least[p]==p]
    @lru_cache(None)
    def fac(x):
        out=set()
        while x>1:
            p=least[x];out.add(p)
            while x%p==0:x//=p
        return frozenset(out)
    def rho(W):return (6/pi**2)*prod(p/(p+1) for p in W)
    def corr(p):return 1-1/(p+1)**2
    C=prod(corr(p) for p in primes)
    bonds=[t for t in range((9*M+4)//5,2*M) if least[t]==t and n%t]
    nums=[0,0];totals=[0.,0.];probe_sq=0.
    small=frozenset((2,3,5,7))
    ell_list=[1]
    for p0 in small:ell_list += [p0*j for j in ell_list]
    h_mom=[sum((h/H)**(2*k) for h in range(low+1,H+1))/(H-low) for k in range(7)]
    for r in range((X+1)//2,3*X//5+1):
        entries=[]
        for t in bonds:
            a0=n*pow(r,-1,t)%t
            a=M+(a0-M)%t
            if a>=2*M or prod(fac(a))!=a:continue
            assert (n-a*r)%t==0 and gcd(a,t)==1
            entries.append((a,t,(-1)**len(fac(a))*log(a)*(1-1/t),fac(a)|fac(n-a*r)))
        @lru_cache(None)
        def K(b,d):
            den=b*d;value=0.
            for j in range(1,X+1):
                x=pi*(r-j)/den
                value+=(sin((2*H+1)*x)-sin((2*low+1)*x))/sin(x) if x else 2*(H-low)
            return log(b)*log(d)*value/den
        pts=[(M+M*j/16,M/48*(1 if j in (0,16) else 2 if j%2==0 else 4)/(M+M*j/16))
             for j in range(17)]
        @lru_cache(None)
        def integ(t):return sum(w*K(t,x) for x,w in pts)
        J=sum(w*integ(x) for x,w in pts)
        for a,t,aw,A in entries:
            for c,u,cw,B in entries:
                if t==u:continue
                mask1=A|{u};mask2=B|{t}
                r1=rho(mask1);r2=rho(mask2)
                joint=r1*r2*C/prod(corr(p) for p in mask1|mask2 if p<=10000)
                delta=K(t,u)-r2*integ(t)-r1*integ(u)+joint*J
                assert delta>0
                index=int(aw*cw<0)
                nums[index]+=1;totals[index]+=aw*cw*delta
        reduced_direct=0.
        for a,t,aw,A in entries:
            for c,u,cw,B in entries:
                joint=rho(A)*rho(B)*prod(corr(p) for p in small-A-B)
                reduced_direct+=aw*cw*(K(t,u)-rho(B)*integ(t)-rho(A)*integ(u)+joint*J)
        series=0.
        for k in range(7):
            Ak=(-1)**k/factorial(2*k)*h_mom[k]*sum((2*pi*H*(r-j)/M**2)**(2*k)
                                                      for j in range(1,X+1))/X
            def G(x):return log(x)/log(M)*(M/x)**(2*k+1)
            gint=sum(w*G(y) for y,w in pts)
            for ell in ell_list:
                ps=fac(ell);V=0.
                for a,t,aw,A in entries:
                    sigma=rho(A)*int(not (A&ps))/prod(p+1 for p in ps)
                    V+=aw*((G(t) if ell==1 else 0)-sigma*gint)
                series+=Ak*(-1)**len(ps)*V*V
                if ell==1 and k==0:probe_sq+=V*V
        series*=2*(H-low)*X*log(M)**2/M**2
        assert abs(series-reduced_direct)<1e-4+1e-8*abs(reduced_direct)
    print(n,'M,X',M,X,'same and mixed ordered counts',*nums,'signed components',
          *[round(v,3) for v in totals],'signed/absolute',round(sum(totals)/(totals[0]-totals[1]),6),'first probe square sum',round(probe_sq,3))

if __name__=='__main__':
    for n in [65536,1048576,960960]:run(n)
```

</details>

<details>
<summary>probe_vaughan.py</summary>

#### probe_vaughan.py

```python
"""Exact Vaughan coefficients and two enumerations of the first probe's Type I arithmetic lines."""
from collections import defaultdict
from functools import lru_cache
from math import gcd,log,pi,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot

def run(n,U,V):
    M=iroot(n**3,5);X=n//(4*M);T=(9*M+4)//5
    least=least_factors(n)
    @lru_cache(None)
    def factors(x):
        out=[]
        while x>1:
            p=least[x];out.append(p)
            while x%p==0:x//=p
        return out
    def mu(x):return (-1)**len(factors(x)) if prod(factors(x))==x else 0
    def lam(x):return log(factors(x)[0]) if len(factors(x))==1 else 0.
    weights={a:mu(a)*log(a) for a in range(M,2*M) if mu(a)}
    ai=defaultdict(float)
    for j in range(1,U+1):
        for b in range(2,V+1):ai[j*b]-=mu(j)*lam(b)
    def first(d,t):
        return (mu(d)*log(t//d) if d<=U else 0)+ai.get(d,0)
    def divs(t):
        ds=[1];w=t
        for p in factors(t):
            prev=ds.copy();e=p
            while w%p==0:ds.extend([e*j for j in prev]);e*=p;w//=p
        return ds
    table={}
    for t in range(T,2*M):
        I=sum(first(d,t) for d in divs(t) if d<=U*V)
        II=sum(lam(e)*sum(mu(d) for d in divs(t//e) if d>U) for e in divs(t) if e>V and t//e>U)
        assert abs(I+II-lam(t))<1e-10
        table[t]=(I,II)
    gint=(1+1/log(M))*(1-1/2)-log(2)/(2*log(M))
    norms=[0.]*4
    def factor(a,t,r):
        m=n-a*r
        rho=6/pi**2*prod(p/(p+1) for p in set(factors(a)+factors(m)))
        return weights[a]*(1-1/t)*(log(t)/log(M)*M/t-rho*gint)/log(t)
    for r in range((X+1)//2,3*X//5+1):
        sums=[0.]*4
        for t,(sI,sII) in table.items():
            g=gcd(t,r)
            if n%g:continue
            mod=t//g;res=n//g*pow(r//g,-1,mod)%mod
            for a in range(M+(res-M)%mod,2*M,mod):
                if a not in weights:continue
                coeff=factor(a,t,r);sums[0]+=coeff*sI;sums[1]+=coeff*sII;sums[2]+=coeff*lam(t)
                if least[t]==t and n%t:sums[3]+=coeff*log(t)
        independent=0.
        for d in range(1,U*V+1):
            for z in range(1,(n-M*r)//T+1):
                mod=d*z;g=gcd(r,mod)
                if n%g:continue
                mod//=g;res=n//g*pow(r//g,-1,mod)%mod
                for a in range(M+(res-M)%mod,2*M,mod):
                    if a not in weights:continue
                    t=(n-a*r)//z
                    if T<=t<2*M:independent+=factor(a,t,r)*first(d,t)
        assert abs(sums[0]-independent)<2e-7 and abs(sums[0]+sums[1]-sums[2])<2e-7
        for i,num in enumerate(sums):norms[i]+=num*num
    print(n,'U,V',U,V,'squared norms Type I,Type II,combined,original prime',*[round(x,4) for x in norms])

if __name__=='__main__':
    run(65536,2,2)
    run(1048576,2,2)
    run(960960,2,2)
```

</details>
