# Issue 9. Small composite witnesses and prime pairs at a fixed cofactor

The target is still B=S−P≤(1−c)(S+P) with a fixed c>0 on every required even target. The original unit input m has 1<m<n and P⁻(m)^3>n; both sums give it Λ(n−m) once. The strict theorem is unproved. The following are paper estimates for two of the remaining sums, followed by finite checks. The prime character estimates below assume Dirichlet ERH. [Exact support and preceding cofactor comparison](B012_ADAPTIVE_COFACTOR_GRIDS.md)

## The full distribution of small composite witnesses

Consider the two-semiprime sector of the terminal comparison. After the fixed collar cuts the tags d,q are distinct primes between n^η and n^(1/2−γ), and the other two entries on a line da+qb=n exceed √n in the fixed relative bulk. Use a fixed wheel W containing the primes through w≥2. In an admissible unit cell let N be the number of slots, F and G the numbers with first and second terminal argument prime respectively, and J₀ the number with both prime. Freeze the positive physical weight to w_dq=(2log d/log n)(2log q/log n) as in the preceding comparison, with vanishing normalized error. Put J=Σw_dq J₀, T=Σw_dq FG/N, and H=𝔖(n)n/log² n. Both J and T are O(H) with constants independent of w: the former by the two-form upper sieve on the raw line, the latter by the preceding marginal evaluation with its bounded local multiplier. In this section J is the semiprime joint count with these scalar weights. All sums keep both orientations and the true multiplicities.

Let Z=log n and log z=exp(√log Z). Keep the full prime powers at all w<p≤z with p∤n in each of the two composite witnesses; write small(a) for the resulting positive integer, also defined when a is prime. The other primes through z either divide n or W and are absent at all unit slots. Divide each fixed physical bulk interval into K equal subintervals, where K=⌊n^κ⌋ for a sufficiently small positive κ depending on the tag gaps. Write u(i) for the bin of slot i. Define two nonnegative tables on (l,h₁,h₂), with l=u(j)−u(i) mod K. In the favorable table count each ordered pair with a_i,b_i prime, assigning (h₁,h₂)=(small(a_j),small(b_j)). In the adverse table require a_i,b_j prime and assign (small(a_j),small(b_i)). Every occurrence gets w_dq/N. Call the tables Fv and Ad. Including all labels makes their exact masses J and T. For h₁,h₂>1 they give precisely the favorable and adverse pairs with explicit composite witnesses. Equal slots cancel in the difference.

At every active prime define a one-input probability law θ_p by θ_p(0)=1−1/(p−1), θ_p(j)=p^(−j) for j≥1. Take its independent product θ on the small-part integers. Define D=∏_{w<p≤z,p∤n}(1−1/(p−1)^2). Under Dirichlet ERH the estimates in the sum of absolute discrepancies over *all* l,h₁,h₂ are

    Fv(l,h₁,h₂) = (J/K) θ(h₁)θ(h₂) 1_{(h₁,h₂)=1}/D + error,
    Ad(l,h₁,h₂) = (T/K) θ(h₁)θ(h₂) + error,                          (1)
    Σ |error| = o_w(H) in each line.

The ratio in the first line has an exact local explanation. On a raw unit slot at an active prime the two zero classes are distinct. The probabilities of (0,0), (j,0) and (0,j) in valuations are 1−2/p, (1−1/p)p^(−j) and (1−1/p)p^(−j). Both valuations positive is impossible. On the single-prime list the opposing variable has the distribution of a linear form when its other leg is a unit. Its valuation law is θ_p. Dividing the product θ_p⊗θ_p by 1−1/(p−1)^2 gives exactly the three raw probabilities on the allowed support. This computation applies to capped valuations as well. The total variation distance between the two full probability laws is exactly 1−D. Thus the adverse mass on shared small primes is (1−D)T+o_w(H), and the favorable mass there is zero. On coprime labels the normalized local shapes coincide.

Here are details for transferring these laws to the observed prime and unit lists. In each cell and physical bin, true a-prime slots with e|b have da≡n mod e, for e built from the active primes. The condition is independent of the true opposing tag q since q>z. Intersect the old wheel cell with this one extra class modulo e. In the complete additive large-sieve estimate (4) of the marginal comparison use modulus We in place of W and retain the appropriate classes. The underlying prime cofactor list remains common as the tags vary. The aggregate absolute error for replacing by its cofactor totals in those classes, divided by n, is at most log^C n times (We n^(−2γ)+n^(−η))^(1/2), per tag dyadic box and bin. The additive estimate uses only coprimality of the wheel to the tags and applies to arbitrary wheel residues. Only the prime-valued leg itself has to occupy a unit class modulo We. [Additive large sieve and varying class multiplicities](B012_OPPOSITE_MIDPOINTS.md#marginal-counts-with-the-largest-prime-fixed-on-each-side)

In the resulting single-class scalar count under Dirichlet ERH the cofactor primes up to O(n/d) have error O(√(n/d)log^C n) in each class of We, even on a subinterval. Removing the prime divisors of n adds O(log n). The total over d,q and old wheel cells, after division by q, is O_w(n^(3/4+o(1))) per e and bin since Σ_{d≤√n}d^(−1/2)≪n^(1/4) and the reciprocal q sum is bounded on the compact range. The prime density on the selected class has precisely the extra factor 1/φ(e) relative to e=1. This argument needs the error only on the selected refined class, including when the opposite cofactor is nonunit modulo e. Raw slot counts for e₁|a,e₂|b follow directly by CRT and the unit mask. They vanish for shared active prime divisors; otherwise there is one class modulo e₁e₂ on the line and error O(τ(n)) per cell and bin. The number of tag pairs is O(n^(1−2γ)); the original wheel stays fixed.

For completeness take a small positive b₀ and cut the required small parts at n^b₀. Given an exact small part h on a single-prime list impose h|b and sieve b/h at the active primes. The local density for divisibility by e is 1/φ(e) before conditioning on h; after h|b the local continuation at p|h is 1/p. On the raw double list first require h₁|a,h₂|b, then sieve (a/h₁)(b/h₂) in dimension at most two. The roots at primes not dividing h₁h₂ are distinct and the forced prime in either h has one remaining zero class. These give exactly the two product laws above. Apply upper and lower fundamental-lemma weights of level n^b₀. The local approximation error is smaller than every inverse log power because log z=o((log n)^ε) for every fixed ε>0. For the raw count assign each sieve prime to one of the at most two roots, counting ≤2^ω(e) CRT systems. For each system, powers already in h₁,h₂ raise the respective modulus when testing residual divisibility. The number of all choices of h₁,h₂,e and K bins, with these factors, is at most n^(3b₀+κ+o(1)). All error exponents above save a fixed power after choosing b₀ and κ sufficiently small compared with γ,η. The main probabilities above the small-part cutoff are O(exp(−b₀ log n/log z)) by the Euler moment of h^(1/log z), which is O(1) for each marginal by partial summation. The actual tail follows by subtracting the nonnegative retained counts from the total estimated at modulus one. This gives aggregate absolute errors o(n/log^A n) for any fixed A in the small-part and bin counts compared with their scalar models. Here the scalar prime mass on each interval retains its logarithmic integral. [Fundamental lemma and prime estimates](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Within a fixed bulk interval the scalar prime mass in each equal bin differs relatively by O(1/log n) from 1/K of its full value since log(a)=log(n/d)+O(1) there. The analogous raw-slot proportion is 1/K, up to the unit-count errors. To obtain (1), the favorable table multiplies each actual J₀(u) by the raw small-part counts in bin u+l and divides by N. Keep J₀(u) as observed; summing over u gives J. The adverse table multiplies the two single-list marginals in bins u,u+l. Errors in either marginal before the relative O(1/log n) replacement can be charged at most once in the absolute sum since the opposite counts sum to at most N. The full scalar counts are also bounded by O(N), by the polynomial slot length, the fixed wheel and the factor 1/log n in the prime densities. The relative replacement costs O(T/log n)+o(H). These facts give (1) including the cyclic lag and the full vector of small powers. Cyclic bins ensure that no varying edge factor multiplies the unknown J₀(u). Ordinary unwrapped bins instead retain that known edge weight. One may use the separate (u,v) formulas before summing if physical edges are needed.

Thus fixing the whole two-witness vector on these scales, or selecting a set of the cyclic offsets in (1), only recovers the same unknown ratio J/T and the specified local factor. It cannot supply the one-sided bound for the total of the four terminal sectors. In a replay with n=1048576, W=6, small primes 5 and 7, and four bins, the observed shared-witness fraction was .08636 against the local .08854. The four signed lag totals were −9.5362, −9.8778, −10.3935, −9.9854. At n=120120 neither 5 nor 7 is active. The full prime powers and both original parity controls were used.

## Keeping the entire right cofactor in the dense prime rows

On the preceding balanced probe let M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, X/2≤r≤3X/5, M≤a<2M, and 9M/5≤t<2M a true prime with (t,n)=1. The equation is ra+tz=n. The row V_r sums μ(a) times the bounded physical mark times log M. As before it may contain the density ρ(a(n−ra)) and fixed smooth endpoint weights. Each t has at most one a. Discard (r,n)>X^.1 at o(M²X) cost in the row energy, using |V_r|≪M and the divisor bound. Set g=(r,n), R=r/g, N=n/g, z=gv. Then

    R a + v t = N,        (R,N)=(R,v)=1,       v≍R.

There are O(1) v's in each class mod R. The Dirichlet ERH prime estimate from the preceding row comparison can be applied in the sum of absolute errors over these v, not just in their signed sum. For example for a≡c mod d, put s=(N−Rc,Rd). Require (v,Rd)=s and t≡((N−Rc)/s)(v/s)⁻¹ mod Q, with Q=Rd/s. In the ranges used here t>Rd, so t is a unit. As v/s varies, the classes have bounded multiplicity because its interval length is O(R/s)≤O(Q). Orthogonality gives sum of squared class errors O(M log^C n) at modulus Q for a full prime interval under ERH. Cauchy bounds the absolute sum over v by O(√(M(R/s+1))log^C n). A physical cut on the product vt may be separated by Perron before Cauchy, using the same uniform hybrid character estimate. Thus an arbitrary bounded weight of the full v may accompany the per-row short divisor test. The following argument also keeps a short interval for t and localizes the unproved signed pairs. [Earlier per-row estimate and full sign](B012_SMALL_PRIME_COUNT_MODES.md#the-positive-prime-measure-within-one-row-and-the-actual-row-square)

Put Z₁=log M, L=log log M, y=exp(L²), B=exp(L⁴) and S=exp(L⁶). These are asymptotic choices, with S=M^o(1). Partition the prime t interval into geometric intervals of log width δ=RS/M with one common origin per row. A translate of the partition may be selected separately for each r. On the allowed bulk its t-length is comparable to RS, so a fixed v has O(S) raw candidates per interval. In a cell (v,j) let D_vj be the log-M mass of all true hits before applying left signs or bounded marks. On squarefree a define h as its entire part on primes ≤y and k=a/h. Let E_vj and O_vj be the sums of (log M)·mark·μ(h) on respectively even and odd Ω(k). The actual μ-signed mass is exactly E_vj−O_vj. Under Dirichlet ERH one can choose the origins so that, uniformly on the retained rows,

    Σ_{v,j} |E_vj+O_vj| = o(M).                                       (2)

The much shorter y and the interval averaging matter here. There is no free choice of a row-specific physical cutoff at every prime.

### The interval estimate

For a modulus Q≤n^C and a log interval I_j with length Δ_j in the t variable, average over an origin uniform in [0,δ). For all j meeting a fixed bounded multiplicative range around M one has

    E_origin Σ_j Σ_{c mod Q}* |Σ_{t prime in I_j, t≡c mod Q} log t
                                      −Δ_j/φ(Q)|² ≪ M log^C₁ n.         (3)

Here 1/M≤δ≤.1 and C₁ is absolute for the fixed polynomial modulus range. One proof uses the explicit formula under Dirichlet ERH. For a primitive character subtract the principal contribution and difference the formula between x and exp(δ)x in x≍M. The nontrivial zeros have coefficients ((exp(δ))^(1/2+iγ)−1)/(1/2+iγ), bounded by O(min(δ,1/(1+|γ|))). In log x on a bounded interval a smooth positive majorant and Fourier decay bound the integral of the squared zero sum by a constant times the sum, over unit ordinate intervals, of the squared sums of coefficient moduli in those intervals. The number of zeros in each is O(log(2Q(2+|γ|))). Summation gives O(δ log²(2QM)) when δ≥1/M, before the factor x in the square. This also proves convergence of the zero sum in local mean square; one may first truncate the explicit formula and then use this bound on the tails. Its elementary terms in the difference have size O(log^C(2QM)); the constant term cancels and a possible term from a zero at zero contributes O(δ). For imprimitive characters, the removed prime powers of the conductor factors cost O(log Q log M) pointwise. For the prime rather than prime-power sum, at each exponent ≥2 the powers at x≍M are separated by ≫√M. The pointwise cost is O((1+δ√M)log² M), whose square is O(Mδ log^C M). Orthogonality averages these bounds over characters. Integrating in dx/x and dividing by δ is exactly the mean over translated partitions, giving (3). [Explicit formula and zeros of Dirichlet L-functions](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Each selected residue for a divisibility test may therefore be counted with an aggregate absolute error O(M log^C n/√S) over v and j, in origin mean, by Cauchy on O((1/δ)R) entries and their bounded multiplicity per interval. The desired estimates only use exp(O(L⁴)) tests, including all subcases below; this leaves an error smaller than M/log^A M for every fixed A. Take an origin with no larger combined positive discrepancy than the mean. The physical a and t endpoints cut at most O(1) intervals per v; those intervals can be discarded in their entirety at cost O(R S log M)=o(M) per row, by counting raw progressions of t. Smooth weights vary by o(1) across a cell since both relative widths are O(RS/M). The factor log M/log t in replacing log t by the row normalization is also smooth. Excluding t|n costs O(log^C n) overall on the true row, since each such t has at most one physical a; in the modular count before physical clipping the class multiplicity bound gives at most O(1) occurrences per tested modulus for each of those t.

### Small signs conditional on every retained cell

Drop v with ℓ=(v,N)>exp(L³). Brun–Titchmarsh gives log-M mass O(M/φ(R)) per v in its true unit class mod R. The count of these v is ≪R exp(−L²)L^C, by summing 1/d for the divisors d|N above exp(L³) and tilting by d^(1/L). The full Euler product Σ_{d|N}d^(−1+1/L) is O(L^C), by splitting at (log n)^4 and using log N≤log n. Thus the cost is o(M) even after the bound R/φ(R)≪L. At a fixed remaining ℓ write v=ℓv′, N=ℓN′, a=ℓA since (ℓ,R)=1. Now (N′,v′)=1 and R A + v′ t=N′.

For s|A, the model at this v,j has mass Δ_j/φ(R) times the following local density: zero if (s,N′v′)>1, and φ(R)/φ(Rs) otherwise. In the allowed case the single class for t mod Rs follows by inversion of v′. The multiplicity over v′ remains bounded per fixed ℓ,s; summing ℓ≤exp(L³) is within the discrepancy budget. These local densities define independent valuations on A. They are zero at primes dividing N′v′, geometric with divisibility probabilities p^(−i) at p|R, and have divisibility probabilities 1/φ(p^i) at the other primes. Primes here are small compared with t. In particular at p∤RN′v′ the probabilities of valuations i≥1 are p^(−i), as in the physical single lists.

To transfer the full distribution of A_{≤y}, count its exact values b≤B by imposing b|A and sifting A/b at primes through y at level B. The local continuation density at p|b is 1/p. A forced zero class of probability one at 2 can be imposed separately, by the difference of the counts with and without one more factor 2. The other tests have dimension at most one uniformly. Upper and lower fundamental-lemma weights give a relative error tending to zero on the nonempty model classes, because log B/log y=L². The number of choices, even before weighting, is at most B² exp(L³), within (3). In each model the moment of (A_{≤y})^(1/log y) is O(1): use the geometric divisibility bounds ≤1/φ(p^i) and Σ_{p≤y}log p/p=O(log y). The tail above B is O(exp(−L²)) in model probability. Subtract the retained positive counts from the total at s=1 to handle the actual tail. Summed over v,j, the total modeled mass is O(M) since v lies in O(1) whole periods of unit classes mod R. This gives o(M) total absolute error in the array of all small-part probabilities multiplied by their cell masses.

Square factors p²|a with p>y cost at most O((M/y+√M)log M) per row, since every actual a has at most one admissible prime divisor t of n−ra. The density ρ(a(n−ra)) may be trimmed on a to primes through Z₁⁶ with uniform error O(log n/Z₁⁶). At fixed v the factors of z are fixed and t∤a, t>z. Thus apart from a smooth factor of t the trimmed density reads only the known ℓ and small part of A. The sign and the squarefree condition at primes dividing ℓ are retained. On the other primes Z₁⁶<p≤y with p∤RNv, the signed model expectation contributed by μ(p^ord(A)) is 1−1/(p−1)−1/p. Its product in absolute value is O((L^C/log² y)) if one uses crude exclusions. More precisely the ordinary product without exclusions on this interval is O((log(Z₁⁶)/log y)^2). Excluding primes of RNv *above Z₁⁶* changes it by a factor 1+o(1), since their reciprocal sum is O(log n/Z₁⁶). Therefore it is O(L^(−2)). All other signed local factors have absolute value at most one, with any fixed bounded density scalar outside. This proves (2), including the actual optional density. It holds after arbitrary bounded multiplication of the cell totals by a function of r,v,j.

### A short mixed-pair estimate that would suffice

Take the ratio of a cell term by D_vj to be zero in an empty cell. Since |E_vj|+|O_vj|≪D_vj, (2) implies Σ|E_vj+O_vj|²/D_vj=o(M) per row. Weighted Cauchy on the actual cells and Σ D_vj≪M show that the following one-sided estimate is sufficient for Σ_r |V_r|²=o(M²X):

    liminf (MX)^(−1) Re Σ_{r,v,j} E_vj conj(O_vj)/D_vj ≥ 0.          (4)

Indeed |E−O|²=|E+O|²−4 Re(E conj(O)). The limsup of the same mixed sum divided by MX is already at most zero by this identity. This criterion strengthens the original dense-row task; the physical #9 inequality still requires its own pointwise estimate. No two-prime correlation for a fixed short shift is being used.

Each pair remaining in (4) has opposite parity of its number of factors above y, so the two hits are distinct. Write them (a,t) and (A,T), still with their actual small signs and endpoint marks. Then

    T=t+Rh,        A=a−vh,        aT−At=hN,       0<|h|≪S.           (5)

Given g,h,t,T the candidate R=(T−t)/h and the unique a in the physical interval from Ra≡N mod t recover the pair when all the cuts hold. If a pair has multiple such admissible labels their actual contributions remain. The determinant is a subpolynomial multiple of n/g. The size of the determinant alone gives no saving with the local normalization D_vj.

There is a useful absolute deletion on these small shifts. Discard cells whose D_vj is less than a sufficiently small constant times RS/φ(R). Their total mass is o(M) by (3) at modulus R on the full intervals and the endpoint deletion; the same holds for their mixed contribution in absolute value. On the other cells, after summing r, the absolute contribution at each fixed h is

    ≪ (MX/S) ∏_{p|h, p>2} (p−1)/(p−2) + o(MX/S)·∏_{p|h,p>2}(p−1)/(p−2).

For this bound fix g|n and a retained R≍X/g with (R,n/g)=1. Count t and t+Rh both prime in an interval of size O(M) by the two-form upper sieve, giving O(M/Z₁²) times the binary local product over primes of Rh (an odd difference gives no large primes). Each t has at most one a and v. Pay the two actual prime marks and divide by the lower cell mass. The factor φ(R)/R cancels the local product from R up to a bounded product of 1+O(1/p²). Summing R uses O((X/g)φ(n/g)/(n/g)+τ(n/g)) by direct unit counting; Σ_{g|n}φ(n/g)/n=1 and Σ_{g|n}τ(n/g)=n^o(1). This proves the bound uniformly in the retained h. The square of the displayed h product has bounded mean by its absolutely convergent divisor-density product. Any o(S) selected shifts can thus be removed at o(MX) cost. The range |h|≤εS costs O(εMX)+o(MX) for fixed ε>0 by the ordinary first mean. The remaining estimate is signed and concerns a dense set of positive and negative h of subpolynomial size.

The interval experiment below uses finite additive t blocks of width RH and several origins, so that the geometry in (5) is checked on the actual hits. Its denominator is the observed mass of squarefree marked hits, a finite diagnostic choice; the proof uses the log-M mass of all hits before the marks. On 1048576 the independent enumeration agrees on 167 squarefree hits. With H=32, y=7 and origin zero there are 79 mixed pairs at 22 distinct signed shifts. The signed mixed statistic was +.261871 and the calibration statistic was 31.968095. Shifting the origin by 19 changed the mixed statistic to +.130719. These values check the determinant and algebra and do not establish (2) or (4) at their asymptotic parameters.

## Replays

Run each block from the repository root with Python 3. The two original rough-unit parity controls are tested separately from the auxiliary prime rows.

### witness.py

```python
"""Full small-part labels, actual multiplicities, and cyclic bulk-bin lags."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd,log,prod
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def local(p,k):
    Q=p**k
    def val(x):
        j=0
        while j<k and x%p==0:j+=1;x//=p
        return j
    raw=Counter();unit=Counter()
    for x in range(Q):
        a=val(x);b=val((1-x)%Q)
        raw[a,b]+=1
        if b==0:unit[a]+=1
    th={a:Fraction(v,sum(unit.values())) for a,v in unit.items()}
    D=1-Fraction(1,(p-1)**2)
    for i,j in product(th,repeat=2):
        assert Fraction(raw[i,j],Q)==(0 if min(i,j)>0 else th[i]*th[j]/D)
    return D


def run(n,W,z,J,exact=False):
    least=least_factors(n)
    lo=n//4;hi=n-lo;L=hi-lo+1
    ps=[p for p in range(2,z+1) if least[p]==p and gcd(p,n*W)==1]
    D=prod(1-1/(p-1)**2 for p in ps);P=prod(ps)
    def small(x):
        a=1
        for p in ps:
            while x%p==0:a*=p;x//=p
        return a
    smalls=[1]+[small(a) for a in range(1,n+1)]
    tags=[p for p in range(max(11,z+1),min(48,int(n**.5)//5)) if least[p]==p and n%p and W%p]
    fav=Counter();adv=Counter();dd=Counter();joint=indep=0.;wc=Counter()
    for d,q in product(tags,repeat=2):
        if d==q:continue
        m0=d*(n*pow(d,-1,q)%q)
        cells=defaultdict(list)
        for m in range(lo+(m0-lo)%(d*q),hi+1,d*q):
            if gcd(m,n)>1 or gcd(m*(n-m),W)>1:continue
            a=m//d;b=(n-m)//q
            assert a>z and b>z
            cells[m%W].append(((m-lo)*J//L,smalls[a],smalls[b],least[a]==a,least[b]==b))
        w=4*log(d)*log(q)/log(n)**2
        for slots in cells.values():
            N=len(slots);total=Counter();both=Counter();left=Counter();right=Counter()
            for i,A,B,f,g in slots:
                total[i,A,B]+=1
                if f and g:both[i]+=1
                if f:left[i,B]+=1
                if g:right[i,A]+=1
            joint+=w*sum(both.values());indep+=w*sum(left.values())*sum(right.values())/N
            for i,v in both.items():
                for (j,A,B),cnt in total.items():fav[(j-i)%J,A,B]+=w*v*cnt/N
            for (i,B),v in left.items():
                for (j,A),cnt in right.items():adv[(j-i)%J,A,B]+=w*v*cnt/N
            if exact:
                for i,A,B,f,g in slots:
                    for j,C,E,F,G in slots:
                        if f and g:dd['+', (j-i)%J,C,E]+=w/N
                        if f and G:dd['-', (j-i)%J,C,B]+=w/N
    assert abs(sum(fav.values())-joint)<1.e-7 and abs(sum(adv.values())-indep)<1.e-7
    assert all(gcd(a,b)==1 for lag,a,b in fav)
    if exact:
        for flag,table in (('+',fav),('-',adv)):
            assert all(abs(dd[flag,*k]-v)<1.e-7 for k,v in table.items())
            assert abs(sum(v for k,v in dd.items() if k[0]==flag)-sum(table.values()))<1.e-7
    bad=sum(v for (i,a,b),v in adv.items() if gcd(a,b)>1)
    print(n,"prime witnesses",ps,"joint/product",round(joint,5),round(indep,5),
          "shared small prime in adverse, predicted fraction",round(bad/indep,5),round(1-D,5))
    print("lag residuals",*[round(sum(v for (j,a,b),v in fav.items() if j==i)-
                                   sum(v for (j,a,b),v in adv.items() if j==i),4) for i in range(J)])
    assert arrays(n)[2]==[1.,-1.]
for p in (3,5,7,11,13):local(p,3)
for n in (65536,120120,262144,1048576):run(n,6,7,4,n==65536)
```

### shift.py

```python
"""One-to-one reconstruction of prime hits and mixed pairs at fixed r and z."""
from collections import Counter,defaultdict
from fractions import Fraction
from math import gcd,log,pi,prod
from sys import path
path.insert(0,"attack/src")
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays


def run(n,y,H,offset):
    M=int(n**.6)
    while (M+1)**5<=n**3:M+=1
    while M**5>n**3:M-=1
    X=n//(4*M);sp=least_factors(3*M)
    def fs(x):
        ps=[]
        while x>1:p=sp[x];ps.append(p);x//=p
        return ps
    primes=[t for t in range((9*M+4)//5,2*M) if sp[t]==t and n%t]
    original=local=cal=mixed=0.
    mixed_n=0;dets=Counter();ncells=0;check_total=0
    for r in range((X+1)//2,3*X//5+1):
        g=gcd(n,r);R=r//g;N=n//g
        by=defaultdict(list);seen=set()
        for t in primes:
            a=M+(n*pow(r,-1,t)-M)%t
            if a>=2*M:continue
            v=(N-R*a)//t
            assert R*a+v*t==N and gcd(v,R)==1
            ff=fs(a)
            if len(set(ff))<len(ff):continue
            hsign=(-1)**sum(p<=y for p in ff);big=sum(p>y for p in ff)%2
            w=6/pi**2*prod(p/(p+1) for p in set(ff)|set(fs(v*g))|{t})
            key=(v,(t+offset)//(R*H))
            by[key].append((t,a,hsign,big,w))
            seen.add((a,t));check_total+=1
        # Enumerate the equation independently with the progression modulus R.
        back=set()
        for v in range(1,(N-1)//max(primes[0] if primes else 1,1)+1):
            if gcd(v,R)!=1:continue
            t0=N*pow(v,-1,R)%R if R>1 else 0
            for t in range((9*M+4)//5+(t0-(9*M+4)//5)%R,2*M,R):
                if sp[t]!=t or n%t==0:continue
                a=(N-v*t)//R
                if M<=a<2*M and len(set(fs(a)))==len(fs(a)):back.add((a,t))
        assert back==seen
        row=sum(w*s*(-1)**b for hits in by.values() for t,a,s,b,w in hits)
        original+=row*row
        for (v,j),hits in by.items():
            ncells+=1;mass=sum(x[4] for x in hits)
            E=sum(w*s for t,a,s,b,w in hits if b==0)
            O=sum(w*s for t,a,s,b,w in hits if b==1)
            local+=(E-O)**2/mass;cal+=(E+O)**2/mass;mixed+=E*O/mass
            direct=0.
            for t,a,s,sg,w in hits:
                if sg:continue
                for T,A,S,SG,W in hits:
                    if not SG:continue
                    h=(T-t)//R
                    assert 0<abs(h)<H and A==a-v*h and a*T-A*t==h*N
                    direct+=w*W*s*S/mass;mixed_n+=1;dets[h]+=1
            assert abs(direct-E*O/mass)<1.e-8
    assert abs(local-cal+4*mixed)<1.e-8
    if n<=1200000:assert arrays(n)[2]==[1.,-1.]
    print(n,y,H,"hits/cells/mixed",check_total,ncells,mixed_n,"row square, local energy, calibration, mixed",
          *[round(x,6) for x in (original,local,cal,mixed)],"distinct signed shifts",len(dets))
for args in ((65536,7,32,0),(1048576,7,32,0),(1048576,7,32,19),(1051058,7,64,11),(16777216,13,64,31)):
    run(*args)
```
