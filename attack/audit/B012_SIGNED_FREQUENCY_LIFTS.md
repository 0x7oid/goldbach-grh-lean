# Möbius cancellation when the denominator and frequency share factors

Issue 9 asks for a fixed positive saving in the signed rough sum with weight Λ(n−m). The calculation below cancels a family of actual terms in the separated cofactor dispersion. It uses the Möbius signs and keeps the logarithmic weights. The remaining frequencies have no uniform bound here. These are paper deductions and finite checks. [Issue 9](https://github.com/nisbenz/goldbach-grh-lean/issues/9) · [Wave 57](B012_W57_COFACTOR_CRT_PARSEVAL_BAND.md) · [Wave 64](B012_W64_DENOMINATOR_PAIRS.md)

## The frequency and the support

Put B=⌊n^(3/5)⌋, X=⌊n/(4B)⌋ and H=⌊n^(4/5)⌋. Take B≤a,b,c,d<2B, gcd(b,d)=gcd(a,b)=gcd(c,d)=1 and a≠c. Define Q=bd and r modulo Q by ar≡n modulo b and cr≡n modulo d. Use the actual common cofactor interval 1≤x≤X. It keeps ax,cx<n and both recovered right cofactors positive. For e(v)=exp(2πiv), each positive harmonic in H/2<h≤H contributes

    w(a)w(b)w(c)w(d) e(hr/Q) Q⁻¹ Σ_{j=1}^X e(−hj/Q),    w(s)=μ(s)log(s).

The negative harmonic is its conjugate. All identities below using a common frequency also hold with any common window in j. Further cutoffs depending on the lifted denominator would have to be preserved separately. The dispersion comparison scale here is B²X, up to constant factors. Its coefficient diagnostics replace μ on all four divisor coordinates by 1±λ. The issue's two countermodels on m have different definitions. The program also computes those exact ratios separately on the cube-root-rough coprime support with the same mass in the numerator and denominator. [Rough measure and prime-power endpoints](B012_BILINEAR_PARITY_ATTACK.md)

## An exact cancellation of sixteen signed terms

Replace (b,h) by (tu,tk), keeping a,c,d,u,k fixed. Assume gcd(a,tu)=gcd(c,d)=gcd(tu,d)=1. Every CRT solution reduces to the same residue modulo ud. Consequently h/Q=k/(ud) and hr/Q modulo one are common to all lifts. Only the factor μ(tu)log(tu)/t varies after removing factors independent of t.

The two lifts t=5,6 already leave less than 1/11 of their combined absolute mass when (u,30)=1 and μ(u)≠0. The ratio is |6log(5u)−5log(6u)| / (6log(5u)+5log(6u)). Each parity mask has support on at most one member. For instance take .25B≤u<.30B, .12H≤k<.15H, and squarefree, pairwise coprime u,a,c,d all coprime to 30. With a in [B,1.05B), c in [1.70B,1.75B), and d in [1.85B,1.95B) both tuples have determinant of order B² and gcd(ad,bc)=1.

For exact cancellation take E₁={10,14,11,13} and E₂={51,57,47,61}. Write Lᵢ=lcm(Eᵢ) and Tᵢ={Lᵢ/e : e∈Eᵢ}. Each Lᵢ is squarefree, and they are coprime. Since 10+14=11+13 and 51+57=47+61, with two semiprimes on the left and two primes on the right in each identity,

    Σ_{s∈Tᵢ} μ(s)/s = μ(Lᵢ)/Lᵢ Σ_{e∈Eᵢ} μ(e)e = 0.

Use all sixteen t=sv, s∈T₁ and v∈T₂. For squarefree u coprime to L₁L₂, expand log(usv)=log u+log s+log v. Each of the three sums contains one of the two zero factors. Thus

    Σ_{t∈T₁T₂} μ(ut) log(ut)/t = 0.

This cancels the complex coefficient before summing against any other phase. The two cofactor controls have nonnegative coefficients and share the same phase throughout. For outer coordinates with the relevant parity and a nonzero window factor their contributing terms add with no loss.

The smallest and largest t are 32,563,245 and 59,168,109. Their ratio is below 1.82. For example choose u∈[1.001B/min(t),1.01B/min(t)) and k∈[.51H/min(t),.53H/min(t)). All b and h stay strictly inside the prescribed intervals. Fixed windows 1.60B≤a<1.65B, B≤c<1.02B and 1.94B≤d<1.98B give |ad−bc|≫B². Require u,a,c,d to be squarefree, pairwise coprime and coprime to L₁L₂. These conditions have positive joint density in the fixed boxes as n grows. Sieve out primes through a fixed cutoff by CRT. The local factors at other primes are 1−O(1/p²), since an excluded event needs a square or two coordinates divisible by p. The tail beyond a cutoff Z costs O(B⁴/Z+B^(7/2)+B³log B) by summing over multiples. The boxes have fixed positive relative widths, including the very small u window. Taking Z sufficiently large establishes the assertion. The tuples are disjoint across choices of u,k since gcd(b,L₁L₂)=t determines the lift. They have positive asymptotic index density, with a small constant. Every chosen h shares a factor of at least 32,563,245 with b. This last restriction is essential.

## Primitive frequencies and reflection

If gcd(h,Q)=1 and Q>2B², keeping the same reduced rational frequency h/Q forces the denominator in [B²,4B²) to be Q. On a coprime partition Q=bd the outer Möbius sign is μ(Q) for all splits. Changing only the denominator and frequency as above therefore misses this sector.

A second attempt keeps Q fixed, sums both signs of every h in the shell, and combines equal CRT residues and reflected residues r and X+1−r. Write the resulting real kernel as K_Q(r). These two residues have exactly equal kernels. With prime b,d in [1.8B,2B) and b,d coprime to n, Q has only two allowed ordered partitions, which are transposes. At each residue r there is at most one a and one c for a given partition, since the interval has length B. For a reflected partner a′ the necessary relation modulo b is

    a′ = n a / ((X+1)a−n).

The possible pair a,a′ lies on a translated modular hyperbola. In fact putting v=n/(X+1) in the prime field gives (a−v)(a′−v)=v². For large n, X+1<b. The number of pairs with both entries in [B,2B) is B²/b+O(√b log²b), uniformly in v≠0. At least (6/π²−5/9−o(1))B squarefree a have no partner even before imposing a squarefree condition on a′. Here 6/π² is the usual squarefree density from inclusion-exclusion. [Chan and Shparlinski, equation (1)](https://www.impan.pl/shop/en/publication/transaction/download/product/83339)

There are ≫B² unmatched pairs (a,c) per such b,d after taking squarefree c and removing a=c, |ad−bc|≤n^(3/10), and gcd(ad,bc)>n^(1/10). Discard the O(B) pairs with either input equal to b or d. Then the last gcd equals gcd(a,c), and the upper tail costs O(B²/n^(1/10)+B log B) by counting multiples. Each a has O(1) c in the determinant cutoff. The map to r is injective for a fixed orientation. Thus a fixed positive fraction of the Q residues carries an unmatched coefficient of absolute size at least log⁴ B. Transposition duplicates its sign.

Even after summing h first, every subset of a fixed positive density of the Q residues has total |K_Q| at least a constant times X, uniformly for these Q. To see this, set m=⌊H/2⌋, ε=H−2m, θ=(r−(X+1)/2)/Q, z=exp(2πiθ) and f(h)=sin(πhX/Q)/(X sin(πh/Q)). Then (Q/X)K_Q=2 Re Σ f(h)z^h over m<h≤H. Away from z=1, two summations by parts give

    Σ f(h)z^h = (f(m+1) z^(m+1) − f(H) z^(H+1))/(1−z) + O(1/(H|1−z|²)).

Indeed f and its first two differences are O(1), O(1/H) and O(1/H²) by the smooth sinc formula on this range. Along any subsequence choose a further subsequence where HX/Q has a limit in [1/16,1/12] and ε is fixed. The endpoint values converge to positive constants A and D. Over uniform r, (z,z^m) tends to Haar measure on two circles. For any fixed nonzero integer frequency pair (j,k), Q does not divide j+km eventually because m→∞ and m/Q→0. The limiting real function for z≠1 is 2 Re[(A z v−D z^(ε+1)v²)/(1−z)]. For every such z it has only finitely many zeros in v because its first harmonic is nonzero. The normalized kernel therefore has arbitrarily little mass *in counting measure* in a sufficiently small neighborhood of zero, uniformly in the stated Q range. This proves the assertion on positive-density subsets.

The prime number theorem gives ≫B²/log²B eligible pairs of prime denominators, excluding the O(1) primes of this size dividing n. Consequently, after summing the full shell in h and combining all pairs at each fixed Q and folded r, taking absolute values costs at least a constant times B²X log²B on the genuine four-logarithm weights. This is a lower bound for that triangle inequality only. It proves no lower bound for the signed dispersion and gives no upper bound on B/U.

## Numerical checks

Run the following from the repository root.

```sh
python3 attack/src/check_cofactor_folded_band.py
python3 attack/src/check_cofactor_folded_band.py --lifts
python3 attack/src/check_cofactor_folded_band.py --exact-lifts
```

The full enumeration uses both orientations, both signs of h and the determinant and gcd cutoffs above. At n=1000 the full shell's termwise absolute cost, its cost after merging by Q and reflection, and its cost after pooling equal folded integer distances across Q were respectively 38.03297, 32.13269 and 3.24636 times B²X for the genuine coefficients. The signed value was 0.13070 times B²X. The direct rough B/U values at that target were −0.50256, +1 and −1. The finite cofactor value and this separate detector ratio do not establish a uniform implication.

The two-lift computation samples 500 eligible pairs per target at n=32768, 100000, 262144 and 1048576. The retained absolute-mass fractions ranged from 0.07728 to 0.08054 for μ and equalled one for each nonzero control total. The sixteen-lift test uses exact rational phase arguments and exact rational coefficients of each log prime, for four choices of u and both all-prime and all-semiprime outer coordinates. It samples constructed groups at large n, without enumerating those full targets.

## A switch at primitive frequencies

A different switch preserves the full modulus and CRT residue while changing a Möbius sign. It therefore also works when gcd(h,Q)=1. Take primes p,s with p≡1 and s≡−1 modulo 30 such that a=7s−22p is prime. Put u=11p. Take a prime v≡1 modulo 30 and c≡11 modulo 30. Use either a prime c or c=13 times a prime. Keep all the underlying primes distinct. Compare the following tuples in the order of the four divisor variables.

    (a, 5u, c, 6v)     and     (7s, 6u, c, 5v).

They have Q=30uv. Modulo u the first input is the same since 7s=a+2u. Modulo v the input c is unchanged. Modulo 5, a and c are both 1. Modulo 6, 7s and c are both 5. Thus the CRT residue r is identical for every n, including targets that are not units. The Möbius products have opposite signs. All four logarithms equal log B+O(1) on the box, so the absolute residual is O(1/log B) of the two individual absolute contributions, uniformly in h. On the original tuple a,5u,6v have odd parity, while on the switched tuple 7s,6u,5v have even parity. Prime c activates the first tuple in the minus control. Semiprime c activates the second in the plus control. In each case the active control retains its entire mass.

For the count take .23B≤u<.25B, .26B≤v<.28B, 1.08B≤a<1.14B and 1.80B≤c<1.82B. Both tuples have gcd(ad,bc)=1 and determinant of order B², using the variables of the corresponding tuple. There are ≫B²/log³B choices for (p,s) by the complexity-one prime linear forms theorem on the two-dimensional polygon. After substituting p=30i+1, s=30j−1, the three forms p,s,7s−22p have distinct linear directions. At 2,3,5 all three residues are units. At any other prime, three lines of zeros cannot cover the affine plane. The polygon has positive scaled area. The usual prime-power errors are negligible. The prime number theorem in fixed residue classes gives ≫B/log B independent choices for each of c and v. For c=13r take r≡17 modulo 30. Deleting coincidences of prime factors loses O(B³) quadruples. The switch is injective on both sides, distinguished by the divisor 5 or 6 in the second position. Thus the construction applies to ≫B⁴/log⁵B pairs of tuples. A positive proportion of the shell is coprime to 30uv, since the count of multiples of the fixed primes has its usual density and the remaining primes p and v grow with B. This count uses an external theorem and has no kernel verdict. [Green and Tao, *Linear equations in primes*](https://annals.math.princeton.edu/2010/171-3/p08)

Run `python3 attack/src/check_cofactor_folded_band.py --primitive-switch`. At B=49,999, 99,999, 199,999 and 399,999 it reconstructed the identical CRT residues for 60 pairs per box. The retained fractions of the coefficient masses were 0.01581, 0.01542, 0.01427 and 0.01365. Both nonempty parity control totals retained exactly one. The count is a lower bound for this particular family. Neither this logarithmic gain nor the sixteen-term identity estimates the full dispersion.

## The remaining pair of prime denominators

For b prime in J=[1.8B,2B), b∤n, and 1≤x≤X, n−ax is positive and less than B² for large n. It admits at most one prime divisor in J. Let L(x) sum μ(a)log a times the logarithm of that prime over B≤a<2B, with zero weight when the prime is absent. This combines the original multiplicities across prime denominators at an actual cofactor x. Squaring L includes the diagonal and does not impose the determinant or gcd cuts. For the two controls hold the prime denominator fixed and change only μ(a) to 1±λ(a).

One can remove the principal character exactly. Its value independent of x is

    C(w) = Σ_{p∈J, p∤n} log(p)/(p−1) [Σ_{B≤a<2B} w(a)log a − w(p)log p].

Classical prime number theorem bounds for the summatory Möbius function give C(μ)=o(B). For the two masks the leading value is asymptotic to log(10/9) B log B by the prime number theorem, partial summation and the vanishing mean of λ. The large principal term in the controls accounts for part of their apparent separation.

At n=1,048,576, exact agreement of prime-divisor sieving and modular-inverse enumeration gave 2,801 occupied (a,x) positions. The three values of ΣₓL(x)²/(B²X) were 0.008460, 0.802056 and 0.686098. After subtracting the exact C(w) they were 0.008248, 0.05420 and 0.05546. The genuinely signed off-diagonal was negative on this target and positive on two of the other seven. A fixed favorable sign is unavailable as a general inference from these tests. [Reproducible prime-row test](../src/check_cofactor_prime_partner.py)

To prove an upper bound in this prime sector one must still control the nonprincipal characters jointly with the target phases, including the residues outside the physical interval in the sharp band. An estimate for these eight targets, or for the constant mode alone, gives no such bound. The issue's full one-sided Λ inequality remains open.
