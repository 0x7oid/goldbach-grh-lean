# Wave 48. Bilinear cancellation after the reciprocal phase loses modulus

Let q range in (D,2D], let the other divisor have length E, and let H be comparable to DE/n. Consider an actual convolution component with two independent factors u,v in intervals of lengths comparable to U,V, with UV comparable to E. At D=E comparable to n^(3/5), with U,V at least a constant times n^(1/5), the portion with 1≤|h|≤CH and gcd(q,nh)≥n^(2/15+δ) contributes o(n) for every fixed δ>0. This holds for bounded product weights, or with each bound enlarged by n^o(1). The deduction below uses two finite inequalities proved in Lean. It addresses factored components of the coprime W38 sum. The primitive full-conductor portion remains open.

## Incidence and cancellation on the reduced modulus

Fix a positive frequency h and put g=gcd(q,nh), s=q/g, c=nh/g. For (uv,q)=1 the phase e(nh(uv)⁻¹/q) equals e(c u⁻¹v⁻¹/s), with (c,s)=1. Here each inverse is taken modulo the relevant denominator. On a dyadic range G≤g<2G, we can encode q by a divisor g of nh and an integer s≤2D/G. Thus at most τ(nh)floor(2D/G) moduli occur. This count is the first part of the Lean theorem.

Group the two sets of coefficients in the residues x=c u⁻¹ and y=v⁻¹ modulo s. The masks for coprimality with q factor between u and v. Call the grouped coefficients A(x),B(y). Parseval and Cauchy–Schwarz bound the square of the bilinear sum by s (Σ|A|²)(Σ|B|²). The second part of the Lean theorem proves this inequality for the actual standard additive character on every positive cyclic modulus, including s=1. There are at most 1+U/s terms in each first bucket and at most 1+V/s in each second bucket, when the integer intervals have lengths U,V. Applying Cauchy–Schwarz inside the buckets shows the local sum is at most a constant times

    E sqrt(s/E + 1/U + 1/V + 1/s).

The same argument allows an independent divisor-bound weight on each factor. In particular, a third short factor can be convolved into either factor, provided the resulting coefficient is bounded by n^o(1). We do not replace μ(uv) by μ(u)μ(v). A Heath-Brown component must supply an actual convolution. A product cutoff E<uv≤2E, if needed, costs O(log n): order v in its interval, expand the interval selected by u by finite Fourier inversion on the v-index, and use the uniform bound min(1,O(1/min(j,V−j))) on each normalized interval coefficient. This leaves separated weights for each frequency j.

## Size of the excluded part

Sum the local bound over h≤CH and the counted q, multiply by n/(DE), and divide by n. Up to a factor n^o(1), the resulting bound on a gcd block is

    H/G · sqrt(D/(GE) + 1/U + 1/V + G/D).

At the balanced corner H is comparable to n^(1/5). Writing G=n^γ, the first term after taking the square root has exponent 1/5−3γ/2. The terms from U,V have exponents at most 1/10−γ. The last has exponent −1/10−γ/2. Thus γ≥2/15+δ gives a power saving in every block, including the endpoint s=1 by its small incidence. Dyadic summation costs O(log n). The factor q of the original weight can carry any n^o(1)-bounded coefficient, including another convolution of this size. This power calculation is a paper deduction. [Recorded finite theorem](W48_REDUCED_KLOOSTERMAN.statement)

For the sharp W38 count, put m=uv and use j=(first summand)/m as the variable in the progression. Its nonzero Fourier coefficient is q⁻¹Σ_{0≤j<ceil(n/m)} e(−hj/q). Replacing this by the integral from 0 to n/m, with the same normalization, costs O((1+|h|n/(mq))/q), by the bound on the derivative and the endpoint. Summed for |h|≤CH it costs O(n^o(1) HE), which is o(n) at the corner. The integral equals (n/(mq)) times the integral of e(−znh/(mq)) over 0≤z≤1. Its absolutely convergent exponential series separates h,q,u,v. After normalizing their dyadic magnitudes the coefficients have summable majorants of the form C₁ʲ/j!. The bilinear bound therefore applies to the true kernel on the specified frequency and gcd ranges. Frequencies above CH and noncoprime original divisor pairs are outside this argument.

## Numerical tests

Run `python3 attack/src/check_reduced_kloosterman.py`. It checks each original phase against its reduced phase, reconstructs the grouped bilinear sum independently, and tests the exact squared-energy inequality. It compares μ, 1+λ and 1−λ both on m=uv without factorization and on separate u,v factors. At n=2020, D=64, U=7, V=10, H=4 and G≥6 there were 51 retained (h,q) pairs. The three magnitudes for the whole m weight were 23.7261, 40.8804 and 502.4851. For factored weights they were 6.9048, 15.4100 and 741.0614. These diagnostics use unit frequency coefficients and omit logarithms. The bound treats the models uniformly and supplies no parity distinction on this portion.

## Local verification

The declaration matched the recorded type. The pinned `lake env lean Goldbach/ReducedKloosterman.lean` check exited zero. A separate import and `#print axioms Goldbach.ReducedKloosterman` returned [propext, Classical.choice, Quot.sound]. The token scan passed in run `7fe5bf15455044709d259b10a629367f`. The strict verdict is recorded below.

## Strict project verdict

Run `c7fdaeefc1d74578b1f8a9004d335925` accepted the recorded finite theorem. The source digest is `b45c89aee05ceeb06717ba42d3d00dad2a616e9826bc81f85e66a5ebf2269d96`.

```text
ACCEPTED (check): Goldbach.ReducedKloosterman; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 9 constants of [Goldbach.ReducedKloosterman]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/ReducedKloosterman.lean attack/audit/W48_REDUCED_KLOOSTERMAN.statement --statement-import Init --statement-import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar --statement-import Mathlib.NumberTheory.Divisors --statement-import Mathlib.Algebra.Order.BigOperators.Ring.Finset --statement-import Mathlib.Tactic.Ring
```
