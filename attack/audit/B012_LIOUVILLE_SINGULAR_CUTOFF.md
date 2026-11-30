# B-012 — one-sided control of the full major-arc transfer

The signed Ramanujan window on nearby even totals preserves the
small rational frequencies of the target. This note estimates the
contribution from **all** conventional major arcs, including the
denominators beyond the window cutoff. The arithmetic and major-arc
estimates below are paper deductions. The positive window lower
bound imported from the previous note uses explicit Dirichlet ERH.
[The center-free signed window](B012_LIOUVILLE_RATIONAL_KERNEL.md)

## Uniform comparison of odd singular-series truncations

Let `n` be a positive even integer. Write

```text
S_T^odd(n) = Σ_{q≤T, q odd} μ²(q)c_q(n)/φ(q)²
W_n       = ∏_{p|n, p odd} (1+1/(p−1)).
```

Give each squarefree odd divisor `d|n` the weight `1/φ(d)`, and divide
by `W_n` to obtain a probability law for a random divisor `D`. Its
prime choices are independent with inclusion probability `1/p).
For an interval `I=(x,y]` with `1<x<y`, expand
`log d=Σ_{p|d} log p` and remove each marked `p` from `d`. The finite
marked-divisor equality is the statement checked in Lean. Dropping the
condition that the remaining divisor omit `p` gives

```text
E[1_{D in I} log D] ≤ E[Σ_{x/D<p≤y/D} log(p)/(p−1)]
                    ≪ 1+log(y/x).
```

The last inequality is uniform in the scale of the interval by
partial summation and Chebyshev's bound for `Σ_{p≤u}log p`. It follows
that `Pr(x<D≤y)≪(1+log(y/x))/log x`.

Split an odd squarefree denominator as `q=db` with `d|n` and
`(b,n)=1`. The local Ramanujan factors give

```text
S_T^odd(n) = Σ_{d|rad(n), d odd, d≤T} A_n(T/d)/φ(d),
A_n(U)     = Σ_{b≤U, b odd, (b,n)=1} μ(b)/φ(b)².
```

The absolutely convergent sum has
`|A_n(U)−A_n(∞)|≪U^(-1/2)` uniformly, since
`Σ b^(1/2)/φ(b)²` is finite. Also
`A_n(∞)=∏_{p>2, p∤n}(1−1/(p−1)²)` is bounded away from zero.
After dividing the accumulated error by `W_n`, the contribution
from `D≤sqrt(T)` is `O(T^(-1/4))`. Above `sqrt(T)`, split into
dyadic intervals `(T/2^(j+1),T/2^j]`. The probability of each clipped
interval is `O(1/log T)` by the marked-divisor bound, and the error
weight is at most `O(2^(-j/2))`. Therefore, uniformly in `n`,

```text
S_T^odd(n) = W_n A_n(∞) Pr(D≤T) + O(W_n/log T).
```

In particular `S_V^odd(n)−S_U^odd(n)≥−O(W_n/log U)` for
`V≥U≥3`. Exact monotonicity is false. For `n=16384`, the odd
sum falls from 1 at cutoff 1 to 3/4 at cutoff 3.

For the choice `Q≈sqrt(log n)/(log log n)^2` in the short window,
`S_Q^odd(n)≫W_n`. To see this, put `Y=Q^ε` with small absolute
`ε>0`. The probability of choosing no prime above `Y` is bounded
below by an absolute positive constant. Mertens' product between
`Y` and `log n` gives a lower bound of order `log Y/log log n`,
and the sum of reciprocals of prime divisors of `n` above `log n`
is `O(1/log log n)`. Conditional on omitting these primes above `Y`,
the expected log of the remaining divisor is `O(log Y)`. For
small enough `ε` this is at most `(log Q)/2`, so at least half
the conditional mass lies below `Q`. The error `O(W_n/log Q)`
is then small relative to the retained main term.

## The short window averages the singular series at all cutoffs

Keep the weights `w_h=H^(-1)Σ_{s≤Q}c_s(h)`, `1≤h≤H`, with even
shifts `2h`, from the preceding report. For odd `q`, the full
period average of `c_s(h)c_q(n+2h)` is zero unless `s=q), when it
is `c_q(n)). In the Fourier expansion the condition is
`a/s+2b/q=0 mod 1` with both fractions reduced. Because `q` is
odd, the second fraction still has reduced denominator `q`.

For a length-`H` window, expand both Ramanujan sums by
`c_q(t)=Σ_{d|q,d|t}d μ(q/d)`. Each joint pair of congruences has
either no solution or one residue class modulo the least common
multiple of the periods. Its average differs from the full-period
density by at most `1/H`. The error for fixed `s,q` is therefore
at most `σ₁(s)σ₁(q)/H`. Sum over `s≤Q`, using
`Σ_{s≤Q}σ₁(s)≤Q²`. For squarefree `q), one has
`Σ_{q≤T} μ²(q)σ₁(q)/φ(q)²≪log(2T)`. For example,
`μ²(q)σ₁(q)/φ(q)²` is bounded by
`q^(-1)∏_{p|q}(1+O(1/p))`, whose partial sums have that bound
by expansion of the product into divisor weights.

For even `t`, use `c_{2d}(t)=c_d(t)` and `φ(2d)=φ(d)` for
odd squarefree `d`. Writing `S_T(t)` for the truncation including
even denominators, the result is

```text
Σ_h w_h S_T(n+2h)
  = 2 S_Q^odd(n) + O(Q² log(2T)/H),    T≥2Q.
```

With `T=n²`, this gives the same formula for the full singular
series up to an additional `o(1)` in the parameter range of the
preceding report. To bound the discarded tail, split `q=db`
as before and use `d≤t≤2n` and the absolute tail
`Σ_{b>n²/d} μ²(b)/φ(b)²≪(n²/d)^(-1/2)`. Then multiply by the
window's absolute weight sum `O(Q)).

For a finite replay, at `n=30030,Q=7,H=1536,T=96` the weighted
truncation is approximately 3.811055 and the retained term is
`23/6`. Exact rational enumeration independently verified the
full-period identity for odd `q≤31` and `s≤7`.

## Application to the signed transfer

Write `L=log n`, `H=ceil(L^8)`, and take `Q` as above. Freeze the cutoff
`z=γ n^(1/3)` with fixed positive `γ≤1`, and let `B` be the Fourier
transform of the one-variable indicator of negative
Liouville sign and prime factors at least `z`, supported up to
`n+2H`. Use the same indicator on both arguments and at all nearby totals. For `T=L^C` with
fixed `C>1`, take major arcs of width `T/n` about reduced
fractions of denominator at most `T`.

On these arcs Siegel–Walfisz and partial summation approximate the
prime part of `B` by `μ(q)V(β)/φ(q)`, where
`V(β)=∫_z^(n+2H)e(−βu)du/log u`. Choose arbitrarily large
logarithmic savings in the progression estimate before summing over
the polylogarithmic number of arcs. The major-arc prime energy is
`O(n log L/L²)`. The triprime part has total energy
`O_γ(n/L³)`. Cauchy and the multiplier bound `|1−K|≪Q` give
`o(n/L²)` for the error from replacing `B²` by its prime square
on these arcs, since `Q sqrt(log L/L)→0).
[Energy estimates with the filtered support](B012_LIOUVILLE_SHIFT_ENERGY.md)

The integral of `e(tβ)V(β)^2` is `n/L²+O(n log L/L³)`
for all `t=n+2h` in question, from the continuous convolution
and the negligible endpoints. Restriction to `|β|≤T/n` costs
`O(n/(T L²))`, from the bound
`|V(β)|≪(n/L)min(1,1/(n|β|))`.
Summing the reduced numerators keeps their total Ramanujan factor.
Using `|S_T(t)|≪log L` and the absolute weight sum `O(Q)`
on the small main-term and endpoint errors gives

```text
∫_{major arcs} e(nα)(1−K(α)) B(α)^2 dα
 = (n/L²)[S_T(n)−2 S_Q^odd(n)] + o(n/L²)
 ≥ −O(W_n n/(L² log Q)) + o(n/L²).
```

The last inequality uses `S_T(n)=S_T^odd(n)+S_{T/2}^odd(n)`
and the one-sided comparison at both cutoffs. Thus, with the signed
baseline under ERH of size `W_n n/L²`, all these major arcs together
cost a vanishing fraction on the negative side. It remains to
control the signed integral on the true minor arcs at the fixed
target. This result does not supply that estimate.

## Power-sized prime major arcs under ERH

One can also move the signed error onto the prime sequence before
splitting the circle. At the center and each shifted total, the
composite-bearing count is `O_γ(n log L/L⁴)`. Its contribution to the
**entire** centered signed difference is `O_γ((1+Q)n log L/L⁴)`, which
is negligible. Thus large major arcs can be calculated on the prime
square without separately bounding composite energy on those arcs.
[Composite-bearing bound](B012_LIOUVILLE_NEAR_CUBE.md)

For any fixed `0<κ<1/2`, put `T=n^κ` and take disjoint arcs
`|α−a/q|≤T/(qn)` for each reduced `a/q` with `q≤T`. On the
prime sequence the ERH character estimate and additive-twist estimate
from the rough major-arc analysis give the same principal term
`μ(q)V(β)/φ(q)` and a root-mean-square error over reduced `a` of
`O_ε(n^(1/2+ε) sqrt(1+n|β|))`. Nonunit prime inputs come only from
prime divisors of `q` and add at most `O(log n)`. With
`u=n|β|`, summing the squared errors costs
`O_ε(n^(2ε) T² log(2T))`; the two cross terms cost
`O_ε(n^(1/2+ε)T)`. These are negligible even after multiplication
by the window's absolute weight sum. The estimates here are the
prime-only use of the preceding ERH major-arc argument.
[ERH character and additive-twist estimate](B012_ROUGH_MAJOR_ARCS.md)

For each nearby total `t`, the coherent part keeps the Ramanujan
sum at modulus `q`. Extending the beta integral to the line has cost
`O(n q/(T L²))` before the Ramanujan coefficient. The summed error
is negligible using, for any fixed `0<σ<1`,

```text
Σ_q μ²(q)|c_q(t)| q^σ/φ(q)²
  ≤ (Σ_{d|rad(t)} d^σ/φ(d)) (Σ_b μ²(b)b^σ/φ(b)²)
  ≪_ε n^ε.
```

The same moment controls the omitted conductor tail. This yields the
full singular series on the power-sized major arcs. Applying the
center-free average identity and the one-sided cutoff comparison above
leaves at most a vanishing negative fraction of the window baseline
on these arcs as well. The outstanding estimate is the signed prime
transfer off the power-sized major arcs, with both the target phase
and the window multiplier intact.

## Reproduce the exact finite check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleDivisorToggle)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleDivisorToggle.lean \
  attack/audit/B012_LIOUVILLE_DIVISOR_TOGGLE.statement \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.Data.Finset.Powerset \
  --statement-import Mathlib.Tactic.Ring
```

Strict checker run `bbc8a872c3514a5b927fe77e3391dde1` accepted the exact finite identity.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `9a2ea0d222474ae99cde7fecce75355e`.
