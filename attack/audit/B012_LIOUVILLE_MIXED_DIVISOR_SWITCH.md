# B-012 — switch the mixed square-root error to prime and Möbius sums

Keep the complete reduced-numerator blocks with `M≤q≤2M`,
`M≍sqrt(N)`, and common `|β|≤c/M²`. Let `P_q(a,β)` be the
prime Fourier sum with negative exponential convention. Its
principal model is `μ(q)V(β)/φ(q)`, where `V` is the continuous
prime model for the same frozen interval. The prime inputs are
in `[γN^(1/3),N+2H]` with fixed positive `γ≤1` and
`H=ceil((log N)^8)`. Take `t=N+O(H)` even.
[Square-root blocks and their errors](B012_LIOUVILLE_PRODUCT_CONDUCTORS.md)

The mixed term is the product of one principal model and
one progression error. This report gives an exact expansion,
an unconditional removal of the small progression moduli by
Bombieri–Vinogradov, and removal of the residual model under
explicit ERH. The large-divisor prime sum and the double
progression error remain open.

## Complete the numerator and switch the divisor

Write

```text
Δ_d(t,β) = Σ_{p≡t mod d} e(−pβ) − 1_{(d,t)=1} V(β)/φ(d)
```

with the stated prime cutoffs. For squarefree `q`, one has

```text
Σ_{d|q,(d,t)=1} d μ(q/d)/φ(d) = μ(q)c_q(t)/φ(q).
```

Both sides factor over the primes dividing `q`. At a prime
dividing `t`, the factor is `−1`; otherwise it is `1/(p−1)`.
Expanding the Ramanujan sum in the numerator completion therefore
gives the exact mixed contribution, apart from its common factor
`2V(β)e(tβ)`, as

```text
Σ_{M≤q≤2M} μ(q)/φ(q) Σ_{d|q} d μ(q/d) Δ_d(t,β).
```

Put `k=q/d`. Since only squarefree `q` contributes, the two
Möbius factors give `μ(d) μ²(k)` on coprime pairs, and
`φ(q)=φ(d)φ(k)`. Thus the exact switched expression is

```text
Σ_{M≤dk≤2M,(d,k)=1} μ(d) μ²(k) d/(φ(d)φ(k)) · Δ_d(t,β).
```

Lean checks the finite signed Möbius identity with arbitrary
integer divisor weights. The paper identity applies term by
term to the complex progression weights as well.

## Uniform control of the small divisors

Write `L=log N`. If `(d,t)>1`, every actual prime counted in
`Δ_d` divides `t`. A bound by `O(L)` for each such class and
`Σ_{q≍M} σ₁(q)/φ(q)≪M L^C` gives a power saving after
integration, since `|V|≪N/L` and the detuning interval has
length `O(1/N)`. The divisor sum bound follows, for instance,
from `σ₁(q)/φ(q)≤τ(q)q/φ(q)` and the ordinary divisor mean.

Fix `A>0` and take `D=sqrt(N)/L^B` with `B` sufficiently
large for Bombieri–Vinogradov. The coefficient on any `d≤D`,
before its error, is at most

```text
(d/φ(d)) Σ_{M/d≤k≤2M/d} 1/φ(k) ≪ log log N.
```

The reciprocal sum over the dyadic interval is bounded:
expand `k/φ(k)` as `Σ_{l|k} μ²(l)/φ(l)` and sum the
multiples. The sum of maximal prime progression errors over
`d≤D`, in the prime-counting formulation of
Bombieri–Vinogradov, is `O_A(N/L^A)` with (B) adjusted for
the desired exponent. The short exponential twist costs a
bounded factor by partial summation, since `N|β|=O(1)`.
Multiplication by `V` and integration preserves arbitrary
logarithmic saving after enlarging the input exponent.
The estimate is uniform at each nearby target and can absorb
the polylogarithmic total variation of the signed window.
[Bombieri–Vinogradov theorem](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Vinogradov_theorem)

## The residual arithmetic model is negligible under ERH

For `d>D` the quotient `k` is at most `2M/D≪L^B`.
Fix (k) and write `K=kt`. The subtracted model on the
coprime divisors has (d)-weight

```text
μ(d) d/φ(d)^2 · 1_{(d,K)=1}.
```

Set `g(d)=μ(d)(d/φ(d))²1_{(d,K)=1}`.
Its Dirichlet series is `ζ(s)^(-1)` times an Euler correction.
At primes not dividing `K` the correction is

```text
[1−(p/(p−1))² p^(−s)] / [1−p^(−s)],
```

and at primes dividing `K` it is `(1−p^(−s))^(-1)`.
The auxiliary coefficients are absolutely summable with weight
`d^(-3/4)`, with norm `O_ε(K^ε)` uniformly in (K).
The first product is absolutely convergent because its
local absolute errors are `O(p^(-7/4))`. For the second,
split at a fixed large prime and use
`Σ_{p|K} log p≤log K` to bound the remaining product by
an arbitrarily small power of `K`.

Under ordinary RH, contained in the explicit ERH assumption,
the Mertens sum is `O(x^(3/4))`. Convolve with the auxiliary
coefficients to obtain `Σ_{d≤x}g(d)=O_ε(x^(3/4)K^ε)`.
Partial summation gives
`Σ_{d∈I}g(d)/d=O_ε(D^(-1/4)K^ε)` for the interval
`I=(D,∞)∩[M/k,2M/k]`. The short quotient sum and
the integral involving `V²` preserve the resulting power
saving. This removes the residual model; ERH supplies no
corresponding bound here for the prime records.
[RH and the Mertens sum](https://en.wikipedia.org/wiki/Mertens_function)

## Remaining signed prime sum

For the remaining bits write `p=t-dr`. The divisor (d) is
odd because (t) is even and ((d,t)=1). The prime (p) is
odd and therefore (r) is odd. Also `r≥1`: an admissible
`p>t` would have `0<p−t=O(H)<d`, and `p=t` is impossible.
One is left with the actual sum

```text
Σ_{k≤2M/D} μ²(k)/φ(k)
  Σ_{d>D, M≤dk≤2M, (d,kt)=1} μ(d) d/φ(d)
    Σ_{r≥1, t−dr in the frozen prime interval}
       1_{t−dr prime} e(−(t−dr)β).
```

A sufficient bound for the mixed contribution would be
`o(N/L)` for the difference between this sum at the center and its
signed window average, with the target phases retained and
uniformly over the detuning. Even the
(k=1) term involves the signed Möbius weight on a divisor
of size about `sqrt(N)` with a prime on the affine complement.
Neither the progression estimate below `D` nor the
cancellation of the arithmetic model yields this bound.
The independent double-error estimate at the fixed target
also remains open.

A finite check compared the numerator formula with the switched
divisor expression at three targets and two detunings, using
actual primes through 4096 and moduli from 64 to 128.

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleMixedMobius)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleMixedMobius.lean \
  attack/audit/B012_LIOUVILLE_MIXED_MOBIUS.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  --statement-import Mathlib.Tactic.Ring
```

Strict checker run `25d6089a565940ebb5c9e8a8a3030c3e` accepted the exact finite identity.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `da5ba03cc2bb4562af0dd9a96607e2cb`.
