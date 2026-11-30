# B-012 — a signed short window retaining the target's small rational frequencies

Fix a large even target `N`. Set `L=log N`, `H=ceil(L^8)`,
`Q=floor(sqrt(L)/(log L)^2)` and `R=floor(L)`. Write `c_q` for a Ramanujan sum.
Use the real signed weights and the corresponding Fourier multiplier

```text
w_h = H^(-1) Σ_{q≤Q} c_q(h),     1≤h≤H
K(α) = Σ_{h=1}^H w_h e(2hα).
```

The weights act on the even totals `N+2h` and do not use the center.
The aim is to retain the small-denominator main term at `N` while
keeping all shifts of polylogarithmic size. The interpolation is
unconditional. The application to the genuine Liouville counts below is
a paper deduction under explicit Dirichlet ERH.

## Short Fourier interpolation

Let `F_Q` consist of all reduced rational nodes modulo one with
denominator at most `Q`. Define `D_H(θ)=H^(-1)Σ_{h=1}^H e(hθ)`.
Expanding the Ramanujan sums gives

```text
K(α) = Σ_{v in F_Q} D_H(2α−v).
```

The geometric sum is bounded by `min(1,1/(2H||θ||))` away from
zero. For a rational `u` of reduced denominator at most `R`,
an unmatched (v) is at circular distance at least `1/(RQ)` from
`u`. The other nodes in each direction from a nearest node are
spaced at least `1/Q²` apart. Summing the inverse distances gives

```text
|Σ_{v in F_Q} D_H(u−v) − 1_{u in F_Q}|
  ≪ (RQ + Q² log(2Q))/H.
```

Lean checks the underlying finite unit-circle inequality after the
matching node is removed. The distance and harmonic sum estimates
then give the formula above. At a matched node the error simplifies
to `O(Q² log(2Q)/H)`. In particular `Σ w_h=1+o(1)`.

For the squared weight norm, expand the square of
`Σ_{v in F_Q} e(−hv)` and use the same matched-node bound for each
row. This gives `Σ|w_h|²≪Q²/H` and hence `Σ|w_h|≪Q`. The coefficients
are real by reflection of the nodes. The permission to use signed
weights matters. Exact value one at every rational of denominator
up to `Q), for a positive window of mass one, would force the support
to consist of multiples of their least common multiple.

## Positive arithmetic main term under ERH

Write `S_R(t)=Σ_{q≤R} μ²(q)c_q(t)/φ(q)²`. The Fourier multiplier at
`a/q` keeps that term precisely when `q/gcd(q,2)≤Q), up to the small
interpolation error. For squarefree `q` and even `N`, the odd part
`d` has `c_{2d}(N)=c_d(N)` and `φ(2d)=φ(d)`. Since `R≥2Q` for large
`N`, the surviving main term is

```text
Σ_{h=1}^H w_h S_R(N+2h)
  = 2 Σ_{d≤Q, d odd} μ²(d)c_d(N)/φ(d)² + o(1).
```

Indeed the interpolation error is bounded by
`O((RQ + Q² log(2Q)) log(2R)/H)`, using
`Σ_{q≤R}1/φ(q)≪log(2R)`. The retained sum is uniformly positive.
Split each odd squarefree `d` into `ab` with `a|N` and `(b,N)=1).
The outer coefficients are positive and include the term `a=1`.
Each inner sum is at least

```text
1 − Σ_{b>1, b odd} μ²(b)/φ(b)²
  = 2 − ∏_{p>2}(1+1/(p−1)²)
  ≥ 2 − exp(π²/24) > 0.
```

For the actual prime counts, freeze the left cutoff at `N^(1/3)`.
The local-window mean square in the preceding audit gives a normalized
root-mean-square error
`O((L³/sqrt(H) + L⁵/H + (log L)²/L)^(1/2))` on the window, for the
ordered count with prime left entry and Mangoldt right entry. Its
main term is `I(t)S_R(t)`, with `I(t)=∫_{N^(1/3)}^t du/log u`.
By Cauchy, using `Σ|w_h|²≪Q²/H`, the signed average of the error
is `o(N/L)`, since `Q log L/sqrt(L)→0`. In the main term one can replace `I(t)` by `N/L`:
the relative error is `O(1/L+H/N)` and
`|S_R(t)|≪log(2R)`.
[Local Fourier mean square and truncated model](B012_ROUGH_LOCAL_WINDOWS.md)

Fix a positive `γ≤1` and instead count the ordered negative-sign
Liouville pairs `F(t)` on which both summands have all prime factors
at least `z=γ N^(1/3)`. Divide the weighted prime count by `L` and
discard proper prime powers. The log weight differs from `L` by
`O(log L)` when the right prime is at least `N/L^6`. Those below that
endpoint contribute at most `N/L^6` terms. The dimension-two upper
sieve gives `O(N log L/L²)` prime pairs at each nearby total.
Changing either small-factor cutoff by `O(N^(1/3))) costs at most
that many possible summands. The composite-bearing terms cost
`O_γ(N log L/L^4)` by the near-cube-root upper bound. All these errors,
multiplied by `Σ|w_h|≪Q`, are `o(N/L²)`. Consequently

```text
Σ_{h=1}^H w_h F(N+2h)
  = (N/L²) [2 Σ_{d≤Q, d odd} μ²(d)c_d(N)/φ(d)² + o(1)]
  ≫ N/L²
```

under Dirichlet ERH, uniformly for sufficiently large even `N).
[Near-cube-root bound for composite-bearing pairs](B012_LIOUVILLE_NEAR_CUBE.md)

## What remains at the center

Use the same filtered sequence `b) with support up to `N+2H` at
the center and nearby targets, and its Fourier transform `B` with
the negative exponential convention. The exact transfer is

```text
F(N) − Σ_h w_h F(N+2h)
  = ∫ e(Nα)(1−K(α)) B(α)^2 dα.
```

On the standard narrow major arcs with `q/gcd(q,2)≤Q`, the
interpolation makes this contribution negligible. The change in
`K` away from the rational by `β` costs `O(QH|β|)`, which is
negligible for polylogarithmic widths over `N`. The diagonal energy
of `B` is `O(N/L)`. The remaining signed integral still needs a
one-sided estimate. The positive window mean alone permits an
exception at the center, and B-012 remains open.
[Absolute transfer cost on the filtered support](B012_LIOUVILLE_SHIFT_ENERGY.md)

At `Q=10,H=2048,R=32`, direct rational summation and independent
Fourier expansion agree on the weighted truncated series at
`N=16384,18000,30030`. The weight mass is exactly `2031/2048`.
The largest node errors on the matched and unmatched tested
denominators are below 0.020 and 0.060, respectively.

## Reproduce the Lean interpolation bound

```sh
(cd attack/lean && lake build Goldbach.LiouvilleRationalKernel)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleRationalKernel.lean \
  attack/audit/B012_LIOUVILLE_RATIONAL_KERNEL.statement \
  --statement-import Mathlib.Algebra.Field.GeomSum \
  --statement-import Mathlib.Analysis.Complex.Norm \
  --statement-import Mathlib.Tactic.NormNum
```

Strict checker run `381ae35b20654eef8c7ccaf1ef230679` accepted the exact finite interpolation bound.
Axioms `propext`, `Classical.choice`, and `Quot.sound`.
Desk submission `1846255c10e542118dbd586f12f222b2`.
