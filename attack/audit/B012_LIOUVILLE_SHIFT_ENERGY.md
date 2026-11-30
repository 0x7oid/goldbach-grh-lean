# B-012 — the absolute cost of transferring a short-window lower bound

The short-window analysis gives lower bounds on a set of nearby even
totals under explicit hypotheses. The question here is whether those
bounds can be transferred to one prescribed total by bounding the
absolute Fourier error of moving the averaging kernel to the center.
The calculation below treats the actual near-cube-root Liouville
sequence. It is unconditional. The finite shift-energy inequality
has a separate Lean check.
[Existing short-window bounds and signed remainder](B012_ROUGH_LOCAL_WINDOWS.md)

## Normalize the sequence and window

Fix `0<γ≤1`, let `z=γ X^(1/3)`, and let `b` indicate integers in
`[X,2X]` with Liouville sign −1 and all prime factors at least `z`, with
zero extension off this interval. Write `B(α)=Σ b(n)e(−nα)` and
`F(N)=Σ b(a)b(N−a)`. Let `w_h` be finitely supported real weights of
sum one, let `A=Σ|w_h|`, and put `K(α)=Σ w_h e(hα)`. Then

```text
F(N) − Σ_h w_h F(N+h) = ∫ e(Nα)(1−K(α)) B(α)^2 dα.
```

All integrals are over the unit torus or the indicated subset. The
center enters through the phase `e(Nα)` and through the square
`B(α)^2`.

## Nonzero shifts leave most of the diagonal energy

Put `E=Σ b(n)^2` and `C_h=Σ b(n)b(n+h)`. On this support every
composite contributing to `b) is a product of three primes, with
multiplicity. The two smallest factors are in a constant-ratio interval
about `X^(1/3)`. Each of their reciprocal-prime sums is
`O_γ(1/log X)`. Counting the remaining prime with the Chebyshev
bound gives at most `O_γ(X/log³ X)` such composites. In particular,
`E∼X/log X` by the prime number theorem.
[Factorization and reciprocal band](B012_LIOUVILLE_NEAR_CUBE.md)

For `0<|h|≤X`, the prime-prime part of `C_h` is zero for odd `h`
and bounded for even `h` by `O(S(h)X/log² X)` using the
dimension-two upper sieve on `n,n+h`. The local factors give
`S(h)≪log log(3X)` uniformly. For example, split primes dividing
`h` at `log(3X)` and use Mertens' product on the smaller ones.
There are at most `log X/log log(3X)` larger divisors that are prime,
so their reciprocal sum is bounded. The terms involving a composite
cost at most twice the total number of composites. For `|h|>X`
the overlap is zero.

Parseval therefore gives the following for any such window.

```text
∫ (1−Re K) |B|²
  = E − Σ_h w_h C_h
  = (1−w_0)E + O_γ(A X log log(3X)/log² X).
```

For nonnegative weights the real-domain counterpart is half the weighted
sum of squared translation differences. Lean checks its lower bound
given a uniform upper bound for the overlaps. This isolates why an
absolute-error comparison fails even on the genuine sequence.
[Selberg upper-bound sieve, Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## The same cost remains outside the major arcs

Fix `k>0`, set `Q=(log X)^k`, and take major arcs of width `Q/X`
about reduced fractions of denominator at most `Q`. Let `P(α)`
be the exponential sum over primes in `[X,2X]`. The
Siegel–Walfisz estimate and partial summation give, on the arc at
`a/q`,

```text
P(a/q+β) = μ(q)/φ(q) · ∫_X^(2X) e(−βt) dt/log t + O_{k,L}(X/log^L X)
```

for each fixed `L). The integral is bounded by
`O((X/log X) min(1,1/(X|β|)))`. Its squared integral over an arc
is `O(X/log² X)`. Summing the squares of the rational coefficients
over reduced numerators costs at most `Σ_{q≤Q} 1/φ(q)≪log(2Q)`.
Choosing `L` large absorbs the summed errors over arcs of total
length `O(Q³/X)). The composite part of `B` has total Fourier
energy `O_γ(X/log³ X)` by Parseval. Thus the major-arc energy of
`B` is `O_{γ,k}(X log log(3X)/log² X)`.
[Siegel–Walfisz theorem](https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem)

Use `|1−K|≥1−Re K` and bound the major-arc loss by `1+A` times
the major-arc energy. On the complementary minor arcs `m` this gives

```text
∫_m |1−K| |B|²
  ≥ (1−w_0) E − O_{γ,k}((1+A) X log log(3X)/log² X).
```

In particular, if `w_0=0` and
`A=o(log X/log log X)`, the absolute cost is at least
`(1−o(1))X/log X`. This includes every probability weight supported
away from the center. That cost exceeds the Goldbach lower-bound
scale even after allowing the uniform bound for the singular series.
The calculation leaves open control of the real part of the signed
minor-arc integral with `e(Nα)B(α)^2`.

There is an extra simplification for a **signed** estimate. For both
the center and every shifted target in `[2X,4X]), the prior
near-cube-root bound controls the composite-bearing part by
`O_γ(S(N+h)X/log^4 X)`. It vanishes outside that interval.
Consequently discarding composites changes the actual signed transfer
by `O_γ((1+A)X log log(3X)/log^4 X)`. A bound at the expected
main-term scale must therefore address the signed prime transfer.
[Uniform bound on composite-bearing pairs](B012_LIOUVILLE_NEAR_CUBE.md)

## Finite check

For `X=4096,z=12,N=3X`, using equal weights on the 32 shifts
`±2,±4,…,±32`, direct enumeration gives diagonal energy 486,
average nonzero overlap `1775/16`, and signed transfer `1003/32`.
The 32768-point discrete Fourier calculation reproduces the full
absolute cost `6001/16` exactly up to rounding error. After excluding
arcs of width `4/X` about denominators at most 4, the grid gives
about 345.10 for the absolute cost. This is a numerical check of
the mechanism, independent of the asymptotic argument.

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleShiftEnergy)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleShiftEnergy.lean \
  attack/audit/B012_LIOUVILLE_SHIFT_ENERGY.statement \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Algebra.Order.BigOperators.Group.Finset \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.Algebra.Group.Equiv.Basic \
  --statement-import Mathlib.Tactic.Linarith \
  --statement-import Mathlib.Tactic.Ring
```

Strict checker run `4bbd2e55f16446dca3def497ca2205ed` accepted the exact finite statement.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `1d4a135df5d34247ad4e2bdb031e6b6f`.
