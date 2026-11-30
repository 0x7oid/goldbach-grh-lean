# B-003 — testing multiplicative symmetry on the filtered support

The upstream proof completes Liouville signs on central representatives
modulo a prime `P>3`. Its exact dilation requires a nonzero sign at the
doubled residue of each nonzero sign. Removing the even representatives
breaks this condition. This wave tested whether a smaller invariant
subset, a different multiplier, or known Liouville correlation estimates
could recover the needed pointwise argument.
[Upstream proof](https://github.com/CaptainSude/Liouville-Goldbach/blob/da3c528c16975781e21f3b7270c61331e70da8d2/lean/PROOF.md)

## No invariant subset for centered doubling

For `0<x<P/2`, the absolute central representative of `2*x` is
`2*x` if `4*x<P` and `P-2*x` otherwise. The first branch is even.
An orbit remaining in odd representatives must always take the second
branch. For `x_(j+1)=P-2*x_j`, one has

```text
3*x_j-P = (-2)^j (3*x_0-P).
```

The left side has absolute value less than `P` on every allowed
representative. The right side reaches absolute value at least `P` as
soon as `2^j≥P`, since `3∤P`. Consequently even a nonempty subset of the
odd representatives cannot be used as support for the exact dilation.
Lean proves the support statement for every integer modulus with
`3∤P` and every integer-valued function on the representatives.

## Odd replacements for the doubling multiplier

The following is a paper deduction under RH, implied by the repository's
explicit ERH hypothesis. Let `P` be a large odd prime and let `d≥3` be odd.
Take `d ≤ sqrt(P)/log(P)^3`. For a prime `x ∈ [P/8,P/2]`, write the
centered representative of `d*x` as `d*x-kP`, with `k` the nearest
integer to `d*x/P`. This representative is even exactly when `k` is odd.

Write `d=2m+1`. In the real interval `[0,P/2]`, each window with
`k ∈ {1,…,m}` has length `P/d`. There are `ceil(m/2)` odd windows, with
total length at least `P/5`. Intersecting with `[P/8,P/2]` leaves at
least `3P/40`. These are at most `d` intervals. The RH estimate
`π(y)=Li(y)+O(sqrt(y)*log y)` gives an aggregate error
`O(d*sqrt(P)*log P)=O(P/log(P)^2)`. Hence at least a constant times
`P/log P` primes in this range map to even representatives,
uniformly in the stated range of odd `d`. For each fixed odd `d`, the
ordinary prime number theorem gives the same conclusion unconditionally.

For a cutoff below `P/8`, the filtered Liouville function still has unit
magnitude at these primes and vanishes at their images. Thus the
absolute dilation defect is at least of order `P/log P`. A direct
absolute-error comparison of that defect to the conjectured Goldbach
pair scale `P/log(P)^2` cannot yield the required lower bound. This
argument leaves open methods that preserve signed cancellations or use
a different arithmetic operation.
[RH prime-counting estimate, von Koch theorem](https://mathworld.wolfram.com/VonKochsTheorem.html)

## Trying to transfer two-point Liouville estimates

Let `W(a)` indicate that both `a` and `N-a` avoid primes below the
chosen cutoff. Direct expansion gives four times the ordered
negative-negative count as

```text
Σ W(a) − 2 Σ W(a) λ(a) + Σ W(a) λ(a)λ(N-a).
```

The symmetry `W(a)=W(N-a)` combines the two first moments. On expanding
the small-prime exclusions by Möbius inversion, each term of the last
sum fixes divisors `d|a` and `e|(N-a)`. If `g=gcd(d,e)` divides `N`,
write `a=d(u₀+(e/g)j)` and `N-a=e(v₀-(d/g)j)`. The resulting Liouville
correlation has two varying affine forms and determinant `N/g`.
Complete multiplicativity removes only the outside factor
`λ(d)λ(e)`. Pointwise control of the signed sum over the divisors is
still needed.

Tao's two-point theorem supplies logarithmically averaged cancellation
with fixed affine forms. The forms here vary with the target and the
sieve divisors. Mangerel's quantitative theorem for prime targets gives
an unrestricted sign-pattern lower bound under Dirichlet GRH. Its
lower bound does not impose the jointly filtered weight `W`, and a
single lower bound on the unrestricted count cannot determine the
restricted count. Neither argument supplied the signed estimate in the
display above. B-003 remains open.
[Tao](https://arxiv.org/abs/1509.05422) · [Mangerel, Proposition 1.4](https://arxiv.org/html/2412.17199v1)

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleDoublingSupport)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleDoublingSupport.lean \
  attack/audit/B003_LIOUVILLE_DOUBLING_SUPPORT.statement \
  --statement-import Mathlib.Algebra.Order.Ring.Abs \
  --statement-import Mathlib.Tactic.Ring
```

Strict checker run `c0697b0d61e348f08872283759257afe` accepted the exact statement after replaying
eight constants. Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `c237040db2664cd7b67f55af5e204deb`.
