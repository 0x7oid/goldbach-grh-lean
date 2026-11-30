# B-003 wave — transfer from Liouville–Goldbach

[CaptainSude/Liouville-Goldbach at da3c528](https://github.com/CaptainSude/Liouville-Goldbach/tree/da3c528c16975781e21f3b7270c61331e70da8d2)
was rebuilt with its pinned toolchain and mathlib. The final theorem gives a pair
of negative Liouville signs for every even total greater than two, and its
axiom audit reports only the three standard Lean axioms.

## What the scaling step can produce

The local Lean theorem `Goldbach.LiouvilleScaling` classifies all cases in
which both `c*a` and `c*b` are prime. Either `c=1` and the original summands
are already prime, or `c` is prime and both original summands are 1. Thus for
a base total greater than 2, scaling by a factor greater than 1 cannot give
two primes.

Reading the branches of upstream `Reduction.lean` with this criterion gives
the following consequences for the witnesses constructed there.

- When the half-total has negative sign, the witness repeats that half-total.
  On totals of the form `2*p^3` with `p` prime this gives two composite
  summands, since the half-total has three prime factors.
- When the half-total has positive sign and has a prime divisor `p>3`, the
  proof scales a positive-sign pair at total `2*p` by a negative-sign factor.
  That factor is greater than 1 and the base total exceeds 2.
- The remaining branches scale pairs from the base totals 8, 12 and 18.
  The unscaled pairs are prime pairs. Any scaling by a factor greater than 1
  destroys that property.

## What the roughness detector still needs

For an even total `N>2`, take an integer cutoff `z≥2` with `N<z^3`.
The detector in `Goldbach/Detector.lean` converts a negative-sign pair into
two primes when both summands have all prime factors greater than `z`.
Conversely, any prime pair with both primes greater than `z` is such a
negative-sign pair. Prime pairs with a summand at most `z` can be checked
separately.

The first upstream reflection step doubles both summands at total `p` to
reach total `2*p` while reversing both signs. Every doubled summand has the
prime factor 2, so this step leaves the rough set. Replacing the Liouville
function by zero on excluded inputs also breaks the dilation identity.
If `r>z` is prime and the truncated function is `f`, then `f(r)=-1` and
`f(2*r)=0`, whereas the identity would require `f(2*r)=1`.

A quantitative formulation is to let `L(N)` count ordered negative-sign
pairs and `L_q(N)` count those whose left summand is divisible by the prime
`q`. Reflection gives the same divisibility count on the right. If `q | N`,
the two divisibility events coincide.
Otherwise they are disjoint. The union bound over primes therefore
guarantees a rough pair if
`L(N) > sum_{q prime, q ≤ z} (2 - 1_{q | N}) * L_q(N)`.
This is a sufficient condition. The upstream existence theorem supplies
`L(N) ≥ 1`. A bound for the joint exclusion of small factors remains
missing, so B-003 stays open.

The bound can overcount even with the correction for primes dividing the
total. At `N=20, z=3`, the eight ordered negative-sign pairs come from
`2+18`, `3+17`, `7+13` and `8+12` and their reversals.
Here `L_2=4` and `L_3=3`, giving an upper bound of 10 for excluded pairs,
while `7+13` and its reversal survive.

## Reproduce the local theorem

```sh
(cd attack/lean && lake build Goldbach.LiouvilleScaling)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleScaling.lean \
  attack/audit/B003_LIOUVILLE_SCALING.statement \
  --statement-import Mathlib.Data.Nat.Prime.Basic
```

Strict run `e86f70f670bd4c9987f5b42e0b309c47` accepted the exact statement after replaying
`Goldbach.LiouvilleScaling`. Its only axiom is `propext`.
Desk submission `f9890081187a467d8bd7f72cf66e0c6b`.
