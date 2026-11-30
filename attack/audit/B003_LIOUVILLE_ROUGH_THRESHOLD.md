# B-003 wave — exact threshold for detecting primes from Liouville signs

The upstream theorem `LiouvilleGoldbach.liouville_goldbach` gives at least one
pair of positive integers with Liouville sign `-1` at every even total
greater than 2. The upstream source does not require the witnesses to avoid
small prime factors. [Verified upstream commit](https://github.com/CaptainSude/Liouville-Goldbach/tree/da3c528c16975781e21f3b7270c61331e70da8d2)

## Exact threshold

Fix a prime `p`. Require every prime factor of either summand to be at least
`p`. The least sum of two negative-sign integers with that restriction and
with a composite summand is exactly `p^3+p`. A negative-sign composite has
at least three prime factors counted with multiplicity, so it is at least
`p^3`. The other summand is at least `p`. The pair `(p^3,p)` attains the
threshold, including at even totals.

Thus at any total `N < p^3+p`, a restricted negative-sign pair is already
a prime pair. The converse holds for prime pairs with both primes at least
`p`. One can test primes below `p` separately. This reduces the remaining
problem for the Liouville route to obtaining a witness with the joint
factor restriction from an appropriate cutoff.

## A weaker target near the threshold

Let `s` be the next prime after `p`. Assume every prime factor of both
summands is at least `p`. A negative-sign composite other than `p^3`
has either a factor at least `s` among its three or more prime factors,
or at least five factors all equal to `p`. Its size is at least
`min(p^2*s,p^5)`. So if `N < min(p^2*s,p^5)+p`, the only possible
composite summand is `p^3`. For any fixed total in that range, at most one
**unordered** restricted negative-sign pair can contain a composite. A
proof of two distinct unordered pairs would therefore suffice. A proof of
one would also suffice whenever `N-p^3` is inadmissible.

For example, with `p=5` and `N=130`, both `125+5` and `113+17`
meet the sign and factor conditions. Only the second is a prime pair.
This deduction on the range around the threshold is an arithmetic
argument accompanying the Lean theorem. The upstream existence theorem
supplies neither the joint factor restriction nor the second witness.
B-003 remains open.

## Reproduce

```sh
(cd attack/lean && lake build Goldbach.LiouvilleRoughThreshold)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleRoughThreshold.lean \
  attack/audit/B003_LIOUVILLE_ROUGH_THRESHOLD.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Tactic.NormNum
```

Strict checker run `a58efa70bc7a4353ae4b4c8b62de8d1b` accepted the exact statement after replaying
nine constants. Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `97a7bc589231414fb747e0c12f0018b1`.
