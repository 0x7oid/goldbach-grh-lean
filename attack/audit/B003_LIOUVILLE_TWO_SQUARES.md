# B-003 — a lower cutoff using two square-divisibility tests

Let `r<s<t` be consecutive primes. Require both summands to have negative
Liouville sign and all their prime factors to be at least `r`. Additionally
exclude divisibility by `r²` and `s²` from both summands.

If a summand is composite, it has at least three prime factors counted with
multiplicity. In order, the first three have lower bounds `r,s,t`. The
second factor cannot still be `r`, and the third cannot be in `{r,s}`
without a repetition. The other summand is at least `r`. Thus below
`r*s*t+r` both summands must be prime. Lean checks this implication.
The pair `(r*s*t,r)` shows sharpness, including at even totals. It
satisfies both square-divisibility tests.

This lets the search screen fewer prime divisors while testing only two
specific squares. It does not require both summands to be squarefree.

## A short list of square-divisible candidates

Take `N < r*s*t+r` and keep the negative-sign and lower-factor restrictions.
For `q` equal to `r` or `s`, any excluded summand has the form `q²*k`.
The sign of `k` is negative by multiplicativity, its prime factors are at
least `r`, and `k ≤ floor((N-r)/q²) < s*t/r`. Bertrand's postulate gives
`s*t < 8*r² ≤ r⁴` for `r≥3`; for `r=2`, `s*t=15≤16`. Hence
`k<r³`. A negative-sign composite with this lower factor bound would be
at least `r³`, so `k` is prime.

Let `M_r(N)` be the number of unordered negative-sign pairs with all
prime factors at least `r`, before imposing the square-divisibility tests.
A sufficient bound for a prime pair is

```text
M_r(N) > sum_{q in {r,s}} #{prime k : r ≤ k ≤ floor((N-r)/q²)}.
```

Each listed composite can contaminate at most one unordered pair at
that total. The sum may count composites that do not occur in a
negative-sign pair. These counting deductions accompany the Lean
implication.

## Finite cutoff comparison

For even totals 4 through 100,000, I compared the least prime cutoff with
`N<r³+r` against the least one with `N<r*s*t+r`. The cutoff moved down
one prime at 39,854 totals and two primes at 4,083 totals. It stayed the
same at 6,062 totals, where the cube condition already suffices.

For the totals with a lower cutoff, the sum in the counting criterion
was at most 6. This computation compares cutoffs and possible
contaminants. It supplies no lower bound for `M_r(N)`. For an example
above the initial small primes, at `N=47,056` the new cutoff is
`r=31` with `s=37,t=41`, the previous cutoff is 37, and the bound is
6. Direct factorization enumerates 361 lower-factor negative-sign pairs
there. The only composite-bearing pair is `1889+45167`, with
`45167=31²*47`. The open part is to prove a sufficient supply of negative-sign
pairs with both summands free of factors below the lower cutoff.

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleTwoSquares)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleTwoSquares.lean \
  attack/audit/B003_LIOUVILLE_TWO_SQUARES.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Tactic.NormNum
```

Strict checker run `02065dcae79a4cb8a798672471c8f8f3` accepted the exact statement after replaying
15 constants. Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `487e3e7056844fc4a5f5be89ef5f7bc1`.
