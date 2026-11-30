# B-003 — testing joint small-factor avoidance

For each prime `P>3`, the upstream proof first obtains two positive
Liouville signs at total `2P`. It then uses unrestricted multiplication
to produce negative-sign pairs. I tested whether its positive-sign
assertion can be imposed after filtering out small prime factors.
[Upstream proof](https://github.com/CaptainSude/Liouville-Goldbach/blob/da3c528c16975781e21f3b7270c61331e70da8d2/lean/PROOF.md)

## The restricted upstream assertion fails

At `P=7`, the smallest prime cutoff `p` with `2P < p^3+p` is `p=3`.
Excluding primes below 3 means both summands must be odd. The odd
unordered pairs at 14 are `(1,13)`, `(3,11)`, `(5,9)`, and `(7,7)`.
Each contains a prime, whose Liouville sign is negative. The Lean theorem
`Goldbach.LiouvillePositivePairCounterexample` checks that the filtered
positive-positive assertion fails. The unrestricted positive-positive
pair `(4,10)` and the restricted prime pair `(3,11)` illustrate that
this defeats the proposed transfer while leaving a prime pair at 14.

## Changing signs at the excluded primes leaves square divisors

Consider a completely multiplicative function formed by changing some of
the values of Liouville at primes below the cutoff from `-1` to `+1`.
For any such function `f`, `f(q^2*r)=f(r)`, since `f(q)^2=1`. This
identity persists even if all assignments to the small prime signs are
tested. With cutoff 5 and total 112, the coprime pair `(99,13)` has two
negative signs under every one of these twists. Here `99=3^2*11`, so the
factor 3 must still be excluded. The example is below the sharp
threshold `5^3+5`; the failure is the filter, since this pair passes the
sign tests and fails the factor restriction.

## Exact condition for the remaining estimate

Fix a total `N` and a cutoff prime `p`. For a positive integer `a`,
let `V(a)` count the prime factors below `p`, with multiplicity.
Sum over unordered negative-sign pairs `a+b=N` and form

```text
F(t) = sum t^(V(a) + V(b)).
```

The upstream theorem is `F(1)>0`. The required filtered witness is
`F(0)>0`, with the constant term evaluated as usual. Testing the two
signs `t=±1` can separate even from odd exponents but leaves every
positive even exponent in the even class. An exact multiplicative filter
is available using roots of unity. For any integer
`K > 2 log_2 N`, with `ζ = exp(2πi/K)`, orthogonality gives

```text
F(0) = (1/K) * sum_{j=0}^{K-1} F(ζ^j).
```

Each exponent is a nonnegative integer less than `K), so the average
keeps exactly the terms with zero factors below `p). The formula
specifies the signed average to estimate. A positive lower bound at
every relevant total is still missing. These deductions about twists
and the filter are arithmetic arguments accompanying the checked
counterexample.

## Reproduce the checked counterexample

```sh
(cd attack/lean && lake build Goldbach.LiouvillePositivePairCounterexample)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvillePositivePairCounterexample.lean \
  attack/audit/B003_LIOUVILLE_POSITIVE_PAIR_COUNTEREXAMPLE.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Tactic.NormNum
```

Strict checker run `9f1d465689be425190c1e1c54a49737d` accepted the exact statement after replaying
six constants. Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `b746dfaa05e242b599391aa8c121ccf3`.
