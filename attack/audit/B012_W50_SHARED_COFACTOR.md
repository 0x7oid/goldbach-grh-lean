# Wave 50. Large shared factors in the off-diagonal convolution split

In the four-cofactor off-diagonal, the normalized contribution of points with gcd(by,dz)≥R is at most n^o(1)/R, for bounded or divisor-bound weights. This applies throughout the bottom-left kite. It removes, in particular, every pair of convolution terms sharing a factor at least n^δ across the two right remainders, for any fixed δ>0.

## Spacing away from the cofactor diagonal

Use ax+by=cx+dz=n with a≠c. Order the two copies so that a<c. Set g to any common divisor of n−ax and n−cx. Then (c−a)x is divisible by g. Put r=g/gcd(g,x). The nonzero positive difference c−a is divisible by r. At fixed x,a,g and with c≤K there are at most floor(K/r) choices of c. There is no additive 1 since c=a was excluded. Moreover gcd(g,x) divides both x and n, since it divides n−ax and ax. Lean proves the finite counting inequality and this divisibility together. [Exact statement](W50_SHARED_COFACTOR.statement)

## Summing the remainders

Take x in (D,2D] and a,c≤K=floor(n/D), with positive remainders. Write T for max_{1≤m≤n} τ(m). For each x,a, at most T choices of g divide n−ax. When g≥R the spacing bound is at most K gcd(x,n)/R. For each resulting pair a,c there are at most T² choices for b|n−ax and d|n−cx. The values of y,z are then fixed. Summing over x and the at most K choices for a, and paying a factor two for the ordering, gives at most

    (2 K² T³/R) Σ_{D<x≤2D} gcd(x,n) ≤ 4 K² T³ D τ(n)/R

ordered points. The last bound follows by summing g floor(2D/g) over the divisors g of n. Multiplication by D/n² bounds the normalized point count by 4 T³ τ(n)/R. The standard divisor estimate T=n^o(1) gives the asserted power saving at R=n^δ. The same estimate holds after any point weight bounded in magnitude by n^o(1), including ordinary logarithms and divisor-bound convolutions.

After splitting y=u₁u₂u₃ and z=v₁v₂v₃, a shared divisor of any of b,u₁,u₂,u₃ and any of d,v₁,v₂,v₃ divides the full gcd. A repeated factor of polynomial size can therefore be discarded in absolute value. With a fixed number of factors, the number of factorizations of y or z is bounded by a fixed divisor function, hence n^o(1), even if the tuples are counted with multiplicity. This conclusion is a paper deduction from the finite spacing lemma. It leaves distinct factors sharing only small divisors, including the pairwise coprime case. Cancellation there remains unproved.

## Tests

Run `python3 attack/src/check_shared_cofactor.py`. The test exhausts the integer boxes, verifies the spacing, its quotient encoding and the gcd relation, then compares μ(y)μ(z) with both parity weights on the selected pairs. It uses the half of the off-diagonal with a<c.

| n | D | E | R | All | Selected | μ | 1+λ | 1−λ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2020 | 100 | 201 | 16 | 6488 | 1548 | 99 | 2380 | 1000 |
| 4096 | 150 | 150 | 24 | 18887 | 4799 | −5 | 5180 | 4600 |
| 12000 | 500 | 700 | 100 | 90435 | 12767 | −14 | 11284 | 14656 |
| 10000 | 250 | 250 | 40 | 103222 | 35637 | −46 | 28228 | 43804 |

## Local verification

The source type matched its recorded statement. The pinned `lake env lean Goldbach/SharedCofactor.lean` run exited zero. A separate `#print axioms Goldbach.SharedCofactor` query returned [propext, Classical.choice, Quot.sound]. The source scan passed in run `4a2b9638e2cb44f19e44f3c6bd5249ed`. The strict verdict is recorded below.

## Strict project verdict

Run `b49a010b42e14ab39716e6af258ad30e` accepted the recorded finite theorem. The source digest is `708a76acb00a9dfa4373f132f36b9fe106d7d9596f1c381011843aaf2b969ae6`.

```text
ACCEPTED (check): Goldbach.SharedCofactor; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 4 constants of [Goldbach.SharedCofactor]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/SharedCofactor.lean attack/audit/W50_SHARED_COFACTOR.statement --statement-import Init --statement-import Mathlib.Data.Nat.ModEq --statement-import Mathlib.Order.Interval.Finset.Nat --statement-import Mathlib.Data.Finset.Card
```
