# Wave 47. Counting ordinary differences in the cofactor square

At (A,B)=(3/5,3/5), one may discard any specified set of at most n^(3/5−δ) ordinary differences z−y, for fixed δ>0, at a power saving in the normalized off-diagonal. The equal-slope family is covered by Wave 40. The estimate here counts the remaining points in absolute value. It holds with genuine Möbius weights and with either parity model.

## A fixed difference

Use ax+by=cx+dz=n, with x in (D,2D] and y,z in (E,2E]. Exchange the two copies for a negative difference. For h=z−y≥0, fixed b,d,h, the elimination identity is

    M = nb−nd−bdh = x(bc−ad).

If M=0, the slope ratio is exactly one. Otherwise x is a positive divisor of |M|. For two possible y at the same x, both b times their difference and d times their difference are multiples of x. The differences are thus multiples of L=lcm(x/gcd(x,b),x/gcd(x,d))=x/gcd(x,b,d). The quotient floor(y/L) distinguishes all y for this x. Given x,y,b,d,h, the two positive cofactors a,c are uniquely determined. Lean proves the exact bound Σ_{x∣|M|}(1+floor(2E/L)), with the sum over positive divisors. Its proof maps points into divisor and quotient pairs. [Recorded theorem](W47_ORDINARY_DIFFERENCE.statement)

## Uniformity in the prescribed shifts

Restrict the divisor sum to the first-coordinate interval D<x≤2D, as in the same injection. For each fixed b,d,h the count is at most τ(|M|)(1+2E gcd(b,d)/D). In the integer boxes |M| is polynomial in n, so τ(|M|)=Oε(n^ε). For K=floor(n/E), the elementary divisor sum gives

    Σ_{1≤b,d≤K} gcd(b,d) ≤ Σ_{g≤K} g floor(K/g)² ≤ K²(1+log K).

The count per ordinary difference is therefore at most n^o(1) K²(1+E/D). Multiply by D/n², the normalization of the dispersion, and by the cardinality J of a specified set of differences. For D comparable to n^A and E comparable to n^B this gives J n^(max(A,B)−2B+o(1)). It applies to point weights bounded by n^o(1). Wave 40 bounds the exceptional slope-one family separately by n^(A−1+o(1)), paid once. At fixed A≤B<1 the normalized contributions of both families tend to zero whenever J≤n^(B−δ). In particular, the ordinary zero shift is covered even if the two first cofactors differ. The summation and asymptotic consequences are paper deductions.

This controls concentration of the number of points over ordinary differences. The multiplicity within each shift depends on y. An unweighted two-point Möbius correlation bound cannot simply be substituted for the multiplicity-weighted sum. Wave 42 treats a different integer, the dilated difference tz−uy.

## Tests and local verification

Run `python3 attack/src/check_cofactor_difference.py`. It verifies the elimination identity, period and injectivity at every tested point with z≥y. In the table, the last three columns sum the weights for 0≤h≤3 after removing equal slopes.

| n | D | E | Equal-slope points | Other points | Differences | Largest fiber | Selected points | μ | 1+λ | 1−λ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2020 | 100 | 201 | 99 | 6441 | 193 | 104 | 269 | 115 | 608 | 144 |
| 4096 | 150 | 150 | 0 | 19066 | 150 | 417 | 1008 | 2 | 1744 | 984 |
| 12000 | 500 | 700 | 921 | 89950 | 694 | 872 | 1400 | 8 | 1572 | 3064 |
| 10000 | 250 | 250 | 220 | 103881 | 249 | 1758 | 3706 | −14 | 5200 | 5824 |

The exact recorded theorem matched its declaration. The pinned `lake env lean Goldbach/CofactorOrdinaryDifference.lean` build passed and the separate `#print axioms Goldbach.CofactorOrdinaryDifference` returned [propext, Classical.choice, Quot.sound]. The token scan passed in run `1c0fe48bfa2c44ed9d93b28ab9057695`. The strict verdict is recorded below.

## Strict project verdict

Run `762160b01e4e4d0e8f609abdacf5d888` accepted the recorded finite theorem. The source digest is `893ea0edf5a0465312c1e43c04f6f4ec863083a183550204cc7056f6f39610b6`.

```text
ACCEPTED (check): Goldbach.CofactorOrdinaryDifference; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2 constants of [Goldbach.CofactorOrdinaryDifference]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CofactorOrdinaryDifference.lean attack/audit/W47_ORDINARY_DIFFERENCE.statement --statement-import Init --statement-import Mathlib.NumberTheory.Divisors --statement-import Mathlib.Data.Nat.ModEq --statement-import Mathlib.Data.Finset.Prod --statement-import Mathlib.Algebra.BigOperators.Group.Finset.Basic --statement-import Mathlib.Tactic.Ring
```
