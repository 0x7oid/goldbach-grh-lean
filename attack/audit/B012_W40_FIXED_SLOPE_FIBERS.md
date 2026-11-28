# Wave 40. A divisor bound at each fixed ratio of slopes

Fix n and the orientation of Wave 31. Write the cofactor equations as ax+by=n and cx+dz=n with positive variables. For Wave 35 the ratio of the two positive step sizes is ad/(bc). Let t/u be its reduced fraction. In each dyadic divisor box with x in (D₁,2D₁], the number of admissible points at this ratio is at most n^(1+o(1)), uniformly over ratios occurring in the box. Thus few distinct ratios contribute negligibly even in the bottom-left kite. This counts points with multiplicity in the original sum.

## The encoding

Fix x,a first. There are at most D₁ floor(n/D₁) ≤ n such choices. Then b divides the positive remainder n−ax. From uad=tbc and cx+dz=n we get

    tbn = d (uax + tbz).

Hence d divides tbn. For fixed b,d the slope relation determines c=uad/(tb), and the equations determine y,z. This gives an injection into the choices b | n−ax, d | tbn. Both divisibility tests are necessary. Enlarging to all their divisor choices gives an upper bound.

The exact theorem in Lean bounds the cardinality for fixed n,x,a,t,u by the sum over b | n−ax of the number of divisors of tbn. It includes c=a and does not require t,u to be coprime. Applying it to the off-diagonal gives the announced estimate. [Recorded type](W40_FIXED_SLOPE.statement)

For the asymptotic deduction let τ(m) count the positive divisors of m. For each ε>0, τ(m) ≤ Cε m^ε. Indeed, for p ≥ 2^(1/ε), e+1 ≤ 2^e ≤ p^(εe). For the finitely many smaller primes the product of suprema of (e+1)/p^(εe) is finite. Here t ≤ ad ≤ n² and b ≤ n, so tbn ≤ n⁴. The number of points per ratio is therefore at most Cε² n^(1+5ε). These double-divisor and asymptotic bounds have distinct verification scopes. Lean checks the former. The preceding elementary argument proves the latter on paper.

For R distinct ratios and weights of absolute value at most W per point, multiply by R W and by the dispersion factor D₁/n². With D₁ comparable to n^A the result is Oε(W R n^(A−1+5ε)). Thus R ≤ n^(1−A−δ) is admissible for fixed δ>0 and W = n^o(1). In particular, ratios with max(t,u) ≤ n^h have negligible total unsigned contribution whenever 2h < 1−A. At (A,B) = (3/5,3/5) this removes all slopes of reduced height ≤ n^(1/5−δ) for fixed 0<δ<1/5. The estimate does not use progression length or cancellation. It bounds both parity models by taking W=4. Any gain from distinguishing Möbius coefficients must still be found among the other ratios.

## Numerical stress test

Run `python3 attack/src/check_cofactor_slope_fibers.py`. Every ordered off-diagonal point was tested for both divisibilities, the integer identity, and exact reconstruction. At fixed x,a,b,t,u each d was unique. The following counts include every positive cofactor compatible with the divisor intervals.

| n | D₁ | D₂ | Height cutoff | All points | Distinct ratios | Largest fiber | Points at low height | Möbius sum | Plus sum | Minus sum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2020 | 100 | 201 | 2 | 12976 | 849 | 265 | 560 | 12 | 632 | 520 |
| 4096 | 150 | 150 | 2 | 37774 | 5182 | 226 | 104 | −10 | 104 | 56 |
| 12000 | 500 | 700 | 3 | 180870 | 2809 | 3482 | 19800 | −204 | 21016 | 18584 |
| 10000 | 250 | 250 | 3 | 206444 | 19169 | 1372 | 6766 | −266 | 5760 | 7240 |

The signs here concern bounded Möbius and Liouville-model products. The counting argument works with either sign, and the small sample supplies no uniform saving for the remaining ratios.

## Verification

The exact source type matches the recorded statement. In the pinned attack project, `lake env lean Goldbach/CofactorSlopeFiber.lean` exited 0. A separate import of the compiled module reported `[propext, Classical.choice, Quot.sound]` for `#print axioms Goldbach.CofactorSlopeFiber`. The quick source scan passed in run 81dcc42b3d604cd38b19cb2754f0d40e. The strict verdict is recorded below.

## Strict project verdict

Run `5370d1afb74e45928c8bdc73c8ea4a01` accepted the recorded finite theorem. The source digest is `e452cfa37b230d3827ee2592d83c21f8dea14ff38767aaf4469de28e263e0201`.

```text
ACCEPTED (check): Goldbach.CofactorSlopeFiber; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 3 constants of [Goldbach.CofactorSlopeFiber]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CofactorSlopeFiber.lean attack/audit/W40_FIXED_SLOPE.statement --statement-import Init --statement-import Mathlib.NumberTheory.Divisors --statement-import Mathlib.Algebra.BigOperators.Group.Finset.Basic --statement-import Mathlib.Tactic.Ring
```
