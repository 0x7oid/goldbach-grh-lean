# Wave 43. A count uniform in the other slope coordinate

At the corner (3/5,3/5), all rows with either coordinate of the reduced slope ratio at most n^(2/5−δ) cost o(1) of the normalized dispersion budget for every fixed 0<δ<2/5 and weights n^o(1). The other coordinate is unrestricted. The estimate holds in absolute value for genuine Möbius products and for both parity models. It leaves the case where both coordinates are large.

## A sharper count

Fix x in (D₁,2D₁], the first cofactor a, and the positive numerator t of ad/(bc)=t/u. The positive remainder n−ax determines the choices b | n−ax. Wave 40's identity tbn=d(uax+tbz) restricts d to the divisors of tbn even as u varies freely.

For each b,d, every admissible z satisfies dz≡n modulo x. If z,z' are two such values, then nz≡dzz'≡nz' modulo x. Hence z≡z' modulo Q=x/gcd(x,n). Equality of floor(z/Q) and floor(z'/Q) forces z=z'. Since 0≤z≤2D₂, the quotient takes at most 1+floor(2D₂/Q) values. Knowing b,d,z gives y=(n−ax)/b and c=(n−dz)/x. This proves the explicit bound

    Σ_{b | n−ax} τ(tbn) (1+floor(2D₂/Q))

for the number of points at fixed n,x,a,t. The Lean theorem proves the finite inequality and does not need the numerator and denominator to be coprime. [Recorded theorem](W43_NUMERATOR_FIBER.statement)

## Normalization over the dyadic box

Write ε>0 for an arbitrarily small fixed exponent. Since n−ax ≤ n and tbn ≤ n⁴, the divisor bound from the Wave 40 audit contributes Oε(n^(5ε)). There are at most n/D₁ choices of a at each x. For the exceptional x sharing many factors with n, use

    Σ_{D₁<x≤2D₁} gcd(x,n)
        ≤ Σ_{g|n} g floor(2D₁/g) ≤ 2D₁ τ(n).

Thus the point count per fixed t is Oε(n^(1+6ε)(1+D₂/D₁)). Interchanging the two copies proves the identical bound per fixed u. For a union of R numerators or denominators, count overlaps by the union bound. After multiplying by D₁/n², with Dᵢ comparable to n^A and n^B respectively, the cost is Oε(R n^(max(A,B)−1+6ε)). A point weight of absolute value W multiplies this bound by W. Therefore R ≤ n^(1−max(A,B)−δ) and W=n^o(1) give a power saving for fixed δ>0. The divisor bound, summation and asymptotic consequence here are paper deductions. This is a count and supplies no signed saving for ratios outside the exceptional family.

## Exact tests of the encoding

Run `python3 attack/src/check_cofactor_numerator.py`. The test reconstructs the code at every off-diagonal point and checks it is injective at fixed x,a,t, even across different denominators u. The last three columns are signed totals on the part with min(t,u) at most the cutoff.

| n | D₁ | D₂ | Cutoff | All points | Selected points | Möbius | Plus | Minus |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2020 | 100 | 201 | 2 | 12976 | 6492 | 102 | 7784 | 5528 |
| 4096 | 150 | 150 | 2 | 37774 | 9396 | −82 | 8128 | 10104 |
| 12000 | 500 | 700 | 3 | 180870 | 104386 | −286 | 109768 | 97944 |
| 10000 | 250 | 250 | 3 | 206444 | 64354 | −334 | 55128 | 73488 |

## Verification

The exact theorem type matches the recorded file and the project build `lake env lean Goldbach/CofactorNumeratorFiber.lean` exited 0. The compiled module's axiom report was [propext, Classical.choice, Quot.sound]. Source scan a593715d245242afbd8014787a5bf526 passed. The strict verdict is recorded below.

## Strict project verdict

Run `f433f452abfa4dcfb190c5654b9617e8` accepted the recorded finite theorem. The source digest is `23ca1ee07a83b278fb105d0a1baf239a6e67660dcf704941786d43127dc069a3`.

```text
ACCEPTED (check): Goldbach.CofactorNumeratorFiber; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 4 constants of [Goldbach.CofactorNumeratorFiber]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CofactorNumeratorFiber.lean attack/audit/W43_NUMERATOR_FIBER.statement --statement-import Init --statement-import Mathlib.NumberTheory.Divisors --statement-import Mathlib.Data.Nat.ModEq --statement-import Mathlib.Data.Finset.Prod --statement-import Mathlib.Algebra.BigOperators.Group.Finset.Basic --statement-import Mathlib.Tactic.Ring
```
