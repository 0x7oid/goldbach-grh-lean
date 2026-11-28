# Wave 44. The absolute CRT discrepancy in a large-divisor box

On coprime divisor pairs, the exact W38 discrepancy already costs at least a constant times n log D log E after taking absolute values with the genuine Möbius and logarithmic weights. At powers of two this order is sharp in every fixed interior box. This identifies the size of the signed cancellation still needed even with an exact indicator expansion.

## Lower bound

Take integers D<a≤2D, E<b≤2E with 2D,2E≤n and DE≥2n. Write H(a,b) for the CRT count on 0≤x<n. For coprime a,b it is either zero or one. Put d=n/(ab). Since 0<d≤1/2, |H−d|≥d for each pair. Thus, with w=μ(a)μ(b) log a log b,

    Σ |w(H−d)| ≥ Σ |w| d ≥ n log D log E · C(D,E)/(4DE),

where C counts coprime squarefree pairs in the box. The finite absolute-value inequality is the first part of Goldbach.AbsoluteCrtMass. It allows arbitrary real weights.

For D and E growing as positive fixed powers of n, C(D,E)/(DE) tends to the positive product ∏ₚ(1−3/p²+2/p³). For each fixed finite set of primes this follows by counting residue pairs modulo the product of their squares. Above a cutoff Y, square divisors cost O(1/Y+D^(−1/2)+E^(−1/2)) of the box. Common primes cost O(1/Y+(1/D+1/E)log n) by summing (D/p+1)(E/p+1) up to 2 min(D,E). Taking n large and then Y large proves the asserted density. This is a paper deduction.

## Upper bound

For positive x=ka and n−x=lb, put K=floor(n/D), L=floor(n/E), and g=gcd(k,l). A solution requires g|n. For each k,l, all first coordinates a lie in one class modulo l/g. Fixing a determines b. The second part of the Lean theorem bounds the count by floor(D/(l/g))+1 via an injection into equal-length blocks. Exchanging coordinates yields the other bound floor(E/(k/g))+1. Hence the count is at most

    1 + min(Dg/l, Eg/k) ≤ 1 + g √(DE/(kl)).

Summing the ones costs at most KL. Group the second term by g|n, write k=gu, l=gv, and omit the coprimality requirement on u,v. The elementary bound Σ_{j≤J} 1/√j ≤ 2√J then gives at most 4√(DEKL) Σ_{g|n}1/g ≤ 4n σ₋₁(n). At x=0 there are at most D τ(n) additional pairs. This term is needed for W38's half-open convention. The sum of d over the coprime box is at most n. The triangle inequality gives the explicit upper bound

    Σ |w(H−d)| ≤ log(2D)log(2E) [n + KL + 4n σ₋₁(n) + D τ(n)].

For n=2ʲ, fixed A,B<1 with A+B>1, D comparable to nᴬ and E comparable to nᴮ, we have τ(n)=j+1, σ₋₁(n)<2, KL=o(n), and Dτ(n)=o(n). Consequently the lower and upper bounds have the same order n log D log E. For general n in such a box, the elementary divisor bound τ(n)=n^o(1) gives an upper bound n^(1+o(1)), already a power improvement over DE. Neither bound estimates the signed Möbius sum. The finite inequalities are formalized. The sum over cofactors, density and asymptotics are proved above on paper.

## Integer and parity checks

Run `python3 attack/src/check_absolute_crt_mass.py`. The CRT hit is computed with an exact modular inverse. The table gives the genuine log-weighted sums divided by n. The script applies the same checks to coefficients 1+λ and 1−λ. At n=12000 the unsigned sums divided by n were 19.2258 for 1+λ and 21.2707 for 1−λ. The integral counts in the table are exact. The weighted sums are rounded floating-point diagnostics.

| n | D | E | Coprime pairs | Hits | Hits at zero | Σ abs(w)d / n | Unsigned / n | Signed / n |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1024 | 96 | 96 | 5618 | 312 | 48 | 3.1325 | 6.0221 | 0.1051 |
| 4096 | 180 | 192 | 21042 | 1204 | 90 | 4.3265 | 8.1471 | −0.0937 |
| 5040 | 192 | 224 | 26165 | 1433 | 412 | 4.3755 | 7.7307 | −0.2002 |
| 12000 | 300 | 320 | 58271 | 3520 | 560 | 5.0462 | 9.2821 | −0.0291 |
| 1024 | 510 | 512 | 158665 | 256 | 255 | 5.8858 | 5.8858 | −0.0075 |

[Exact Lean statement](W44_ABSOLUTE_CRT_MASS.statement)

The direct Lean build and the separate allowed-axiom report passed. The token scan passed in run `425e134dfa894e47afe6f6825014e114`.

## Strict project verdict

Run `2eb9923fa8b44ebfa17ed9fefa805dc7` accepted the recorded finite theorem. The source digest is `d5ed9777ed0f131665e9c297b11577f282fbf1def17c4adcc85ae42e460e7595`.

```text
ACCEPTED (check): Goldbach.AbsoluteCrtMass; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 4 constants of [Goldbach.AbsoluteCrtMass]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/AbsoluteCrtMass.lean attack/audit/W44_ABSOLUTE_CRT_MASS.statement --statement-import Init --statement-import Mathlib.Algebra.Order.BigOperators.Group.Finset --statement-import Mathlib.Basic.Real.Basic --statement-import Mathlib.Data.Nat.ModEq --statement-import Mathlib.Tactic.Linarith
```
