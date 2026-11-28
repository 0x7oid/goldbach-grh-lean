# Wave 45. Character projections of the prime Farey–Hilbert row

At a prime denominator p, each multiplicative character projects the Farey–Hilbert row onto one twisted sum of the original divisor weights. Every even character has zero multiplier. For an odd prime and a target with p∤n the exact sine pairing nevertheless has norm (p−1)²/2 over arbitrary residue weights of magnitude at most one. Thus oddness alone leaves a quadratic worst case at that prime. This norm allows weights chosen for the row. The genuine Möbius weights must work simultaneously at all primes, and their signed estimate remains open.

## Divisor weights on a prime row

For W37 take α(q)=Σ_{m≤Q, q|m} w(m)/m, p≤Q prime, and 1≤a<p. Set K(r)=cot(πr/p) on the nonzero residues. The W37 sum over primitive fractions, with its equal-fraction term omitted, equals

    H(a) = Σ_{1≤r<p} W(r) K(ar),    W(r)=Σ_{m≤Q, m≡r (mod p)} w(m).

To verify this deduction, expand α and collect the coefficient of each w(m)/m. Reducing j/m to lowest terms bijects the m grid points with the primitive fractions of denominators dividing m (W32). If p∤m, the cotangent multiplication identity from W37 gives m cot(πma/p). If p|m, the grid contains a/p. Reflection j ↦ 2am/p−j modulo m pairs the nonsingular terms with their negatives. The pole is omitted and a possible antipodal fixed point has cotangent zero. Thus the whole contribution vanishes at p|m. This grouping argument is a paper deduction using the earlier identities.

## The surviving coefficients

Let χ be a multiplicative character of the units modulo p. Multiplying H(a) by χ(a) and summing over units gives exactly

    Σₐ χ(a) H(a) = [Σᵤ χ(u) K(u)] [Σᵣ W(r) χ(r⁻¹)].

The change of variables u=ar proves the identity. Negation of u shows that the first factor vanishes whenever χ(−1)=1. These two statements for the actual real cotangent kernel, complex weights and multiplicative characters are the content of the Lean theorem. [Exact statement](W45_FAREY_ODD_CHARACTERS.statement)

For nonzero n modulo p, W37's sine–cotangent sum evaluates the row pairing directly. Its coefficient at residue r is p−2s, where s is the least positive residue of nr⁻¹ modulo p. As r varies, s runs through 1,…,p−1 exactly once. For p=2k+1, the absolute values of these coefficients are the first k odd numbers, each appearing twice. Their sum is 2k²=(p−1)²/2. The choice W(r)=sign(p−2s) attains it, so this is an operator norm, before the outer factor α(p). For p|n every sine sample vanishes. At p=2 the only unit has cotangent kernel cot(π/2)=0, so the norm there is zero for every target. Both the reduction and the norm are local in p. Summing separately optimized norms across primes does not prove that a single divisor weight attains them all.

## Numerical test

Run `python3 attack/src/check_farey_characters.py`. The test builds the primitive-fraction row directly, compares it with the residue formula, checks every multiplicative character, and reconstructs the sine pairing from the odd modes. It tests genuine µ log and the two (1±λ) log weights on Q/2<m≤Q. The norm check uses integer inverses and integer arithmetic. Trigonometric comparisons are floating-point diagnostics. The largest discrepancy between the direct and regrouped Hilbert values was below 3.2×10⁻¹¹.

| Q | p | n | µ sine pairing | Plus | Minus | Exact bounded-weight norm |
|---:|---:|---:|---:|---:|---:|---:|
| 22 | 17 | 100 | 105.924875 | 190.473989 | −181.340428 | 128 |
| 46 | 31 | 512 | 227.115669 | −12.270549 | −51.739436 | 450 |
| 64 | 43 | 1000 | 30.067997 | −37.314471 | 124.817324 | 882 |
| 64 | 43 | 1032 | 0 | 0 | 0 | 0 |

The tested W(r) contain logarithms and need not have magnitude ≤1. The norm column refers to the stated unit bound on W. At n=512 the absolute genuine row exceeds both parity rows. This rules out strict domination in that particular rowwise comparison.

## Local verification

The theorem declaration and recorded statement agree. Direct Lean 4.36.0 compilation and the separate `#print axioms` query passed. The token scan passed in run `2932c933fbcf400bad13967fa44fd4e1`. The desk accepted the submission under lease `fc36f42af7c644cfa1d41f2226d6a3b8`.

## Strict project verdict

Run `b6b93fedec37441b99234058c814c7e5` accepted the recorded finite theorem. The source digest is `f07ead7bd5732707b2a6300fe2b103d46e6ee8abc0364fa94c9f451829a00b3a`.

```text
ACCEPTED (check): Goldbach.FareyOddCharacters; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 8 constants of [Goldbach.FareyOddCharacters]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/FareyOddCharacters.lean attack/audit/W45_FAREY_ODD_CHARACTERS.statement --statement-import Init --statement-import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic --statement-import Mathlib.Basic.Complex.BigOperators --statement-import Mathlib.Data.ZMod.Basic --statement-import Mathlib.Tactic.FieldSimp --statement-import Mathlib.Tactic.Ring
```
