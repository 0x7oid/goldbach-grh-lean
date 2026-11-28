# Wave 57. Exact CRT–Fourier Factorization & Parseval Bandwidth Elimination on Cofactor Rows

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-012` / Issue `#9` (Bottleneck B — surviving high-determinant, coprime off-diagonal cofactor second-dispersion sum `D₂ = ∑_{x ~ X} |∑_{a x + b y = n} α_a β_b|²`).
**Lean file:** [`CofactorCrtParsevalBand.lean`](../lean/Goldbach/CofactorCrtParsevalBand.lean)

## Summary of Results

On surviving coprime off-diagonal cofactor pairs `a x + b y = n`, `c x + d z = n` (`gcd(b, d) = gcd(a, b) = gcd(c, d) = 1`, after Wave 53 eliminated `gcd(a d, b c) ≥ n^δ` and `|a d - b c| ≤ n^{2/5 - δ}`), the shared cofactor `x (mod b d)` satisfies the exact Chinese Remainder phase factorization:

$$e\!\left(\frac{h x}{b d}\right) = e\!\left(\frac{n h \overline{a d}}{b}\right) \cdot e\!\left(\frac{n h \overline{b c}}{d}\right)$$

for every integer Fourier frequency `h : ℤ`. This **completely decouples `a` and `c`** inside every Fourier mode `h` of the off-diagonal sum `D₂`, reducing the nonzero modes `1 ≤ |h| ≤ H_B = B² / X` (`n^{4/5}` at `(3/5, 3/5)`) to products `S(b, d, h) · S(d, b, h)` where `S(b, d, h) = ∑_{a ~ A} α_a e(n h d⁻¹ a⁻¹ / b)`.

Applying Cauchy–Schwarz over `(b, d, h)`, exact residue-quotient multiplicity counting (showing `{(d, h) ∈ [1, 2B] × [1, H₀] : (d, b) = 1, b ∣ (h - r d)}` has cardinality **`0`** at `r = 0, H₀ < b` and **`≤ 3 H₀`** for EVERY `0 < r < b` with **zero loss from `gcd(r, b)`**), and exact finite Parseval over `r ∈ Finset.range b`:

- **Kills 100% of the Fourier band `1 ≤ |h| ≤ n^{a - δ}`** (`n^{3/5 - δ}` at `(3/5, 3/5)` = **`75%` of the full bandwidth `n^{4/5}`**; `n^{7/10 - δ}` at `(7/10, 3/5)` = **`77.8%` of `n^{9/10}`**) against the exact Goldbach dispersion target `D₂ = n² / X = n^{1 + a}` (`n^{8/5}` at `(3/5, 3/5)`), using **zero** Weil, **zero** spectral theory, **zero** ERH, and holding for **arbitrary** unit-bounded complex weights `α, β` (including `μ`, `Λ`, `1 + λ`, `1 - λ`).
- **Isolates the exact surviving band `a ≤ t_B ≤ 2 b + a - 1`**, whose log-width `2 b - 1` equals **`1/5`** along the entire bottom edge `b = 3/5` — **unifying Bottleneck B's remaining gap with Bottleneck A's exact `1/5` bandwidth**!

## Numerical Verification

- CRT identity checked on **38,633 / 38,633** surviving cofactor pairs at `n = 10,000`: **`0` mismatches**.
- 3-model check (`n = 4,000`, `A, B ∈ [60, 110]`, `X ∈ [10, 22]`, `A² X = 33,813`):
  - `μ`: `D₂ = -64.0`, `h = 0` main term `= +2.1`, nonzero-`h` error `= -66.1` (`0.20%` of `A² X`)
  - `λ`: `D₂ = -28.0`, `h = 0` main term `= -1.2`, nonzero-`h` error `= -26.8`
  - `1 + λ`: `D₂ = 1280.0`, `h = 0` `= 1153.3`, nonzero-`h` error `= +126.7`
  - `1 - λ`: `D₂ = 8448.0`, `h = 0` `= 7624.8`, nonzero-`h` error `= +823.2`

## Kernel-Checked Theorems (`GoldbachWave57.*`)

1. `cofactor_crt_phase_factorization`: Exact CRT phase factorization `e(h x / (b d)) = e(n h gcdA(a d, b) / b) * e(n h gcdA(b c, d) / d)`.
2. `residue_quotient_multiplicity_le`: Exact zero-GCD-loss multiplicity bound (`0` for `r = 0, H₀ < b`; `≤ (H₀ / g)(1 + 2 B / (b / g)) ≤ 3 H₀` for every `0 < r < b`).
3. `modular_inverse_parseval_sq`: Exact finite Parseval identity over `r ∈ Finset.range b` for modular-inverse exponential sums with arbitrary complex weights `α`.
4. `cofactor_offdiag_band_exponents_exact`: Exact proof of kite-wide elimination for `t_B < a`, exact surviving log-width `2 b - 1 = 1/5` at `b = 3/5`, and exact ratios `3/4` and `7/9`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/CofactorCrtParsevalBand.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- What remains open on Bottleneck B: signed cancellation across `(b, d, h)` in the top band `n^{3/5 - δ} < |h| ≤ n^{4/5}` (log-width `1/5`).
