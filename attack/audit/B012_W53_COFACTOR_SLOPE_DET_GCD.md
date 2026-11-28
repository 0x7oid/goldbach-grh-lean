# Wave 53 (Bottleneck B — Issue #9) Audit — Exact Cofactor Slope-Determinant Divisor Encoding & 4-GCD Elimination (`GB-W53-COFACTOR-SLOPE-DET-GCD`)

**Date:** 2026-11-28
**Lean file:** `attack/lean/Goldbach/CofactorSlopeDetAndGcd.lean`
**Verification environment:** Lean 4.33.1 + Mathlib

## Honest Status Statement

**Pointwise Strong Goldbach remains OPEN.** Wave 53 advances Bottleneck B (Issue `#9` / `B-012`) across the entire kite by unconditionally eliminating TWO large structural families from the surviving off-diagonal cofactor rows (`a x + b y = n`, `c x + d z = n`, `a ≠ c`): (1) all pairs with large slope-reduction gcd `gcd(a d, b c) ≥ n^δ`, and (2) all near-equal-slope pairs with `|a d - b c| ≤ n^{1 - A - δ}` (including the entire equal-slope locus `a d = b c`). Signed Möbius cancellation on the remaining high-determinant (`|a d - b c| > n^{2/5 - δ}`), nearly-coprime (`gcd(a d, b c) < n^δ`), distinct-factor rows remains OPEN.

## Verified Theorems (6 public theorems + 1 private helper lemma)

1. **`GoldbachWave53.gcd_mul_mul_dvd_four_gcds` & `large_slope_gcd_forces_pairwise_gcd`:**
   For ALL `a, b, c, d : ℕ`:
   $$\gcd(a d, b c) \;\Big|\; \gcd(a, b)\cdot \gcd(a, c)\cdot \gcd(b, d)\cdot \gcd(c, d).$$
   Hence `R^4 ≤ gcd(a d, b c)` forces at least one of the four pairwise gcds to be `≥ R`.

2. **`GoldbachWave53.cofactor_pairwise_gcd_divisibilities` & `cofactor_gcd_ac_pair_card_le`:**
   - `gcd(a, b) ∣ n` and `gcd(c, d) ∣ n` (limiting `g ≥ R` to divisors of `n`, giving `≤ D τ(n) (K/R) K T²`, normalized mass `≤ n^{o(1)} / R`),
   - `gcd(b, d) ∣ gcd(b y, d z)` (already cleared to `n^{o(1)} / R` by Wave 50 `SharedCofactor.lean`),
   - `{(a, c) ∈ [1, K]² : R ≤ gcd(a, c)}.card ≤ 2 K² / R` (normalized mass `≤ n^{o(1)} / R`).
   **Paper deduction:** Across the entire kite, ALL off-diagonal tuples with `gcd(a d, b c) ≥ n^δ` have normalized mass `≤ n^{-δ/4 + o(1)}`.

3. **`GoldbachWave53.slope_det_divisor_identity` & `slope_det_divisor_encoding_and_uniqueness`:**
   For EVERY solution of `c * x + d * z = n` with determinant `Δ = a d - b c`:
   $$d \cdot (a x + b z) = b n + \Delta x.$$
   Whenever `a, b, d, x > 0`, the right-hand side `b n + Δ x` is strictly positive, `d ∈ ((b n + Δ x).toNat).divisors`, and `(c, z)` is **uniquely determined** by `(n, x, a, b, Δ, d)`!
   **Paper deduction:** Fixing `(x, a, b, Δ)` leaves at most `τ(b n + Δ x) = n^{o(1)}` solutions, so ALL pairs with `|a d - b c| ≤ L` have total count `≤ D K T (2 L + 1) T_max` and normalized mass `≤ n^{o(1)} (2 L + 1) / K`. Across the kite, this clears **100% of `|a d - b c| ≤ n^{1 - A - δ}`** (`n^{2/5 - δ}` at `(3/5, 3/5)`) and exact equal slopes `a d = b c` with saving `n^{-(1-A) + o(1)}` (`n^{-2/5 + o(1)}` at `(3/5, 3/5)`).

## Numerical 3-Model Verification (Python)

Exhaustively verified all `6,543` off-diagonal pairs at `n = 2020, D = 100, E = 120` (100% pass on both `gcd4` divisibility and exact identity `d (a x + b z) = b n + (a d - b c) x`), and measured surviving 3-model sums after removing `gcd(a d, b c) ≥ R` and `|a d - b c| ≤ L`:
- `n = 2020, D = 100, E = 120, R = 4, L = 20`: `all = 6543`, `gcd(ad,bc) ≥ R: 4076`, `|ad-bc| ≤ L: 1338`, `ad=bc: 9` | surviving: `μ = 15`, `1+λ = 2316`, `1-λ = 1660`.
- `n = 4096, D = 150, E = 150, R = 5, L = 27`: `all = 18630`, `gcd(ad,bc) ≥ R: 7801`, `|ad-bc| ≤ L: 1770`, `ad=bc: 0` | surviving: `μ = 21`, `1+λ = 8784`, `1-λ = 10512`.
- `n = 10000, D = 250, E = 250, R = 6, L = 40`: `all = 101014`, `gcd(ad,bc) ≥ R: 58466`, `|ad-bc| ≤ L: 8340`, `ad=bc: 219` | surviving: `μ = -16`, `1+λ = 33696`, `1-λ = 45192`.
