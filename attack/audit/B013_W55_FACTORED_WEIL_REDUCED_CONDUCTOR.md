# Wave 55. Factored-Modulus Weil–Estermann on Reduced Conductors

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — reduced-conductor signed CRT discrepancy at full natural frequency `H = n^{1/5}` and across the kite).
**Lean file:** [`FactoredWeilReducedConductor.lean`](../lean/Goldbach/FactoredWeilReducedConductor.lean)

## Summary of Results

Combining Wave 54's factored-modulus Cauchy–Schwarz dispersion in `(r, m)` + classical Weil–Estermann (1961) with reduced conductor `G₁ = gcd(q, n) = n^{g₁}` and `G₂ = gcd(q / G₁, h) = n^{g₂}` (`G = G₁ G₂ = n^g`) yields normalized squared exponents at `(3/5, 3/5)`, FULL natural frequency `t = 1/5`:

- Diagonal: `1/5 - 2 g₁ - g₂ - b₂`
- Zero frequency (`k = 0`): `-1/5 - b₂ - g₁ - g₂`
- Nonzero Weil–Estermann: `1/10 + b₂ / 2 - (5 / 2)(g₁ + g₂)`

shattering Wave 48 (`2/15 = 0.1333`) and Wave 52 (`1/10 = 0.1000`) across every factorization tier using elementary Weil–Estermann alone (zero spectral theory, zero Selberg, zero ERH):

| Factorization tier at `(3/5, 3/5)`, full `t = 1/5` | Required conductor reduction `g = g₁ + g₂` | Gain vs Wave 48 (`2/15 = 0.1333`) |
|---|---|---|
| Balanced semiprime `b₂ = (3/5 - g) / 2` | `g > 1/11 ≈ 0.0909` | `31.8%` sharper |
| Fixed Heath-Brown `b₂ = 1/5` | `g > 2/25 = 0.0800` | `40.0%` sharper |
| Optimal small factor `b₂ = 1/5 - 2 g₁ - g₂ + ε`, general `gcd(q, n h)` | `g > 1/15 ≈ 0.0667` | **`50.0%` sharper (half of W48)** |
| Optimal small factor `b₂`, `gcd(q, n)` only (`g₂ = 0`) | `g₁ > 2/35 ≈ 0.0571` | **`2.33×` sharper** |

Across the entire kite `{3/5 ≤ b ≤ a, 2a + b ≤ 2}` at full natural frequency `t = a + b - 1`, exact feasibility holds whenever `7 g₁ + 6 g₂ > 3 a + 6 b - 5` and `5(g₁ + g₂) > 2 a + 5 b - 4` (`g > 1/15` at `(3/5, 3/5)`, `g > 7/60` at `(7/10, 3/5)`, `g > 1/6` uniformly up to `(2/3, 2/3)`).

## Kernel-Checked Theorems (`GoldbachWave55.*`)

1. `reduced_phase_cancellation_eq`: Exact phase identity `e(n h m⁻¹ / (g₁ g₂ r s)) = e((n / g₁)(h / g₂) m⁻¹ / (r s))` whenever `g₁ ∣ n`, `g₂ ∣ h`, `Nat.Coprime m (g₁ g₂ r s)`.
2. `multiple_Icc_card_le`: Exact multiple count `((Icc 1 M).filter (g ∣ ·)).card ≤ M / g`.
3. `reduced_conductor_weil_corner_exact`: Exact sharp rational thresholds `1/11`, `2/25`, `1/15`, and `2/35` at `(3/5, 3/5)`, `t = 1/5`.
4. `reduced_conductor_weil_full_kite_exact`: Exact full-kite feasibility at `t = a + b - 1`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/FactoredWeilReducedConductor.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
