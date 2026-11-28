# Wave 56. Deshouillers–Iwaniec Spectral Large Sieve + Hecke Factoring on `Γ₀(s₁ s₂)`

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — pushing unconditional full-conductor frequency cutoff to `98.04%` of full `1/5` and pinning the exact `3/320` Ramanujan–Petersson gap).
**Lean file:** [`SpectralHeckeKloostermanKite.lean`](../lean/Goldbach/SpectralHeckeKloostermanKite.lean)

## Summary of Results

Applying **Hecke multiplicativity** `ν_j(n u) = ∑_{d ∣ gcd(n, u)} μ(d) λ_j(n / d) ν_j(u / d)` to pull the large fixed Goldbach target `n` completely out of the Kuznetsov `Γ₀(s₁ s₂)` inner sum inside Wave 54's off-diagonal dispersion, and then applying the classical **Deshouillers–Iwaniec (1982) Theorem 2 Spectral Large Sieve** simultaneously to `u = h₁ s₂ - h₂ s₁ ~ H S` (with `U / q_lev = H / S ≤ 1` and exact multiplicity `≤ 1 + H / s₁ = 1` for `H < s₁`) and `k ~ K = R S² / E` (with `K / q_lev = R / E ≤ 1`), produces the normalized squared exponent:

$$E_{\mathrm{DI}}(a, b, b_2, t, \theta_{\mathrm{RP}}, \theta_\infty) = -\frac{a + b}{2} + \frac{3}{2} b_2 + t + \theta_{\mathrm{RP}} + \theta_\infty (a + b - 1 - t).$$

### Breakthrough Thresholds at `(3/5, 3/5)` (No Pascadi Preprint, No ERH)

| Regime | Frequency / conductor threshold | Comparison |
|---|---|---|
| **Unconditional Kim–Sarnak** (`θ_RP = θ_∞ = 7/64`), optimal `b₂ = t + ε` | **`t < 10/51 ≈ 0.19608`** | **`98.04%` of full `1/5`** (`3.50×` W51's `7/125`, `+63.4%` over W54's `3/25`) |
| **Unconditional Kim–Sarnak**, fixed Heath-Brown `b₂ = 1/5` | **`t < 18/95 ≈ 0.18947`** | `94.74%` of full `1/5` |
| **Unconditional Kim–Sarnak**, reduced `gcd(q, n h)` at FULL `t = 1/5` | **`g₁ + g₂ > 3/640 ≈ 0.00469`** | **`28.4×` sharper than W48's `2/15`** (`14.2×` sharper than W55) |
| **Unconditional Kim–Sarnak**, reduced `gcd(q, n)` at FULL `t = 1/5` | **`g₁ > 3/1475 ≈ 0.00203`** | **`65.6×` sharper than W48's `2/15`** |
| **Exact sharp barrier at FULL `t = 1/5`** | `θ_RP < 1/10` (`X = 1` kills `θ_∞` identically!) | Kim–Sarnak `7/64` misses full `1/5` by **literally `3/320 = 0.009375`** |
| **Conditional Ramanujan–Petersson (`θ_RP = 0`) ALONE** (NO Selberg, `θ_∞ = 7/64`, NO ERH) | **`t < 37/153 ≈ 0.2418 > 1/5`** at `(3/5, 3/5)`; **`t < 1/4 = t_nat`** at `(13/20, 3/5)` | **Clears 100% of full natural frequency `t = 1/5`** on factored moduli! |

## Kernel-Checked Theorems (`GoldbachWave56.*`)

1. `hecke_target_factor_norm_le`: Exact divisor-swap Hecke–Möbius identity and norm bound separating `λ(n / d)` from `∑_{u ∈ U, d ∣ u} a_u ν(u / d)`.
2. `spectral_weighted_cauchy_schwarz`: Exact weighted spectral Cauchy–Schwarz pulling out scalar `‖Λ j‖ ≤ M`.
3. `linear_form_multiplicity_le`: Exact multiplicity bound `≤ 1 + H / s₁` (and `≤ 1` for `H < s₁`) for `h₁ s₂ - h₂ s₁ = u` with coprime `s₁, s₂`.
4. `di_hecke_kite_thresholds_exact`: Exact proof of `10/51`, `18/95`, small-`U'` dyadic stability `-9/32 < 0`, the exact `θ_RP < 1/10` (`7/64 - 1/10 = 3/320`) sharp barrier at full `t = 1/5`, and Ramanujan-only full clearance `37/153 > 1/5` and `1/4`.
5. `di_hecke_reduced_conductor_exact`: Exact unconditional Kim–Sarnak reduced-conductor thresholds `3/640` and `3/1475` at full `t = 1/5`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/SpectralHeckeKloostermanKite.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 5 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- What remains open on Bottleneck A: closing the final `3/320` Ramanujan–Petersson gap at full `t = 1/5` unconditionally (without `θ_RP < 1/10`), and unfactored `(prime q × prime m)` pairs (which carry the prime-pair signal itself per Wave 46).
