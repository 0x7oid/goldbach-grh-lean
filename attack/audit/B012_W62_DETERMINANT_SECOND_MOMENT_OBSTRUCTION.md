# Wave 62. Formalization of the `GL₂` Determinant Phase Collapse & Cauchy–Schwarz Self-Defeat Obstruction

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-012` / Issue `#9` (Bottleneck B — kernel-formalizing the four structural obstructions of `B012_W6_GL2_DETERMINANT_STRIKE.md`, previously paper-only with no Lean verdict).
**Lean file:** [`DeterminantSecondMomentObstruction.lean`](../lean/Goldbach/DeterminantSecondMomentObstruction.lean)

## Summary of Results

Formalizes in Lean 4 all four structural barrier theorems of Wave 6 (`B012_W6_GL2_DETERMINANT_STRIKE.md`) on the reflected-prime determinant `q₂ p₁ - q₁ p₂ = N (q₂ - q₁)` and its Cauchy–Schwarz second moment:

1. **Exact `GL₂` Determinant Kloosterman-Phase Collapse (`determinant_phase_collapse_eq`):**
   For coprime `q₁, q₂` (`0 < q₂`) and `h = N (q₂ - q₁)`, `(q₂ : ℤ) ∣ (h · gcdA(q₁, q₂) + N)`, so for every Poisson frequency `k : ℤ`, `e(-k h q₁⁻¹ / q₂) = e(k N / q₂)`. The inverse `q₁⁻¹` cancels identically from the direct Poisson phase, explaining formally why direct `GL₂` spectral averaging finds no inverse-`q₁` Kloosterman twist.
2. **Exact Affine Lattice Bijection (`determinant_affine_lattice_iff`):**
   For coprime `0 < q₁, q₂` and `p₁, p₂ < N`, `q₂ p₁ + N q₁ = q₁ p₂ + N q₂` holds iff there exists a unique `r ∈ [1, (N - 1) / max(q₁, q₂)]` with `p₁ + q₁ r = N ∧ p₂ + q₂ r = N`.
3. **Exact Cauchy–Schwarz Second-Moment Self-Defeat Theorem (`cauchy_schwarz_second_moment_self_defeat`):**
   For any finite probability space `(I, μ)` and nonnegative row statistics `T ≥ 0` with mean `s`, second moment `m₂`, and ceiling-2 overshoot `δ = √(∑ μ (T - 2)_+²)`:
   - `s² ≤ m₂ ≤ 2 s + √m₂ · δ`, and
   - at the Selberg ceiling `T ≤ 2`: **`m₂ < 4 ↔ s < 2`**.
   Proves formally why any Cauchy–Schwarz second-moment saving below `4` is strictly equivalent to already having a first-moment parity-breaking saving below `2`!
4. **Exact Local Second-Moment Singular-Series Square (`local_second_moment_eq_singular_series_sq`):**
   For every prime `ℓ` (including `ℓ = 2` and `ℓ ∣ N`), `((ℓ - 1) k_ℓ²) / (ℓ³ (1 - 1/ℓ)⁵) = (ℓ k_ℓ / (ℓ - 1)²)² = s_ℓ²`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/DeterminantSecondMomentObstruction.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
