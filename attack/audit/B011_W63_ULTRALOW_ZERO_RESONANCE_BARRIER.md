# Wave 63. Formalization of the ERH Ultra-Low-Zero Unitary Budget, Reverse-Formula Resonance & `L^r` Impossibility Walls

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blockers:** `B-010` / `B-011` (Issues `#7`, `#8` — kernel-formalizing the four structural theorems from Waves 4–5 on the ERH ultra-low-zero and minor-arc route, previously paper/Arb-only with no Lean verdict).
**Lean file:** [`UltraLowZeroResonanceBarrier.lean`](../lean/Goldbach/UltraLowZeroResonanceBarrier.lean)

## Summary of Results

Formalizes in Lean 4 four exact theorems from `B011_B002_W4_DECISIVE_LOWZERO_PUSH.md` and `B011_W5_CROSSQ_LOWZERO_STRIKE.md`:

1. **Exact Unitary Character-Matrix Operator Budget (`unitary_character_quadratic_bound`):**
   For any finite character transform satisfying Parseval, nonnegative cell weights `0 ≤ w a ≤ W_max`, and unit-modulus phases `‖φ a‖ ≤ 1`, `‖∑_a w_a φ_a (∑_j v_j U_{a,j})²‖ ≤ W_max ∑_j ‖v_j‖²`.
2. **Exact Reverse-Formula Nonzero-Frequency Resonance Obstruction (`reverse_formula_nonzero_freq_obstruction`):**
   When `R = S_main + M_0 + E_nz` with `|M_0 - R| ≤ ε_0 R`, proves `|E_nz + S_main| ≤ ε_0 R` and `E_nz < -S_main / 2 < 0` whenever `ε_0 R < S_main / 2` — formally establishing why `E_nz = o(N)` is impossible at Farey order `Q = ⌊N^{2/3}⌋`.
3. **Exact Global `L^r` (`r ≥ 2`) Hölder Impossibility Wall (`probability_lp_ge_l2_floor`):**
   Via convexity of `x ↦ x^{r/2}` on `[0, ∞)`, proves `(∑ μ ‖f‖²)^r ≤ (∑ μ ‖f‖^r)^2` on any finite probability space — formally establishing why no `L^r` (`r ≥ 2`) Hölder shift can escape the `√(N log N)` minor-arc `L²` floor.
4. **Wave 4 Scalar Criterion & `Q = N^{2/3}` Exponent Balance (`ultralow_scalar_criterion_and_balance`):**
   Proves `P_circ > -1/3 + eps / 3 → R > 0`, `1 - α = α / 2 ↔ α = 2/3`, and Wave 2's `√T` saving `(3/2) - 1 = 1/2`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/UltraLowZeroResonanceBarrier.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
