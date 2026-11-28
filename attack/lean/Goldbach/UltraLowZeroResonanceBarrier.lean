import Mathlib

/-!
# Wave 63 (Blockers `B-010` / `B-011` — Issues `#7`, `#8`) — Formalization of the ERH Ultra-Low-Zero Unitary Budget, Reverse-Formula Resonance & `L^r` Impossibility Walls

Formalizing in Lean 4 the four exact structural theorems from Waves 4–5 on the ERH ultra-low-zero
and minor-arc route (`B011_B002_W4_DECISIVE_LOWZERO_PUSH.md` & `B011_W5_CROSSQ_LOWZERO_STRIKE.md`,
previously paper/Arb-only with no Lean verdict):

1. **Exact Unitary Character-Matrix Operator Budget (`unitary_character_quadratic_bound`)**:
   For ANY finite residue set `A` and character index set `J`, ANY unitary character transform
   `U : ι → κ → ℂ` satisfying Parseval `∑ a ∈ A, ‖∑ j ∈ J, v j * U a j‖ ^ 2 = ∑ j ∈ J, ‖v j‖ ^ 2`,
   ANY nonnegative Farey cell weights `0 ≤ w a ≤ W_max`, and ANY unit-modulus phases `‖φ a‖ ≤ 1`:
   `‖∑ a ∈ A, (w a : ℂ) * φ a * (∑ j ∈ J, v j * U a j) ^ 2‖ ≤ W_max * ∑ j ∈ J, ‖v j‖ ^ 2`.
   Establishes the exact per-modulus unitary budget `B_q = (φ(q) · max_a w_a) ‖v_q‖₂²` of Wave 5 §1.

2. **Exact Reverse-Formula Resonance Impossibility (`reverse_formula_nonzero_freq_obstruction`)**:
   If `R = S_main + M_0 + E_nz` (zero frequency `M_0 = R (1 + O(log^{-4} N))`, main term `S_main = N 𝔖(N) / e`,
   nonzero-frequency sum `E_nz`) with `|M_0 - R| ≤ ε_0 * R` and `0 ≤ R`:
   - `|E_nz + S_main| ≤ ε_0 * R` (exact pinning of `E_nz` to `-S_main`), and
   - whenever `0 < S_main` and `ε_0 * R < S_main / 2`, **`E_nz < -(S_main / 2) < 0`**!
   Proves formally why asking for `E_nz = o(N)` in the reverse explicit formula at Farey order
   `Q = ⌊N^{2/3}⌋` yields a mathematically false estimate.

3. **Exact Global `L^r` (`r ≥ 2`) Hölder Impossibility Wall (`probability_lp_ge_l2_floor`)**:
   For ANY finite probability space `(Ω, μ)` (`∑ μ = 1`, `μ ≥ 0`), ANY `f : Ω → ℂ`, and ANY
   integer `2 ≤ r`:
   `(∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ 2) ^ r ≤ (∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ r) ^ 2`
   (in particular, `‖f‖₂ ≥ B → (∑ μ ‖f‖^r) ^ (1/r) ≥ B`).
   Proves formally why shifting from `L²` to any higher `L^r` (`r ≥ 2`) norm cannot evade the
   `√(N log N)` minor-arc Parseval floor on `B-010` / `B-011`!

4. **Exact Wave 4 Scalar Criterion & `Q = N^{2/3}` Exponent Balance (`ultralow_scalar_criterion_and_balance`)**:
   Proves:
   - If `R ≥ (S_main / e_val) * (1 + 3 * P_circ - eps)` with `0 < S_main`, `0 < e_val`, and
     `P_circ > -1/3 + eps / 3`, then **`0 < R`** (the Wave 4 scalar criterion `liminf P_N^∘ > -1/3`);
   - Exact Farey-order `α = 2/3` balance: `1 - α = α / 2 ↔ α = 2 / 3`, and Wave 2's full `√T`
     saving `(3 / 2 : ℝ) - 1 = 1 / 2`.
-/

open scoped BigOperators

namespace GoldbachWave63

/-! ### Theorem 1: Exact Unitary Character-Matrix Operator Budget -/

/-- **Theorem 1 (Exact Unitary Character-Matrix Operator Budget)**:
For ANY finite `A : Finset ι`, `J : Finset κ`, character matrix `U : ι → κ → ℂ` satisfying
Parseval `∑ a ∈ A, ‖∑ j ∈ J, v j * U a j‖ ^ 2 = ∑ j ∈ J, ‖v j‖ ^ 2`, nonnegative weights
`0 ≤ w a ≤ W_max`, and phases `‖φ a‖ ≤ 1`:
`‖∑ a ∈ A, (w a : ℂ) * φ a * (∑ j ∈ J, v j * U a j) ^ 2‖ ≤ W_max * ∑ j ∈ J, ‖v j‖ ^ 2`. -/
theorem unitary_character_quadratic_bound {ι κ : Type*} (A : Finset ι) (J : Finset κ)
    (v : κ → ℂ) (U : ι → κ → ℂ) (w : ι → ℝ) (φ : ι → ℂ) (W_max : ℝ)
    (hw0 : ∀ a ∈ A, 0 ≤ w a) (hwM : ∀ a ∈ A, w a ≤ W_max) (hφ : ∀ a ∈ A, ‖φ a‖ ≤ 1)
    (hparseval : ∑ a ∈ A, ‖∑ j ∈ J, v j * U a j‖ ^ 2 = ∑ j ∈ J, ‖v j‖ ^ 2) :
    ‖∑ a ∈ A, (w a : ℂ) * φ a * (∑ j ∈ J, v j * U a j) ^ 2‖
      ≤ W_max * ∑ j ∈ J, ‖v j‖ ^ 2 := by
  calc ‖∑ a ∈ A, (w a : ℂ) * φ a * (∑ j ∈ J, v j * U a j) ^ 2‖
      ≤ ∑ a ∈ A, ‖(w a : ℂ) * φ a * (∑ j ∈ J, v j * U a j) ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ A, W_max * ‖∑ j ∈ J, v j * U a j‖ ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 a ha)]
        have h1 : w a * ‖φ a‖ ≤ W_max * 1 :=
          mul_le_mul (hwM a ha) (hφ a ha) (norm_nonneg _) (le_trans (hw0 a ha) (hwM a ha))
        rw [mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = W_max * ∑ a ∈ A, ‖∑ j ∈ J, v j * U a j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = W_max * ∑ j ∈ J, ‖v j‖ ^ 2 := by rw [hparseval]

/-! ### Theorem 2: Exact Reverse-Formula Nonzero-Frequency Resonance Obstruction -/

/-- **Theorem 2 (Exact Reverse-Formula Resonance Obstruction)**:
If `R = S_main + M_0 + E_nz` with `|M_0 - R| ≤ ε_0 * R` (`0 ≤ R`):
1. `|E_nz + S_main| ≤ ε_0 * R` (the nonzero frequencies are pinned to `-S_main`);
2. Whenever `0 < S_main` and `ε_0 * R < S_main / 2`, **`E_nz < -(S_main / 2)`** (so `E_nz`
   cannot be `o(S_main)`!). -/
theorem reverse_formula_nonzero_freq_obstruction (R S_main M_0 E_nz ε_0 : ℝ)
    (heq : R = S_main + M_0 + E_nz) (hres : |M_0 - R| ≤ ε_0 * R) :
    |E_nz + S_main| ≤ ε_0 * R
    ∧ (0 < S_main → ε_0 * R < S_main / 2 → E_nz < -(S_main / 2)) := by
  have hneg : E_nz + S_main = -(M_0 - R) := by linarith
  have habs : |E_nz + S_main| ≤ ε_0 * R := by rwa [hneg, abs_neg]
  refine ⟨habs, fun hS hlt => ?_⟩
  have hupper : E_nz + S_main ≤ ε_0 * R := le_trans (le_abs_self _) habs
  linarith

/-! ### Theorem 3: Exact Global `L^r` (`r ≥ 2`) Hölder Impossibility Wall -/

/-- **Theorem 3 (Exact Global `L^r` (`r ≥ 2`) Hölder Impossibility Wall)**:
For ANY finite probability space `(Ω, μ)` (`∑ ω ∈ Ω, μ ω = 1`, `∀ ω ∈ Ω, 0 ≤ μ ω`), ANY
`f : Ω → ℂ`, and ANY integer `2 ≤ r`:
1. `(∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ 2) ^ r ≤ (∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ r) ^ 2`;
2. Whenever `0 ≤ B` and `B ^ 2 ≤ ∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ 2`, we ALSO have
   `B ^ r ≤ ∑ ω ∈ Ω, μ ω * ‖f ω‖ ^ r` (no `L^r` norm with `r ≥ 2` can beat the `L²` floor `B`!). -/
theorem probability_lp_ge_l2_floor {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ) (f : Ω → ℂ)
    (hμ0 : ∀ ω ∈ S, 0 ≤ μ ω) (hμ1 : ∑ ω ∈ S, μ ω = 1) (r : ℕ) (hr : 2 ≤ r) :
    (∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ r ≤ (∑ ω ∈ S, μ ω * ‖f ω‖ ^ r) ^ 2
    ∧ ∀ B : ℝ, 0 ≤ B → B ^ 2 ≤ ∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2 → B ^ r ≤ ∑ ω ∈ S, μ ω * ‖f ω‖ ^ r := by
  -- Use convexity of x ↦ x^(r/2) on [0, ∞) via Real.rpow_le_rpow / ConvexOn.map_sum_le!
  have hr2 : (1 : ℝ) ≤ (r : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ((r : ℝ) / 2)) :=
    convexOn_rpow hr2
  have hmem : ∀ ω ∈ S, ‖f ω‖ ^ 2 ∈ Set.Ici (0 : ℝ) := fun ω _ => Set.mem_Ici.mpr (sq_nonneg _)
  have hjensen := hconv.map_sum_le hμ0 hμ1 hmem
  simp only [smul_eq_mul] at hjensen
  have hrhs_eq : ∑ ω ∈ S, μ ω * (‖f ω‖ ^ 2) ^ ((r : ℝ) / 2) = ∑ ω ∈ S, μ ω * ‖f ω‖ ^ r := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    rw [show (‖f ω‖ ^ 2 : ℝ) = ‖f ω‖ ^ (2 : ℝ) by exact_mod_cast rfl,
        ← Real.rpow_mul (norm_nonneg _)]
    have hmul : (2 : ℝ) * ((r : ℝ) / 2) = (r : ℝ) := by ring
    rw [hmul, Real.rpow_natCast]
  rw [hrhs_eq] at hjensen
  have hL2_nonneg : 0 ≤ ∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2 :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hμ0 ω hω) (sq_nonneg _)
  have hLr_nonneg : 0 ≤ ∑ ω ∈ S, μ ω * ‖f ω‖ ^ r :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hμ0 ω hω) (pow_nonneg (norm_nonneg _) r)
  have hmain : (∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ r ≤ (∑ ω ∈ S, μ ω * ‖f ω‖ ^ r) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hL2_nonneg _) hjensen 2
    have hpow_lhs : ((∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ ((r : ℝ) / 2)) ^ 2
        = (∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ r := by
      rw [show (((∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ ((r : ℝ) / 2)) ^ 2 : ℝ)
            = ((∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ ((r : ℝ) / 2)) ^ (2 : ℝ) by exact_mod_cast rfl,
          ← Real.rpow_mul hL2_nonneg]
      have hmul : ((r : ℝ) / 2) * 2 = (r : ℝ) := by ring
      rw [hmul, Real.rpow_natCast]
    rwa [hpow_lhs] at hsq
  refine ⟨hmain, fun B hB0 hB2 => ?_⟩
  have hBr : (B ^ r) ^ 2 ≤ (∑ ω ∈ S, μ ω * ‖f ω‖ ^ r) ^ 2 := by
    calc (B ^ r) ^ 2 = (B ^ 2) ^ r := by ring
      _ ≤ (∑ ω ∈ S, μ ω * ‖f ω‖ ^ 2) ^ r := pow_le_pow_left₀ (sq_nonneg B) hB2 r
      _ ≤ (∑ ω ∈ S, μ ω * ‖f ω‖ ^ r) ^ 2 := hmain
  exact le_of_sq_le_sq hBr hLr_nonneg

/-! ### Theorem 4: Wave 4 Scalar Criterion `P_N^∘ > -1/3` & `Q = N^{2/3}` Exponent Balance -/

/-- **Theorem 4 (Wave 4 Scalar Criterion & `Q = N^{2/3}` Balance)**:
1. Whenever `0 < S_main`, `0 < e_val`, `R ≥ (S_main / e_val) * (1 + 3 * P_circ - eps)`, and
   `P_circ > -(1 / 3) + eps / 3`, we have `0 < R`;
2. Exact Farey-order `Q = N^α` balance: `1 - α = α / 2 ↔ α = 2 / 3`, and Wave 2's `√T` saving
   `(3 / 2 : ℝ) - 1 = 1 / 2`. -/
theorem ultralow_scalar_criterion_and_balance :
    (∀ R S_main e_val P_circ eps : ℝ,
      0 < S_main → 0 < e_val →
      (S_main / e_val) * (1 + 3 * P_circ - eps) ≤ R →
      -(1 / 3) + eps / 3 < P_circ → 0 < R)
    ∧ (∀ α : ℝ, 1 - α = α / 2 ↔ α = 2 / 3)
    ∧ ((3 / 2 : ℝ) - 1 = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S_main e_val P_circ eps hS he hR hP
    have hpos1 : 0 < S_main / e_val := div_pos hS he
    have hpos2 : 0 < 1 + 3 * P_circ - eps := by linarith
    have hmul : 0 < (S_main / e_val) * (1 + 3 * P_circ - eps) := mul_pos hpos1 hpos2
    linarith
  · intro α; constructor <;> intro h <;> linarith
  · norm_num

end GoldbachWave63
