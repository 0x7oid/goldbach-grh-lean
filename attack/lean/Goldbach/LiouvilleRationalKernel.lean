import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum

open scoped BigOperators

private theorem norm_shifted_geom_sum_le (H : ℕ) {x : ℂ}
    (hx : ‖x‖ = 1) (hx1 : x ≠ 1) :
    ‖∑ h ∈ Finset.range H, x ^ (h + 1)‖ ≤ 2 / ‖x - 1‖ := by
  simp only [pow_succ, ← Finset.sum_mul, Complex.norm_mul, hx, mul_one]
  rw [geom_sum_eq hx1, Complex.norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖x ^ H - 1‖ ≤ ‖x ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
      have h1 : ‖(1 : ℂ)‖ = 1 := by simpa only [Nat.cast_one] using Complex.norm_natCast 1
      rw [Complex.norm_pow, hx, one_pow, h1]
      norm_num

/-- A sum of short geometric kernels retains the diagonal unit-circle node
with an error bounded by the sum of inverse chord distances to other nodes. -/
theorem Goldbach.LiouvilleRationalKernel :
    ∀ (H : ℕ) (s : Finset ℂ) (u : ℂ),
      ‖u‖ = 1 → (∀ r ∈ s, ‖r‖ = 1) →
      ‖(∑ r ∈ s, ∑ h ∈ Finset.range H, (u / r) ^ (h + 1)) -
          (if u ∈ s then (H : ℂ) else 0)‖ ≤
        ∑ r ∈ s.erase u, 2 / ‖u / r - 1‖ := by
  intro H s u hu hs
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hself : (∑ h ∈ Finset.range H, (u / u) ^ (h + 1)) = (H : ℂ) := by
    simp [hu0]
  have hsum :
      (∑ r ∈ s, ∑ h ∈ Finset.range H, (u / r) ^ (h + 1)) -
        (if u ∈ s then (H : ℂ) else 0) =
      ∑ r ∈ s.erase u, ∑ h ∈ Finset.range H, (u / r) ^ (h + 1) := by
    by_cases hmem : u ∈ s
    · simp only [hmem, ite_true]
      rw [← Finset.sum_erase_add _ _ hmem, hself, add_sub_cancel_right]
    · simp [hmem]
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hrnorm := hs r (Finset.mem_of_mem_erase hr)
  have hr0 : r ≠ 0 := by
    intro h
    simp [h] at hrnorm
  apply norm_shifted_geom_sum_le
  · rw [Complex.norm_div, hu, hrnorm, div_one]
  · intro h
    exact (Finset.ne_of_mem_erase hr) ((div_eq_iff hr0).mp h |>.trans (one_mul _) |>.symm)
