import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Shift overlaps below the diagonal force a lower bound for the weighted
average squared shift differences. -/
theorem Goldbach.LiouvilleShiftEnergy :
    ∀ (G : Type) [Fintype G] [AddGroup G] (s : Finset G)
      (f w : G → ℝ) (B : ℝ),
      (∀ h ∈ s, 0 ≤ w h) →
      (∀ h ∈ s, ∑ x : G, f (x + h) * f x ≤ B) →
      2 * (∑ h ∈ s, w h) * ((∑ x : G, (f x) ^ 2) - B) ≤
        ∑ h ∈ s, w h * (∑ x : G, (f (x + h) - f x) ^ 2) := by
  intro G _ _ s f w B hw hcorr
  have hshift (h : G) : (∑ x : G, (f (x + h)) ^ 2) = ∑ x : G, (f x) ^ 2 :=
    Equiv.sum_comp (Equiv.addRight h) (fun x => (f x) ^ 2)
  calc
    _ = ∑ h ∈ s, w h * (2 * ((∑ x : G, (f x) ^ 2) - B)) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h hs
      apply mul_le_mul_of_nonneg_left _ (hw h hs)
      calc
        _ ≤ 2 * ((∑ x : G, (f x) ^ 2) - ∑ x : G, f (x + h) * f x) := by
          linarith [hcorr h hs]
        _ = ∑ x : G, (f (x + h) - f x) ^ 2 := by
          calc
            _ = (∑ x : G, ((f (x + h)) ^ 2 + (f x) ^ 2 - 2 * (f (x + h) * f x))) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
              ring
            _ = _ := by
              apply Finset.sum_congr rfl
              intro x _
              ring
