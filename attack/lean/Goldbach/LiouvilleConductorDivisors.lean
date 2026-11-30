import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators

/-- Summing the contribution of each divisor over positive multiples
is equivalent to counting its multiples first. -/
theorem Goldbach.LiouvilleConductorDivisors :
    ∀ (M : ℕ) (s : Finset ℕ),
      (∑ d ∈ Finset.range M, ∑ k ∈ s.filter (fun k => k ∣ d + 1), k) =
      ∑ k ∈ s, k * (M / k) := by
  intro M s
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_multiples, Nat.cast_id, Nat.mul_comm]
