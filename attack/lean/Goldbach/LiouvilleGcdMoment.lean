import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors

open scoped BigOperators

private theorem sum_multiples {d : ℕ} (hd : 0 < d) (M : ℕ) (a : ℕ → ℝ) :
    (∑ q ∈ (Finset.range M).filter (fun q => d ∣ q + 1), a (q + 1)) =
      ∑ j ∈ Finset.range (M / d), a (d * (j + 1)) := by
  symm
  apply Finset.sum_bij (fun j _ => d * (j + 1) - 1)
  · intro j hj
    have hle : d * (j + 1) ≤ M := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (Finset.mem_range.mp hj)
    have hpos := Nat.mul_pos hd (Nat.succ_pos j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.sub_lt hpos Nat.one_pos).trans_le hle), by
      rw [Nat.sub_add_cancel hpos]
      exact dvd_mul_right d (j + 1)⟩
  · intro j _ k _ h
    have hj := Nat.mul_pos hd (Nat.succ_pos j)
    have hk := Nat.mul_pos hd (Nat.succ_pos k)
    change d * (j + 1) - 1 = d * (k + 1) - 1 at h
    have heq := congrArg (fun x : ℕ => x + 1) h
    rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel hk] at heq
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd heq)
  · intro q hq
    obtain ⟨hqM, hdiv⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hdiv
    have hkpos : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
    have hle : k ≤ M / d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm, ← hk]
      exact Finset.mem_range.mp hqM
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hk1, ← hk]
    omega
  · intro j _
    rw [Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos j))]

/-- A divisor weight of the gcd can be summed before the coefficient on
each multiple. The coefficient may be signed and depend on the modulus. -/
theorem Goldbach.LiouvilleGcdMoment :
    ∀ (M t : ℕ) (a w : ℕ → ℝ), 0 < t →
      (∑ q ∈ Finset.range M, a (q + 1) *
        ∑ d ∈ (Nat.gcd (q + 1) t).divisors, w d) =
      ∑ d ∈ t.divisors, w d *
        ∑ j ∈ Finset.range (M / d), a (d * (j + 1)) := by
  intro M t a w ht
  have hdivisors (q : ℕ) :
      (Nat.gcd (q + 1) t).divisors = t.divisors.filter (fun d => d ∣ q + 1) := by
    rw [← Nat.divisors_filter_dvd_of_dvd ht.ne' (Nat.gcd_dvd_right (q + 1) t)]
    ext d
    simp only [Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hd, hq, _⟩
      exact ⟨hd, hq⟩
    · rintro ⟨hd, hq⟩
      exact ⟨hd, hq, Nat.dvd_of_mem_divisors hd⟩
  simp_rw [hdivisors, Finset.mul_sum, Finset.sum_filter, mul_comm (a _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [sum_multiples (Nat.pos_of_mem_divisors hd), Finset.mul_sum]
