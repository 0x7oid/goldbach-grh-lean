import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open scoped BigOperators
open ArithmeticFunction

/-- Möbius inversion selects the exact conductor from sums over all
characters whose conductor divides a given modulus. -/
theorem Goldbach.LiouvilleRatioDivisor :
    ∀ f c : ℕ, 0 < f → 0 < c →
      (∑ e ∈ f.divisors.filter (fun e => c ∣ e),
        ArithmeticFunction.moebius (f / e)) =
      (if f = c then (1 : ℤ) else 0) := by
  intro f c hf hc
  by_cases hcf : c ∣ f
  · obtain ⟨m, rfl⟩ := hcf
    have hm : m ≠ 0 := by
      intro h
      simp [h] at hf
    have hsum :
        (∑ e ∈ (c * m).divisors.filter (fun e => c ∣ e), moebius (c * m / e)) =
          ∑ d ∈ m.divisors, moebius (m / d) := by
      symm
      apply Finset.sum_bij (fun d _ => c * d)
      · intro d hd
        have hdvd := Nat.dvd_of_mem_divisors hd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left c hdvd, hf.ne'⟩, dvd_mul_right c d⟩
      · intro d _ e _ h
        exact Nat.eq_of_mul_eq_mul_left hc h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he, hc_e⟩
        obtain ⟨d, rfl⟩ := hc_e
        exact ⟨d, Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left hc (Nat.dvd_of_mem_divisors he), hm⟩, rfl⟩
      · intro d _
        rw [Nat.mul_div_mul_left _ _ hc]
    rw [hsum, Nat.sum_div_divisors, ← coe_zeta_mul_apply, coe_zeta_mul_moebius]
    have heq : c * m = c ↔ m = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hc (by simpa using h)
      · rintro rfl
        simp
    simp [ArithmeticFunction.one_apply, heq]
  · have hnil : f.divisors.filter (fun e => c ∣ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hd, hce⟩ := Finset.mem_filter.mp he
      exact hcf (hce.trans (Nat.dvd_of_mem_divisors hd))
    rw [hnil]
    have hne : f ≠ c := fun h => hcf (h ▸ dvd_refl c)
    simp [hne]
