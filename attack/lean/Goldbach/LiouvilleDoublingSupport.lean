import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-- No nonempty set of odd positive central representatives can be closed
under centered doubling when the modulus is not divisible by three. -/
theorem Goldbach.LiouvilleDoublingSupport :
    ∀ (P : ℤ) (f : ℤ → ℤ), ¬ (3 : ℤ) ∣ P →
      (∀ x : ℤ, f x ≠ 0 → 0 < x ∧ 2 * x < P ∧ Odd x) →
      (∀ x : ℤ, f x ≠ 0 →
        (4 * x < P → f (2 * x) ≠ 0) ∧ (P ≤ 4 * x → f (P - 2 * x) ≠ 0)) →
      ∀ x : ℤ, f x = 0 := by
  intro P f hP hsupport hclosed x
  by_contra hx
  have hstep (y : ℤ) (hy : f y ≠ 0) : f (P - 2 * y) ≠ 0 := by
    by_cases hsmall : 4 * y < P
    · have hodd := (hsupport (2 * y) ((hclosed y hy).1 hsmall)).2.2
      obtain ⟨k, hk⟩ := hodd
      omega
    · exact (hclosed y hy).2 (by omega)
  let trajectory : ℕ → ℤ := Nat.rec x (fun _ y => P - 2 * y)
  have hnonzero (k : ℕ) : f (trajectory k) ≠ 0 := by
    induction k with
    | zero => exact hx
    | succ k ih => exact hstep _ ih
  have hexpand (k : ℕ) : 3 * trajectory k - P = (-2) ^ k * (3 * x - P) := by
    induction k with
    | zero => simp [trajectory]
    | succ k ih =>
      change 3 * (P - 2 * trajectory k) - P = _
      calc
        _ = -2 * (3 * trajectory k - P) := by ring
        _ = _ := by rw [ih, pow_succ]; ring
  have hd : 3 * x - P ≠ 0 := by
    intro h
    exact hP ⟨x, by omega⟩
  have hdabs : 1 ≤ |3 * x - P| := by
    have := abs_pos.mpr hd
    omega
  have hpos : 0 < P := by
    have := hsupport x hx
    omega
  let k := P.toNat
  have hbig_nat : P.toNat ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
  have hbig : P ≤ (2 : ℤ) ^ k := by
    rw [← Int.toNat_of_nonneg hpos.le]
    exact_mod_cast hbig_nat
  obtain ⟨hkpos, hkbound, _⟩ := hsupport (trajectory k) (hnonzero k)
  have habs : |3 * trajectory k - P| < P :=
    abs_lt.mpr ⟨by omega, by omega⟩
  have hlower : (2 : ℤ) ^ k ≤ |3 * trajectory k - P| := by
    rw [hexpand, abs_mul, abs_pow, show |(-2 : ℤ)| = 2 by decide]
    exact le_mul_of_one_le_right (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k) hdabs
  exact (not_lt_of_ge (hbig.trans hlower)) habs
