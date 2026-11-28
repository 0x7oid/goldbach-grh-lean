import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

private theorem band_ordered {n h a b k l : Nat}
    (hab : a ≤ b) (hu : h*b < n) (hd : n < (h+1)*a) : k*a + l*b ≠ n := by
  by_cases hkl : k+l ≤ h
  · have upper : k*a + l*b ≤ h*b := calc
      k*a + l*b ≤ k*b + l*b := Nat.add_le_add_right (Nat.mul_le_mul_left k hab) _
      _ = (k+l)*b := (Nat.add_mul ..).symm
      _ ≤ h*b := Nat.mul_le_mul_right b hkl
    omega
  · have lower : (h+1)*a ≤ k*a + l*b := calc
      (h+1)*a ≤ (k+l)*a := Nat.mul_le_mul_right a (by omega)
      _ = k*a + l*a := Nat.add_mul ..
      _ ≤ k*a + l*b := Nat.add_le_add_left (Nat.mul_le_mul_left l hab) _
    omega

/-- Reciprocal-band lattice exclusion and the exact sum over distinct divisor pairs. -/
theorem Goldbach.ReciprocalBand :
(∀ n h a b k l : Nat,
  h*a < n → h*b < n → n < (h+1)*a → n < (h+1)*b → k*a+l*b ≠ n) ∧
(∀ (s : Finset Nat) (f : Nat → Real) (n : Real),
  s.sum (fun a => (s.erase a).sum (fun b => -n*(f a*f b))) =
    -n*((s.sum f)^2 - s.sum (fun a => (f a)^2)))
:= by
  constructor
  · intro n h a b k l ha hb h'a h'b
    by_cases hab : a ≤ b
    · exact band_ordered hab hb h'a
    · rw [Nat.add_comm]
      exact band_ordered (by omega : b ≤ a) ha h'b
  · intro s f n
    have row (a : Nat) (ha : a ∈ s) :
        (s.erase a).sum (fun b => -n*(f a*f b)) =
          (-n*f a)*(s.sum f) - (-n)*(f a)^2 := by
      have h := Finset.sum_erase_add (s := s) f ha
      simp only [← mul_assoc, ← Finset.mul_sum]
      rw [← h]
      ring
    rw [Finset.sum_congr rfl row, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
