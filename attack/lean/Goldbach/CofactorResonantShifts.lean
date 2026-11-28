import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Periodic autocorrelation away from zero and the corresponding product
on a reduced Goldbach cofactor fiber. -/
theorem Goldbach.CofactorResonantShifts :
∀ (p : Nat) [Fact (Nat.Prime p)], p ≠ 2 →
  (∀ h : ZMod p, h ≠ 0 →
    Finset.univ.sum (fun x : ZMod p =>
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x+h)) = -1) ∧
  (∀ t u y z : ZMod p, u ≠ 0 → z ≠ 0 → u*y = t*z →
    quadraticChar (ZMod p) y * quadraticChar (ZMod p) z =
    quadraticChar (ZMod p) (t*u))
:= by
  intro p hp hp₂
  let χ := quadraticChar (ZMod p)
  have sq (v : ZMod p) (hv : v ≠ 0) : χ v * χ v = 1 := by
    exact pow_two (χ v) ▸ quadraticChar_sq_one hv
  constructor
  · intro h hh
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have jac : jacobiSum χ χ = -χ (-1) := by
      have j := jacobiSum_nontrivial_inv (quadraticChar_ne_one hchar)
      rwa [(quadraticChar_isQuadratic _).inv] at j
    have changeVar := Equiv.sum_comp (Equiv.mulLeft₀ (-h) (neg_ne_zero.mpr hh))
      (fun x : ZMod p => χ x * χ (x+h))
    change ∑ x : ZMod p, χ x * χ (x+h) = -1
    calc
      _ = ∑ v : ZMod p, χ (-h*v) * χ (-h*v+h) := changeVar.symm
      _ = χ (-1) * ∑ v : ZMod p, χ v * χ (1-v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [show -h*v+h = h*(1-v) by ring,
            show -h*v = (-1)*(h*v) by ring]
        simp only [map_mul]
        calc
          _ = (χ h * χ h) * (χ (-1) * (χ v * χ (1-v))) := by ring
          _ = _ := by rw [sq h hh, one_mul]
      _ = -1 := by
        change χ (-1) * jacobiSum χ χ = -1
        rw [jac, mul_neg, sq (-1) (neg_ne_zero.mpr one_ne_zero)]
  · intro t u y z hu hz heq
    have e := congrArg χ heq
    simp only [map_mul] at e
    change χ y * χ z = χ (t*u)
    rw [map_mul]
    calc
      _ = χ u * (χ u * χ y) * χ z := by rw [← mul_assoc, sq u hu, one_mul]
      _ = χ t * χ u * (χ z * χ z) := by rw [e]; ring
      _ = _ := by rw [sq z hz, mul_one]
