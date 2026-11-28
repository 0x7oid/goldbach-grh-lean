import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- Each multiplicative character isolates one twisted sum of divisor
coefficients in a prime-modulus cotangent row. Every even mode vanishes. -/
theorem Goldbach.FareyOddCharacters :
∀ (p : Nat) [Fact (Nat.Prime p)] (W : (ZMod p)ˣ → Complex)
    (χ : (ZMod p)ˣ →* Complex),
  let K := fun u : (ZMod p)ˣ =>
    ((Real.cos (Real.pi * ((u : ZMod p).val : Real) / p) /
      Real.sin (Real.pi * ((u : ZMod p).val : Real) / p) : Real) : Complex)
  let C := Finset.univ.sum (fun u : (ZMod p)ˣ => χ u * K u)
  (Finset.univ.sum (fun a : (ZMod p)ˣ =>
    χ a * Finset.univ.sum (fun r : (ZMod p)ˣ => W r * K (a*r))) =
    C * Finset.univ.sum (fun r : (ZMod p)ˣ => W r * χ (r⁻¹))) ∧
  (χ (-1) = 1 → C = 0)
:= by
  intro p hp W χ K C
  have shifted (r : (ZMod p)ˣ) :
      (∑ a : (ZMod p)ˣ, χ (a*r) * K (a*r)) = C :=
    Equiv.sum_comp (Equiv.mulRight r) (fun u => χ u * K u)
  constructor
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    calc
      _ = ∑ a : (ZMod p)ˣ, (χ (a*r) * K (a*r)) * (W r * χ (r⁻¹)) := by
        apply Finset.sum_congr rfl
        intro a _
        have h : χ (a*r) * χ (r⁻¹) = χ a := by rw [← map_mul, mul_inv_cancel_right]
        rw [← h]
        ring
      _ = _ := by rw [← Finset.sum_mul, shifted]
  · intro heven
    have hneg (u : (ZMod p)ˣ) : K (-u) = -K u := by
      have hn : (p : Real) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hu : (u : ZMod p) ≠ 0 := Units.ne_zero u
      have hangle : Real.pi * (((-u : (ZMod p)ˣ) : ZMod p).val : Real) / p =
          Real.pi - Real.pi * ((u : ZMod p).val : Real) / p := by
        rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr (fun h => (hu h).elim),
            Nat.cast_sub (le_of_lt (ZMod.val_lt _))]
        field_simp
      dsimp only [K]
      rw [hangle, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, Complex.ofReal_neg]
    have hn := Equiv.sum_comp (Equiv.mulRight (-1 : (ZMod p)ˣ)) (fun u => χ u * K u)
    change (∑ u : (ZMod p)ˣ, χ (u*(-1)) * K (u*(-1))) = C at hn
    simp_rw [map_mul, heven, mul_one, mul_neg_one, hneg, mul_neg] at hn
    rw [Finset.sum_neg_distrib] at hn
    change -C = C at hn
    exact (neg_eq_self.mp hn)
