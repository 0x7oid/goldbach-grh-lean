import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset
open scoped ComplexConjugate

private theorem orth {s : Nat} [NeZero s] (j k : ZMod s) :
    ∑ x : ZMod s, ZMod.stdAddChar (x*j) * conj (ZMod.stdAddChar (x*k)) =
      if j = k then (s : ℂ) else 0 := by
  have starval (v : ZMod s) : conj (ZMod.stdAddChar v) = ZMod.stdAddChar (-v) := by
    exact AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos s) v
  simp only [starval, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  by_cases he : j = k
  · simp [he, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun hj => (he hj).elim)]
    have hzero : (∑ x : ZMod s, ZMod.stdAddChar ((j-k)*x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar s (sub_ne_zero.mpr he))
    simpa only [mul_comm (j-k)] using hzero

private theorem energy {s : Nat} [NeZero s] (B : ZMod s → ℂ) :
    (∑ x : ZMod s, ‖∑ y, B y * ZMod.stdAddChar (x*y)‖^2) =
      s * ∑ y, ‖B y‖^2 := by
  let F (x : ZMod s) := ∑ y, B y * ZMod.stdAddChar (x*y)
  have coeff (j k : ZMod s) :
      (∑ x : ZMod s, (B j * ZMod.stdAddChar (x*j)) *
         conj (B k * ZMod.stdAddChar (x*k))) =
        (B j * conj (B k)) * (if j = k then (s : ℂ) else 0) := by
    rw [← orth, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul (starRingEnd ℂ)]
    ring
  have diag : (∑ x : ZMod s, F x * conj (F x)) = (s : ℂ) * ∑ j, B j * conj (B j) := by
    let f (x j k : ZMod s) := (B j * ZMod.stdAddChar (x*j)) *
      conj (B k * ZMod.stdAddChar (x*k))
    calc
      _ = ∑ x, ∑ j, ∑ k, f x j k := by
        simp only [F, f, map_sum (starRingEnd ℂ), sum_mul, mul_sum]
        apply sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ x, f x j k := by
        rw [Finset.sum_comm (f := fun x j => ∑ k, f x j k)]
        apply sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by
        simp only [f, coeff, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  have normid (z : ℂ) : z*conj z = (↑(‖z‖^2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  simp only [normid, ← Complex.ofReal_sum] at diag
  exact_mod_cast diag

/-- Large common divisors restrict the modulus count. On the reduced modulus,
the reciprocal factors give a bilinear Fourier form with this energy bound. -/
theorem Goldbach.ReducedKloosterman :
(∀ (N D R : Nat) (S : Finset Nat), 0 < N → 0 < R →
  (∀ q ∈ S, 0 < q ∧ q ≤ 2*D ∧ R ≤ Nat.gcd q N) →
  S.card ≤ N.divisors.card * (2*D/R)) ∧
(∀ (s : Nat) [NeZero s] (A B : ZMod s → Complex),
  ‖Finset.univ.sum (fun x => A x * Finset.univ.sum
    (fun y => B y * ZMod.stdAddChar (x*y)))‖^2 ≤
  s * (Finset.univ.sum (fun x => ‖A x‖^2)) * (Finset.univ.sum (fun y => ‖B y‖^2)))
:= by
  constructor
  · intro N D R S hN hR hS
    let enc (q : Nat) := (Nat.gcd q N, q / Nat.gcd q N)
    calc
      S.card ≤ (N.divisors ×ˢ Finset.Ioc 0 (2*D/R)).card := by
        apply Finset.card_le_card_of_injOn enc
        · intro q hq
          obtain ⟨hp,hd,hg⟩ := hS q hq
          have hg0 := Nat.gcd_pos_of_pos_left N hp
          have hdvd := Nat.gcd_dvd_left q N
          refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q N,hN.ne'⟩,
            mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdvd) hg0,?_⟩⟩
          apply (Nat.le_div_iff_mul_le hR).mpr
          exact (Nat.mul_le_mul_left _ hg).trans ((Nat.div_mul_cancel hdvd).le.trans hd)
        · intro q _ q' _ he
          have h := congrArg (fun z : Nat × Nat => z.2*z.1) he
          simpa [enc, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] using h
      _ = _ := by simp
  · intro s _ A B
    let F (x : ZMod s) := ∑ y, B y * ZMod.stdAddChar (x*y)
    have bound : ‖∑ x, A x * F x‖ ≤ ∑ x, ‖A x‖*‖F x‖ := by
      simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (ZMod s)) (fun x => A x*F x)
    calc
      _ ≤ (∑ x, ‖A x‖*‖F x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) bound 2
      _ ≤ (∑ x, ‖A x‖^2)*(∑ x, ‖F x‖^2) := sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp only [F, energy]; ring
