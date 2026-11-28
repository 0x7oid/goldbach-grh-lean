import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-- Exact low-frequency threshold for the four normalized amplifier constraints
at the balanced three-fifths corner, for both spectral parameters. -/
theorem Goldbach.LowSpectralFrequencies :
∀ (t : Real), 0 ≤ t →
  (∀ θ ∈ ({0, 7/64} : Finset Real),
    (∃ L : Real, 0 ≤ L ∧ t + (1+t)/2 - 3/5 < 0 ∧
      t - (t+L)/2 < 0 ∧ t - (t+3*L)/4 < 0 ∧
      t+L-3/20+max 0 (1+t-8*L)/16 + θ*max 0 (3/5-7*L)/2 < 0) ↔
    t < (if θ = 0 then 7/125 else 7/151))
:= by
  classical
  intro t ht θ hθ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl
  · simp only [zero_mul, zero_div, add_zero, ite_true]
    constructor
    · rintro ⟨L,_,_,hL,_,h⟩
      linarith [le_max_right 0 (1+t-8*L)]
    · intro h
      let L := t+(7/125-t)/4
      refine ⟨L,?_,?_,?_,?_,?_⟩
      all_goals try dsimp [L]
      all_goals try linarith
      rw [max_eq_right (by linarith)]
      linarith
  · norm_num only [show (7/64 : Real) ≠ 0 by norm_num, ite_false]
    constructor
    · rintro ⟨L,_,_,hL,_,h⟩
      linarith [le_max_right 0 (1+t-8*L), le_max_right 0 (3/5-7*L)]
    · intro h
      let L := t+(7/151-t)/4
      refine ⟨L,?_,?_,?_,?_,?_⟩
      all_goals try dsimp [L]
      all_goals try linarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
