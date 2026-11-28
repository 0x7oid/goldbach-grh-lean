import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem capped (p u v : Real) :
    p + max 0 (max u v)/8 < 0 ↔ p < 0 ∧ 8*p+u < 0 ∧ 8*p+v < 0 := by
  constructor
  · intro h
    have hu := (le_max_left u v).trans (le_max_right 0 (max u v))
    have hv := (le_max_right u v).trans (le_max_right 0 (max u v))
    have hz := le_max_left 0 (max u v)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hp,hu,hv⟩
    simp only [max_def]
    split_ifs <;> linarith

/-- Feasibility and sharp endpoint values of the coupled spectral amplifier
after normalization on the cofactor kite. -/
theorem Goldbach.CoupledSpectralKite :
(∀ a b t : Real, 0 ≤ t → b ≤ a → a ≤ 1 →
  ((∃ L : Real, 0 ≤ L ∧ 1+3*t-a-b < 0 ∧ t+a-b-L < 0 ∧
    2*t + a/2-b-L/2 < 0 ∧ 3*(t-L)/2 < 0 ∧
    2*t-a+b/2+2*L + max 0 (max (1+t+3*a-3*b-8*L) (6*a-4*b-14*L))/8 < 0) ↔
    t < (a+b-1)/3 ∧ t < (3*b-2*a)/8 ∧ t < (7*b-3*a-1)/25 ∧ t < b/9)) ∧
(∀ a b : Real, 3/5 ≤ b → b ≤ a → 2*a+b ≤ 2 →
  11/250 ≤ min ((a+b-1)/3) (min ((3*b-2*a)/8) (min ((7*b-3*a-1)/25) (b/9)))) ∧
(min (((7/10 : Real)+3/5-1)/3) (min ((3*(3/5)-2*(7/10))/8)
  (min ((7*(3/5)-3*(7/10)-1)/25) ((3/5)/9))) = 11/250) ∧
(min (((3/5 : Real)+3/5-1)/3) (min ((3*(3/5)-2*(3/5))/8)
  (min ((7*(3/5)-3*(3/5)-1)/25) ((3/5)/9))) = 7/125)
:= by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b t ht hba ha
    constructor
    · rintro ⟨L,_,h1,h2,_,_,h5⟩
      obtain ⟨h0,hu,hv⟩ := (capped ..).mp h5
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1,h2,h3,h4⟩
      let U := min ((a-b/2-2*t)/2) (min ((5*a-b-1-17*t)/8) (a-8*t))
      have between : t+a-b < U :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith))
      obtain ⟨L,hlo,hhi⟩ := exists_between between
      obtain ⟨hu,hv,hw⟩ := (lt_min_iff.mp hhi).imp_right lt_min_iff.mp
      refine ⟨L,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
      apply (capped ..).mpr
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro a b hb hba hk
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  · norm_num [min_def]
  · norm_num [min_def]
