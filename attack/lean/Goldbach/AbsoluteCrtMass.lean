import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-- Absolute rounding error and the capacity of a positive cofactor row. -/
theorem Goldbach.AbsoluteCrtMass :
(∀ (S : Finset (Nat × Nat)) (hit : Nat × Nat → Bool) (w d : Nat × Nat → Real),
  (∀ v ∈ S, 0 ≤ d v ∧ d v ≤ 1/2) →
  S.sum (fun v => |w v| * d v) ≤
    S.sum (fun v => |w v * ((if hit v then 1 else 0) - d v)|)) ∧
(∀ (n k l D : Nat) (S : Finset (Nat × Nat)), 0 < l →
  (∀ v ∈ S, D < v.1 ∧ v.1 ≤ 2*D ∧ k*v.1 + l*v.2 = n) →
  S.card ≤ D / (l / Nat.gcd l k) + 1)
:= by
  constructor
  · intro S hit w d hd
    apply Finset.sum_le_sum
    intro v hv
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨h0, hhalf⟩ := hd v hv
    cases hit v
    · simp [abs_of_nonneg h0]
    · change d v ≤ |1 - d v|
      rw [abs_of_nonneg (by linarith)]
      linarith
  · intro n k l D S hl hS
    let q := l / Nat.gcd l k
    let bucket (v : Nat × Nat) := (v.1 - D)/q
    calc
      S.card ≤ (Finset.range (D/q + 1)).card := by
        apply Finset.card_le_card_of_injOn bucket
        · intro v hv
          obtain ⟨hlo,hhi,_⟩ := hS v hv
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : v.1-D ≤ D)))
        · rintro ⟨a,b⟩ hv ⟨a',b'⟩ hv' he
          obtain ⟨ha,_,hn⟩ := hS _ hv
          obtain ⟨ha',_,hn'⟩ := hS _ hv'
          change D < a at ha
          change D < a' at ha'
          change k*a + l*b = n at hn
          change k*a' + l*b' = n at hn'
          have eq : k*a ≡ k*a' [MOD l] := by
            have e := congrArg (fun i : Nat => i % l) (hn.trans hn'.symm)
            simpa [Nat.ModEq] using e
          have reduced : a ≡ a' [MOD q] := eq.cancel_left_div_gcd hl
          have shifted : a-D ≡ a'-D [MOD q] :=
            Nat.ModEq.sub_right' (by omega) reduced
          have hadiff := (Nat.modEq_iff_eq_of_div_eq he).mp shifted
          change a-D = a'-D at hadiff
          have haa : a = a' := by omega
          subst a'
          have hbb := Nat.add_left_cancel (hn.trans hn'.symm)
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hl hbb)
      _ = _ := Finset.card_range _
