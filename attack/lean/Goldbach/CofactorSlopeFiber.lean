import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-- For a fixed first divisor and cofactor, encode a row of fixed slope ratio
by a divisor of the first remainder and a divisor of the scaled target. -/
theorem Goldbach.CofactorSlopeFiber :
∀ (n x a t u : Nat) (S : Finset (Nat × Nat × Nat)),
  a*x < n → 0 < t →
  (∀ q ∈ S, 0 < q.1 ∧ q.1 ∣ n-a*x ∧
    u*a*q.2.2 = t*q.1*q.2.1 ∧ ∃ z : Nat, q.2.1*x + q.2.2*z = n) →
  S.card ≤ (n-a*x).divisors.sum (fun b => (t*b*n).divisors.card)
:= by
  intro n x a t u S hx ht hS
  let choices (b : Nat) := (t*b*n).divisors.image
    (fun d => (b, u*a*d / (t*b), d))
  have cover : S ⊆ (n-a*x).divisors.biUnion choices := by
    rintro ⟨b,c,d⟩ h
    obtain ⟨hb, hdiv, hratio, z, hz⟩ := hS _ h
    change u*a*d = t*b*c at hratio
    change c*x + d*z = n at hz
    have hfactor : t*b*n = d*(u*a*x + t*b*z) := by
      calc
        t*b*n = t*b*(c*x + d*z) := by rw [hz]
        _ = t*b*c*x + t*b*(d*z) := by ring
        _ = d*(u*a*x + t*b*z) := by rw [← hratio]; ring
    have htb : 0 < t*b := Nat.mul_pos ht hb
    have hn : 0 < n := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨b, Nat.mem_divisors.mpr ⟨hdiv, by omega⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨_, hfactor⟩, Nat.ne_of_gt (Nat.mul_pos htb hn)⟩, ?_⟩
    simp [hratio, Nat.mul_div_cancel_left _ htb]
  calc
    S.card ≤ ((n-a*x).divisors.biUnion choices).card := Finset.card_le_card cover
    _ ≤ (n-a*x).divisors.sum (fun b => (choices b).card) := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le
