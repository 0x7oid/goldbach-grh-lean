import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

private theorem residue_of_cofactor (n x c d z : Nat) (h : n = c*x + d*z) :
    n ≡ d*z [MOD x] := by
  rw [h, Nat.ModEq, Nat.add_comm]
  simp

/-- Fix the slope numerator, allow any denominator, and encode the second
right divisor by its quotient modulo x/gcd(x,n). -/
theorem Goldbach.CofactorNumeratorFiber :
∀ (n x a t E : Nat) (S : Finset (Nat × Nat × Nat)),
  0 < x → a*x < n → 0 < t →
  (∀ v ∈ S, 0 < v.1 ∧ v.1 ∣ n-a*x ∧ v.2.2 ≤ 2*E ∧
    ∃ c u : Nat, n = c*x + v.2.1*v.2.2 ∧ u*a*v.2.1 = t*v.1*c) →
  S.card ≤ (n-a*x).divisors.sum (fun b =>
    (t*b*n).divisors.card * (2*E / (x / Nat.gcd x n) + 1))
:= by
  intro n x a t E S hx ha ht hS
  let Q := x / Nat.gcd x n
  let blocks := Finset.range (2*E/Q + 1)
  let choices (b : Nat) := (((t*b*n).divisors ×ˢ blocks).image (fun v => (b,v)))
  let code (v : Nat × Nat × Nat) := (v.1,v.2.1,v.2.2/Q)
  have cover : ∀ v ∈ S, code v ∈ (n-a*x).divisors.biUnion choices := by
    rintro ⟨b,d,z⟩ hv
    obtain ⟨hb, hdiv, hbound, c, u, hn, hratio⟩ := hS _ hv
    change n = c*x + d*z at hn
    change u*a*d = t*b*c at hratio
    change z ≤ 2*E at hbound
    have hfactor : t*b*n = d*(u*a*x+t*b*z) := by
      calc
        _ = t*b*(c*x+d*z) := by rw [← hn]
        _ = t*b*c*x+t*b*(d*z) := by ring
        _ = _ := by rw [← hratio]; ring
    apply Finset.mem_biUnion.mpr
    refine ⟨b, Nat.mem_divisors.mpr ⟨hdiv, by omega⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(d,z/Q), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.mem_divisors.mpr ⟨⟨_,hfactor⟩, Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ht hb) (by omega))⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hbound))
  have inj : Set.InjOn code (S : Set (Nat × Nat × Nat)) := by
    rintro ⟨b,d,z⟩ h ⟨b',d',z'⟩ h' eq
    change (b,d,z/Q) = (b',d',z'/Q) at eq
    have hb : b = b' := congrArg Prod.fst eq
    have hd : d = d' := congrArg (fun w => w.2.1) eq
    have hquot : z/Q = z'/Q := congrArg (fun w => w.2.2) eq
    subst b'
    subst d'
    obtain ⟨_,_,_,c,_,hn,_⟩ := hS _ h
    obtain ⟨_,_,_,c',_,hn',_⟩ := hS _ h'
    have e := residue_of_cofactor n x c d z hn
    have e' := residue_of_cofactor n x c' d z' hn'
    have same : n*z ≡ n*z' [MOD x] := calc
      n*z ≡ d*z'*z [MOD x] := e'.mul_right z
      _ = d*z*z' := by ac_rfl
      _ ≡ n*z' [MOD x] := e.symm.mul_right z'
    have hz := (Nat.modEq_iff_eq_of_div_eq hquot).mp (same.cancel_left_div_gcd hx)
    simp [hz]
  calc
    _ ≤ ((n-a*x).divisors.biUnion choices).card := Finset.card_le_card_of_injOn code cover inj
    _ ≤ (n-a*x).divisors.sum (fun b => (choices b).card) := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      exact Finset.card_image_le.trans (by simp [Finset.card_product, blocks, Q])
