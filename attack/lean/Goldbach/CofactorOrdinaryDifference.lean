import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

private theorem cofactor_residue {n x b y a : Nat} (hn : n = a*x + b*y) :
    n ≡ b*y [MOD x] := by
  rw [hn, Nat.ModEq, Nat.add_comm]
  simp

/-- At a fixed ordinary difference the first coordinate divides a fixed integer,
and the other coordinate lies in one simultaneous residue class. -/
theorem Goldbach.CofactorOrdinaryDifference :
∀ (n b d h E : Nat) (S : Finset (Nat × Nat)),
  let M := ((n : Int)*b - (n : Int)*d - (b : Int)*d*h).natAbs
  let period := fun x : Nat => Nat.lcm (x / Nat.gcd x b) (x / Nat.gcd x d)
  M ≠ 0 →
  (∀ v ∈ S, 0 < v.1 ∧ v.2 ≤ 2*E ∧ ∃ a c : Nat,
    n = a*v.1 + b*v.2 ∧ n = c*v.1 + d*(v.2+h)) →
  S.card ≤ M.divisors.sum (fun x => 2*E / period x + 1)
:= by
  intro n b d h E S M period hM hS
  let blocks (x : Nat) := (Finset.range (2*E/period x+1)).image (fun j => (x,j))
  let code (v : Nat × Nat) := (v.1,v.2 / period v.1)
  have cover : ∀ v ∈ S, code v ∈ M.divisors.biUnion blocks := by
    rintro ⟨x,y⟩ hv
    obtain ⟨hx,hy,a,c,ha,hc⟩ := hS _ hv
    change n = a*x+b*y at ha
    change n = c*x+d*(y+h) at hc
    have hi : (n : Int) = (a : Int)*x+b*y := by exact_mod_cast ha
    have hj : (n : Int) = (c : Int)*x+d*(y+h) := by exact_mod_cast hc
    have ident : (n : Int)*b - (n : Int)*d - (b : Int)*d*h =
        (x : Int)*((b : Int)*c-(a : Int)*d) := by
      nth_rw 1 [hj]
      nth_rw 1 [hi]
      ring
    have hdiv : x ∣ M := by
      refine ⟨((b : Int)*c-(a : Int)*d).natAbs, ?_⟩
      change ((n : Int)*b - (n : Int)*d - (b : Int)*d*h).natAbs = _
      rw [ident, Int.natAbs_mul, Int.natAbs_natCast]
    apply Finset.mem_biUnion.mpr
    refine ⟨x,Nat.mem_divisors.mpr ⟨hdiv,hM⟩,?_⟩
    apply Finset.mem_image.mpr
    exact ⟨y/period x,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hy)),rfl⟩
  have inj : Set.InjOn code (S : Set (Nat × Nat)) := by
    rintro ⟨x,y⟩ hv ⟨x',z⟩ hw he
    change (x,y/period x) = (x',z/period x') at he
    have xx : x = x' := congrArg Prod.fst he
    subst x'
    have eq : y/period x = z/period x := congrArg Prod.snd he
    obtain ⟨hx,_,a,c,ha,hc⟩ := hS _ hv
    obtain ⟨_,_,a',c',ha',hc'⟩ := hS _ hw
    have eb : b*y ≡ b*z [MOD x] :=
      (cofactor_residue ha).symm.trans (cofactor_residue ha')
    have ed : d*(y+h) ≡ d*(z+h) [MOD x] :=
      (cofactor_residue hc).symm.trans (cofactor_residue hc')
    simp only [Nat.mul_add] at ed
    have yz : y ≡ z [MOD period x] :=
      Nat.modEq_and_modEq_iff_modEq_lcm.mp
        ⟨eb.cancel_left_div_gcd hx, (ed.add_right_cancel' _).cancel_left_div_gcd hx⟩
    exact Prod.ext rfl ((Nat.modEq_iff_eq_of_div_eq eq).mp yz)
  calc
    _ ≤ (M.divisors.biUnion blocks).card := Finset.card_le_card_of_injOn code cover inj
    _ ≤ M.divisors.sum (fun x => (blocks x).card) := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.card_image_le.trans (Finset.card_range _).le
