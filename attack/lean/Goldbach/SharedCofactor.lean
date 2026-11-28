import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/-- On the strict cofactor off-diagonal, a shared divisor forces a nonzero
spacing. The part of that divisor lost in cancellation also divides the target. -/
theorem Goldbach.SharedCofactor :
∀ (n x a K g : Nat) (C : Finset Nat), 0 < g → a*x ≤ n → g ∣ n-a*x →
  (∀ c ∈ C, a < c ∧ c ≤ K ∧ c*x ≤ n ∧ g ∣ n-c*x) →
  C.card ≤ K / (g / Nat.gcd g x) ∧ Nat.gcd g x ∣ Nat.gcd x n
:= by
  intro n x a K g C hg ha hga hC
  let r := g / Nat.gcd g x
  have spacing (c : Nat) (hc : c ∈ C) : r ∣ c-a := by
    obtain ⟨hac,_,hcn,hgc⟩ := hC c hc
    have e : a*x ≡ c*x [MOD g] := ((Nat.modEq_iff_dvd' ha).mpr hga).trans
      ((Nat.modEq_iff_dvd' hcn).mpr hgc).symm
    exact (Nat.modEq_iff_dvd' hac.le).mp (e.cancel_right_div_gcd hg)
  constructor
  · calc
      C.card ≤ (Finset.Ioc 0 (K/r)).card := by
        apply Finset.card_le_card_of_injOn (fun c => (c-a)/r)
        · intro c hc
          obtain ⟨hac,hK,_,_⟩ := hC c hc
          have hd := spacing c hc
          have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left ..))
            (Nat.gcd_pos_of_pos_left x hg)
          exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr,
            Nat.div_le_div_right (by omega)⟩
        · intro c hc c' hc' he
          have e := congrArg (fun k : Nat => k*r) he
          change (c-a)/r*r = (c'-a)/r*r at e
          rw [Nat.div_mul_cancel (spacing c hc), Nat.div_mul_cancel (spacing c' hc')] at e
          have := (hC c hc).1
          have := (hC c' hc').1
          omega
      _ = _ := by simp [r]
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right ..)
    have hd1 : Nat.gcd g x ∣ a*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) a
    have hd2 : Nat.gcd g x ∣ n-a*x := (Nat.gcd_dvd_left ..).trans hga
    simpa [Nat.sub_add_cancel ha] using Nat.dvd_add hd2 hd1
