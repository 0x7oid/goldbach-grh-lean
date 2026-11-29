import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

private theorem count_residues (n x b L : Nat) (S : Finset Nat) (hb : 0 < b)
    (hS : ∀ a ∈ S, a < L*b ∧ x*a ≡ n [MOD b]) :
    S.card ≤ L * Nat.gcd b x := by
  let g := Nat.gcd b x
  let period := b/g
  have hfactor : period*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hp : 0 < period := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ hb)
  calc
    S.card ≤ (Finset.range (L*g)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a/period)
      · intro a ha
        apply Finset.mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        simpa [Nat.mul_assoc, Nat.mul_comm g period, hfactor] using (hS a ha).1
      · intro a ha c hc hq
        exact (Nat.modEq_iff_eq_of_div_eq hq).mp
          (((hS a ha).2.trans (hS c hc).2.symm).cancel_left_div_gcd hb)
    _ = _ := Finset.card_range _

private theorem divisor_mass (X t : Nat) (ht : 0 < t) :
    (Finset.Icc 1 X).sum (fun x => if t ∣ x then t else 0) ≤ X := by
  let multiples := (Finset.Icc 1 X).filter (fun x => t ∣ x)
  have card : multiples.card ≤ X/t := by
    calc
      multiples.card ≤ (Finset.Icc 1 (X/t)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x/t)
        · intro x hx
          obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx1,hxX⟩ := Finset.mem_Icc.mp hi
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx1 hd) ht, Nat.div_le_div_right hxX⟩
        · intro x hx y hy he
          have eq := congrArg (fun z : Nat => z*t) he
          simpa [Nat.div_mul_cancel (Finset.mem_filter.mp hx).2,
            Nat.div_mul_cancel (Finset.mem_filter.mp hy).2] using eq
      _ = _ := by simp
  calc
    _ = multiples.card*t := by
      rw [← Finset.sum_filter]
      simp [multiples]
    _ ≤ X/t*t := Nat.mul_le_mul_right _ card
    _ ≤ X := Nat.div_mul_le_self X t

/-- Uniform count of two affine cofactor rows with fixed coprime denominators. -/
theorem Goldbach.CofactorDenominatorPairs :
∀ (n X b d L M : Nat) (S T : Nat → Finset Nat),
  0 < n → 0 < b → 0 < d → Nat.Coprime b d →
  (∀ x ∈ Finset.Icc 1 X, ∀ a ∈ S x, a < L*b ∧ x*a ≡ n [MOD b]) →
  (∀ x ∈ Finset.Icc 1 X, ∀ c ∈ T x, c < M*d ∧ x*c ≡ n [MOD d]) →
  (Finset.Icc 1 X).sum (fun x => (S x).card * (T x).card) ≤
    L*M*X*(Nat.gcd n (b*d)).divisors.card
:= by
  intro n X b d L M S T hn hb hd cop hS hT
  let D := (Nat.gcd n (b*d)).divisors
  let rows := Finset.Icc 1 X
  let mass (x t : Nat) := if t ∣ x then t else 0
  have Dpos : 0 < Nat.gcd n (b*d) := Nat.gcd_pos_of_pos_left _ hn
  have bound (x : Nat) (hx : x ∈ rows) :
      (S x).card * (T x).card ≤ (L*M) * D.sum (mass x) := by
    by_cases hs : (S x).Nonempty
    · by_cases ht : (T x).Nonempty
      · obtain ⟨a,ha⟩ := hs
        obtain ⟨c,hc⟩ := ht
        let u := Nat.gcd b x
        let v := Nat.gcd d x
        have uv : Nat.Coprime u v := cop.of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
        have ux : u ∣ x := Nat.gcd_dvd_right ..
        have vx : v ∣ x := Nat.gcd_dvd_right ..
        have divides_x := uv.mul_dvd_of_dvd_of_dvd ux vx
        have un : u ∣ n := ((hS x hx a ha).2.dvd_iff (Nat.gcd_dvd_left ..)).mp (dvd_mul_of_dvd_left ux a)
        have vn : v ∣ n := ((hT x hx c hc).2.dvd_iff (Nat.gcd_dvd_left ..)).mp (dvd_mul_of_dvd_left vx c)
        have mem : u*v ∈ D := Nat.mem_divisors.mpr ⟨Nat.dvd_gcd
          (uv.mul_dvd_of_dvd_of_dvd un vn) (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)), Dpos.ne'⟩
        have one : u*v ≤ D.sum (mass x) := by
          calc
            u*v = mass x (u*v) := by simp [mass, divides_x]
            _ ≤ _ := Finset.single_le_sum (fun i _ => Nat.zero_le (mass x i)) mem
        calc
          _ ≤ (L*u)*(M*v) := Nat.mul_le_mul (count_residues _ _ _ _ _ hb (hS x hx))
            (count_residues _ _ _ _ _ hd (hT x hx))
          _ = (L*M)*(u*v) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ one
      · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  calc
    _ ≤ rows.sum (fun x => (L*M) * D.sum (mass x)) := Finset.sum_le_sum bound
    _ = (L*M) * D.sum (fun t => rows.sum (fun x => mass x t)) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (L*M) * D.sum (fun _ => X) := by
      apply Nat.mul_le_mul_left
      exact Finset.sum_le_sum fun t ht => divisor_mass X t (Nat.pos_of_mem_divisors ht)
    _ = _ := by simp [D, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
