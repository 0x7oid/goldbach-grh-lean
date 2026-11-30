import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem pow_cardFactors_le_of_prime_divisors_ge {p m : ℕ} (hm : m ≠ 0)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) : p ^ cardFactors m ≤ m := by
  have product_bound (l : List ℕ) (hl : ∀ q ∈ l, p ≤ q) : p ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have hhead := hl q (by simp)
      have htail := ih (fun r hr => hl r (by simp [hr]))
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hhead htail
  have bound := product_bound m.primeFactorsList (fun q hq =>
    hrough q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rwa [Nat.prod_primeFactorsList hm, ← cardFactors_apply] at bound

private theorem three_le_cardFactors_of_negative_composite {m : ℕ} (hm : 1 < m)
    (hs : liouville m = -1) (hn : ¬m.Prime) : 3 ≤ cardFactors m := by
  have hpositive := cardFactors_pos_iff_one_lt.mpr hm
  have hne1 : cardFactors m ≠ 1 := fun h => hn (cardFactors_eq_one_iff_prime.mp h)
  have hne2 : cardFactors m ≠ 2 := by
    intro h
    rw [liouville_apply (by omega : m ≠ 0), h] at hs
    norm_num at hs
  omega

/-- The least sum admitting a negative-sign pair with all prime factors at least
`p` and a composite summand is `p^3 + p`. -/
theorem Goldbach.LiouvilleRoughThreshold :
    ∀ p : ℕ, p.Prime →
      IsLeast {n : ℕ | ∃ a b : ℕ,
        1 < a ∧ 1 < b ∧ a + b = n ∧
        ArithmeticFunction.liouville a = -1 ∧ ArithmeticFunction.liouville b = -1 ∧
        (∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) ∧
        (∀ q : ℕ, q.Prime → q ∣ b → p ≤ q) ∧
        ¬ (a.Prime ∧ b.Prime)} (p ^ 3 + p) := by
  intro p hp
  have hroughp : ∀ q : ℕ, q.Prime → q ∣ p → p ≤ q := by
    intro q hq hd
    exact (hp.dvd_iff_eq hq.ne_one).mp hd |>.le
  have hp0 : 0 < p := hp.pos
  constructor
  · refine ⟨p ^ 3, p, ?_, hp.one_lt, rfl, ?_, ?_, ?_, hroughp, ?_⟩
    · simpa using Nat.pow_lt_pow_left hp.one_lt (by decide : 3 ≠ 0)
    · rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
      norm_num
    · rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
      norm_num
    · exact fun q hq hd => hroughp q hq (hq.dvd_of_dvd_pow hd)
    · exact fun h => (Nat.Prime.not_prime_pow (by decide : 2 ≤ 3)) h.1
  · intro n hn
    rcases hn with ⟨a, b, ha, hb, hab, hsa, hsb, hra, hrb, hbad⟩
    have hpa := pow_cardFactors_le_of_prime_divisors_ge (by omega : a ≠ 0) hra
    have hpb := pow_cardFactors_le_of_prime_divisors_ge (by omega : b ≠ 0) hrb
    have ha1 : p ≤ a := by
      simpa using (Nat.pow_le_pow_right hp0 (cardFactors_pos_iff_one_lt.mpr ha)).trans hpa
    have hb1 : p ≤ b := by
      simpa using (Nat.pow_le_pow_right hp0 (cardFactors_pos_iff_one_lt.mpr hb)).trans hpb
    by_cases hap : a.Prime
    · have hbp : ¬b.Prime := fun h => hbad ⟨hap, h⟩
      have hb3 := (Nat.pow_le_pow_right hp0
        (three_le_cardFactors_of_negative_composite hb hsb hbp)).trans hpb
      omega
    · have ha3 := (Nat.pow_le_pow_right hp0
        (three_le_cardFactors_of_negative_composite ha hsa hap)).trans hpa
      omega
