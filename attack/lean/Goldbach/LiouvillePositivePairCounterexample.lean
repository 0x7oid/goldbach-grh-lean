import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem prime_liouville_ne_one {p : ℕ} (hp : p.Prime) : liouville p ≠ 1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

private theorem no_ordered_positive_pair_of_sum_fourteen {a b : ℕ}
    (ha : Odd a) (hab : a ≤ b) (hsum : a + b = 14)
    (hsa : liouville a = 1) (hsb : liouville b = 1) : False := by
  have hcases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by
    rcases ha with ⟨k, hk⟩
    omega
  rcases hcases with h | h | h | h
  · have hb : b = 13 := by omega
    subst b
    exact prime_liouville_ne_one (by decide : Nat.Prime 13) hsb
  · subst a
    exact prime_liouville_ne_one (by decide : Nat.Prime 3) hsa
  · subst a
    exact prime_liouville_ne_one (by decide : Nat.Prime 5) hsa
  · subst a
    exact prime_liouville_ne_one (by decide : Nat.Prime 7) hsa

/-- The positive-sign pair at twice the prime 7 cannot avoid the factor 2
in both summands. -/
theorem Goldbach.LiouvillePositivePairCounterexample :
    ¬ ∃ a b : ℕ, Odd a ∧ Odd b ∧ a + b = 14 ∧
      ArithmeticFunction.liouville a = 1 ∧ ArithmeticFunction.liouville b = 1 := by
  rintro ⟨a, b, ha, hb, hsum, hsa, hsb⟩
  rcases le_total a b with hab | hba
  · exact no_ordered_positive_pair_of_sum_fourteen ha hab hsum hsa hsb
  · exact no_ordered_positive_pair_of_sum_fourteen hb hba (by omega) hsb hsa
