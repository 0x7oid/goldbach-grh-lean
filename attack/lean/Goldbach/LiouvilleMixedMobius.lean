import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

open scoped BigOperators
open ArithmeticFunction

/-- The two Möbius factors in the mixed error combine to one signed
divisor factor and one squarefree quotient weight on coprime factors. -/
theorem Goldbach.LiouvilleMixedMobius :
    ∀ (q : ℕ) (w : ℕ → ℕ → ℤ),
      ArithmeticFunction.moebius q *
        (∑ d ∈ q.divisors, ArithmeticFunction.moebius (q / d) * w d (q / d)) =
      ∑ d ∈ q.divisors, if Nat.Coprime d (q / d) then
        ArithmeticFunction.moebius d * ArithmeticFunction.moebius (q / d) ^ 2 * w d (q / d)
        else 0 := by
  intro q w
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hprod : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  split
  · rename_i hcop
    have hmu : moebius q = moebius d * moebius (q / d) := by
      rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, hprod]
    rw [hmu]
    ring
  · rename_i hcop
    have hsq : ¬Squarefree q := by
      intro h
      have hsf : Squarefree (d * (q / d)) := by rwa [hprod]
      exact hcop (Nat.coprime_of_squarefree_mul hsf)
    rw [moebius_eq_zero_of_not_squarefree hsq, zero_mul]
