import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem pow_le_prod_of_lower_bound (z : ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, z ≤ p) : z ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have htail := ih (fun q hq => hl q (by simp [hq]))
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hp htail

/-- A negative-sign composite below the fifth power of a lower bound on its
prime factors has an ordered triple of factors with constrained middle factor. -/
theorem Goldbach.LiouvilleNearCubeFactors :
    ∀ N z m : ℕ, 2 ≤ z → 1 < m → m ≤ N → N < z ^ 5 →
      ArithmeticFunction.liouville m = -1 → ¬ m.Prime →
      (∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        z ≤ p ∧ p ≤ q ∧ q ≤ r ∧ p * q * r = m ∧ z * q ^ 2 ≤ N := by
  intro N z m hz hm hmN hN hsign hcomp hrough
  have hm0 : m ≠ 0 := by omega
  have hfactor : ∀ p ∈ m.primeFactorsList, p.Prime ∧ z ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    exact ⟨hpp, hrough p hpp (Nat.dvd_of_mem_primeFactorsList hp)⟩
  have hprod := Nat.prod_primeFactorsList hm0
  have hpow := pow_le_prod_of_lower_bound z m.primeFactorsList (fun p hp => (hfactor p hp).2)
  rw [hprod, ← cardFactors_apply] at hpow
  have hlt : cardFactors m < 5 := by
    by_contra! hge
    have := Nat.pow_le_pow_right (by omega : 0 < z) hge
    omega
  have hpos := cardFactors_pos_iff_one_lt.mpr hm
  have hne1 : cardFactors m ≠ 1 := fun h => hcomp (cardFactors_eq_one_iff_prime.mp h)
  have hne2 : cardFactors m ≠ 2 := by
    intro h
    rw [liouville_apply hm0, h] at hsign
    norm_num at hsign
  have hne4 : cardFactors m ≠ 4 := by
    intro h
    rw [liouville_apply hm0, h] at hsign
    norm_num at hsign
  have hlen : m.primeFactorsList.length = 3 := by
    rw [← cardFactors_apply]
    omega
  obtain ⟨p, q, r, hlist⟩ := List.length_eq_three.mp hlen
  have hsorted := (Nat.primeFactorsList_sorted m).pairwise
  rw [hlist] at hfactor hprod hsorted
  have hp := hfactor p (by simp)
  have hq := hfactor q (by simp)
  have hr := hfactor r (by simp)
  have hpq : p ≤ q := (List.pairwise_cons.mp hsorted).1 q (by simp)
  have hqr : q ≤ r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 r (by simp)
  have heq : p * q * r = m := by
    simpa [Nat.mul_assoc] using hprod
  refine ⟨p, q, r, hp.1, hq.1, hr.1, hp.2, hpq, hqr, heq, ?_⟩
  have hbound := Nat.mul_le_mul hp.2 (Nat.mul_le_mul (Nat.le_refl q) hqr)
  exact (show z * q ^ 2 ≤ m by simpa [pow_two, ← Nat.mul_assoc, heq] using hbound).trans hmN
