import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic.NormNum

open ArithmeticFunction

private theorem negative_composite_has_three_factors {m : ℕ} (hm : 1 < m)
    (hsign : liouville m = -1) (hcomposite : ¬m.Prime) : 3 ≤ m.primeFactorsList.length := by
  have hpositive := cardFactors_pos_iff_one_lt.mpr hm
  have hne1 : cardFactors m ≠ 1 := fun h => hcomposite (cardFactors_eq_one_iff_prime.mp h)
  have hne2 : cardFactors m ≠ 2 := by
    intro h
    rw [liouville_apply (by omega : m ≠ 0), h] at hsign
    norm_num at hsign
  rw [← cardFactors_apply]
  omega

private theorem three_factor_bound {r s t m : ℕ} (hm : m ≠ 0) (hrs : r < s) (hst : s < t)
    (hgap : ∀ q : ℕ, q.Prime → r ≤ q → q = r ∨ q = s ∨ t ≤ q)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ m → r ≤ q)
    (hr2 : ¬ r ^ 2 ∣ m) (hs2 : ¬ s ^ 2 ∣ m) (hlen : 3 ≤ m.primeFactorsList.length) :
    r * s * t ≤ m := by
  have hfactor : ∀ q ∈ m.primeFactorsList, q.Prime ∧ r ≤ q := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    exact ⟨hp, hrough q hp (Nat.dvd_of_mem_primeFactorsList hq)⟩
  have hprod := Nat.prod_primeFactorsList hm
  have hsorted := (Nat.primeFactorsList_sorted m).pairwise
  cases hl : m.primeFactorsList with
  | nil => simp [hl] at hlen
  | cons x rest =>
    cases rest with
    | nil => simp [hl] at hlen
    | cons y rest =>
      cases rest with
      | nil => simp [hl] at hlen
      | cons z tail =>
        rw [hl] at hfactor hprod hsorted
        simp only [List.prod_cons] at hprod
        have hxy : x ≤ y := (List.pairwise_cons.mp hsorted).1 y (by simp)
        have hyz : y ≤ z :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 z (by simp)
        have hx := hfactor x (by simp)
        have hy := hfactor y (by simp)
        have hz := hfactor z (by simp)
        have hfirst : ¬ (x = r ∧ y = r) := by
          rintro ⟨rfl, rfl⟩
          exact hr2 ⟨z * tail.prod, by simpa [pow_two, Nat.mul_assoc] using hprod.symm⟩
        have hy' : s ≤ y := by
          rcases hgap y hy.1 hy.2 with h | h | h
          · exact (hfirst ⟨by omega, h⟩).elim
          · omega
          · omega
        have hz' : t ≤ z := by
          rcases hgap z hz.1 hz.2 with h | h | h
          · omega
          · have hy_eq : y = s := by omega
            subst y
            subst z
            exact (hs2 ⟨x * tail.prod, by
              simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hprod.symm⟩).elim
          · exact h
        have htail : 1 ≤ tail.prod :=
          List.prod_pos (fun q hq => (hfactor q (by simp [hq])).1.pos)
        rw [← hprod]
        simpa [Nat.mul_assoc] using
          Nat.mul_le_mul hx.2 (Nat.mul_le_mul hy' (Nat.mul_le_mul hz' htail))

/-- Excluding the squares of the first two allowed primes raises the
composite threshold for negative Liouville signs. -/
theorem Goldbach.LiouvilleTwoSquares :
    ∀ r s t a b : ℕ, 2 ≤ r → r < s → s < t →
      (∀ q : ℕ, q.Prime → r ≤ q → q = r ∨ q = s ∨ t ≤ q) →
      1 < a → 1 < b →
      ArithmeticFunction.liouville a = -1 → ArithmeticFunction.liouville b = -1 →
      (∀ q : ℕ, q.Prime → q ∣ a → r ≤ q) →
      (∀ q : ℕ, q.Prime → q ∣ b → r ≤ q) →
      ¬ r ^ 2 ∣ a → ¬ s ^ 2 ∣ a → ¬ r ^ 2 ∣ b → ¬ s ^ 2 ∣ b →
      a + b < r * s * t + r → a.Prime ∧ b.Prime := by
  intro r s t a b _ hrs hst hgap ha hb hsa hsb hra hrb har has hbr hbs hsum
  have lower {m : ℕ} (hm : 1 < m) (hr : ∀ q : ℕ, q.Prime → q ∣ m → r ≤ q) : r ≤ m := by
    have hd := Nat.minFac_dvd m
    exact (hr m.minFac (Nat.minFac_prime (by omega)) hd).trans (Nat.le_of_dvd (by omega) hd)
  have bound {m : ℕ} (hm : 1 < m) (hsign : liouville m = -1)
      (hr : ∀ q : ℕ, q.Prime → q ∣ m → r ≤ q) (hr2 : ¬ r ^ 2 ∣ m)
      (hs2 : ¬ s ^ 2 ∣ m) (hcomposite : ¬m.Prime) : r * s * t ≤ m :=
    three_factor_bound (by omega) hrs hst hgap hr hr2 hs2
      (negative_composite_has_three_factors hm hsign hcomposite)
  constructor
  · by_contra h
    have := bound ha hsa hra har has h
    have := lower hb hrb
    omega
  · by_contra h
    have := bound hb hsb hrb hbr hbs h
    have := lower ha hra
    omega
