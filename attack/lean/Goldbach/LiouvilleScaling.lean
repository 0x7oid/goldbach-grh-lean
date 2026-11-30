import Mathlib.Data.Nat.Prime.Basic

/-- Classify when scaling both summands by the same factor produces two primes. -/
theorem Goldbach.LiouvilleScaling :
    ∀ c a b : ℕ, ((c * a).Prime ∧ (c * b).Prime) ↔
      (c = 1 ∧ a.Prime ∧ b.Prime) ∨ (c.Prime ∧ a = 1 ∧ b = 1) := by
  intro c a b
  constructor
  · rintro ⟨ha, hb⟩
    by_cases hc : c = 1
    · subst c
      exact Or.inl ⟨rfl, by simpa using ha, by simpa using hb⟩
    · rcases Nat.prime_mul_iff.mp ha with ⟨hp, ha⟩ | ⟨_, h⟩
      · rcases Nat.prime_mul_iff.mp hb with ⟨_, hb⟩ | ⟨_, h⟩
        · exact Or.inr ⟨hp, ha, hb⟩
        · exact (hc h).elim
      · exact (hc h).elim
  · rintro (⟨rfl, ha, hb⟩ | ⟨hc, rfl, rfl⟩)
    · simpa using And.intro ha hb
    · simpa using And.intro hc hc
