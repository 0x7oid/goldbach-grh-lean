import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Nat.Prime.Basic

/-!
# Bridge from `lsernau/grh-lean` to `calr3/ternary-goldbach` and `GoldbachAttack`

This module proves, with zero custom axioms and zero `sorry`, the exact type-level bridge for
blocker `B-018` (issue #14):

1. `lsernau/grh-lean`'s `PrimitiveDirichletLZerosOnLine` (proved as
   `LFunction_eq_zero_re_of_isPrimitive` in `grh-compact/src/Main.lean`) directly implies
   `calr3/ternary-goldbach`'s `PlattGRH` hypothesis (`TernaryGoldbach/Statement.lean`).
2. Combining that implication with `calr3/ternary-goldbach`'s
   `ternary_goldbach_large_of_hypotheses` and `ternary_goldbach_of_hypotheses` yields:
   - `GoldbachAttack.WeakGoldbachFrom (10 ^ 27)` with no finite-range hypothesis; and
   - `GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) → GoldbachAttack.WeakGoldbach`.

Neither external repository is assumed here; their exported theorem types appear explicitly as
hypotheses until both upstream Lean `v4.35.0` builds are independently kernel-replayed.
-/

private theorem platt_of_primitive_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
      (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2) := by
  intro q _ χ hprim
  exact ⟨fun _ _ ρ h0 hpos hlt _ => hGRH q χ hprim ρ hpos hlt h0,
         fun _ _ ρ h0 hpos hlt _ => hGRH q χ hprim ρ hpos hlt h0⟩

private theorem calr3_binary_input_of_attack {B : ℕ}
    (hBG : ∀ n : ℕ, 2 < n → n ≤ B → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) :
    ∀ n : ℕ, Even n → 4 ≤ n → n ≤ B →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n heven h4 hle
  have h2 : 2 < n := Nat.lt_of_lt_of_le (by decide : 2 < 4) h4
  obtain ⟨p, q, hp, hq, hsum⟩ := hBG n h2 hle heven
  exact ⟨p, q, hp, hq, hsum.symm⟩

/-- Exact interface bridge from `lsernau/grh-lean`'s `PrimitiveDirichletLZerosOnLine` and
`calr3/ternary-goldbach`'s two main theorems to `GoldbachAttack.WeakGoldbachFrom (10 ^ 27)` and
`GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) → GoldbachAttack.WeakGoldbach`. -/
theorem Goldbach.GrhPlattBridge :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
  ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)) →
  ∀ n : ℕ, Odd n → 10 ^ 27 ≤ n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n) →
((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)) →
  (∀ n : ℕ, Even n → 4 ≤ n → n ≤ 4 * 10 ^ 18 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
  ∀ n : ℕ, Odd n → 5 < n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n) →
(∀ n : ℕ, 10 ^ 27 ≤ n → Odd n →
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r) ∧
((∀ n : ℕ, 2 < n → n ≤ 4 * 10 ^ 18 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
  ∀ n : ℕ, 5 < n → Odd n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r) := by
  intro hGRH hLarge hFull
  have hPlatt := platt_of_primitive_grh hGRH
  refine ⟨?_, ?_⟩
  · intro n hn hodd
    obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hLarge hPlatt n hodd hn
    exact ⟨p, q, r, hp, hq, hr, hsum.symm⟩
  · intro hBG n h5 hodd
    obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hFull hPlatt (calr3_binary_input_of_attack hBG) n hodd h5
    exact ⟨p, q, r, hp, hq, hr, hsum.symm⟩
