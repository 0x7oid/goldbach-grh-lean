import Std

namespace GoldbachWave39

/-- The two cofactor equations, with all three divisor intervals imposed. -/
theorem clipped_row_singleton (p k x y z : Nat) (hp : 3 < p) (hk : 0 < k) :
    (p - 1 < x ∧ x ≤ 2*p - 2 ∧
     2*p - 1 < y ∧ y ≤ 4*p - 2 ∧ 2*p - 1 < z ∧ z ≤ 4*p - 2 ∧
     k*(2*x + y) = k*(5*p) ∧ k*(3*x + z) = k*(5*p)) ↔
    (x = p ∧ y = 3*p ∧ z = 2*p) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, e₁, e₂⟩
    have a := Nat.eq_of_mul_eq_mul_left hk e₁
    have b := Nat.eq_of_mul_eq_mul_left hk e₂
    omega
  · rintro ⟨hx, hy, hz⟩
    subst x
    subst y
    subst z
    have a : 2*p + 3*p = 5*p := by omega
    have b : 3*p + 2*p = 5*p := by omega
    simp only [a, b, and_true]
    omega

/-- Total unsigned mass of the rows retained by a length cutoff. The weights
are natural majorants, for example one per pair of Möbius coefficients. -/
theorem short_row_mass_le (rows : List (List Nat)) (cut weight : Nat)
    (bounded : ∀ row ∈ rows, ∀ w ∈ row, w ≤ weight) :
    ((rows.filter (fun row => row.length ≤ cut)).map List.sum).sum ≤
      rows.length * (cut * weight) := by
  have row_bound (r : List Nat) (h : ∀ w ∈ r, w ≤ weight) :
      r.sum ≤ r.length * weight := by
    induction r with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a (by simp)
      have ht := ih (fun w hw => h w (by simp [hw]))
      omega
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have ht := ih (fun row hr => bounded row (by simp [hr]))
    have hr := row_bound r (bounded r (by simp))
    by_cases h : r.length ≤ cut
    · have hw := Nat.mul_le_mul_right weight h
      simp [h, Nat.succ_mul]
      omega
    · simp [h, Nat.succ_mul]
      omega

end GoldbachWave39

/-- The clipped row and the mass bound used to discard short rows. -/
theorem Goldbach.ClippedCofactorRows :
(∀ (p k x y z : Nat), 3 < p → 0 < k →
  ((p - 1 < x ∧ x ≤ 2*p - 2 ∧
    2*p - 1 < y ∧ y ≤ 4*p - 2 ∧ 2*p - 1 < z ∧ z ≤ 4*p - 2 ∧
    k*(2*x + y) = k*(5*p) ∧ k*(3*x + z) = k*(5*p)) ↔
   (x = p ∧ y = 3*p ∧ z = 2*p))) ∧
(∀ (rows : List (List Nat)) (cut weight : Nat),
  (∀ row ∈ rows, ∀ w ∈ row, w ≤ weight) →
  ((rows.filter (fun row => row.length ≤ cut)).map List.sum).sum ≤
    rows.length * (cut * weight)) :=
  ⟨GoldbachWave39.clipped_row_singleton, GoldbachWave39.short_row_mass_le⟩
