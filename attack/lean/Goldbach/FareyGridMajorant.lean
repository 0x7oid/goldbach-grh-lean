import Mathlib.Basic.Complex.BigOperators
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum

open scoped BigOperators

/-- The zero coefficient of a nonnegative grid majorant pays at least
one grid point, even when its target interval is much shorter. -/
theorem Goldbach.FareyGridMajorant :
∀ (q : Nat) (ζ : Complex) (freq : Finset Nat) (coeff : Nat → Complex)
  (g : Nat → Real) (c : Real), 0 < q → IsPrimitiveRoot ζ q →
  (∀ h ∈ freq, 0 < h ∧ h < q) →
  (∀ j < q, (g j : Complex) = (c : Complex) +
    freq.sum (fun h => coeff h * (ζ ^ h) ^ j)) →
  (∀ j < q, 0 ≤ g j) → 1 ≤ g 0 → 1 ≤ (q : Real) * c
:= by
  intro q ζ freq coeff g c hq hroot hfreq hrep hnonneg hone
  have orth (h : Nat) (hh : h ∈ freq) :
      ∑ j ∈ Finset.range q, (ζ ^ h) ^ j = 0 := by
    obtain ⟨hpos,hlt⟩ := hfreq h hh
    have hne : ζ ^ h ≠ 1 := fun he =>
      Nat.not_le_of_lt hlt (Nat.le_of_dvd hpos ((hroot.pow_eq_one_iff_dvd h).mp he))
    rw [geom_sum_eq hne, ← pow_mul, Nat.mul_comm h q, pow_mul, hroot.pow_eq_one]
    simp
  have grid : ((∑ j ∈ Finset.range q, g j : Real) : Complex) = ((q : Real) * c : Real) := by
    rw [Complex.ofReal_sum]
    calc
      _ = ∑ j ∈ Finset.range q, ((c : Complex) + ∑ h ∈ freq, coeff h * (ζ ^ h) ^ j) :=
        Finset.sum_congr rfl fun j hj => hrep j (Finset.mem_range.mp hj)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range q) (t := freq)]
        simp [← Finset.mul_sum]
        exact Finset.sum_eq_zero (fun h hh => by rw [orth h hh, mul_zero])
  have total := Complex.ofReal_injective grid
  rw [← total]
  exact hone.trans (Finset.single_le_sum (fun j hj => hnonneg j (Finset.mem_range.mp hj))
    (Finset.mem_range.mpr hq))
