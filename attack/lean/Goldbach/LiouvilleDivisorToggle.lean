import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

open scoped BigOperators

/-- In a product-weighted divisor sum, requiring one prime to occur
is equivalent to inserting it into the unrestricted subsets of the other primes. -/
theorem Goldbach.LiouvilleDivisorToggle :
    ∀ (s : Finset ℕ) (p : ℕ) (a : ℕ → ℝ) (g : Finset ℕ → ℝ),
      p ∈ s →
      (∑ d ∈ s.powerset.filter (fun d => p ∈ d),
        (∏ q ∈ d, a q) * g d) =
      a p * (∑ d ∈ (s.erase p).powerset,
        (∏ q ∈ d, a q) * g (insert p d)) := by
  intro s p a g hp
  have hsets :
      s.powerset.filter (fun d => p ∈ d) = (s.erase p).powerset.image (insert p) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hd, hpd⟩
      exact ⟨d.erase p, Finset.erase_subset_erase _ hd, Finset.insert_erase hpd⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨Finset.insert_subset hp (he.trans (Finset.erase_subset _ _)),
        Finset.mem_insert_self _ _⟩
  have hpnot (d : Finset ℕ) (hd : d ∈ (s.erase p).powerset) : p ∉ d :=
    Finset.notMem_of_mem_powerset_of_notMem hd (Finset.notMem_erase _ _)
  rw [hsets, Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.prod_insert (hpnot d hd)]
    ring
  · intro d hd e he h
    simpa [Finset.erase_insert (hpnot d hd), Finset.erase_insert (hpnot e he)] using
      congrArg (fun t : Finset ℕ => t.erase p) h
