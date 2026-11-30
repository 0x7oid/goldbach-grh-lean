import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Binary Goldbach Ramanujan Sums, Singular Series (`S₂(n) > 1.32032`), and Tail Bounds

This module proves from scratch in Lean `v4.36.0` (zero `sorry`, zero `native_decide`,
zero custom axioms) the remaining unconditional analytic lemmas (**Lemmas 2a, 3b, 4a, 4b**)
of `proof/binary_goldbach_exceptional_proof.md`:

1. **Ramanujan sums `c_q(n)` and CRT multiplicativity:**
   - `ramanujanSumC_mul_of_coprime`: `c_{q₁ q₂}(n) = c_{q₁}(n) c_{q₂}(n)` for coprime `q₁, q₂`,
   - `ramanujanSumC_prime`: `c_p(n) = p - 1` if `p ∣ n` else `-1`,
   - `ramanujanSumC_of_squarefree`: exact squarefree Euler product,
   - `sum_abs_aq_le`: `∑_{n ∈ dyadicEvens X} |a_q(n)| ≤ X · b(q) / q²`.
2. **Lemma 3b (singular integral truncation tail `L¹` bound):**
   - `∑_{n ∈ dyadicEvens X} ∑_{q=1}^H |a_q(n)| (q Q / π²) ≤ 2 X^{3/2} (log X)²` for all `X > 4 * 10^18`.
3. **Lemma 4a (infinite binary singular series `S₂(n) > 1.32032`):**
   - Absolute summability `Summable (fun q => |a_q(n)|)` for all `n ≥ 1`,
   - Kernel-checked wheel-30 twin-prime constant bound (7,836 primes through `80,009` +
     wheel-30 tail `299924/299925`) proving `2 ∏_{p ≥ 3} (1 - 1/(p-1)²) ≥ 1.3203205 > 1.32032`,
   - Exact Euler-product limit proving `∑'_{q ≥ 1} a_q(n) > 1.32032` for every even `n ≥ 2`.
4. **Lemma 4b (infinite singular-series tail `L¹` bound):**
   - Discrete Abel summation + exact telescoping inequality
     `(1 + log k)(2k+1)/(k(k+1)²) ≤ 2(F(k-1) - F(k))` for `F(t) = (2 + log t)/t`,
     proving `∑_{n ∈ dyadicEvens X} ∑'_{q > H} |a_q(n)| ≤ 15 √X log X` for all `X > 4 * 10^18`.
-/

namespace Goldbach.BinarySingularSeriesProof

/-! ### 1. Core Definitions -/

private noncomputable def ramanujanSumC (q n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))

private noncomputable def aTerm (q n : ℕ) : ℝ :=
  if 1 ≤ q ∧ Squarefree q then (ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2) else 0

private noncomputable def bFunc (q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1)) else 0

private noncomputable def gFunc (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 1)) else 0

private noncomputable def dyadicEvens (X : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X)

private noncomputable def localFactor (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

/-! ### 2. Elementary Product, Squarefree, and Coprimality Helpers -/

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ihs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                   (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ihs hfs (le_trans hfa hga)

private theorem weierstrass_prod_one_sub_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ihs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                   (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ihs (by linarith)
    nlinarith

private theorem prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hne : n ≠ 0 := hn.ne_zero
  have hfac := Nat.prod_primeFactors_pow_factorization hne
  have hle := (Nat.squarefree_iff_factorization_le_one hne).mp hn
  have h1 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hne (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : n.factorization p ≤ 1 := hle p
    have heq1 : n.factorization p = 1 := by omega
    rw [heq1, pow_one]
  exact h1.symm.trans hfac.symm

private theorem prime_dvd_finset_prod {r : ℕ} (hr : Nat.Prime r) (S : Finset ℕ) :
    r ∣ ∏ p ∈ S, p → ∃ p ∈ S, r ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty, Nat.dvd_one] at h
    exact absurd h hr.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨p, hp, hrp⟩ := ih h2
      exact ⟨p, Finset.mem_insert_of_mem hp, hrp⟩

private theorem primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hprod_ne : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  ext r
  simp only [Nat.mem_primeFactors, ne_eq, hprod_ne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hr_prime, hr_dvd⟩
    obtain ⟨p, hpS, hrp⟩ := prime_dvd_finset_prod hr_prime S hr_dvd
    have hp_prime := hS p hpS
    have : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp hrp
    simpa [this] using hpS
  · intro hrS
    exact ⟨hS r hrS, Finset.dvd_prod_of_mem _ hrS⟩

private theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private theorem totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    rw [Nat.totient_mul hcop, Nat.totient_prime ha_prime, ih hs_prime]

private theorem totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) := by
  conv_lhs => rw [← prod_primeFactors_of_squarefree hq]
  exact totient_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)

private theorem coprime_mul_dvd_iff {a b n : ℕ} (hcop : Nat.Coprime a b) :
    a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
  ⟨fun h => ⟨dvd_trans (dvd_mul_right a b) h, dvd_trans (dvd_mul_left b a) h⟩,
   fun ⟨ha, hb⟩ => hcop.mul_dvd_of_dvd_of_dvd ha hb⟩

private theorem prod_primes_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    rw [coprime_mul_dvd_iff hcop, ih hs_prime]
    simp only [Finset.mem_insert, forall_eq_or_imp]

private theorem coprime_add_mul_right {x y m : ℕ} (h : Nat.Coprime x m) :
    Nat.Coprime (x + y * m) m := by
  refine Nat.coprime_of_dvd fun p hp hpdvd hpm => ?_
  have hpx : p ∣ x := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpm y)).mp hpdvd
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hpx hpm)

private theorem coprime_mod_self {x m : ℕ} (h : Nat.Coprime x m) :
    Nat.Coprime (x % m) m := by
  refine Nat.coprime_of_dvd fun p hp hpdvd hpm => ?_
  have hpx : p ∣ x := by
    rw [← Nat.div_add_mod x m]
    exact dvd_add (dvd_mul_of_dvd_left hpm (x / m)) hpdvd
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hpx hpm)

private theorem card_units_eq_totient (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]

/-! ### 3. Ramanujan Sums: CRT Multiplicativity, Prime Formula, Squarefree Product -/

private theorem exp_neg_two_pi_I_mul_nat (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (-(k : ℂ))) = 1 := by
  have h : 2 * Real.pi * Complex.I * (-(k : ℂ)) =
      (-(k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ))

private theorem ramanujanSumC_one (n : ℕ) : ramanujanSumC 1 n = 1 := by
  unfold ramanujanSumC
  have hset : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
               Nat.coprime_one_right_eq_true, and_true]
    omega
  rw [hset, Finset.sum_singleton]
  simp

private theorem ramanujanSumC_mul_of_coprime {q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (hq2 : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    ramanujanSumC (q₁ * q₂) n = ramanujanSumC q₁ n * ramanujanSumC q₂ n := by
  set U1 := (Finset.range q₁).filter (fun a => Nat.Coprime a q₁)
  set U2 := (Finset.range q₂).filter (fun a => Nat.Coprime a q₂)
  set U12 := (Finset.range (q₁ * q₂)).filter (fun a => Nat.Coprime a (q₁ * q₂))
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hq12_pos : 0 < q₁ * q₂ := Nat.mul_pos (by omega) (by omega)
  have hmaps : ∀ p ∈ U1 ×ˢ U2, f p ∈ U12 := by
    intro ⟨a₁, a₂⟩ hp
    simp only [U1, U2, U12, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨Nat.mod_lt _ hq12_pos, ?_⟩
    apply coprime_mod_self
    apply Nat.Coprime.mul_right
    · exact coprime_add_mul_right (hp.1.2.mul_left hcop.symm)
    · rw [Nat.add_comm]
      exact coprime_add_mul_right (hp.2.2.mul_left hcop)
  have hinj : Set.InjOn f ((U1 ×ˢ U2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hfab
    simp only [U1, U2, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
               Finset.mem_range] at ha hb
    dsimp only [f] at hfab
    have hmod12 : a₁ * q₂ + a₂ * q₁ ≡ b₁ * q₂ + b₂ * q₁ [MOD q₁ * q₂] := hfab
    have hmod1 : a₁ * q₂ ≡ b₁ * q₂ [MOD q₁] := by
      have h1 := hmod12.of_dvd (dvd_mul_right q₁ q₂)
      have hL : a₁ * q₂ + a₂ * q₁ ≡ a₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      have hR : b₁ * q₂ + b₂ * q₁ ≡ b₁ * q₂ [MOD q₁] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact hL.symm.trans (h1.trans hR)
    have hmod2 : a₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
      have h2 := hmod12.of_dvd (dvd_mul_left q₂ q₁)
      have hL : a₁ * q₂ + a₂ * q₁ ≡ a₂ * q₁ [MOD q₂] := by
        rw [Nat.add_comm, Nat.ModEq, Nat.add_mul_mod_self_right]
      have hR : b₁ * q₂ + b₂ * q₁ ≡ b₂ * q₁ [MOD q₂] := by
        rw [Nat.add_comm, Nat.ModEq, Nat.add_mul_mod_self_right]
      exact hL.symm.trans (h2.trans hR)
    have ha1b1 : a₁ ≡ b₁ [MOD q₁] := hmod1.cancel_right_of_coprime hcop
    have ha2b2 : a₂ ≡ b₂ [MOD q₂] := hmod2.cancel_right_of_coprime hcop.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1.1, Nat.mod_eq_of_lt hb.1.1] at ha1b1
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2.1, Nat.mod_eq_of_lt hb.2.1] at ha2b2
    exact Prod.ext ha1b1 ha2b2
  have himg_eq : (U1 ×ˢ U2).image f = U12 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact hmaps p hp
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product,
          card_units_eq_totient, card_units_eq_totient, card_units_eq_totient,
          Nat.totient_mul hcop]
  have hexp_mul : ∀ p ∈ U1 ×ˢ U2,
      Complex.exp (2 * Real.pi * Complex.I * (-((f p * n : ℕ) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (-((p.1 * n : ℕ) : ℂ) / (q₁ : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (-((p.2 * n : ℕ) : ℂ) / (q₂ : ℂ))) := by
    intro ⟨a₁, a₂⟩ _
    set s := a₁ * q₂ + a₂ * q₁
    set t := s / (q₁ * q₂)
    have hs : t * (q₁ * q₂) + f (a₁, a₂) = s := by
      have h := Nat.div_add_mod s (q₁ * q₂)
      dsimp only [t, f, s] at h ⊢
      linarith
    have hq1_ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2_ne : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq12_ne : ((q₁ * q₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((f (a₁, a₂) : ℕ) : ℂ) =
        ((a₁ : ℂ) * (q₂ : ℂ) + (a₂ : ℂ) * (q₁ : ℂ)) - (t : ℂ) * ((q₁ : ℂ) * (q₂ : ℂ)) := by
      have hsC : (t : ℂ) * ((q₁ : ℂ) * (q₂ : ℂ)) + (f (a₁, a₂) : ℂ) =
          (a₁ : ℂ) * (q₂ : ℂ) + (a₂ : ℂ) * (q₁ : ℂ) := by
        exact_mod_cast hs
      linear_combination hsC
    have harg : 2 * Real.pi * Complex.I * (-((f (a₁, a₂) * n : ℕ) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * (-((a₁ * n : ℕ) : ℂ) / (q₁ : ℂ)) +
        2 * Real.pi * Complex.I * (-((a₂ * n : ℕ) : ℂ) / (q₂ : ℂ)) +
        ((t * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hcast]
      field_simp
      ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  change ∑ a ∈ U12, Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) =
    (∑ a ∈ U1, Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q₁ : ℂ)))) *
    (∑ a ∈ U2, Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q₂ : ℂ))))
  rw [← himg_eq, Finset.sum_image (fun a ha b hb h => hinj ha hb h),
      Finset.sum_congr rfl hexp_mul, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]

private theorem ramanujanSumC_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ramanujanSumC p n = if p ∣ n then ((p : ℝ) - 1 : ℂ) else (-1 : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hunits : (Finset.range p).filter (fun a => Nat.Coprime a p) = Finset.Ico 1 p := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨h1, hlt⟩
      refine ⟨hlt, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt
  unfold ramanujanSumC
  rw [hunits]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have h1 : ∀ a ∈ Finset.Ico 1 p,
        Complex.exp (2 * Real.pi * Complex.I * (-((a * (p * k) : ℕ) : ℂ) / (p : ℂ))) = 1 := by
      intro a _
      have harg : -((a * (p * k) : ℕ) : ℂ) / (p : ℂ) = -((a * k : ℕ) : ℂ) := by
        push_cast; field_simp
      rw [harg]
      exact exp_neg_two_pi_I_mul_nat (a * k)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hp1 : 1 ≤ p := hp.one_le
    rw [Nat.cast_sub hp1]
    simp
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (-(n : ℂ) / (p : ℂ)))
    have hpow : ∀ a : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (p : ℂ))) = ζ ^ a := by
      intro a
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hζp : ζ ^ p = 1 := by
      rw [← hpow p]
      have harg : -((p * n : ℕ) : ℂ) / (p : ℂ) = -(n : ℂ) := by
        push_cast; field_simp
      rw [harg]
      exact exp_neg_two_pi_I_mul_nat n
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : -(n : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * Real.pi * Complex.I * (-(n : ℂ) / (p : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
      have hmulC : (-(n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by
        push_cast
        have := congrArg (· * (p : ℂ)) hdiv
        field_simp at this
        simpa [mul_comm] using this
      have hmulZ : -(n : ℤ) = k * (p : ℤ) := Int.cast_injective hmulC
      have hpdvdZ : (p : ℤ) ∣ (n : ℤ) := ⟨-k, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hpdvdZ)
    have hgeom : ∑ a ∈ Finset.range p, ζ ^ a = 0 := by
      rw [geom_sum_eq hζ_ne1 p, hζp, sub_self, zero_div]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
    rw [hsplit, Finset.sum_insert h0not, pow_zero] at hgeom
    calc
      ∑ a ∈ Finset.Ico 1 p, Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (p : ℂ)))
          = ∑ a ∈ Finset.Ico 1 p, ζ ^ a := Finset.sum_congr rfl (fun a _ => hpow a)
      _ = -1 := eq_neg_of_add_eq_zero_right hgeom

private theorem ramanujanSumC_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ramanujanSumC (∏ p ∈ S, p) n =
      ((∏ p ∈ S, if p ∣ n then ((p : ℝ) - 1) else -1 : ℝ) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [ramanujanSumC_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs_pos : 1 ≤ ∏ p ∈ s, p :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_prime p hp).ne_zero))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    rw [ramanujanSumC_mul_of_coprime ha_prime.one_le hs_pos hcop n,
        ramanujanSumC_prime ha_prime n, ih hs_prime]
    split_ifs <;> simp

private theorem ramanujanSum_re_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    (ramanujanSumC q n).re = ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else -1) := by
  conv_lhs => rw [← prod_primeFactors_of_squarefree hq]
  rw [ramanujanSumC_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp) n, Complex.ofReal_re]

private theorem aTerm_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    aTerm q n = ∏ p ∈ q.primeFactors, localFactor n p := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq.ne_zero
  unfold aTerm
  simp only [hq1, hq, and_self, ↓reduceIte]
  rw [ramanujanSum_re_of_squarefree hq n]
  have htot : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_of_squarefree hq, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
  rw [htot, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold localFactor
  split_ifs
  · field_simp
  · ring

private theorem abs_aTerm_of_squarefree {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    |aTerm q n| =
      (∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1)) / ((Nat.totient q : ℝ) ^ 2) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq.ne_zero
  unfold aTerm
  simp only [hq1, hq, and_self, ↓reduceIte]
  rw [ramanujanSum_re_of_squarefree hq n, abs_div,
      abs_of_nonneg (sq_nonneg (Nat.totient q : ℝ)), Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  split_ifs
  · exact abs_of_nonneg (by linarith)
  · norm_num

/-! ### 4. Lemma 2a — Dyadic Average of `|a_q(n)|` and Divisor-Average Bounds -/

private theorem lemma2a_sum_abs_aq_le (X q : ℕ) (hX : 1 ≤ X) (hq1 : 1 ≤ q) (hq : Squarefree q) :
    ∑ n ∈ dyadicEvens X, |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| ≤
      (X : ℝ) * (∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ) ^ 2 := by
  have ha_eq : ∀ n, |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| = |aTerm q n| := by
    intro n; unfold aTerm; rw [if_pos ⟨hq1, hq⟩]
  simp_rw [ha_eq, abs_aTerm_of_squarefree hq]
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) ^ 2 := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    positivity
  have hdiv_pull :
      ∑ n ∈ dyadicEvens X,
        (∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1)) / ((Nat.totient q : ℝ) ^ 2) =
      (∑ n ∈ dyadicEvens X, ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1)) /
        ((Nat.totient q : ℝ) ^ 2) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [hdiv_pull]
  have hexpand : ∀ n : ℕ,
      ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1) =
        ∑ S ∈ q.primeFactors.powerset,
          if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, ((p : ℝ) - 2) else 0 := by
    intro n
    have hterm : ∀ p ∈ q.primeFactors,
        (if p ∣ n then ((p : ℝ) - 1) else 1) = 1 + (if p ∣ n then ((p : ℝ) - 2) else 0) := by
      intro p _; split_ifs <;> ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    by_cases hdvd : (∏ p ∈ S, p) ∣ n
    · simp only [hdvd, ↓reduceIte]
      apply Finset.prod_congr rfl
      intro p hp
      simp only [(prod_primes_dvd_iff hSprime n).mp hdvd p hp, ↓reduceIte]
    · simp only [hdvd, ↓reduceIte]
      have hnotall : ¬ ∀ p ∈ S, p ∣ n := fun h => hdvd ((prod_primes_dvd_iff hSprime n).mpr h)
      push Not at hnotall
      obtain ⟨p₀, hp₀S, hp₀not⟩ := hnotall
      exact Finset.prod_eq_zero hp₀S (by simp only [hp₀not, ↓reduceIte])
  have hmult_bound : ∀ d : ℕ, 1 ≤ d →
      (((dyadicEvens X).filter (fun n => d ∣ n)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    intro d hd
    have hsub : (dyadicEvens X).filter (fun n => d ∣ n) ⊆
        (Finset.Icc 1 X).filter (fun n => d ∣ n) := by
      intro n hn
      simp only [dyadicEvens, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
    have hcard_nat : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
      calc
        ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (X / d)).card := by
          apply Finset.card_le_card_of_injOn (fun n => n / d)
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) (by omega), Nat.div_le_div_right hn.1.2⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            have h := congrArg (· * d) heq
            simpa [Nat.div_mul_cancel hn₁.2, Nat.div_mul_cancel hn₂.2] using h
        _ = X / d := by simp
    have hle1 : (((dyadicEvens X).filter (fun n => d ∣ n)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) hcard_nat
    have hle2 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      rw [le_div_iff₀ hd_r]
      exact_mod_cast Nat.div_mul_le_self X d
    exact le_trans hle1 hle2
  have hnum_le : ∑ n ∈ dyadicEvens X,
      ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1) ≤
      (X : ℝ) * ∏ p ∈ q.primeFactors, (2 * ((p : ℝ) - 1) / (p : ℝ)) := by
    calc
      ∑ n ∈ dyadicEvens X, ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1)
          = ∑ n ∈ dyadicEvens X, ∑ S ∈ q.primeFactors.powerset,
              if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, ((p : ℝ) - 2) else 0 :=
            Finset.sum_congr rfl (fun n _ => hexpand n)
      _ = ∑ S ∈ q.primeFactors.powerset, ∑ n ∈ dyadicEvens X,
              if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, ((p : ℝ) - 2) else 0 := Finset.sum_comm
      _ ≤ ∑ S ∈ q.primeFactors.powerset,
              ((X : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) * ∏ p ∈ S, ((p : ℝ) - 2) := by
            apply Finset.sum_le_sum
            intro S hS
            have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
              Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
            have hd_pos : 1 ≤ ∏ p ∈ S, p :=
              Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).ne_zero))
            have hprod_nonneg : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 2) := by
              apply Finset.prod_nonneg
              intro p hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hSprime p hp).two_le
              linarith
            have hsum_ite :
                ∑ n ∈ dyadicEvens X, (if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, ((p : ℝ) - 2) else 0) =
                  (((dyadicEvens X).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
                    ∏ p ∈ S, ((p : ℝ) - 2) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hsum_ite]
            exact mul_le_mul_of_nonneg_right (hmult_bound _ hd_pos) hprod_nonneg
      _ = (X : ℝ) * ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (((p : ℝ) - 2) / (p : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            rw [Nat.cast_prod, Finset.prod_div_distrib]
            ring
      _ = (X : ℝ) * ∏ p ∈ q.primeFactors, (1 + ((p : ℝ) - 2) / (p : ℝ)) := by
            rw [Finset.prod_one_add]
      _ = (X : ℝ) * ∏ p ∈ q.primeFactors, (2 * ((p : ℝ) - 1) / (p : ℝ)) := by
            congr 1
            apply Finset.prod_congr rfl
            intro p hp
            have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
            field_simp
            ring
  have halg : ((X : ℝ) * ∏ p ∈ q.primeFactors, (2 * ((p : ℝ) - 1) / (p : ℝ))) /
        ((Nat.totient q : ℝ) ^ 2) =
      (X : ℝ) * (∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ) ^ 2 := by
    have hq_prod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← prod_primeFactors_of_squarefree hq]
      rw [Nat.cast_prod]
    have htot_prod : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      rw [totient_of_squarefree hq, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
    rw [hq_prod, htot_prod, ← Finset.prod_pow, ← Finset.prod_pow,
        mul_div_assoc, mul_div_assoc, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  calc
    (∑ n ∈ dyadicEvens X, ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℝ) - 1) else 1)) /
        ((Nat.totient q : ℝ) ^ 2)
        ≤ ((X : ℝ) * ∏ p ∈ q.primeFactors, (2 * ((p : ℝ) - 1) / (p : ℝ))) /
            ((Nat.totient q : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum_le (le_of_lt htot_pos)
    _ = (X : ℝ) * (∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ) ^ 2 := halg

/-! ### 5. Self-Contained Lemma 2 Divisor-Average Bounds (`B(N)` and `∑ b(q)/q`) -/

private theorem harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp : n + 1 ∉ Finset.Icc 1 n)]
    have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hn1_pos)] at hle
    have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith

private theorem sum_tau_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hswap_nat : ∑ m ∈ Finset.Icc 1 N, m.divisors.card =
      ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card := by
    calc
      ∑ m ∈ Finset.Icc 1 N, m.divisors.card
          = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hm0 : m ≠ 0 := by simp only [Finset.mem_Icc] at hm; omega
            have hleN : m ≤ N := (Finset.mem_Icc.mp hm).2
            rw [← Finset.card_filter]; congr 1; ext d
            simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
                     le_trans (Nat.le_of_dvd (by omega) hd) hleN⟩, hd⟩,
                   fun ⟨_, hd⟩ => ⟨hd, hm0⟩⟩
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then 1 else 0) := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card := by
            apply Finset.sum_congr rfl; intro d _; rw [Finset.card_filter]
  have hmult_card : ∀ d ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hcard_nat : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
      calc
        ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ (Finset.Icc 1 (N / d)).card := by
          apply Finset.card_le_card_of_injOn (fun m => m / d)
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd_pos, Nat.div_le_div_right hm.1.2⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
            have h := congrArg (· * d) heq
            simpa [Nat.div_mul_cancel hm₁.2, Nat.div_mul_cancel hm₂.2] using h
        _ = N / d := by simp
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ))]
      exact_mod_cast Nat.div_mul_le_self N d
    exact le_trans (by exact_mod_cast hcard_nat) hdiv_le
  calc
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)
        = ∑ d ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) := by
          exact_mod_cast hswap_nat
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := Finset.sum_le_sum hmult_card
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N hN) (by positivity)

private theorem sum_tau_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) / (m : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
  have hinner : ∀ m ∈ Finset.Icc 1 N,
      (m.divisors.card : ℝ) / (m : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by simp only [Finset.mem_Icc] at hm; omega
    have hleN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : (Finset.Icc 1 N).filter (fun d => d ∣ m) = m.divisors := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hd⟩ => ⟨hd, hm0⟩,
             fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
               le_trans (Nat.le_of_dvd (by omega) hd) hleN⟩, hd⟩⟩
    rw [hset]; ring
  have hcol : ∀ d ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) ≤
        ((1 : ℝ) / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    set F := (Finset.Icc 1 N).filter (fun m => d ∣ m)
    have hinj : Set.InjOn (fun m => m / d) (F : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      simp only [F, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      have h := congrArg (· * d) heq
      simpa [Nat.div_mul_cancel hm₁.2, Nat.div_mul_cancel hm₂.2] using h
    have hsub : F.image (fun m => m / d) ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd_pos, le_trans (Nat.div_le_self m d) hm.1.2⟩
    calc
      ∑ m ∈ F, (1 : ℝ) / (m : ℝ)
          = ∑ m ∈ F, (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / ((m / d : ℕ) : ℝ)) := by
            apply Finset.sum_congr rfl; intro m hm
            have hmul : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
            rw [← hmul]; ring
      _ = ∑ k ∈ F.image (fun m => m / d), (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / (k : ℝ)))
              (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hH_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) :=
          Finset.sum_congr rfl hinner
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) / (m : ℝ) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 N, ((1 : ℝ) / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum hcol
    _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hH_nonneg (harmonic_le_one_add_log N hN) 2

private theorem squarefree_divisors_card {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  have hprod_eq := prod_primeFactors_of_squarefree hn
  have hbij : n.divisors = n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hd, _⟩
      refine ⟨d.primeFactors, ?_, prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd)⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, hn.ne_zero⟩
    · rintro ⟨S, hSsub, rfl⟩
      exact ⟨by rw [← hprod_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub, hn.ne_zero⟩
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)),
         primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp))] at this
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powerset]

private theorem gFunc_nonneg (d : ℕ) : 0 ≤ gFunc d := by
  unfold gFunc; split_ifs with h
  · apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  · rfl

private theorem bFunc_le_conv (q : ℕ) :
    bFunc q ≤ ∑ d ∈ q.divisors, gFunc d * ((q / d).divisors.card : ℝ) := by
  by_cases hsq : Squarefree q
  · have hprod_q := prod_primeFactors_of_squarefree hsq
    have hbij : q.divisors = q.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨d.primeFactors, ?_, prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd)⟩
        intro p hp
        exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, hsq.ne_zero⟩
      · rintro ⟨S, hSsub, rfl⟩
        exact ⟨by rw [← hprod_q]; exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub, hsq.ne_zero⟩
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
        (q.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have := congrArg Nat.primeFactors heq
      rwa [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)),
           primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp))] at this
    have heq_rhs : ∑ d ∈ q.divisors, gFunc d * ((q / d).divisors.card : ℝ) =
        ∑ S ∈ q.primeFactors.powerset,
          (∏ p ∈ S, (2 / ((p : ℝ) - 1))) * (∏ _p ∈ q.primeFactors \ S, (2 : ℝ)) := by
      rw [hbij, Finset.sum_image hinj]
      apply Finset.sum_congr rfl; intro S hS
      have hSsub : S ⊆ q.primeFactors := Finset.mem_powerset.mp hS
      have hpS : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
      have hpRest : ∀ p ∈ q.primeFactors \ S, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      set d := ∏ p ∈ S, p
      set m := ∏ p ∈ q.primeFactors \ S, p
      have hdm : m * d = q := by
        simpa [d, m, hprod_q] using Finset.prod_sdiff (f := fun p : ℕ => p) hSsub
      have hd_sq : Squarefree d := hsq.squarefree_of_dvd ⟨m, by rw [mul_comm]; exact hdm.symm⟩
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd ⟨d, hdm.symm⟩
      have hquot : q / d = m := by rw [← hdm, Nat.mul_div_cancel m (Nat.pos_of_ne_zero hd_sq.ne_zero)]
      have hg : gFunc d = ∏ p ∈ S, (2 / ((p : ℝ) - 1)) := by
        unfold gFunc; simp [hd_sq, d, primeFactors_prod_primes hpS]
      have htau : ((q / d).divisors.card : ℝ) = ∏ _p ∈ q.primeFactors \ S, (2 : ℝ) := by
        rw [hquot, squarefree_divisors_card hm_sq, primeFactors_prod_primes hpRest]; simp
      rw [hg, htau]
    have hprod_expand : bFunc q =
        ∑ S ∈ q.primeFactors.powerset,
          (∏ p ∈ S, (2 / ((p : ℝ) - 1))) * (∏ _p ∈ q.primeFactors \ S, (2 : ℝ)) := by
      have hb : bFunc q = ∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1)) := by
        unfold bFunc; simp [hsq]
      rw [hb]
      have hterm : ∀ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1)) = 2 / ((p : ℝ) - 1) + 2 := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_add]
    rw [hprod_expand, heq_rhs]
  · have hb : bFunc q = 0 := by unfold bFunc; simp [hsq]
    rw [hb]
    exact Finset.sum_nonneg (fun d _ => mul_nonneg (gFunc_nonneg d) (by positivity))

private theorem telescoping_recip_from (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have : (a : ℝ) ≠ 0 := by linarith
    have : (a : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  | succ n hn ih =>
    have hsplit : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp : n + 1 ∉ Finset.Icc a n), ih]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hsub]
    field_simp; ring

private theorem sum_gFunc_div_le_exp_two (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ) ≤ Real.exp 2 := by
  set P := (Finset.Icc 2 N).filter Nat.Prime
  set F := (Finset.Icc 1 N).filter Squarefree
  have hF_sum : ∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ) = ∑ d ∈ F, gFunc d / (d : ℝ) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro d _
    by_cases hsq : Squarefree d <;> simp [gFunc, hsq]
  have hinj : Set.InjOn Nat.primeFactors (F : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [← prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd₁).2,
        ← prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd₂).2, heq]
  have hsub : F.image Nat.primeFactors ⊆ P.powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨d, hd, rfl⟩
    rw [Finset.mem_powerset]; intro p hp
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hd_mem).1
             (Nat.dvd_of_mem_primeFactors hp)) (Finset.mem_Icc.mp hd_mem).2⟩, hp_prime⟩
  have hterm_eq : ∀ d ∈ F,
      gFunc d / (d : ℝ) = ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro d hd
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← prod_primeFactors_of_squarefree hsq]; rw [Nat.cast_prod]
    have hg : gFunc d = ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 1)) := by unfold gFunc; simp [hsq]
    rw [hg, hprod_d, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro p _; rw [div_div, mul_comm ((p : ℝ) - 1)]
  have hprod_exp : ∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∏ p ∈ P, Real.exp (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    apply real_prod_le_prod P
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · intro p _; linarith [Real.add_one_le_exp (2 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have hsum_P_le : ∑ p ∈ P, (2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    by_cases hN2 : N < 2
    · have hPe : P = ∅ := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hPe]; simp
    · have htele := telescoping_recip_from 2 N (le_refl 2) (by omega)
      push_cast at htele
      calc
        ∑ p ∈ P, (2 / ((p : ℝ) * ((p : ℝ) - 1)))
            ≤ ∑ m ∈ Finset.Icc 2 N, (2 / ((m : ℝ) * ((m : ℝ) - 1))) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro m hm _
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              positivity
        _ = 2 * ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
        _ = 2 * (1 - 1 / (N : ℝ)) := by rw [htele]; ring
        _ ≤ 2 := by
              have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
              linarith
  calc
    ∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ)
        = ∑ d ∈ F, ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [hF_sum]; exact Finset.sum_congr rfl hterm_eq
    _ = ∑ S ∈ F.image Nat.primeFactors, ∏ p ∈ S, (2 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (2 / ((p : ℝ) * ((p : ℝ) - 1))))
            (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro S hS _; apply Finset.prod_nonneg; intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
    _ = ∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [Finset.prod_one_add]
    _ ≤ ∏ p ∈ P, Real.exp (2 / ((p : ℝ) * ((p : ℝ) - 1))) := hprod_exp
    _ = Real.exp (∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum P _).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum_P_le

private theorem lemma2_B_bounds (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ Finset.Icc 1 N, bFunc q) ≤ Real.exp 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) ∧
    (∑ q ∈ Finset.Icc 1 N, bFunc q / (q : ℝ)) ≤ Real.exp 2 * (1 + Real.log (N : ℝ)) ^ 2 := by
  have hlog_nonneg : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)); linarith
  have hG := sum_gFunc_div_le_exp_two N hN
  constructor
  · have hstep1 : ∑ q ∈ Finset.Icc 1 N, bFunc q ≤
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ q then gFunc d * ((q / d).divisors.card : ℝ) else 0 := by
      apply Finset.sum_le_sum; intro q hq
      have hq0 : q ≠ 0 := by simp only [Finset.mem_Icc] at hq; omega
      have hqN : q ≤ N := (Finset.mem_Icc.mp hq).2
      have hdiv_eq : (Finset.Icc 1 N).filter (fun d => d ∣ q) = q.divisors := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ => ⟨hd, hq0⟩,
               fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
                 le_trans (Nat.le_of_dvd (by omega) hd) hqN⟩, hd⟩⟩
      rw [← Finset.sum_filter, hdiv_eq]; exact bFunc_le_conv q
    have hinner : ∀ d ∈ Finset.Icc 1 N,
        ∑ q ∈ Finset.Icc 1 N, (if d ∣ q then gFunc d * ((q / d).divisors.card : ℝ) else 0) ≤
          (gFunc d / (d : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hNd_ge1 : 1 ≤ N / d := Nat.div_pos (Finset.mem_Icc.mp hd).2 hd_pos
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      set F := (Finset.Icc 1 N).filter (fun q => d ∣ q)
      have hinj : Set.InjOn (fun q => q / d) (F : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have h := congrArg (· * d) heq
        simpa [Nat.div_mul_cancel hq₁.2, Nat.div_mul_cancel hq₂.2] using h
      have hsub : F.image (fun q => q / d) ⊆ Finset.Icc 1 (N / d) := by
        intro m hm; rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2) hd_pos, Nat.div_le_div_right hq.1.2⟩
      have htau_bound : ∑ m ∈ Finset.Icc 1 (N / d), (m.divisors.card : ℝ) ≤
          ((N : ℝ) / (d : ℝ)) * (1 + Real.log (N : ℝ)) := by
        have hNd_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ))]
          exact_mod_cast Nat.div_mul_le_self N d
        have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < N / d))
            (by exact_mod_cast Nat.div_le_self N d)
        calc
          ∑ m ∈ Finset.Icc 1 (N / d), (m.divisors.card : ℝ)
              ≤ ((N / d : ℕ) : ℝ) * (1 + Real.log ((N / d : ℕ) : ℝ)) := sum_tau_le (N / d) hNd_ge1
          _ ≤ ((N : ℝ) / (d : ℝ)) * (1 + Real.log (N : ℝ)) := by
                apply mul_le_mul hNd_le (by linarith)
                · have := Real.log_nonneg (by exact_mod_cast hNd_ge1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ))
                  linarith
                · positivity
      calc
        gFunc d * ∑ q ∈ F, ((q / d).divisors.card : ℝ)
            = gFunc d * ∑ m ∈ F.image (fun q => q / d), (m.divisors.card : ℝ) := by
              rw [Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ))
                (fun a ha b hb h => hinj ha hb h)]
        _ ≤ gFunc d * ∑ m ∈ Finset.Icc 1 (N / d), (m.divisors.card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                (gFunc_nonneg d)
        _ ≤ gFunc d * (((N : ℝ) / (d : ℝ)) * (1 + Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left htau_bound (gFunc_nonneg d)
        _ = (gFunc d / (d : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by ring
    calc
      ∑ q ∈ Finset.Icc 1 N, bFunc q
          ≤ ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
              if d ∣ q then gFunc d * ((q / d).divisors.card : ℝ) else 0 := hstep1
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
              if d ∣ q then gFunc d * ((q / d).divisors.card : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (gFunc d / (d : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) :=
            Finset.sum_le_sum hinner
      _ = (∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
            rw [← Finset.sum_mul]
      _ ≤ Real.exp 2 * ((N : ℝ) * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hG (by positivity)
      _ = Real.exp 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  · have hstep1 : ∑ q ∈ Finset.Icc 1 N, bFunc q / (q : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ q then (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) else 0 := by
      apply Finset.sum_le_sum; intro q hq
      have hq0 : q ≠ 0 := by simp only [Finset.mem_Icc] at hq; omega
      have hqN : q ≤ N := (Finset.mem_Icc.mp hq).2
      have hdiv_eq : (Finset.Icc 1 N).filter (fun d => d ∣ q) = q.divisors := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ => ⟨hd, hq0⟩,
               fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
                 le_trans (Nat.le_of_dvd (by omega) hd) hqN⟩, hd⟩⟩
      rw [← Finset.sum_filter, hdiv_eq]
      have hsum_div : (∑ d ∈ q.divisors, gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) =
          ∑ d ∈ q.divisors, (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [← hsum_div]
      exact div_le_div_of_nonneg_right (bFunc_le_conv q) (by positivity)
    have hinner : ∀ d ∈ Finset.Icc 1 N,
        ∑ q ∈ Finset.Icc 1 N, (if d ∣ q then (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) else 0) ≤
          (gFunc d / (d : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter]
      set F := (Finset.Icc 1 N).filter (fun q => d ∣ q)
      have hinj : Set.InjOn (fun q => q / d) (F : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have h := congrArg (· * d) heq
        simpa [Nat.div_mul_cancel hq₁.2, Nat.div_mul_cancel hq₂.2] using h
      have hsub : F.image (fun q => q / d) ⊆ Finset.Icc 1 N := by
        intro m hm; rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2) hd_pos, le_trans (Nat.div_le_self q d) hq.1.2⟩
      have hrewrite : ∑ q ∈ F, (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) =
          (gFunc d / (d : ℝ)) * ∑ q ∈ F, ((q / d).divisors.card : ℝ) / ((q / d : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q hq
        have hmul : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel (Finset.mem_filter.mp hq).2
        rw [← hmul]; ring
      calc
        ∑ q ∈ F, (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ)
            = (gFunc d / (d : ℝ)) *
                ∑ m ∈ F.image (fun q => q / d), (m.divisors.card : ℝ) / (m : ℝ) := by
              rw [hrewrite, Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) / (m : ℝ))
                (fun a ha b hb h => hinj ha hb h)]
        _ ≤ (gFunc d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) / (m : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                (div_nonneg (gFunc_nonneg d) (by positivity))
        _ ≤ (gFunc d / (d : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_tau_div_le N hN)
                (div_nonneg (gFunc_nonneg d) (by positivity))
    calc
      ∑ q ∈ Finset.Icc 1 N, bFunc q / (q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
              if d ∣ q then (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) else 0 := hstep1
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
              if d ∣ q then (gFunc d * ((q / d).divisors.card : ℝ)) / (q : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (gFunc d / (d : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 :=
            Finset.sum_le_sum hinner
      _ = (∑ d ∈ Finset.Icc 1 N, gFunc d / (d : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul]
      _ ≤ Real.exp 2 * (1 + Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hG (sq_nonneg _)

/-! ### 6. Lemma 3b — Singular Integral Truncation Tail `L¹` Bound -/

private theorem Q_H_bounds {X : ℕ} (hX : 4 * 10 ^ 18 < X) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let H := Q / 2
    (Q : ℝ) ≤ (251 / 100 : ℝ) * Real.sqrt (X : ℝ) ∧
    Real.sqrt (X : ℝ) ≤ (H : ℝ) ∧
    (H : ℝ) ≤ (126 / 100 : ℝ) * Real.sqrt (X : ℝ) ∧
    10 ^ 9 ≤ H ∧
    2 + Real.log (H : ℝ) ≤ Real.log (X : ℝ) := by
  intro Q H
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsqrtX_ge : (2 * 10 ^ 9 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hsq : ((2 * 10 ^ 9 : ℝ) ^ 2) ≤ (X : ℝ) := by
      have : (2 * 10 ^ 9) ^ 2 ≤ X := by omega
      exact_mod_cast this
    calc
      (2 * 10 ^ 9 : ℝ) = Real.sqrt ((2 * 10 ^ 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hsq
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsqrt_hi : Real.sqrt (2 * Real.pi * (X : ℝ)) ≤ (251 / 100 : ℝ) * Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      Real.sqrt (2 * Real.pi) ≤ Real.sqrt ((251 / 100 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      _ = 251 / 100 := Real.sqrt_sq (by norm_num)
  have hsqrt_lo : (25 / 10 : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (2 * Real.pi * (X : ℝ)) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      (25 / 10 : ℝ) = Real.sqrt ((25 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith)
  have hQ_le : (Q : ℝ) ≤ (251 / 100 : ℝ) * Real.sqrt (X : ℝ) :=
    le_trans (Nat.floor_le (Real.sqrt_nonneg _)) hsqrt_hi
  have hQ_ge : (25 / 10 : ℝ) * Real.sqrt (X : ℝ) - 1 < (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt (2 * Real.pi * (X : ℝ)))]
  have hH_le_halfQ : (H : ℝ) ≤ (Q : ℝ) / 2 := by
    have : (2 : ℝ) * (H : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.mul_div_le Q 2
    linarith
  have hH_ge_halfQ : (Q : ℝ) / 2 - 1 ≤ (H : ℝ) := by
    have : Q ≤ 2 * H + 1 := by omega
    have hR : (Q : ℝ) ≤ 2 * (H : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hH_ge_sqrt : Real.sqrt (X : ℝ) ≤ (H : ℝ) := by linarith
  have hH_le : (H : ℝ) ≤ (126 / 100 : ℝ) * Real.sqrt (X : ℝ) := by linarith
  have hH_ge_1e9 : 10 ^ 9 ≤ H := by
    have : (10 ^ 9 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hlog_bound : 2 + Real.log (H : ℝ) ≤ Real.log (X : ℝ) := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    have h1 : Real.log (H : ℝ) ≤ Real.log ((126 / 100 : ℝ) * Real.sqrt (X : ℝ)) :=
      Real.log_le_log hHpos hH_le
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hXpos)),
        Real.log_sqrt (le_of_lt hXpos)] at h1
    have hlog126 : Real.log (126 / 100 : ℝ) ≤ 26 / 100 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 126 / 100)]
    -- Need 2 + 26/100 ≤ (1/2) * log X, i.e., 5 ≤ log X (trivial since e^5 < 3^5 = 243 < X)
    have hlogX_ge5 : (5 : ℝ) ≤ Real.log (X : ℝ) := by
      rw [Real.le_log_iff_exp_le hXpos]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he5 : Real.exp 5 < 3 ^ 5 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he3 (le_of_lt (Real.exp_pos 1)) (by decide : 5 ≠ 0)
      have hX35 : (3 : ℝ) ^ 5 ≤ (X : ℝ) := by
        have : 3 ^ 5 ≤ X := by omega
        exact_mod_cast this
      linarith
    linarith
  exact ⟨hQ_le, hH_ge_sqrt, hH_le, hH_ge_1e9, hlog_bound⟩

private theorem lemma3b_truncation_tail_sum (X : ℕ) (hX : 4 * 10 ^ 18 < X) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let H := Q / 2
    (∑ n ∈ dyadicEvens X,
      ∑ q ∈ Finset.Icc 1 H,
        (if Squarefree q then
          |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| else 0) *
          ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2))
      ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2 := by
  intro Q H
  obtain ⟨hQ_le, hH_ge_sqrt, _, hH_ge_1e9, hlog_bound⟩ := Q_H_bounds hX
  have hH1 : 1 ≤ H := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX32 : (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
        Real.rpow_add hXpos, Real.rpow_one]
  have hconst : (251 / 100 : ℝ) * Real.exp 2 / Real.pi ^ 2 ≤ 2 := by
    have he : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < (27183 / 10000 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide : 2 ≠ 0)
    have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hpi2 : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi (by norm_num) (by decide : 2 ≠ 0)
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have hlogH_nonneg : 0 ≤ 1 + Real.log (H : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H : ℝ)); linarith
  have hlogH_le_logX : (1 + Real.log (H : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogH_nonneg (by linarith) 2
  have hBdiv := (lemma2_B_bounds H hH1).2
  have hinner_q : ∀ q ∈ Finset.Icc 1 H,
      ∑ n ∈ dyadicEvens X,
        (if Squarefree q then |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| else 0) *
          ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2)
      ≤ ((X : ℝ) * (Q : ℝ) / Real.pi ^ 2) * (bFunc q / (q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Finset.sum_mul]
    by_cases hsq : Squarefree q
    · simp only [if_pos hsq]
      have havg := lemma2a_sum_abs_aq_le X q (by omega) hq1 hsq
      have hmul := mul_le_mul_of_nonneg_right havg (by positivity : 0 ≤ (q : ℝ) * (Q : ℝ) / Real.pi ^ 2)
      have hb : bFunc q = ∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1)) := by
        unfold bFunc; simp [hsq]
      rw [hb]
      have hsimp : ((X : ℝ) * (∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ) ^ 2) *
            ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2) =
          ((X : ℝ) * (Q : ℝ) / Real.pi ^ 2) *
            ((∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ)) := by
        field_simp
      linarith
    · simp [bFunc, hsq]
  calc
    ∑ n ∈ dyadicEvens X, ∑ q ∈ Finset.Icc 1 H,
        (if Squarefree q then |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| else 0) *
          ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2)
        = ∑ q ∈ Finset.Icc 1 H, ∑ n ∈ dyadicEvens X,
            (if Squarefree q then |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| else 0) *
              ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2) := Finset.sum_comm
    _ ≤ ∑ q ∈ Finset.Icc 1 H, ((X : ℝ) * (Q : ℝ) / Real.pi ^ 2) * (bFunc q / (q : ℝ)) :=
          Finset.sum_le_sum hinner_q
    _ = ((X : ℝ) * (Q : ℝ) / Real.pi ^ 2) * ∑ q ∈ Finset.Icc 1 H, bFunc q / (q : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ ((X : ℝ) * (Q : ℝ) / Real.pi ^ 2) * (Real.exp 2 * (1 + Real.log (H : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hBdiv (by positivity)
    _ ≤ ((X : ℝ) * ((251 / 100 : ℝ) * Real.sqrt (X : ℝ)) / Real.pi ^ 2) *
          (Real.exp 2 * (Real.log (X : ℝ)) ^ 2) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ_le (le_of_lt hXpos)) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_left hlogH_le_logX (le_of_lt (Real.exp_pos 2))
          · positivity
          · positivity
    _ = ((251 / 100 : ℝ) * Real.exp 2 / Real.pi ^ 2) *
          ((X : ℝ) * Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by ring
    _ ≤ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hconst (by positivity)
          · exact sq_nonneg _
    _ = 2 * (X : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2 := by rw [hX32]

/-! ### 7. Lemma 4a — Kernel-Checked Twin-Prime Constant (`> 1.32032`) & Infinite `S₂(n)` -/

private def smallPrimeMask283 : ℕ :=
  19674280434355202967231409036048691817531241277622719788261895336125227841152965290152

private def primGt5List : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def primGt5 : ℕ :=
  232511917861792318800612972797816161118155994160700027402657720192865791303538149860085774393127571598898831494648399

private theorem primGt5_eq_prod : primGt5 = primGt5List.prod := by decide

private theorem prime_gt_283_coprime_primGt5 {p : ℕ} (hp : Nat.Prime p) (h283 : 283 < p) :
    Nat.gcd p primGt5 = 1 := by
  have hnotdvd : ¬ p ∣ primGt5List.prod := by
    have hbounds : ∀ x ∈ primGt5List, 1 ≤ x ∧ x ≤ 283 := by decide
    have haux' : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x ∧ x ≤ 283) → ¬ p ∣ L.prod := by
      intro L
      induction L with
      | nil => intro _ hd; exact hp.not_dvd_one hd
      | cons a t ih =>
        intro hb hd
        rw [List.prod_cons] at hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · have hba := hb a (by simp)
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
        · exact ih (fun x hx => hb x (by simp [hx])) h2
    exact haux' primGt5List hbounds
  rw [primGt5_eq_prod]
  exact (hp.coprime_iff_not_dvd).mpr hnotdvd

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem smallPrimeMask283_cover :
    ∀ k : Fin 284, 3 ≤ k.val → Nat.Prime k.val → smallPrimeMask283.testBit k.val = true := by
  decide +kernel

private def twinStep (v m : ℕ) : ℕ :=
  let b := (m - 1) * (m - 1)
  v * (b - 1) / b

private theorem twinStep_le_real (v m : ℕ) (hm : 3 ≤ m) :
    (twinStep v m : ℝ) ≤ (v : ℝ) * (1 - 1 / ((m : ℝ) - 1) ^ 2) := by
  unfold twinStep
  set b := (m - 1) * (m - 1)
  have hb_pos : 0 < b := by
    have : 2 ≤ m - 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hb_ge4 : 4 ≤ b := by
    have : 2 ≤ m - 1 := by omega
    exact Nat.mul_le_mul this this
  have hdiv : ((v * (b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ (v : ℝ) * ((b - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (v * (b - 1)) b
  have hb_r_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hb_eq : (b : ℝ) = ((m : ℝ) - 1) ^ 2 := by
    have hm1 : 1 ≤ m := by omega
    simp only [b, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, sq]
  have hb1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    exact Nat.cast_sub (by omega : 1 ≤ b)
  rw [hb1_eq] at hdiv
  have hle : ((v * (b - 1) / b : ℕ) : ℝ) ≤ (v : ℝ) * (((b : ℝ) - 1) / (b : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hb_r_pos]
    exact hdiv
  have hfrac : ((b : ℝ) - 1) / (b : ℝ) = 1 - 1 / ((m : ℝ) - 1) ^ 2 := by
    rw [← hb_eq]
    have hne : (b : ℝ) ≠ 0 := ne_of_gt hb_r_pos
    field_simp
  rwa [hfrac] at hle

private theorem twinStep_le_self (v m : ℕ) (hm : 3 ≤ m) :
    (twinStep v m : ℝ) ≤ (v : ℝ) := by
  have h1 := twinStep_le_real v m hm
  have hnonneg : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) ^ 2 := by positivity
  have hv : (0 : ℝ) ≤ (v : ℝ) := by positivity
  nlinarith

private def smallTwinLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | len + 1, m, v =>
    let v' := if smallPrimeMask283.testBit m then twinStep v m else v
    smallTwinLoop len (m + 1) v'

private theorem smallTwinLoop_sound (len m v : ℕ) (hm : 3 ≤ m) (hbound : m + len ≤ 284)
    (S : Finset ℕ) (hSprime : ∀ p ∈ S, Nat.Prime p)
    (hSsub : ∀ p ∈ S, m ≤ p ∧ p < m + len) :
    (smallTwinLoop len m v : ℝ) ≤ (v : ℝ) * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  induction len generalizing m v S with
  | zero =>
    have hSe : S = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hSsub p hp; omega
    rw [hSe]; simp [smallTwinLoop]
  | succ len ih =>
    simp only [smallTwinLoop]
    set S' := S.erase m
    have hS'prime : ∀ p ∈ S', Nat.Prime p := fun p hp => hSprime p (Finset.mem_of_mem_erase hp)
    have hS'sub : ∀ p ∈ S', m + 1 ≤ p ∧ p < m + 1 + len := by
      intro p hp
      have hne : p ≠ m := (Finset.mem_erase.mp hp).1
      have hmem := hSsub p (Finset.mem_of_mem_erase hp)
      omega
    have hih := ih (m + 1) (if smallPrimeMask283.testBit m then twinStep v m else v)
      (by omega) (by omega) S' hS'prime hS'sub
    have hprod_nonneg : 0 ≤ ∏ p ∈ S', (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      apply Finset.prod_nonneg; intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hS'sub p hp; omega : 3 ≤ p)
      have hden : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hden
      linarith
    by_cases hmS : m ∈ S
    · have hpm : Nat.Prime m := hSprime m hmS
      have hbit : smallPrimeMask283.testBit m = true :=
        smallPrimeMask283_cover ⟨m, by omega⟩ hm hpm
      simp only [hbit, ↓reduceIte] at hih ⊢
      have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          (1 - 1 / ((m : ℝ) - 1) ^ 2) * ∏ p ∈ S', (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
        (Finset.mul_prod_erase S (fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2) hmS).symm
      rw [hsplit]
      calc
        (smallTwinLoop len (m + 1) (twinStep v m) : ℝ)
            ≤ (twinStep v m : ℝ) * ∏ p ∈ S', (1 - 1 / ((p : ℝ) - 1) ^ 2) := hih
        _ ≤ ((v : ℝ) * (1 - 1 / ((m : ℝ) - 1) ^ 2)) * ∏ p ∈ S', (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (twinStep_le_real v m hm) hprod_nonneg
        _ = (v : ℝ) * ((1 - 1 / ((m : ℝ) - 1) ^ 2) * ∏ p ∈ S', (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by ring
    · have hS'eq : S' = S := Finset.erase_eq_of_notMem hmS
      rw [hS'eq] at hih hprod_nonneg
      have hstep_le : ((if smallPrimeMask283.testBit m then twinStep v m else v : ℕ) : ℝ) ≤ (v : ℝ) := by
        split_ifs
        · exact twinStep_le_self v m hm
        · exact le_refl _
      exact le_trans hih (mul_le_mul_of_nonneg_right hstep_le hprod_nonneg)

private def wheelStep (v m : ℕ) : ℕ :=
  if 283 < m ∧ Nat.gcd m primGt5 = 1 then twinStep v m else v

private theorem wheelStep_sound (v m : ℕ) (S : Finset ℕ) (hSprime : ∀ p ∈ S, Nat.Prime p)
    (hS283 : ∀ p ∈ S, 283 < p) :
    (wheelStep v m : ℝ) * ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
      (v : ℝ) * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  have hprod_nonneg : 0 ≤ ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (hSprime p (Finset.mem_of_mem_erase hp)).two_le
    have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  by_cases hmS : m ∈ S
  · have hgt : 283 < m := hS283 m hmS
    have hgcd : Nat.gcd m primGt5 = 1 := prime_gt_283_coprime_primGt5 (hSprime m hmS) hgt
    unfold wheelStep
    simp only [hgt, hgcd, and_self, ↓reduceIte]
    have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        (1 - 1 / ((m : ℝ) - 1) ^ 2) * ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      (Finset.mul_prod_erase S (fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2) hmS).symm
    rw [hsplit]
    calc
      (twinStep v m : ℝ) * ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2)
          ≤ ((v : ℝ) * (1 - 1 / ((m : ℝ) - 1) ^ 2)) * ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (twinStep_le_real v m (by omega)) hprod_nonneg
      _ = (v : ℝ) * ((1 - 1 / ((m : ℝ) - 1) ^ 2) * ∏ p ∈ S.erase m, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by ring
  · rw [Finset.erase_eq_of_notMem hmS] at hprod_nonneg ⊢
    apply mul_le_mul_of_nonneg_right _ hprod_nonneg
    unfold wheelStep
    split_ifs with hc
    · exact twinStep_le_self v m (by omega)
    · exact le_refl _

private def wheel30Block (j v : ℕ) : ℕ :=
  let v1 := wheelStep v (30 * j + 1)
  let v2 := wheelStep v1 (30 * j + 7)
  let v3 := wheelStep v2 (30 * j + 11)
  let v4 := wheelStep v3 (30 * j + 13)
  let v5 := wheelStep v4 (30 * j + 17)
  let v6 := wheelStep v5 (30 * j + 19)
  let v7 := wheelStep v6 (30 * j + 23)
  wheelStep v7 (30 * j + 29)

private theorem mod30_coprime_cases :
    ∀ r : Fin 30, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
      r.val = 1 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨
      r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 := by
  decide

private theorem prime_mod_30_mem {p : ℕ} (hp : Nat.Prime p) (h5 : 5 < p) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
    p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have h5d : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h; omega
  have h2m : (p % 30) % 2 ≠ 0 := by
    intro h; exact h2 (Nat.dvd_of_mod_eq_zero (by omega))
  have h3m : (p % 30) % 3 ≠ 0 := by
    intro h; exact h3 (Nat.dvd_of_mod_eq_zero (by omega))
  have h5m : (p % 30) % 5 ≠ 0 := by
    intro h; exact h5d (Nat.dvd_of_mod_eq_zero (by omega))
  exact mod30_coprime_cases ⟨p % 30, Nat.mod_lt p (by decide)⟩ h2m h3m h5m

private theorem wheel30Block_sound (j v : ℕ) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, Nat.Prime p) (hS283 : ∀ p ∈ S, 283 < p) :
    (wheel30Block j v : ℝ) *
        ∏ p ∈ S.filter (fun p => p / 30 ≠ j), (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
      (v : ℝ) * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  set S1 := S.erase (30 * j + 1)
  set S2 := S1.erase (30 * j + 7)
  set S3 := S2.erase (30 * j + 11)
  set S4 := S3.erase (30 * j + 13)
  set S5 := S4.erase (30 * j + 17)
  set S6 := S5.erase (30 * j + 19)
  set S7 := S6.erase (30 * j + 23)
  set S8 := S7.erase (30 * j + 29)
  have hS8_eq : S8 = S.filter (fun p => p / 30 ≠ j) := by
    ext p
    simp only [S8, S7, S6, S5, S4, S3, S2, S1, Finset.mem_erase, Finset.mem_filter]
    constructor
    · intro h
      have hpS : p ∈ S := h.2.2.2.2.2.2.2.2
      refine ⟨hpS, ?_⟩
      intro hdiv
      have hmod := prime_mod_30_mem (hSprime p hpS) (by have := hS283 p hpS; omega)
      have hdivmod : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
      omega
    · rintro ⟨hpS, hne⟩
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hpS⟩
  set v1 := wheelStep v (30 * j + 1)
  set v2 := wheelStep v1 (30 * j + 7)
  set v3 := wheelStep v2 (30 * j + 11)
  set v4 := wheelStep v3 (30 * j + 13)
  set v5 := wheelStep v4 (30 * j + 17)
  set v6 := wheelStep v5 (30 * j + 19)
  set v7 := wheelStep v6 (30 * j + 23)
  have hstep1 := wheelStep_sound v (30 * j + 1) S hSprime hS283
  have hstep2 := wheelStep_sound v1 (30 * j + 7) S1
    (fun p hp => hSprime p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS283 p (Finset.mem_of_mem_erase hp))
  have hstep3 := wheelStep_sound v2 (30 * j + 11) S2
    (fun p hp => hSprime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    (fun p hp => hS283 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  have hstep4 := wheelStep_sound v3 (30 * j + 13) S3
    (fun p hp => hSprime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
    (fun p hp => hS283 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
  have hstep5 := wheelStep_sound v4 (30 * j + 17) S4
    (fun p hp => hSprime p (by simp only [S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2))
    (fun p hp => hS283 p (by simp only [S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2))
  have hstep6 := wheelStep_sound v5 (30 * j + 19) S5
    (fun p hp => hSprime p (by simp only [S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2))
    (fun p hp => hS283 p (by simp only [S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2))
  have hstep7 := wheelStep_sound v6 (30 * j + 23) S6
    (fun p hp => hSprime p (by simp only [S6, S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2.2))
    (fun p hp => hS283 p (by simp only [S6, S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2.2))
  have hstep8 := wheelStep_sound v7 (30 * j + 29) S7
    (fun p hp => hSprime p (by simp only [S7, S6, S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2.2.2))
    (fun p hp => hS283 p (by simp only [S7, S6, S5, S4, S3, S2, S1, Finset.mem_erase] at hp; exact hp.2.2.2.2.2.2.2))
  rw [← hS8_eq]
  unfold wheel30Block
  exact le_trans hstep8 (le_trans hstep7 (le_trans hstep6 (le_trans hstep5
    (le_trans hstep4 (le_trans hstep3 (le_trans hstep2 hstep1))))))

private def wheel30Loop : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | len + 1, j, v => wheel30Loop len (j + 1) (wheel30Block j v)

private theorem wheel30Loop_sound (len j v : ℕ) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, Nat.Prime p) (hS283 : ∀ p ∈ S, 283 < p) :
    (wheel30Loop len j v : ℝ) *
        ∏ p ∈ S.filter (fun p => ¬ (j ≤ p / 30 ∧ p / 30 < j + len)),
          (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
      (v : ℝ) * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  induction len generalizing j v S with
  | zero =>
    have hfilt : S.filter (fun p => ¬ (j ≤ p / 30 ∧ p / 30 < j + 0)) = S := by
      ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
    rw [hfilt]; simp [wheel30Loop]
  | succ len ih =>
    simp only [wheel30Loop]
    set S' := S.filter (fun p => p / 30 ≠ j)
    have hS'prime : ∀ p ∈ S', Nat.Prime p := fun p hp => hSprime p (Finset.mem_filter.mp hp).1
    have hS'283 : ∀ p ∈ S', 283 < p := fun p hp => hS283 p (Finset.mem_filter.mp hp).1
    have hfilt_eq : S'.filter (fun p => ¬ (j + 1 ≤ p / 30 ∧ p / 30 < j + 1 + len)) =
        S.filter (fun p => ¬ (j ≤ p / 30 ∧ p / 30 < j + (len + 1))) := by
      ext p
      simp only [S', Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpS, hne⟩, hnot⟩; exact ⟨hpS, by omega⟩
      · rintro ⟨hpS, hnot⟩; exact ⟨⟨hpS, by omega⟩, by omega⟩
    have h1 := wheel30Block_sound j v S hSprime hS283
    have h2 := ih (j + 1) (wheel30Block j v) S' hS'prime hS'283
    rw [hfilt_eq] at h2
    exact le_trans h2 h1

-- 11 fast chunked kernel evaluations (total 21,264 gcds covering all 7,836 primes in [3, 80009]):
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v0 : smallTwinLoop 281 3 (2 * 10 ^ 12) = 1320989709262 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v1 : wheel30Loop 266 9 1320989709262 = 1320339697176 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v2 : wheel30Loop 266 275 1320339697176 = 1320331249323 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v3 : wheel30Loop 266 541 1320331249323 = 1320328545522 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v4 : wheel30Loop 266 807 1320328545522 = 1320327260647 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v5 : wheel30Loop 266 1073 1320327260647 = 1320326474604 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v6 : wheel30Loop 266 1339 1320326474604 = 1320325970429 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v7 : wheel30Loop 266 1605 1320325970429 = 1320325609238 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v8 : wheel30Loop 266 1871 1320325609238 = 1320325341285 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v9 : wheel30Loop 266 2137 1320325341285 = 1320325137595 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twin_v10 : wheel30Loop 264 2403 1320325137595 = 1320324976814 := by decide +kernel

private theorem wheel30Loop_add (a b j v : ℕ) :
    wheel30Loop (a + b) j v = wheel30Loop b (j + a) (wheel30Loop a j v) := by
  induction a generalizing j v with
  | zero => simp [wheel30Loop]
  | succ a ih =>
    rw [Nat.succ_add, wheel30Loop, wheel30Loop, ih (j + 1) (wheel30Block j v)]
    congr 1; omega

private theorem twin_v_final :
    wheel30Loop 2658 9 (smallTwinLoop 281 3 (2 * 10 ^ 12)) = 1320324976814 := by
  rw [twin_v0]
  rw [show (2658 : ℕ) = 266 + 2392 by decide, wheel30Loop_add, twin_v1]
  rw [show (2392 : ℕ) = 266 + 2126 by decide, wheel30Loop_add, twin_v2]
  rw [show (2126 : ℕ) = 266 + 1860 by decide, wheel30Loop_add, twin_v3]
  rw [show (1860 : ℕ) = 266 + 1594 by decide, wheel30Loop_add, twin_v4]
  rw [show (1594 : ℕ) = 266 + 1328 by decide, wheel30Loop_add, twin_v5]
  rw [show (1328 : ℕ) = 266 + 1062 by decide, wheel30Loop_add, twin_v6]
  rw [show (1062 : ℕ) = 266 + 796 by decide, wheel30Loop_add, twin_v7]
  rw [show (796 : ℕ) = 266 + 530 by decide, wheel30Loop_add, twin_v8]
  rw [show (530 : ℕ) = 266 + 264 by decide, wheel30Loop_add, twin_v9]
  exact twin_v10

private theorem twin_prod_head_ge (S : Finset ℕ) (hSprime : ∀ p ∈ S, Nat.Prime p)
    (hSlo : ∀ p ∈ S, 3 ≤ p) (hShi : ∀ p ∈ S, p < 80010) :
    (1320324976814 : ℝ) / (10 ^ 12 : ℝ) ≤ 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  set S_small := S.filter (fun p => p ≤ 283)
  set S_mid := S.filter (fun p => 283 < p)
  have hdisj : Disjoint S_small S_mid := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : S_small ∪ S_mid = S := by
    ext p; simp only [S_small, S_mid, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : p ≤ 283; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩
  have hprod_split : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
      (∏ p ∈ S_small, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ S_mid, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [← hunion, Finset.prod_union hdisj]
  have h1 := smallTwinLoop_sound 281 3 (2 * 10 ^ 12) (le_refl 3) (by decide) S_small
    (fun p hp => hSprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨hSlo p (Finset.mem_filter.mp hp).1,
                  by have := (Finset.mem_filter.mp hp).2; omega⟩)
  have hmid_empty : S_mid.filter (fun p => ¬ (9 ≤ p / 30 ∧ p / 30 < 9 + 2658)) = ∅ := by
    ext p; simp only [S_mid, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hpS, h283⟩, hnot⟩
    have hlt := hShi p hpS
    omega
  have h2 := wheel30Loop_sound 2658 9 (smallTwinLoop 281 3 (2 * 10 ^ 12)) S_mid
    (fun p hp => hSprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hmid_empty, Finset.prod_empty, mul_one, twin_v_final] at h2
  have hprod_mid_nonneg : 0 ≤ ∏ p ∈ S_mid, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply Finset.prod_nonneg; intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hSlo p (Finset.mem_filter.mp hp).1
    have hden : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hcomb : (1320324976814 : ℝ) ≤
      ((2 * 10 ^ 12 : ℕ) : ℝ) * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [hprod_split, ← mul_assoc]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h1 hprod_mid_nonneg)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (10 ^ 12 : ℝ))]
  have hcast : ((2 * 10 ^ 12 : ℕ) : ℝ) = 2 * (10 ^ 12 : ℝ) := by norm_num
  rw [hcast] at hcomb
  linarith

private theorem twin_prod_tail_ge (S : Finset ℕ) (hSprime : ∀ p ∈ S, Nat.Prime p)
    (hSge : ∀ p ∈ S, 80010 ≤ p) :
    (299924 / 299925 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  have h0 : ∀ p ∈ S, (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := fun _ _ => by positivity
  have h1 : ∀ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hSge p hp; omega : 3 ≤ p)
    have : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    exact div_le_one_of_le₀ this (by positivity)
  have hweier := weierstrass_prod_one_sub_ge S (fun p => 1 / ((p : ℝ) - 1) ^ 2) h0 h1
  set J := max 2667 (S.sup (fun p => p / 30))
  have hsum_le : ∑ p ∈ S, (1 / ((p : ℝ) - 1) ^ 2) ≤ 1 / 299925 := by
    have hpartition : ∑ p ∈ S, (1 / ((p : ℝ) - 1) ^ 2) =
        ∑ j ∈ Finset.Icc 2667 J, ∑ p ∈ S.filter (fun p => p / 30 = j), (1 / ((p : ℝ) - 1) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p / 30) (t := Finset.Icc 2667 J)]
      intro p hp
      simp only [Finset.mem_Icc]
      refine ⟨by have := hSge p hp; omega, ?_⟩
      exact le_trans (Finset.le_sup (f := fun p => p / 30) hp) (le_max_right _ _)
    have hfiber_le : ∀ j ∈ Finset.Icc 2667 J,
        ∑ p ∈ S.filter (fun p => p / 30 = j), (1 / ((p : ℝ) - 1) ^ 2) ≤
          (8 / 900 : ℝ) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) := by
      intro j hj
      have hj_ge : 2667 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcard_le : (S.filter (fun p => p / 30 = j)).card ≤ 8 := by
        set R : Finset ℕ := ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).image (fun r => 30 * j + r)
        have hsubR : S.filter (fun p => p / 30 = j) ⊆ R := by
          intro p hp
          obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
          have hmod := prime_mod_30_mem (hSprime p hpS) (by have := hSge p hpS; omega)
          have hdm : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
          simp only [R, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨p % 30, ?_, by omega⟩
          rcases hmod with h | h | h | h | h | h | h | h <;> simp [h]
        have hRcard : R.card ≤ 8 :=
          le_trans Finset.card_image_le (by decide : ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card ≤ 8)
        exact le_trans (Finset.card_le_card hsubR) hRcard
      have hterm_le : ∀ p ∈ S.filter (fun p => p / 30 = j),
          (1 / ((p : ℝ) - 1) ^ 2) ≤ 1 / (900 * ((j : ℝ) * ((j : ℝ) - 1))) := by
        intro p hp
        obtain ⟨hpS, hdiv⟩ := Finset.mem_filter.mp hp
        have hmod := prime_mod_30_mem (hSprime p hpS) (by have := hSge p hpS; omega)
        have hdm : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
        have hp_ge : 30 * j + 1 ≤ p := by omega
        have hp1_ge : (30 : ℝ) * (j : ℝ) ≤ (p : ℝ) - 1 := by
          have : (30 * j + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
          linarith
        have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
        have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
        have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
        have hjj_pos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := mul_pos hj_pos hj1_pos
        have hden_pos : (0 : ℝ) < 900 * ((j : ℝ) * ((j : ℝ) - 1)) := by positivity
        have hj_sq : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hj_pos)
        have hp_sq : (30 * (j : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hp1_ge 2
        have h30 : (30 * (j : ℝ)) ^ 2 = 900 * (j : ℝ) ^ 2 := by ring
        have hden_le : 900 * ((j : ℝ) * ((j : ℝ) - 1)) ≤ ((p : ℝ) - 1) ^ 2 := by linarith
        exact one_div_le_one_div_of_le hden_pos hden_le
      calc
        ∑ p ∈ S.filter (fun p => p / 30 = j), (1 / ((p : ℝ) - 1) ^ 2)
            ≤ ∑ _p ∈ S.filter (fun p => p / 30 = j), (1 / (900 * ((j : ℝ) * ((j : ℝ) - 1)))) :=
              Finset.sum_le_sum hterm_le
        _ = ((S.filter (fun p => p / 30 = j)).card : ℝ) * (1 / (900 * ((j : ℝ) * ((j : ℝ) - 1)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 8 * (1 / (900 * ((j : ℝ) * ((j : ℝ) - 1)))) := by
              have hcard_r : ((S.filter (fun p => p / 30 = j)).card : ℝ) ≤ 8 := by exact_mod_cast hcard_le
              have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
              have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
              have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
              have hjj_pos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) - 1) := mul_pos hj_pos hj1_pos
              have : (0 : ℝ) ≤ 1 / (900 * ((j : ℝ) * ((j : ℝ) - 1))) := by positivity
              exact mul_le_mul_of_nonneg_right hcard_r this
        _ = (8 / 900 : ℝ) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) := by
              simp only [one_div, mul_inv]; ring
    have htele := telescoping_recip_from 2667 J (by decide) (le_max_left _ _)
    push_cast at htele
    calc
      ∑ p ∈ S, (1 / ((p : ℝ) - 1) ^ 2)
          = ∑ j ∈ Finset.Icc 2667 J, ∑ p ∈ S.filter (fun p => p / 30 = j), (1 / ((p : ℝ) - 1) ^ 2) :=
            hpartition
      _ ≤ ∑ j ∈ Finset.Icc 2667 J, (8 / 900 : ℝ) * (1 / ((j : ℝ) * ((j : ℝ) - 1))) :=
            Finset.sum_le_sum hfiber_le
      _ = (8 / 900 : ℝ) * ∑ j ∈ Finset.Icc 2667 J, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
      _ = (8 / 900 : ℝ) * (1 / 2666 - 1 / (J : ℝ)) := by rw [htele]; ring
      _ ≤ (8 / 900 : ℝ) * (1 / 2666) := by
            have : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
            linarith
      _ = 1 / 299925 := by norm_num
  linarith

private theorem twin_prod_all_ge (S : Finset ℕ) (hSprime : ∀ p ∈ S, Nat.Prime p)
    (hSlo : ∀ p ∈ S, 3 ≤ p) :
    (13203205 / 10000000 : ℝ) ≤ 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  set S_lo := S.filter (fun p => p < 80010)
  set S_hi := S.filter (fun p => 80010 ≤ p)
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : S_lo ∪ S_hi = S := by
    ext p; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hlt : p < 80010; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩
  have hsplit : 2 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
      (2 * ∏ p ∈ S_lo, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ S_hi, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [← hunion, Finset.prod_union hdisj]; ring
  have hhead := twin_prod_head_ge S_lo
    (fun p hp => hSprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => hSlo p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have htail := twin_prod_tail_ge S_hi
    (fun p hp => hSprime p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hsplit]
  have hmul := mul_le_mul hhead htail (by norm_num) (by linarith)
  have hnum : (13203205 / 10000000 : ℝ) ≤ ((1320324976814 : ℝ) / (10 ^ 12 : ℝ)) * (299924 / 299925 : ℝ) := by
    norm_num
  exact le_trans hnum hmul

/-! #### Infinite `S₂(n)` summability and Euler-product limit -/

private theorem summable_abs_aTerm (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => |aTerm q n|) := by
  classical
  have hnonneg : ∀ q : ℕ, 0 ≤ |aTerm q n| := fun _ => abs_nonneg _
  set Cn : ℝ := (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1))) * Real.exp 2
  refine summable_of_sum_le hnonneg (c := Cn) fun F => ?_
  set M := max 2 (F.sup id)
  set P := (Finset.Icc 2 M).filter Nat.Prime
  set Fsq := F.filter (fun q => 1 ≤ q ∧ Squarefree q)
  have hF_eq : ∑ q ∈ F, |aTerm q n| = ∑ q ∈ Fsq, |aTerm q n| := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro q _
    by_cases h : 1 ≤ q ∧ Squarefree q
    · simp [h]
    · simp [aTerm, h]
  have hinj : Set.InjOn Nat.primeFactors (Fsq : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [← prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq₁).2.2,
        ← prod_primeFactors_of_squarefree (Finset.mem_filter.mp hq₂).2.2, heq]
  have hsub : Fsq.image Nat.primeFactors ⊆ P.powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
    rw [Finset.mem_powerset]; intro p hp
    have hqF : q ∈ F := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.1
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le_q : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hq_le_M : q ≤ M := le_trans (Finset.le_sup (f := id) hqF) (le_max_right _ _)
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, le_trans hp_le_q hq_le_M⟩, hp_prime⟩
  have hterm : ∀ q ∈ Fsq, |aTerm q n| = ∏ p ∈ q.primeFactors, |localFactor n p| := by
    intro q hq
    rw [aTerm_of_squarefree (Finset.mem_filter.mp hq).2.2 n, Finset.abs_prod]
  have hP_split : ∏ p ∈ P, (1 + |localFactor n p|) ≤ Cn := by
    set P1 := P.filter (fun p => p ∣ n)
    set P2 := P.filter (fun p => ¬ p ∣ n)
    have hdisj : Disjoint P1 P2 := by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2 h1
    have hunion : P1 ∪ P2 = P := by
      ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
             fun h => by by_cases hd : p ∣ n; exact Or.inl ⟨h, hd⟩; exact Or.inr ⟨h, hd⟩⟩
    rw [← hunion, Finset.prod_union hdisj]
    have hP1_sub : P1 ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpP, hpdvd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hpdvd, by omega⟩
    have hP1_le : ∏ p ∈ P1, (1 + |localFactor n p|) ≤
        ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      have h1 : ∏ p ∈ P1, (1 + |localFactor n p|) = ∏ p ∈ P1, (1 + 1 / ((p : ℝ) - 1)) := by
        apply Finset.prod_congr rfl; intro p hp
        obtain ⟨hpP, hpdvd⟩ := Finset.mem_filter.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
        have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        unfold localFactor
        simp only [hpdvd, ↓reduceIte, abs_of_nonneg hpos]
      rw [h1, ← Finset.prod_sdiff hP1_sub]
      have hone_le : 1 ≤ ∏ p ∈ n.primeFactors \ P1, (1 + 1 / ((p : ℝ) - 1)) := by
        conv_lhs => rw [← Finset.prod_const_one (s := n.primeFactors \ P1)]
        apply real_prod_le_prod (n.primeFactors \ P1) _ _ (fun _ _ => by norm_num)
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
        linarith
      have hnonneg_P1 : 0 ≤ ∏ p ∈ P1, (1 + 1 / ((p : ℝ) - 1)) := by
        apply Finset.prod_nonneg; intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (hP1_sub hp)).two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      exact le_mul_of_one_le_left hnonneg_P1 hone_le
    have hP2_le : ∏ p ∈ P2, (1 + |localFactor n p|) ≤ Real.exp 2 := by
      have hterm2 : ∀ p ∈ P2, 1 + |localFactor n p| ≤ Real.exp (1 / ((p : ℝ) - 1) ^ 2) := by
        intro p hp
        obtain ⟨_, hndvd⟩ := Finset.mem_filter.mp hp
        unfold localFactor
        simp only [hndvd, ↓reduceIte, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2)]
        linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1) ^ 2)]
      have hsum2 : ∑ p ∈ P2, (1 / ((p : ℝ) - 1) ^ 2) ≤ 2 := by
        have hP2_sub : P2 ⊆ Finset.Icc 2 M := by
          intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have h2_bound : ∑ m ∈ Finset.Icc 2 M, (1 / ((m : ℝ) - 1) ^ 2) ≤ 2 := by
          have hsplit2 : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit2, Finset.sum_insert (by simp : 2 ∉ Finset.Icc 3 M)]
          have h2val : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) ^ 2 = 1 := by norm_num
          rw [h2val]
          by_cases hM3 : M < 3
          · have hI : Finset.Icc 3 M = ∅ := by ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hI]; norm_num
          · have htele := telescoping_recip_from 2 (M - 1) (le_refl 2) (by omega)
            have htele_val : ∑ k ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
                1 - 1 / ((M - 1 : ℕ) : ℝ) := by
              rw [htele]; norm_num
            have hle_t : ∑ m ∈ Finset.Icc 3 M, (1 : ℝ) / ((m : ℝ) - 1) ^ 2 ≤
                ∑ k ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
              have hshift : Finset.Icc 3 M = (Finset.Icc 2 (M - 1)).image (fun k => k + 1) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_image]
                constructor
                · intro ⟨h3, hM⟩; exact ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
                · rintro ⟨k, ⟨h2, hM1⟩, rfl⟩; omega
              rw [hshift, Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) - 1) ^ 2)
                (fun _ _ _ _ h => by omega)]
              apply Finset.sum_le_sum; intro k hk
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
              rw [hsub]
              exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
            have : (0 : ℝ) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by positivity
            linarith
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP2_sub (fun _ _ _ => by positivity)) h2_bound
      calc
        ∏ p ∈ P2, (1 + |localFactor n p|)
            ≤ ∏ p ∈ P2, Real.exp (1 / ((p : ℝ) - 1) ^ 2) :=
              real_prod_le_prod P2 _ _ (fun _ _ => by positivity) hterm2
        _ = Real.exp (∑ p ∈ P2, 1 / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum P2 _).symm
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum2
    exact mul_le_mul hP1_le hP2_le (Finset.prod_nonneg (fun _ _ => by positivity))
      (Finset.prod_nonneg (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity))
  calc
    ∑ q ∈ F, |aTerm q n|
        = ∑ q ∈ Fsq, ∏ p ∈ q.primeFactors, |localFactor n p| := by
          rw [hF_eq]; exact Finset.sum_congr rfl hterm
    _ = ∑ S ∈ Fsq.image Nat.primeFactors, ∏ p ∈ S, |localFactor n p| :=
          (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, |localFactor n p|)
            (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, |localFactor n p| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = ∏ p ∈ P, (1 + |localFactor n p|) := by rw [Finset.prod_one_add]
    _ ≤ Cn := hP_split

private theorem lemma4a_singular_series (n : ℕ) (hn2 : 2 ≤ n) (heven : Even n) :
    Summable (fun q : ℕ => |aTerm q n|) ∧ (132032 / 100000 : ℝ) < ∑' q : ℕ, aTerm q n := by
  classical
  have hsum_abs : Summable (fun q : ℕ => |aTerm q n|) := summable_abs_aTerm n (by omega)
  have hsum : Summable (fun q : ℕ => aTerm q n) := hsum_abs.of_abs
  refine ⟨hsum_abs, ?_⟩
  -- For every M ≥ 2, smooth(P_M) gives the exact Euler product ≥ 1.3203205,
  -- and the complement lies in {q | M < q}, whose absolute tail → 0.
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  have hprod_ge : ∀ M : ℕ, 2 ≤ M →
      (13203205 / 10000000 : ℝ) ≤
        ∑ q ∈ (((Finset.Icc 2 M).filter Nat.Prime).powerset).image (fun S => ∏ p ∈ S, p),
          aTerm q n := by
    intro M hM
    set P := (Finset.Icc 2 M).filter Nat.Prime
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (P.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hp₁ : ∀ p ∈ S₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₁ hp)).2
      have hp₂ : ∀ p ∈ S₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS₂ hp)).2
      have := congrArg Nat.primeFactors heq
      rwa [primeFactors_prod_primes hp₁, primeFactors_prod_primes hp₂] at this
    have heuler : ∑ q ∈ P.powerset.image (fun S => ∏ p ∈ S, p), aTerm q n =
        ∏ p ∈ P, (1 + localFactor n p) := by
      rw [Finset.sum_image (f := fun q => aTerm q n) (fun a ha b hb h => hinj ha hb h)]
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro S hS
      have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
      rw [aTerm_of_squarefree (squarefree_prod_primes hSprime) n, primeFactors_prod_primes hSprime]
    rw [heuler]
    have h2mem : 2 ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_refl 2, hM⟩, Nat.prime_two⟩
    rw [← Finset.mul_prod_erase P (fun p => 1 + localFactor n p) h2mem]
    have h2val : 1 + localFactor n 2 = 2 := by
      unfold localFactor; simp only [h2dvd, ↓reduceIte]; norm_num
    rw [h2val]
    have hodd_le : ∏ p ∈ P.erase 2, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ P.erase 2, (1 + localFactor n p) := by
      apply real_prod_le_prod (P.erase 2)
      · intro p hp
        have hp_mem := Finset.mem_erase.mp hp
        have hp_prime := (Finset.mem_filter.mp hp_mem.2).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := hp_prime.two_le; exact_mod_cast (by omega : 3 ≤ p)
        have hden : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hden
        linarith
      · intro p hp
        have hp_mem := Finset.mem_erase.mp hp
        have hp_prime := (Finset.mem_filter.mp hp_mem.2).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        unfold localFactor
        split_ifs
        · have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have h1 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
          have h2 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
        · linarith
    have htwin := twin_prod_all_ge (P.erase 2)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2)
      (fun p hp => by
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have h2 : 2 ≤ p := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.two_le
        omega)
    linarith
  -- Show the smooth partial sums converge to ∑' q, aTerm q n.
  set smooth : ℕ → Finset ℕ := fun M =>
    (((Finset.Icc 2 M).filter Nat.Prime).powerset).image (fun S => ∏ p ∈ S, p)
  have hcover : ∀ q : ℕ, 1 ≤ q → Squarefree q → ∀ M : ℕ, q ≤ M → q ∈ smooth M := by
    intro q hq1 hqsq M hqM
    simp only [smooth, Finset.mem_image, Finset.mem_powerset]
    refine ⟨q.primeFactors, ?_, prod_primeFactors_of_squarefree hqsq⟩
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, le_trans hp_le hqM⟩, hp_prime⟩
  have hlim : Filter.Tendsto (fun M => ∑ q ∈ smooth M, aTerm q n) Filter.atTop
      (nhds (∑' q : ℕ, aTerm q n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := hsum.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at ht
    obtain ⟨F, hF⟩ := ht ε hε
    refine ⟨max 2 (F.sup id), fun M hM => ?_⟩
    -- Notice smooth M contains all squarefree elements of F, and non-squarefree have aTerm = 0!
    set F' := smooth M ∪ F
    have hsub : F ⊆ F' := Finset.subset_union_right
    have heq_sum : ∑ q ∈ smooth M, aTerm q n = ∑ q ∈ F', aTerm q n := by
      apply Finset.sum_subset Finset.subset_union_left
      intro q hqF' hqnot
      by_cases hq : 1 ≤ q ∧ Squarefree q
      · exfalso
        have hqF : q ∈ F := by
          rcases Finset.mem_union.mp hqF' with h1 | h2
          · exact absurd h1 hqnot
          · exact h2
        have hqM : q ≤ M := le_trans (Finset.le_sup (f := id) hqF) (le_trans (le_max_right 2 _) hM)
        exact hqnot (hcover q hq.1 hq.2 M hqM)
      · simp [aTerm, hq]
    rw [heq_sum]
    exact hF F' hsub
  have hge_lim : (13203205 / 10000000 : ℝ) ≤ ∑' q : ℕ, aTerm q n :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hprod_ge⟩)
  linarith

/-! ### 8. Lemma 4b — Discrete Abel Summation & Infinite Tail `≤ 15 √X log X` -/

private theorem abel_telescoping_step (k : ℕ) (hk : 3 ≤ k) :
    (1 + Real.log (k : ℝ)) * (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) ≤
      2 * ((2 + Real.log ((k - 1 : ℕ) : ℝ)) / ((k - 1 : ℕ) : ℝ) -
           (2 + Real.log (k : ℝ)) / (k : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ k)
  rw [hk_sub]
  have hlog_step : Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) ≤ 1 / ((k : ℝ) - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at h
    have hsub : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
      have : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
      field_simp; ring
    linarith
  have hlog_k_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hF_lower :
      ((1 + Real.log (k : ℝ)) * ((k : ℝ) - 1) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) ≤
        (2 + Real.log ((k : ℝ) - 1)) / ((k : ℝ) - 1) - (2 + Real.log (k : ℝ)) / (k : ℝ) := by
    have hrew : (2 + Real.log ((k : ℝ) - 1)) / ((k : ℝ) - 1) - (2 + Real.log (k : ℝ)) / (k : ℝ) =
        (2 + Real.log (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) -
        (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) / ((k : ℝ) - 1) := by
      have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
      field_simp; ring
    rw [hrew]
    have h2 : (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) / ((k : ℝ) - 1) ≤
        (1 / ((k : ℝ) - 1)) / ((k : ℝ) - 1) :=
      div_le_div_of_nonneg_right hlog_step (le_of_lt hk1_pos)
    have h3 : ((1 + Real.log (k : ℝ)) * ((k : ℝ) - 1) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) =
        (2 + Real.log (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) - (1 / ((k : ℝ) - 1)) / ((k : ℝ) - 1) := by
      have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
      field_simp; ring
    linarith
  have hcore : (1 + Real.log (k : ℝ)) * (2 * (k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) ≤
      2 * (((1 + Real.log (k : ℝ)) * ((k : ℝ) - 1) - 1) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) := by
    have hden1 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) ^ 2 := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hden1 hden2]
    -- Factor out k > 0; check polynomial margin:
    -- 2 * ((1+L)*(k-1) - 1) * (k+1)^2 - (1+L)*(2k+1)*(k-1)^2
    -- = (1+L)*(k-1)*(5k+3) - 2*(k+1)^2 ≥ 1*(k-1)*(5k+3) - 2*(k+1)^2 = 3k^2 - 6k - 5 > 0 for k ≥ 3!
    have hpoly : 2 * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) - 1) * (5 * (k : ℝ) + 3) := by nlinarith
    have hL1 : (1 : ℝ) ≤ 1 + Real.log (k : ℝ) := by linarith
    have hfac : 2 * ((k : ℝ) + 1) ^ 2 ≤ (1 + Real.log (k : ℝ)) * (((k : ℝ) - 1) * (5 * (k : ℝ) + 3)) := by
      have : (0 : ℝ) ≤ ((k : ℝ) - 1) * (5 * (k : ℝ) + 3) := by nlinarith
      nlinarith
    have hid :
        2 * ((1 + Real.log (k : ℝ)) * ((k : ℝ) - 1) - 1) * ((k : ℝ) * ((k : ℝ) + 1) ^ 2) -
        (1 + Real.log (k : ℝ)) * (2 * (k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) - 1) ^ 2) =
        (k : ℝ) * ((1 + Real.log (k : ℝ)) * (((k : ℝ) - 1) * (5 * (k : ℝ) + 3)) - 2 * ((k : ℝ) + 1) ^ 2) := by
      ring
    nlinarith
  linarith

private theorem sum_bFunc_div_sq_partial (H M : ℕ) (hH : 3 ≤ H) (hHM : H + 1 ≤ M) :
    ∑ q ∈ Finset.Icc (H + 1) M, bFunc q / (q : ℝ) ^ 2 ≤
      Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ) +
      2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ)) := by
  let B : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 1 k, bFunc j
  have hB_nonneg : ∀ k, 0 ≤ B k := by
    intro k; apply Finset.sum_nonneg; intro j _
    unfold bFunc; split_ifs with h
    · apply Finset.prod_nonneg; intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · rfl
  have hB_step : ∀ q : ℕ, 1 ≤ q → bFunc q = B q - B (q - 1) := by
    intro q hq
    simp only [B]
    have hsplit : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  -- Discrete Abel summation by induction on M ≥ H + 1:
  have habel : ∀ m : ℕ, H + 1 ≤ m →
      ∑ q ∈ Finset.Icc (H + 1) m, bFunc q / (q : ℝ) ^ 2 =
        B m / (m : ℝ) ^ 2 - B H / ((H + 1 : ℕ) : ℝ) ^ 2 +
        ∑ k ∈ Finset.Icc (H + 1) (m - 1),
          B k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hI : Finset.Icc (H + 1) H = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, hI, Finset.sum_empty,
                 add_zero]
      rw [hB_step (H + 1) (by omega), Nat.add_sub_cancel]
      ring
    | succ m hm ih =>
      have hsplit1 : Finset.Icc (H + 1) (m + 1) = insert (m + 1) (Finset.Icc (H + 1) m) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc (H + 1) m = insert m (Finset.Icc (H + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          Nat.add_sub_cancel, hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hB_step (m + 1) (by omega), Nat.add_sub_cancel]
      ring
  rw [habel M hHM]
  have hBM : B M / (M : ℝ) ^ 2 ≤ Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ) := by
    have h1 := (lemma2_B_bounds M (by omega)).1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg (M : ℝ))
    have hsimp : Real.exp 2 * (M : ℝ) * (1 + Real.log (M : ℝ)) / (M : ℝ) ^ 2 =
        Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ) := by
      have : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      field_simp
    linarith
  have hBH_nonneg : 0 ≤ B H / ((H + 1 : ℕ) : ℝ) ^ 2 := div_nonneg (hB_nonneg H) (sq_nonneg _)
  let F : ℕ → ℝ := fun t => (2 + Real.log (t : ℝ)) / (t : ℝ)
  have hsum_mid : ∑ k ∈ Finset.Icc (H + 1) (M - 1),
      B k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * Real.exp 2 * F H := by
    have hterm : ∀ k ∈ Finset.Icc (H + 1) (M - 1),
        B k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          2 * Real.exp 2 * (F (k - 1) - F k) := by
      intro k hk
      have hk3 : 3 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdiff_eq : 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 =
          (2 * (k : ℝ) + 1) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
      have hdiff_nonneg : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hdiff_eq]; positivity
      have hBk := (lemma2_B_bounds k (by omega)).1
      have hstep := abel_telescoping_step k hk3
      calc
        B k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
            ≤ (Real.exp 2 * (k : ℝ) * (1 + Real.log (k : ℝ))) *
                (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hBk hdiff_nonneg
        _ = Real.exp 2 * ((1 + Real.log (k : ℝ)) * (2 * (k : ℝ) + 1) /
              ((k : ℝ) * ((k : ℝ) + 1) ^ 2)) := by
              rw [hdiff_eq]
              have : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
              field_simp
        _ ≤ Real.exp 2 * (2 * (F (k - 1) - F k)) :=
              mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos 2))
        _ = 2 * Real.exp 2 * (F (k - 1) - F k) := by ring
    have htele : ∀ n : ℕ, H ≤ n →
        ∑ k ∈ Finset.Icc (H + 1) n, (F (k - 1) - F k) = F H - F n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hI : Finset.Icc (H + 1) H = ∅ := by
          ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hI]; simp
      | succ m hm ih =>
        have hsplit : Finset.Icc (H + 1) (m + 1) = insert (m + 1) (Finset.Icc (H + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
            Nat.add_sub_cancel]
        ring
    have hFM_nonneg : 0 ≤ F (M - 1) := by
      simp only [F]
      have h1 : 1 ≤ M - 1 := by omega
      have := Real.log_nonneg (by exact_mod_cast h1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ))
      have : (0 : ℝ) ≤ 2 + Real.log ((M - 1 : ℕ) : ℝ) := by linarith
      positivity
    calc
      ∑ k ∈ Finset.Icc (H + 1) (M - 1), B k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc (H + 1) (M - 1), 2 * Real.exp 2 * (F (k - 1) - F k) :=
            Finset.sum_le_sum hterm
      _ = 2 * Real.exp 2 * ∑ k ∈ Finset.Icc (H + 1) (M - 1), (F (k - 1) - F k) := by
            rw [← Finset.mul_sum]
      _ = 2 * Real.exp 2 * (F H - F (M - 1)) := by rw [htele (M - 1) (by omega)]
      _ ≤ 2 * Real.exp 2 * F H := by
            have : 0 ≤ 2 * Real.exp 2 := by positivity
            nlinarith
  linarith

private theorem lemma4b_singular_series_tail_sum (X : ℕ) (hX : 4 * 10 ^ 18 < X) :
    let H := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ))) / 2
    (∑ n ∈ dyadicEvens X,
      ∑' q : ℕ,
        if H < q ∧ Squarefree q then
          |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)|
        else 0)
      ≤ 15 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  intro H
  obtain ⟨_, hH_ge_sqrt, _, hH_ge_1e9, hlog_bound⟩ := Q_H_bounds hX
  have hH3 : 3 ≤ H := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let tailTerm : ℕ → ℕ → ℝ := fun n q =>
    if H < q ∧ Squarefree q then |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| else 0
  have hsumm_n : ∀ n ∈ dyadicEvens X, Summable (tailTerm n) := by
    intro n hn
    have hn4 : 4 ≤ n := by
      simp only [dyadicEvens, Finset.mem_filter] at hn; exact hn.2.1
    refine Summable.of_nonneg_of_le (fun q => by simp only [tailTerm]; split_ifs <;> positivity)
      (fun q => ?_) (summable_abs_aTerm n (by omega))
    simp only [tailTerm, aTerm]
    by_cases hq : H < q ∧ Squarefree q
    · have hq1 : 1 ≤ q := by omega
      simp only [hq, hq1, and_self, ↓reduceIte, le_refl]
    · simp only [hq, ↓reduceIte]; exact abs_nonneg _
  have hswap_tsum :
      ∑ n ∈ dyadicEvens X, ∑' q : ℕ, tailTerm n q =
        ∑' q : ℕ, ∑ n ∈ dyadicEvens X, tailTerm n q :=
    (Summable.tsum_finsetSum hsumm_n).symm
  rw [hswap_tsum]
  -- Bound the tsum via limit of partial sums over Finset.range (M + 1).
  have hsumm_tot : Summable (fun q : ℕ => ∑ n ∈ dyadicEvens X, tailTerm n q) :=
    summable_sum hsumm_n
  have hlim_partial : Filter.Tendsto
      (fun M : ℕ => ∑ q ∈ Finset.range (M + 1), ∑ n ∈ dyadicEvens X, tailTerm n q)
      Filter.atTop (nhds (∑' q : ℕ, ∑ n ∈ dyadicEvens X, tailTerm n q)) := by
    have h1 := hsumm_tot.hasSum.tendsto_sum_nat
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_rhs : Filter.Tendsto
      (fun M : ℕ => (X : ℝ) * (Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ)) +
        (X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))))
      Filter.atTop (nhds ((X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))))) := by
    have hlog_div : Filter.Tendsto (fun M : ℕ => (1 + Real.log (M : ℝ)) / (M : ℝ))
        Filter.atTop (nhds 0) := by
      have h1' : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
        have hr := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
        have hr' : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
          refine hr.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
          rw [Real.rpow_one]
        exact hr'.comp tendsto_natCast_atTop_atTop
      have hadd := h1'.add h2
      simp only [add_zero] at hadd
      refine hadd.congr (fun M => by ring)
    have hzero : Filter.Tendsto
        (fun M : ℕ => (X : ℝ) * (Real.exp 2 * ((1 + Real.log (M : ℝ)) / (M : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (hlog_div.const_mul (Real.exp 2)).const_mul (X : ℝ)
    have hzero' : Filter.Tendsto
        (fun M : ℕ => (X : ℝ) * (Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ)))
        Filter.atTop (nhds 0) :=
      hzero.congr (fun M => by ring)
    simpa using hzero'.add tendsto_const_nhds
  have hle_ev : ∀ᶠ M in Filter.atTop,
      (∑ q ∈ Finset.range (M + 1), ∑ n ∈ dyadicEvens X, tailTerm n q) ≤
        (X : ℝ) * (Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ)) +
        (X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (H + 1)] with M hM
    have hsplit_range :
        ∑ q ∈ Finset.range (M + 1), ∑ n ∈ dyadicEvens X, tailTerm n q =
          ∑ q ∈ Finset.Icc (H + 1) M, ∑ n ∈ dyadicEvens X, tailTerm n q := by
      symm
      apply Finset.sum_subset
      · intro q hq; simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega
      · intro q hq hnot
        apply Finset.sum_eq_zero; intro n _
        simp only [Finset.mem_range, Finset.mem_Icc] at hq hnot
        have hleH : ¬ H < q := by omega
        simp [tailTerm, hleH]
    rw [hsplit_range]
    have hterm_q : ∀ q ∈ Finset.Icc (H + 1) M,
        ∑ n ∈ dyadicEvens X, tailTerm n q ≤ (X : ℝ) * (bFunc q / (q : ℝ) ^ 2) := by
      intro q hq
      have hqH : H < q := by have := (Finset.mem_Icc.mp hq).1; omega
      by_cases hsq : Squarefree q
      · have heq : ∀ n, tailTerm n q = |(ramanujanSumC q n).re / ((Nat.totient q : ℝ) ^ 2)| := by
          intro n; simp [tailTerm, hqH, hsq]
        simp_rw [heq]
        have hb : bFunc q = ∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1)) := by
          unfold bFunc; simp [hsq]
        rw [hb, ← mul_div_assoc]
        exact lemma2a_sum_abs_aq_le X q (by omega) (by omega) hsq
      · simp [tailTerm, bFunc, hsq]
    have hpart := sum_bFunc_div_sq_partial H M hH3 hM
    calc
      ∑ q ∈ Finset.Icc (H + 1) M, ∑ n ∈ dyadicEvens X, tailTerm n q
          ≤ ∑ q ∈ Finset.Icc (H + 1) M, (X : ℝ) * (bFunc q / (q : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_q
      _ = (X : ℝ) * ∑ q ∈ Finset.Icc (H + 1) M, bFunc q / (q : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (X : ℝ) * (Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ) +
            2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))) :=
            mul_le_mul_of_nonneg_left hpart (le_of_lt hXpos)
      _ = (X : ℝ) * (Real.exp 2 * (1 + Real.log (M : ℝ)) / (M : ℝ)) +
            (X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))) := by ring
  have htsum_le : (∑' q : ℕ, ∑ n ∈ dyadicEvens X, tailTerm n q) ≤
      (X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))) :=
    le_of_tendsto_of_tendsto hlim_partial hlim_rhs hle_ev
  have h2e2 : 2 * Real.exp 2 ≤ 15 := by
    have he : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < (27183 / 10000 : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide : 2 ≠ 0)
    nlinarith
  have hX_div_H : (X : ℝ) / (H : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [div_le_iff₀ hHpos]
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (le_of_lt hXpos)
    have := mul_le_mul_of_nonneg_left hH_ge_sqrt (Real.sqrt_nonneg (X : ℝ))
    linarith
  have hlogH_nonneg : 0 ≤ 2 + Real.log (H : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ)); linarith
  calc
    (∑' q : ℕ, ∑ n ∈ dyadicEvens X, tailTerm n q)
        ≤ (X : ℝ) * (2 * Real.exp 2 * ((2 + Real.log (H : ℝ)) / (H : ℝ))) := htsum_le
    _ = (2 * Real.exp 2) * ((X : ℝ) / (H : ℝ)) * (2 + Real.log (H : ℝ)) := by ring
    _ ≤ 15 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
          apply mul_le_mul _ hlog_bound hlogH_nonneg (by positivity)
          exact mul_le_mul h2e2 hX_div_H (by positivity) (by norm_num)

end Goldbach.BinarySingularSeriesProof

open Goldbach.BinarySingularSeriesProof in
/-- Complete formalization of Lemmas 2a, 3b, 4a, and 4b of
`proof/binary_goldbach_exceptional_proof.md` on Lean `v4.36.0`:
exact squarefree Ramanujan sums and dyadic `|a_q(n)|` average, truncation-tail `L¹` bound
`≤ 2 X^(3/2) (log X)^2`, kernel-verified binary singular series `S₂(n) > 1.32032`, and
infinite singular-series tail `L¹` bound `≤ 15 √X log X`. -/
theorem Goldbach.BinarySingularSeriesAndTails :
(∀ X q : ℕ, 1 ≤ X → 1 ≤ q → Squarefree q →
  (∑ n ∈ @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X),
    |(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))).re /
      ((Nat.totient q : ℝ) ^ 2)|)
    ≤ (X : ℝ) * (∏ p ∈ q.primeFactors, (2 * (p : ℝ) / ((p : ℝ) - 1))) / (q : ℝ) ^ 2) ∧
(∀ X : ℕ, 4 * 10 ^ 18 < X →
  let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
  let H := Q / 2
  (∑ n ∈ @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X),
    ∑ q ∈ Finset.Icc 1 H,
      (if Squarefree q then
        |(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))).re /
          ((Nat.totient q : ℝ) ^ 2)|
      else 0) * ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2))
    ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 2) ∧
(∀ n : ℕ, 2 ≤ n → Even n →
  Summable (fun q : ℕ =>
    if 1 ≤ q ∧ Squarefree q then
      |(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))).re /
        ((Nat.totient q : ℝ) ^ 2)|
    else 0) ∧
  (132032 / 100000 : ℝ) <
    ∑' q : ℕ,
      if 1 ≤ q ∧ Squarefree q then
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))).re /
          ((Nat.totient q : ℝ) ^ 2)
      else 0) ∧
(∀ X : ℕ, 4 * 10 ^ 18 < X →
  let H := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ))) / 2
  (∑ n ∈ @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X),
    ∑' q : ℕ,
      if H < q ∧ Squarefree q then
        |(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Complex.exp (2 * Real.pi * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))).re /
          ((Nat.totient q : ℝ) ^ 2)|
      else 0)
    ≤ 15 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
  refine ⟨lemma2a_sum_abs_aq_le, lemma3b_truncation_tail_sum, ?_, lemma4b_singular_series_tail_sum⟩
  intro n hn2 heven
  obtain ⟨hs, hgt⟩ := lemma4a_singular_series n hn2 heven
  refine ⟨?_, hgt⟩
  refine hs.congr fun q => ?_
  unfold aTerm ramanujanSumC
  split_ifs <;> simp

