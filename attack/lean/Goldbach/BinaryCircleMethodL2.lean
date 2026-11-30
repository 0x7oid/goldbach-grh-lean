import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Goldbach Circle-Method L² Engine, Fourier Inversion & Major-Arc Decomposition

Formalizes the real-analysis and circle-method core of Lemmas 1 and 3 of
`proof/binary_goldbach_exceptional_proof.md` on Lean `v4.36.0` using real Mathlib definitions
(`MeasureTheory.integral`, `intervalIntegral`, `Complex.exp`, `ArithmeticFunction.vonMangoldt`,
`ArithmeticFunction.moebius`, `Nat.totient`, `Squarefree`) — zero `sorry`, zero `native_decide`,
and zero custom axioms:

1. **Exact real Fourier inversion & truncation tail (Lemma 3):**
   `∫ β : ℝ, (1/X - 2πiβ)⁻² e(-nβ) = n exp(-n/X)` and truncation error `≤ 1 / (2π² w)`.
2. **Exact arctangent L² norm & totient reciprocal sum (Lemma 1):**
   `∫ β : ℝ, ‖(1/X - 2πiβ)⁻¹‖² = X/2` and `∑_{q=1}^H 1/φ(q) ≤ e(1 + log H)`.
3. **Euler totient lower bound & Dirichlet approximation (Lemma 1):**
   `√(q/2) ≤ φ(q)` and rational approximation `|α - a/q| ≤ 1/(qQ)` for `1 ≤ q ≤ Q`.
4. **Major-arc disjointness, piecewise `M(X, α)`, exact `M₂(n)` tail & `∫ ‖M‖²` (Lemmas 1 & 3).**
5. **Real exponential sum `S(X, α)`, exact `R₂(X, n)` Fourier coefficient & Parseval bound (Lemma 1).**
6. **Complete Lemma 1 circle-method L² bound:** pointwise `‖S - M‖ ≤ 20 X^(3/4) log X` and
   Bessel `∑_{n ∈ I} ‖R₂(X, n) - M₂(X, n)‖² ≤ 1600 X^(5/2) (log X)³`.
-/

namespace Goldbach.BinaryCircleMethodL2Proof

open MeasureTheory Filter Topology Real

/-! ### 1. Core Definitions and Elementary Complex / Exponential Helpers -/

private noncomputable def zKernel (X β : ℝ) : ℂ :=
  1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)

private noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private noncomputable def S_sum (X : ℕ) (α : ℝ) : ℂ :=
  ∑' m : ℕ,
    ((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def M_arcs (X : ℕ) (α : ℝ) : ℂ :=
  let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
  let H := Q / 2
  ∑ q ∈ Finset.Icc 1 H, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    if |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) then
      (ArithmeticFunction.moebius q : ℂ) /
        ((Nat.totient q : ℂ) *
          (1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((α - (a : ℝ) / (q : ℝ) : ℝ) : ℂ)))
    else 0

private noncomputable def dyadicEvens (X : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X)

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private theorem zKernel_re (X β : ℝ) : (zKernel X β).re = 1 / X := by
  unfold zKernel
  simp [Complex.sub_re, Complex.div_re, Complex.mul_re]

private theorem zKernel_im (X β : ℝ) : (zKernel X β).im = -(2 * Real.pi * β) := by
  unfold zKernel
  simp [Complex.sub_im, Complex.div_im, Complex.mul_im]

private theorem norm_zKernel_sq (X β : ℝ) :
    ‖zKernel X β‖ ^ 2 = (1 / X) ^ 2 + (2 * Real.pi * β) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, zKernel_re, zKernel_im]
  ring

private theorem zKernel_ne_zero {X : ℝ} (hX : 0 < X) (β : ℝ) : zKernel X β ≠ 0 := by
  intro h
  have hre : (zKernel X β).re = 0 := by rw [h]; simp
  rw [zKernel_re] at hre
  have : (0 : ℝ) < 1 / X := by positivity
  linarith

private theorem norm_zKernel_inv_sq (X β : ℝ) :
    ‖(zKernel X β)⁻¹‖ ^ 2 = ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹ := by
  rw [norm_inv, inv_pow, norm_zKernel_sq]

private theorem norm_zKernel_sq_inv (X β : ℝ) :
    ‖((zKernel X β) ^ 2)⁻¹‖ = ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, norm_zKernel_sq]

private theorem norm_exp_I_mul_real (y : ℝ) : ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I y

private theorem norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private theorem norm_exp_neg_two_pi_I (y : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = (((-2 * Real.pi * y : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * y)

private theorem norm_exp_two_pi_I (y : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = (((2 * Real.pi * y : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

private theorem norm_exp_two_pi_I_int (k : ℤ) (α : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ) =
      (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (k : ℝ) * α)

private theorem norm_exp_neg_two_pi_I_nat (n : ℕ) (α : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) =
      (((-2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * (n : ℝ) * α)

private theorem integrableOn_Iic_of_even {g : ℝ → ℝ} (heven : ∀ x : ℝ, g (-x) = g x)
    {a : ℝ} (hIoi : IntegrableOn g (Set.Ioi a)) :
    IntegrableOn g (Set.Iic (-a)) := by
  have hpre : Neg.neg ⁻¹' Set.Ioi a = Set.Iio (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hcomp : IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Set.Ioi a) :=
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
  rw [hpre] at hcomp
  have hfun : g ∘ Neg.neg = g := funext heven
  rw [hfun] at hcomp
  exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm

private theorem intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (intervalIntegrable_const (c := (0 : E)) (a := a) (b := b) (μ := volume))
  | @insert k t hk ih =>
    have hrew : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert hk]
    rw [hrew]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    intervalIntegral (fun x => ∑ i ∈ s, f i x) a b volume =
      ∑ i ∈ s, intervalIntegral (f i) a b volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have hrew : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert hk]
    rw [hrew, Finset.sum_insert hk,
      intervalIntegral.integral_add (f := f k) (g := fun x => ∑ i ∈ t, f i x)
        (hf k (Finset.mem_insert_self k t))
        (intervalIntegrable_finset_sum t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem integral_eChar_int (c : ℝ) (k : ℤ) :
    intervalIntegral (fun α : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
      c (c + 1) volume = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · simp only [hk, ↓reduceIte]
    set ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hω : ω ≠ 0 := by
      simp only [ω, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc c (c + 1),
        HasDerivAt (fun α : ℝ => Complex.exp (ω * (α : ℂ)) / ω) (Complex.exp (ω * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun α : ℝ => ω * (α : ℂ)) ω x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
      have h2 : HasDerivAt (fun α : ℝ => Complex.exp (ω * (α : ℂ))) (Complex.exp (ω * (x : ℂ)) * ω) x :=
        h1.cexp
      have h3 := h2.div_const ω
      have hsimp : Complex.exp (ω * (x : ℂ)) * ω / ω = Complex.exp (ω * (x : ℂ)) := by
        field_simp [hω]
      rwa [hsimp] at h3
    have hcont : Continuous (fun α : ℝ => Complex.exp (ω * (α : ℂ))) := by
      fun_prop
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (ω * (α : ℂ))) volume c (c + 1) :=
      hcont.intervalIntegrable c (c + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (ω * ((c + 1 : ℝ) : ℂ)) = Complex.exp (ω * (c : ℂ)) := by
      have harg : ω * ((c + 1 : ℝ) : ℂ) = ω * (c : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [ω]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-! ### 2. Part 1 & Part 2a: Exact Arctangent Integral, Fourier Inversion & Tail Bound -/

private theorem hasDerivAt_arctan_kernel {X : ℝ} (hX : 0 < X) (β : ℝ) :
    HasDerivAt (fun t : ℝ => (X / (2 * Real.pi)) * Real.arctan (2 * Real.pi * X * t))
      (((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹) β := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * X * t) (2 * Real.pi * X) β := by
    simpa using (hasDerivAt_id β).const_mul (2 * Real.pi * X)
  have h2 := (Real.hasDerivAt_arctan (2 * Real.pi * X * β)).comp β h1
  have h3 := h2.const_mul (X / (2 * Real.pi))
  have hval : (X / (2 * Real.pi)) * (1 / (1 + (2 * Real.pi * X * β) ^ 2) * (2 * Real.pi * X)) =
      ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹ := by
    have hXne : X ≠ 0 := ne_of_gt hX
    have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden1 : (1 / X) ^ 2 + (2 * Real.pi * β) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (2 * Real.pi * X * β) ^ 2 ≠ 0 := by positivity
    field_simp
  change HasDerivAt (fun t : ℝ => (X / (2 * Real.pi)) * Real.arctan (2 * Real.pi * X * t)) _ β at h3
  rwa [hval] at h3

private theorem integrable_inv_sq_kernel {X : ℝ} (hX : 0 < X) :
    Integrable (fun β : ℝ => ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹) := by
  let G : ℝ → ℝ := fun t => (X / (2 * Real.pi)) * Real.arctan (2 * Real.pi * X * t)
  have hderiv : ∀ t : ℝ, HasDerivAt G (((1 / X) ^ 2 + (2 * Real.pi * t) ^ 2)⁻¹) t :=
    hasDerivAt_arctan_kernel hX
  have hpos : ∀ t : ℝ, 0 ≤ ((1 / X) ^ 2 + (2 * Real.pi * t) ^ 2)⁻¹ := fun _ => by positivity
  have htop : Tendsto G atTop (𝓝 (X / 4)) := by
    have hmul : Tendsto (fun t : ℝ => 2 * Real.pi * X * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hatan : Tendsto (fun t : ℝ => Real.arctan (2 * Real.pi * X * t)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hmul
    have hscaled := hatan.const_mul (X / (2 * Real.pi))
    have hval : (X / (2 * Real.pi)) * (Real.pi / 2) = X / 4 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rwa [hval] at hscaled
  have hbot : Tendsto G atBot (𝓝 (-(X / 4))) := by
    have hmul : Tendsto (fun t : ℝ => 2 * Real.pi * X * t) atBot atBot :=
      Tendsto.const_mul_atBot (by positivity) tendsto_id
    have hatan : Tendsto (fun t : ℝ => Real.arctan (2 * Real.pi * X * t)) atBot (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hmul
    have hscaled := hatan.const_mul (X / (2 * Real.pi))
    have hval : (X / (2 * Real.pi)) * (-(Real.pi / 2)) = -(X / 4) := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rwa [hval] at hscaled
  have hIoi : IntegrableOn (fun β : ℝ => ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) (fun t _ => hpos t) htop
  have hIic : IntegrableOn (fun β : ℝ => ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹) (Set.Iic 0) := by
    simpa using integrableOn_Iic_of_even (fun β => by congr 1; ring) hIoi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private theorem integral_norm_zKernel_inv_sq {X : ℝ} (hX : 0 < X) :
    ∫ β : ℝ, ‖(zKernel X β)⁻¹‖ ^ 2 = X / 2 := by
  simp_rw [norm_zKernel_inv_sq]
  let G : ℝ → ℝ := fun t => (X / (2 * Real.pi)) * Real.arctan (2 * Real.pi * X * t)
  have hderiv : ∀ t : ℝ, HasDerivAt G (((1 / X) ^ 2 + (2 * Real.pi * t) ^ 2)⁻¹) t :=
    hasDerivAt_arctan_kernel hX
  have htop : Tendsto G atTop (𝓝 (X / 4)) := by
    have hmul : Tendsto (fun t : ℝ => 2 * Real.pi * X * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have hatan : Tendsto (fun t : ℝ => Real.arctan (2 * Real.pi * X * t)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hmul
    have hscaled := hatan.const_mul (X / (2 * Real.pi))
    have hval : (X / (2 * Real.pi)) * (Real.pi / 2) = X / 4 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rwa [hval] at hscaled
  have hbot : Tendsto G atBot (𝓝 (-(X / 4))) := by
    have hmul : Tendsto (fun t : ℝ => 2 * Real.pi * X * t) atBot atBot :=
      Tendsto.const_mul_atBot (by positivity) tendsto_id
    have hatan : Tendsto (fun t : ℝ => Real.arctan (2 * Real.pi * X * t)) atBot (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hmul
    have hscaled := hatan.const_mul (X / (2 * Real.pi))
    have hval : (X / (2 * Real.pi)) * (-(Real.pi / 2)) = -(X / 4) := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rwa [hval] at hscaled
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_inv_sq_kernel hX) hbot htop]
  ring

private theorem real_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
  exact h1

private theorem integrableOn_Ioi_t_mul_exp_neg {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t / X)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => t * Real.exp (-t / X)) (Set.Ioi 0) := by fun_prop
  have hdom : IntegrableOn (fun t : ℝ => 2 * X * Real.exp (-(1 / (2 * X)) * t)) (Set.Ioi 0) := by
    have hneg : -(1 / (2 * X)) < 0 := by
      have : (0 : ℝ) < 1 / (2 * X) := by positivity
      linarith
    have h0 := integrableOn_exp_mul_Ioi (a := -(1 / (2 * X))) hneg 0
    exact h0.const_mul (2 * X)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hnn : 0 ≤ t * Real.exp (-t / X) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hu : (t / (2 * X)) * Real.exp (-(t / (2 * X))) ≤ 1 := real_mul_exp_neg_le (by positivity)
  have hexp_split : Real.exp (-t / X) = Real.exp (-(t / (2 * X))) * Real.exp (-(1 / (2 * X)) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hmul : t * Real.exp (-(t / (2 * X))) ≤ 2 * X := by
    have h := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 * X by positivity)
    have hXne : X ≠ 0 := ne_of_gt hX
    have hlhs : 2 * X * (t / (2 * X) * Real.exp (-(t / (2 * X)))) = t * Real.exp (-(t / (2 * X))) := by
      field_simp
    linarith
  calc
    t * (Real.exp (-(t / (2 * X))) * Real.exp (-(1 / (2 * X)) * t))
        = (t * Real.exp (-(t / (2 * X)))) * Real.exp (-(1 / (2 * X)) * t) := by ring
    _ ≤ (2 * X) * Real.exp (-(1 / (2 * X)) * t) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos _))

private theorem fourier_inversion_singular_integral {X : ℝ} (hX : 0 < X) (n : ℕ) (hn : 1 ≤ n) :
    ∫ β : ℝ, ((zKernel X β) ^ 2)⁻¹ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)) =
      (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t => if 0 < t then (((t * Real.exp (-t / X) : ℝ) : ℂ)) else 0
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => (((max 0 t * Real.exp (-t / X) : ℝ) : ℂ))) := by fun_prop
    refine h1.congr (fun t => ?_)
    simp only [f]
    split_ifs with ht
    · rw [max_eq_right (le_of_lt ht)]
    · rw [max_eq_left (not_lt.mp ht)]; simp
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · have hzero : Set.EqOn f (fun _ => (0 : ℂ)) (Set.Iic 0) := by
        intro t ht; simp only [f]; rw [if_neg (not_lt.mpr ht)]
      exact (integrableOn_zero (s := Set.Iic 0)).congr_fun hzero.symm measurableSet_Iic
    · have hdom := (integrableOn_Ioi_t_mul_exp_neg hX)
      refine hdom.mono' hf_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      simp only [f, ht0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (by positivity))
  have hf_fourierInv : ∀ β : ℝ, FourierTransformInv.fourierInv f β = ((zKernel X β) ^ 2)⁻¹ := by
    intro β
    rw [Real.fourierInv_eq']
    have hsplit : ∫ t : ℝ, Complex.exp (((2 * Real.pi * inner ℝ t β : ℝ) : ℂ) * Complex.I) • f t =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(zKernel X β) * (t : ℂ)) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
      · have hzero : ∫ t in Set.Iic (0 : ℝ),
            Complex.exp (((2 * Real.pi * inner ℝ t β : ℝ) : ℂ) * Complex.I) • f t = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
          have ht0 : t ≤ 0 := ht
          simp only [f, not_lt.mpr ht0, ↓reduceIte, smul_zero]
        rw [hzero, zero_add]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        simp only [f, ht0, ↓reduceIte, smul_eq_mul, RCLike.inner_apply, conj_trivial, zKernel]
        rw [Complex.ofReal_mul t (Real.exp (-t / X)), Complex.ofReal_exp, ← mul_assoc,
            mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      · have hzero : Set.EqOn (fun t : ℝ => Complex.exp (((2 * Real.pi * inner ℝ t β : ℝ) : ℂ) * Complex.I) • f t)
            (fun _ => (0 : ℂ)) (Set.Iic 0) := by
          intro t ht
          have ht0 : t ≤ 0 := ht
          simp only [f, not_lt.mpr ht0, ↓reduceIte, smul_zero]
        exact (integrableOn_zero (s := Set.Iic 0)).congr_fun hzero.symm measurableSet_Iic
      · refine (hf_int.integrableOn (s := Set.Ioi 0)).norm.mono' ?_ ?_
        · exact (Continuous.aestronglyMeasurable (by fun_prop)).restrict
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hsplit]
    set z : ℂ := zKernel X β
    have hz : z ≠ 0 := zKernel_ne_zero hX β
    let F : ℝ → ℂ := fun t => -(((t : ℂ) * z + 1) / z ^ 2) * Complex.exp (-z * (t : ℂ))
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F ((t : ℂ) * Complex.exp (-z * (t : ℂ))) t := by
      intro t _
      have ht1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => -(((s : ℂ) * z + 1) / z ^ 2)) (-(z / z ^ 2)) t := by
        have ha : HasDerivAt (fun s : ℝ => (s : ℂ) * z + 1) z t := by
          simpa using (ht1.mul_const z).add_const (1 : ℂ)
        exact (ha.div_const (z ^ 2)).neg
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
          (Complex.exp (-z * (t : ℂ)) * (-z)) t := by
        have hb : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
          simpa using ht1.const_mul (-z)
        exact hb.cexp
      have hprod := hlin.mul hexp
      have hsimp : -(z / z ^ 2) * Complex.exp (-z * (t : ℂ)) +
          -(((t : ℂ) * z + 1) / z ^ 2) * (Complex.exp (-z * (t : ℂ)) * (-z)) =
          (t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
        field_simp [hz]; ring
      change HasDerivAt F _ t at hprod
      rwa [hsimp] at hprod
    have hint_f' : IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine (integrableOn_Ioi_t_mul_exp_neg hX).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hre : (-z * (t : ℂ)).re = -t / X := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, z, zKernel_re]
        ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp, hre]
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ t : ℝ, 0 ≤ t →
          ‖F t‖ ≤ (‖z‖ / ‖z ^ 2‖) * (t * Real.exp (-t / X)) + (1 / ‖z ^ 2‖) * Real.exp (-t / X) := by
        intro t ht
        have hre : (-z * (t : ℂ)).re = -t / X := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, z, zKernel_re]
          ring
        simp only [F, norm_mul, norm_neg, norm_div, Complex.norm_exp, hre]
        have htri : ‖(t : ℂ) * z + 1‖ ≤ t * ‖z‖ + 1 := by
          calc
            ‖(t : ℂ) * z + 1‖ ≤ ‖(t : ℂ) * z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ = t * ‖z‖ + 1 := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_one]
        have hdiv := div_le_div_of_nonneg_right htri (norm_nonneg (z ^ 2))
        have hexp_nn : 0 ≤ Real.exp (-t / X) := le_of_lt (Real.exp_pos _)
        have hmul := mul_le_mul_of_nonneg_right hdiv hexp_nn
        linarith [show (t * ‖z‖ + 1) / ‖z ^ 2‖ * Real.exp (-t / X) =
            (‖z‖ / ‖z ^ 2‖) * (t * Real.exp (-t / X)) + (1 / ‖z ^ 2‖) * Real.exp (-t / X) by ring]
      have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t / X)) atTop (𝓝 0) := by
        have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Tendsto.const_mul_atTop (by positivity : 0 < 1 / X) tendsto_id)
        have h0' := h0.const_mul X
        rw [mul_zero] at h0'
        refine h0'.congr (fun t => ?_)
        simp only [Function.comp_apply, pow_one, id_eq]
        have hXne : X ≠ 0 := ne_of_gt hX
        have harg : -(1 / X * t) = -t / X := by ring
        rw [harg]
        field_simp
      have h2 : Tendsto (fun t : ℝ => Real.exp (-t / X)) atTop (𝓝 0) := by
        have hneg : -(1 / X) < 0 := by
          have hpos : 0 < 1 / X := by positivity
          linarith
        have h0 := Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
        refine h0.congr (fun t => ?_)
        simp only [Function.comp_apply, id_eq]; congr 1; ring
      have hrhs : Tendsto (fun t : ℝ => (‖z‖ / ‖z ^ 2‖) * (t * Real.exp (-t / X)) +
          (1 / ‖z ^ 2‖) * Real.exp (-t / X)) atTop (𝓝 0) := by
        have h3 := (h1.const_mul (‖z‖ / ‖z ^ 2‖)).add (h2.const_mul (1 / ‖z ^ 2‖))
        rwa [mul_zero, mul_zero, add_zero] at h3
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (eventually_atTop.mpr ⟨0, hbound⟩) hrhs
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' htend]
    dsimp only [F]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, mul_zero, Complex.exp_zero, mul_one,
      inv_eq_one_div]
    ring
  have h'f_int : Integrable (FourierTransform.fourier f) := by
    have h'f_eq : FourierTransform.fourier f = fun β : ℝ => ((zKernel X (-β)) ^ 2)⁻¹ := by
      ext β
      have h := Real.fourierInv_eq_fourier_neg f (-β)
      rw [neg_neg] at h
      rw [← h, hf_fourierInv (-β)]
    have h'f_cont : Continuous (fun β : ℝ => ((zKernel X (-β)) ^ 2)⁻¹) := by
      have hz_cont : Continuous (fun β : ℝ => zKernel X (-β)) := by
        unfold zKernel
        exact continuous_const.sub
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg))
      exact (hz_cont.pow 2).inv₀ (fun β => pow_ne_zero 2 (zKernel_ne_zero hX (-β)))
    rw [h'f_eq]
    refine (integrable_inv_sq_kernel hX).mono' h'f_cont.aestronglyMeasurable ?_
    filter_upwards with β
    rw [norm_zKernel_sq_inv]
    have : (2 * Real.pi * (-β)) ^ 2 = (2 * Real.pi * β) ^ 2 := by ring
    rw [this]
  have hinv := congrFun (hf_cont.fourier_fourierInv_eq hf_int h'f_int) (n : ℝ)
  have hfn : f (n : ℝ) = (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) := by
    simp only [f]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp [hn_pos]
  rw [hfn] at hinv
  rw [← hinv, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun β => ?_)
  dsimp only
  rw [hf_fourierInv β, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 2
  push_cast; ring

private theorem singular_integral_tail_bound {X : ℝ} (hX : 0 < X) (n : ℕ) (hn : 1 ≤ n)
    {w : ℝ} (hw : 0 < w) :
    ‖intervalIntegral
        (fun β : ℝ => ((zKernel X β) ^ 2)⁻¹ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)))
        (-w) w volume -
      (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)‖ ≤
      1 / (2 * Real.pi ^ 2 * w) := by
  let g : ℝ → ℂ := fun β =>
    ((zKernel X β) ^ 2)⁻¹ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))
  have hg_norm : ∀ β : ℝ, ‖g β‖ = ((1 / X) ^ 2 + (2 * Real.pi * β) ^ 2)⁻¹ := by
    intro β
    simp only [g, norm_mul, norm_zKernel_sq_inv, norm_exp_neg_two_pi_I_nat, mul_one]
  have hg_int : Integrable g := by
    refine (integrable_inv_sq_kernel hX).mono' ?_ (Eventually.of_forall fun β => le_of_eq (hg_norm β))
    have hcont : Continuous g := by
      apply Continuous.mul
      · exact Continuous.inv₀ (by unfold zKernel; fun_prop) (fun β => pow_ne_zero 2 (zKernel_ne_zero hX β))
      · fun_prop
    exact hcont.aestronglyMeasurable
  have hfull : ∫ β : ℝ, g β = (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) :=
    fourier_inversion_singular_integral hX n hn
  have hsplit : ∫ β : ℝ, g β =
      (∫ β in Set.Iic (-w), g β) + (∫ β in Set.Ioc (-w) w, g β) + (∫ β in Set.Ioi w, g β) := by
    have hunion1 : Set.Iic w = Set.Iic (-w) ∪ Set.Ioc (-w) w :=
      (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hdisj1 : Disjoint (Set.Iic (-w)) (Set.Ioc (-w) w) := Set.Iic_disjoint_Ioc le_rfl
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := w),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
        hunion1, setIntegral_union hdisj1 measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
  have hinterval : intervalIntegral g (-w) w volume = ∫ β in Set.Ioc (-w) w, g β :=
    intervalIntegral.integral_of_le (by linarith)
  have hdiff : intervalIntegral g (-w) w volume - (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) =
      -((∫ β in Set.Iic (-w), g β) + (∫ β in Set.Ioi w, g β)) := by
    rw [hinterval, ← hfull, hsplit]; ring
  rw [hdiff, norm_neg]
  have hdom_Ioi : IntegrableOn (fun β : ℝ => (4 * Real.pi ^ 2 * β ^ 2)⁻¹) (Set.Ioi w) := by
    have hderiv : ∀ t ∈ Set.Ioi w,
        HasDerivAt (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) ((4 * Real.pi ^ 2 * t ^ 2)⁻¹) t := by
      intro t ht
      have ht_ne : t ≠ 0 := by linarith [ht.out]
      have h1 : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x) (4 * Real.pi ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi ^ 2)
      have h2 := (h1.inv (by positivity : 4 * Real.pi ^ 2 * t ≠ 0)).neg
      convert h2 using 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    have hcont_at : ContinuousWithinAt (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) (Set.Ici w) w := by
      have hw_ne : 4 * Real.pi ^ 2 * w ≠ 0 := by positivity
      exact (ContinuousAt.neg (ContinuousAt.inv₀ (by fun_prop) hw_ne)).continuousWithinAt
    have htend : Tendsto (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 4 * Real.pi ^ 2 * x) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    exact integrableOn_Ioi_deriv_of_nonneg hcont_at hderiv (fun _ _ => by positivity) htend
  have hpos_tail : ‖∫ β in Set.Ioi w, g β‖ ≤ 1 / (4 * Real.pi ^ 2 * w) := by
    have hval : ∫ β in Set.Ioi w, (4 * Real.pi ^ 2 * β ^ 2)⁻¹ = 1 / (4 * Real.pi ^ 2 * w) := by
      have hderiv : ∀ t ∈ Set.Ici w,
          HasDerivAt (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) ((4 * Real.pi ^ 2 * t ^ 2)⁻¹) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hw ht
        have h1 : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x) (4 * Real.pi ^ 2) t := by
          simpa using (hasDerivAt_id t).const_mul (4 * Real.pi ^ 2)
        have h2 := (h1.inv (by positivity : 4 * Real.pi ^ 2 * t ≠ 0)).neg
        convert h2 using 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        field_simp
      have htend : Tendsto (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => 4 * Real.pi ^ 2 * x) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        simpa using (tendsto_inv_atTop_zero.comp h1).neg
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom_Ioi htend]
      ring
    calc
      ‖∫ β in Set.Ioi w, g β‖ ≤ ∫ β in Set.Ioi w, ‖g β‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ β in Set.Ioi w, (4 * Real.pi ^ 2 * β ^ 2)⁻¹ := by
            refine setIntegral_mono_on hg_int.norm.integrableOn hdom_Ioi measurableSet_Ioi fun β hβ => ?_
            rw [hg_norm β]
            have hβ_pos : 0 < β := lt_trans hw hβ
            have hden : 4 * Real.pi ^ 2 * β ^ 2 ≤ (1 / X) ^ 2 + (2 * Real.pi * β) ^ 2 := by
              have : 4 * Real.pi ^ 2 * β ^ 2 = (2 * Real.pi * β) ^ 2 := by ring
              have : (0 : ℝ) ≤ (1 / X) ^ 2 := by positivity
              linarith
            exact inv_anti₀ (by positivity) hden
      _ = 1 / (4 * Real.pi ^ 2 * w) := hval
  have hneg_tail : ‖∫ β in Set.Iic (-w), g β‖ ≤ 1 / (4 * Real.pi ^ 2 * w) := by
    have hdom_int : IntegrableOn (fun β : ℝ => (4 * Real.pi ^ 2 * β ^ 2)⁻¹) (Set.Iic (-w)) :=
      integrableOn_Iic_of_even (fun β => by congr 1; ring) hdom_Ioi
    have hval : ∫ β in Set.Iic (-w), (4 * Real.pi ^ 2 * β ^ 2)⁻¹ = 1 / (4 * Real.pi ^ 2 * w) := by
      have hderiv : ∀ t ∈ Set.Iic (-w),
          HasDerivAt (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) ((4 * Real.pi ^ 2 * t ^ 2)⁻¹) t := by
        intro t ht
        have ht_ne : t ≠ 0 := by linarith [Set.mem_Iic.mp ht]
        have h1 : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x) (4 * Real.pi ^ 2) t := by
          simpa using (hasDerivAt_id t).const_mul (4 * Real.pi ^ 2)
        have h2 := (h1.inv (mul_ne_zero (by positivity) ht_ne)).neg
        convert h2 using 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      have htend : Tendsto (fun x : ℝ => -(4 * Real.pi ^ 2 * x)⁻¹) atBot (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => 4 * Real.pi ^ 2 * x) atBot atBot :=
          Tendsto.const_mul_atBot (by positivity) tendsto_id
        simpa using (tendsto_inv_atBot_zero.comp h1).neg
      rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hdom_int htend]
      simp only [sub_zero, mul_neg, inv_neg, neg_neg, one_div]
    calc
      ‖∫ β in Set.Iic (-w), g β‖ ≤ ∫ β in Set.Iic (-w), ‖g β‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ β in Set.Iic (-w), (4 * Real.pi ^ 2 * β ^ 2)⁻¹ := by
            refine setIntegral_mono_on hg_int.norm.integrableOn hdom_int measurableSet_Iic fun β hβ => ?_
            rw [hg_norm β]
            have hβ_neg : β < 0 := lt_of_le_of_lt hβ (by linarith)
            have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero (ne_of_lt hβ_neg)
            have hden : 4 * Real.pi ^ 2 * β ^ 2 ≤ (1 / X) ^ 2 + (2 * Real.pi * β) ^ 2 := by
              have : 4 * Real.pi ^ 2 * β ^ 2 = (2 * Real.pi * β) ^ 2 := by ring
              have : (0 : ℝ) ≤ (1 / X) ^ 2 := by positivity
              linarith
            exact inv_anti₀ (by positivity) hden
      _ = 1 / (4 * Real.pi ^ 2 * w) := hval
  calc
    ‖(∫ β in Set.Iic (-w), g β) + (∫ β in Set.Ioi w, g β)‖
        ≤ ‖∫ β in Set.Iic (-w), g β‖ + ‖∫ β in Set.Ioi w, g β‖ := norm_add_le _ _
    _ ≤ 1 / (4 * Real.pi ^ 2 * w) + 1 / (4 * Real.pi ^ 2 * w) := add_le_add hneg_tail hpos_tail
    _ = 1 / (2 * Real.pi ^ 2 * w) := by ring

/-! ### 3. Parts 2b & 3: Totient Reciprocal Sum, Totient Lower Bound & Dirichlet Approximation -/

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

private theorem prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (h : p ∣ ∏ x ∈ s, x) : ∃ x ∈ s, p ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨x, hxt, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hxt, hpx⟩

private theorem prod_primeFactors_of_squarefree {q : ℕ} (hq : Squarefree q) :
    ∏ p ∈ q.primeFactors, p = q := by
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hne : n ≠ 0 := hq.ne_zero
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpm; exact hne hpm.symm
      have hm_lt : m < n := by
        have hp2 := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm_ne]
      have hm_sq : Squarefree m := hq.squarefree_of_dvd ⟨p, by linarith⟩
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hdiv
        have hp2 : p * p ∣ n := by
          rcases hdiv with ⟨k, hk⟩
          exact ⟨k, by rw [← hpm, hk]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hq p hp2))
      have hp_not_mem : p ∉ m.primeFactors := fun hmem =>
        hp_not_dvd_m (Nat.dvd_of_mem_primeFactors hmem)
      rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_ne, hp.primeFactors,
          Finset.singleton_union, Finset.prod_insert hp_not_mem, ih m hm_lt hm_sq]

private theorem primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_prime p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hs_ne,
        ha_prime.primeFactors, ih hs_prime, Finset.singleton_union]

private theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private theorem totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) := by
  have hprod := prod_primeFactors_of_squarefree hq
  suffices ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) by
    conv_lhs => rw [← hprod]
    exact this q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    have ha_prime : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨p, hps, hap⟩ := prime_dvd_finset_prod ha_prime s hdvd
      have : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hps)).mp hap
      exact ha (this ▸ hps)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime ha_prime, ih hs_prime]

private theorem div_totient_eq_sum_squarefree {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) =
      ∑ d ∈ q.divisors, if Squarefree d then (1 : ℝ) / (Nat.totient d : ℝ) else 0 := by
  classical
  have htot_eq : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors q
    have hq_cast : (Nat.totient q : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℚ))⁻¹) := h
    have hr := congrArg (Rat.cast (K := ℝ)) hq_cast
    simpa [one_div] using hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod_eq : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [htot_eq, div_mul_eq_div_div, div_self (ne_of_gt hq_pos), one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ) ≠ 0 := by linarith
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hprod_eq, Finset.prod_one_add]
  have hsq_div : q.divisors.filter Squarefree =
      q.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hd, _⟩, hdsq⟩
      refine ⟨d.primeFactors, ?_, prod_primeFactors_of_squarefree hdsq⟩
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd, by omega⟩
    · rintro ⟨S, hSsub, rfl⟩
      have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
      refine ⟨⟨?_, by omega⟩, squarefree_prod_primes hSprime⟩
      have hrad : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hSsub) hrad
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)),
         primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp))] at this
  rw [← Finset.sum_filter, hsq_div, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  apply Finset.sum_congr rfl; intro S hS
  have hSprime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
  have hsqS : Squarefree (∏ p ∈ S, p) := squarefree_prod_primes hSprime
  rw [totient_of_squarefree hsqS, primeFactors_prod_primes hSprime, Nat.cast_prod,
      one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro p hp
  rw [Nat.cast_sub (hSprime p hp).one_le, Nat.cast_one, one_div]

private theorem sum_inv_totient_le (H : ℕ) (hH : 1 ≤ H) :
    ∑ q ∈ Finset.Icc 1 H, (1 : ℝ) / (Nat.totient q : ℝ) ≤
      Real.exp 1 * (1 + Real.log (H : ℝ)) := by
  classical
  have hinner : ∀ q ∈ Finset.Icc 1 H,
      (1 : ℝ) / (Nat.totient q : ℝ) =
        ∑ d ∈ Finset.Icc 1 H,
          if d ∣ q ∧ Squarefree d then (1 : ℝ) / ((q : ℝ) * (Nat.totient d : ℝ)) else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqH : q ≤ H := (Finset.mem_Icc.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hdiv := div_totient_eq_sum_squarefree hq1
    have h1 : (1 : ℝ) / (Nat.totient q : ℝ) =
        (1 / (q : ℝ)) * ∑ d ∈ q.divisors, if Squarefree d then (1 : ℝ) / (Nat.totient d : ℝ) else 0 := by
      rw [← hdiv]; field_simp [ne_of_gt hq_pos]
    rw [h1, Finset.mul_sum]
    have hsub : q.divisors ⊆ Finset.Icc 1 H := by
      intro d hd
      obtain ⟨hdd, _⟩ := Nat.mem_divisors.mp hd
      simp only [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hdd (by omega), le_trans (Nat.le_of_dvd (by omega) hdd) hqH⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro d hd
      have hdd : d ∣ q := (Nat.mem_divisors.mp hd).1
      by_cases hsq : Squarefree d
      · simp only [hsq, hdd, and_self, ↓reduceIte]; ring
      · simp only [hsq, and_false, ↓reduceIte, mul_zero]
    · intro d hd hnot
      have hnd : ¬ d ∣ q := fun h => hnot (Nat.mem_divisors.mpr ⟨h, by omega⟩)
      simp [hnd]
  have hcol : ∀ d ∈ Finset.Icc 1 H,
      ∑ q ∈ Finset.Icc 1 H,
        (if d ∣ q ∧ Squarefree d then (1 : ℝ) / ((q : ℝ) * (Nat.totient d : ℝ)) else 0) ≤
        (if Squarefree d then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) else 0) *
          (1 + Real.log (H : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hsq : Squarefree d
    · simp only [hsq, and_true, ↓reduceIte]
      rw [← Finset.sum_filter]
      set F := (Finset.Icc 1 H).filter (fun q => d ∣ q)
      have hinj : Set.InjOn (fun q => q / d) (F : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have h := congrArg (· * d) heq
        simpa [Nat.div_mul_cancel hq₁.2, Nat.div_mul_cancel hq₂.2] using h
      have hsub : F.image (fun q => q / d) ⊆ Finset.Icc 1 H := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2) (by omega), le_trans (Nat.div_le_self q d) hq.1.2⟩
      calc
        ∑ q ∈ F, (1 : ℝ) / ((q : ℝ) * (Nat.totient d : ℝ))
            = ∑ q ∈ F, ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) * ((1 : ℝ) / ((q / d : ℕ) : ℝ)) := by
              apply Finset.sum_congr rfl; intro q hq
              have hmul : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
                exact_mod_cast Nat.div_mul_cancel (Finset.mem_filter.mp hq).2
              rw [← hmul]; ring
        _ = ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) * ∑ q ∈ F, (1 : ℝ) / ((q / d : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]
        _ = ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
              ∑ m ∈ F.image (fun q => q / d), (1 : ℝ) / (m : ℝ) := by
              congr 1
              exact (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
                (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
              ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / (m : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                (by positivity)
        _ ≤ ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) * (1 + Real.log (H : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_le_one_add_log H hH) (by positivity)
    · simp [hsq]
  have heuler : ∑ d ∈ Finset.Icc 1 H,
      (if Squarefree d then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) else 0) ≤ Real.exp 1 := by
    set P := (Finset.Icc 2 H).filter Nat.Prime
    set F := (Finset.Icc 1 H).filter Squarefree
    rw [← Finset.sum_filter]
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
    have hterm : ∀ d ∈ F,
        (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) =
          ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← prod_primeFactors_of_squarefree hsq]; rw [Nat.cast_prod]
      have htot_prod : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        rw [totient_of_squarefree hsq, Nat.cast_prod]
        apply Finset.prod_congr rfl; intro p hp
        exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
      rw [hd_prod, htot_prod, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [one_div]
    have hsum_P : ∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
      by_cases hH2 : H < 2
      · have hPe : P = ∅ := by
          ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hPe]; simp
      · have htele := telescoping_recip_from 2 H (le_refl 2) (by omega)
        push_cast at htele
        calc
          ∑ p ∈ P, (1 / ((p : ℝ) * ((p : ℝ) - 1)))
              ≤ ∑ m ∈ Finset.Icc 2 H, (1 / ((m : ℝ) * ((m : ℝ) - 1))) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro m hm _
                have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
                have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
                positivity
          _ = 1 - 1 / (H : ℝ) := by rw [htele]; ring
          _ ≤ 1 := by
                have : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
                linarith
    calc
      ∑ d ∈ F, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
          = ∑ d ∈ F, ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.sum_congr rfl hterm
      _ = ∑ S ∈ F.image Nat.primeFactors, ∏ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))))
              (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro S hS _; apply Finset.prod_nonneg; intro p hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.two_le
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
      _ = ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [Finset.prod_one_add]
      _ ≤ ∏ p ∈ P, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            apply real_prod_le_prod P
            · intro p hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity
            · intro p _; linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))]
      _ = Real.exp (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum P _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum_P
  have hlog_nn : 0 ≤ 1 + Real.log (H : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ)); linarith
  calc
    ∑ q ∈ Finset.Icc 1 H, (1 : ℝ) / (Nat.totient q : ℝ)
        = ∑ q ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
            (if d ∣ q ∧ Squarefree d then (1 : ℝ) / ((q : ℝ) * (Nat.totient d : ℝ)) else 0) :=
          Finset.sum_congr rfl hinner
    _ = ∑ d ∈ Finset.Icc 1 H, ∑ q ∈ Finset.Icc 1 H,
            (if d ∣ q ∧ Squarefree d then (1 : ℝ) / ((q : ℝ) * (Nat.totient d : ℝ)) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 H,
            (if Squarefree d then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) else 0) *
              (1 + Real.log (H : ℝ)) := Finset.sum_le_sum hcol
    _ = (∑ d ∈ Finset.Icc 1 H,
            if Squarefree d then (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) else 0) *
          (1 + Real.log (H : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ Real.exp 1 * (1 + Real.log (H : ℝ)) := mul_le_mul_of_nonneg_right heuler hlog_nn

private theorem odd_totient_sq_ge {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) :
    q ≤ (Nat.totient q) ^ 2 := by
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; decide
    · have hp_exists : ∃ p, Nat.Prime p ∧ p ∣ n := Nat.exists_prime_and_dvd hn1
      rcases hp_exists with ⟨p, hp, hpdvd⟩
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro h2; subst h2
          rcases hodd with ⟨k, hk⟩
          rcases hpdvd with ⟨m, hm⟩
          omega
        omega
      set k := n.factorization p
      have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpdvd
      set a := p ^ k
      set b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have hcop : Nat.Coprime a b := by
        have h := Nat.coprime_ordCompl hp (by omega : n ≠ 0)
        exact h.pow_left k
      have hb1 : 1 ≤ b := by
        by_contra hb0
        have hb_eq0 : b = 0 := Nat.lt_one_iff.mp (not_le.mp hb0)
        rw [hb_eq0, mul_zero] at hab; omega
      have hb_lt : b < n := by
        have ha2 : 2 ≤ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
        nlinarith
      have hb_odd : Odd b := by
        rcases Nat.even_or_odd b with he | ho
        · exfalso
          rcases he with ⟨m, hm⟩
          rcases hodd with ⟨r, hr⟩
          rw [hm, hr] at hab
          have : 2 * (a * m) = 2 * r + 1 := by linarith
          omega
        · exact ho
      have ha_bound : a ≤ (Nat.totient a) ^ 2 := by
        rw [Nat.totient_prime_pow hp hk1]
        have hpow : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        have h1 : p ≤ (p - 1) ^ 2 := by
          have hp_eq : p = (p - 1) + 1 := by omega
          have hpm : 2 ≤ p - 1 := by omega
          nlinarith
        have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
          rw [sq]; exact Nat.le_mul_self _
        calc
          a = p ^ (k - 1) * p := hpow
          _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      have hb_bound : b ≤ (Nat.totient b) ^ 2 := ih b hb_lt hb1 hb_odd
      rw [← hab, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul ha_bound hb_bound

private theorem two_mul_totient_sq_ge {q : ℕ} (hq : 1 ≤ q) :
    q ≤ 2 * (Nat.totient q) ^ 2 := by
  set k := q.factorization 2
  set a := 2 ^ k
  set b := q / a
  have ha_dvd : a ∣ q := Nat.ordProj_dvd q 2
  have hab : a * b = q := Nat.mul_div_cancel' ha_dvd
  have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left k
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hb_eq0 : b = 0 := Nat.lt_one_iff.mp (not_le.mp hb0)
    rw [hb_eq0, mul_zero] at hab; omega
  have hb_odd : Odd b := by
    have hnot2 : ¬ 2 ∣ b := by
      intro h2
      have hcop2 : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two (by omega)
      have := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hcop2.gcd_eq_one] at this
      omega
    rcases Nat.even_or_odd b with he | ho
    · exfalso; exact hnot2 (even_iff_two_dvd.mp he)
    · exact ho
  have hb_bound : b ≤ (Nat.totient b) ^ 2 := odd_totient_sq_ge hb1 hb_odd
  have ha_bound : a ≤ 2 * (Nat.totient a) ^ 2 := by
    by_cases hk0 : k = 0
    · simp [a, hk0]
    · have hk1 : 1 ≤ k := by omega
      rw [Nat.totient_prime_pow Nat.prime_two hk1]
      simp only [Nat.reduceSub, mul_one]
      have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
      have h2 : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      omega
  rw [← hab, Nat.totient_mul hcop, mul_pow]
  calc
    a * b ≤ (2 * (Nat.totient a) ^ 2) * (Nat.totient b) ^ 2 := Nat.mul_le_mul ha_bound hb_bound
    _ = 2 * ((Nat.totient a) ^ 2 * (Nat.totient b) ^ 2) := by ring

private theorem sqrt_half_le_totient (q : ℕ) (hq : 1 ≤ q) :
    Real.sqrt ((q : ℝ) / 2) ≤ (Nat.totient q : ℝ) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast two_mul_totient_sq_ge hq
  linarith

private theorem dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bin : ℕ → ℕ := fun j => Nat.floor ((Q : ℝ) * Int.fract ((j : ℝ) * α))
  have hmaps : ∀ j ∈ Finset.range (Q + 1), bin j ∈ Finset.range Q := by
    intro j _
    rw [Finset.mem_range]
    have hlt : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (Q : ℝ) := by
      have hf := Int.fract_lt_one ((j : ℝ) * α)
      nlinarith
    exact (Nat.floor_lt (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))).mpr hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hbin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hordered : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ Q ∧ bin k₁ = bin k₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j₁, j₂, hlt, by rw [Finset.mem_range] at hj₂; omega, hbin⟩
    · exact ⟨j₂, j₁, hgt, by rw [Finset.mem_range] at hj₁; omega, hbin.symm⟩
  rcases hordered with ⟨k₁, k₂, hk_lt, hk₂_le, hbk⟩
  set q₀ : ℕ := k₂ - k₁
  set a₀ : ℤ := ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by omega
  have hdiff_lt : |(q₀ : ℝ) * α - (a₀ : ℝ)| < 1 / (Q : ℝ) := by
    have h1 := Nat.floor_le (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg ((k₁ : ℝ) * α)))
    have h2 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h3 := Nat.floor_le (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg ((k₂ : ℝ) * α)))
    have h4 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₂ : ℝ) * α))
    have hb_eq : (bin k₁ : ℝ) = (bin k₂ : ℝ) := by exact_mod_cast hbk
    have hscaled : |(Q : ℝ) * (Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α))| < 1 := by
      rw [abs_lt]
      dsimp only [bin] at hb_eq
      constructor <;> linarith
    have hident : (q₀ : ℝ) * α - (a₀ : ℝ) = Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) := by
      have hq0_cast : (q₀ : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub (le_of_lt hk_lt)
      simp only [a₀, Int.cast_sub, Int.fract, hq0_cast]
      ring
    rw [hident]
    rw [abs_mul, abs_of_pos hQ_pos] at hscaled
    rw [lt_div_iff₀ hQ_pos]
    linarith
  set g : ℕ := Int.gcd a₀ q₀
  have hg_pos : 1 ≤ g := by
    have : 0 < Int.gcd a₀ q₀ := Int.gcd_pos_of_ne_zero_right a₀ (by omega)
    omega
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hg_dvd_q₀ : g ∣ q₀ := Int.ofNat_dvd.mp (Int.gcd_dvd_right a₀ q₀)
  have hg_dvd_a₀ : (g : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ q₀
  have hqg : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q₀
  have hag : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a₀
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq_eq0 : q = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hq_eq0, zero_mul] at hqg; omega
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q₀ g) hq₀_le
  have hcop : Int.gcd a q = 1 := by
    have hmul_gcd : Int.gcd (a * (g : ℤ)) ((q * g : ℕ) : ℤ) = Int.gcd a q * g := by
      have hnat1 : (a * (g : ℤ)).natAbs = a.natAbs * g := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hnat2 : ((q * g : ℕ) : ℤ).natAbs = q * g := Int.natAbs_natCast (q * g)
      simp only [Int.gcd, hnat1, hnat2, Int.natAbs_natCast, Nat.gcd_mul_right]
    rw [hag, hqg] at hmul_gcd
    have h1 : Int.gcd a q * g = 1 * g := by rw [← hmul_gcd, one_mul]
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hg_r_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hq0_r : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hqg.symm
  have ha0_r : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast hag.symm
  have hrew : (q₀ : ℝ) * α - (a₀ : ℝ) = ((q : ℝ) * (g : ℝ)) * (α - (a : ℝ) / (q : ℝ)) := by
    rw [hq0_r, ha0_r]; field_simp [ne_of_gt hq_r_pos]
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * (g : ℝ))] at hdiff_lt
  have hle1 : (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| ≤ ((q : ℝ) * (g : ℝ)) * |α - (a : ℝ) / (q : ℝ)| := by
    have : (q : ℝ) ≤ (q : ℝ) * (g : ℝ) := le_mul_of_one_le_right (le_of_lt hq_r_pos) hg_r_ge1
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hle2 : (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (Q : ℝ) := le_trans hle1 (le_of_lt hdiff_lt)
  rw [le_div_iff₀ (mul_pos hq_r_pos hQ_pos)]
  rw [le_div_iff₀ hQ_pos] at hle2
  linarith

/-! ### 4. Part 4: Major-Arc Disjointness, Piecewise `M(X, α)`, Exact `M₂(n)` & `∫ ‖M‖²` -/

private theorem Q_H_bounds_cm {X : ℕ} (hX : 4 * 10 ^ 18 < X) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let H := Q / 2
    (25 / 10 : ℝ) * Real.sqrt (X : ℝ) ≤ (Q : ℝ) ∧
    (Q : ℝ) ≤ (251 / 100 : ℝ) * Real.sqrt (X : ℝ) ∧
    Real.sqrt (X : ℝ) ≤ (H : ℝ) ∧
    (H : ℝ) ≤ (126 / 100 : ℝ) * Real.sqrt (X : ℝ) ∧
    10 ^ 9 ≤ H ∧
    20 ≤ Q ∧
    (42 : ℝ) ≤ Real.log (X : ℝ) := by
  intro Q H
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge : (4 * 10 ^ 18 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsqrtX_ge : (2 * 10 ^ 9 : ℝ) < Real.sqrt (X : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hsqrt2pi_lo : (2506 / 1000 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hsqrt2pi_hi : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hsqrt_split : Real.sqrt (2 * Real.pi * (X : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (X : ℝ) :=
    Real.sqrt_mul (by positivity) (X : ℝ)
  have hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt (2 * Real.pi * (X : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_lt_Q1 : Real.sqrt (2 * Real.pi * (X : ℝ)) < (Q : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hQ_le : (Q : ℝ) ≤ (251 / 100 : ℝ) * Real.sqrt (X : ℝ) := by
    rw [hsqrt_split] at hQ_le_sqrt
    have := mul_le_mul_of_nonneg_right (le_of_lt hsqrt2pi_hi) (Real.sqrt_nonneg (X : ℝ))
    linarith
  have hQ_ge : (25 / 10 : ℝ) * Real.sqrt (X : ℝ) ≤ (Q : ℝ) := by
    rw [hsqrt_split] at hsqrt_lt_Q1
    have h1 : (2506 / 1000 : ℝ) * Real.sqrt (X : ℝ) < Real.sqrt (2 * Real.pi) * Real.sqrt (X : ℝ) :=
      mul_lt_mul_of_pos_right hsqrt2pi_lo (Real.sqrt_pos.mpr hX_pos)
    linarith
  have hH_ge_real : (Q : ℝ) / 2 - 1 ≤ (H : ℝ) := by
    have hnat : Q ≤ 2 * H + 1 := by omega
    have hr : (Q : ℝ) ≤ 2 * (H : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hH_le_real : (H : ℝ) ≤ (Q : ℝ) / 2 := by
    have hnat : 2 * H ≤ Q := by omega
    have hr : 2 * (H : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hnat
    linarith
  have hH_ge_sqrt : Real.sqrt (X : ℝ) ≤ (H : ℝ) := by linarith
  have hH_le : (H : ℝ) ≤ (126 / 100 : ℝ) * Real.sqrt (X : ℝ) := by linarith
  have hH_ge_1e9 : 10 ^ 9 ≤ H := by
    have h1 : (10 ^ 9 : ℝ) < (H : ℝ) := by linarith
    have h2 : (10 ^ 9 : ℕ) < H := by exact_mod_cast h1
    omega
  have hQ_ge_20 : 20 ≤ Q := by omega
  have hlog_ge_42 : (42 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hX_pos]
    have he : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he42 : Real.exp 42 < (27183 / 10000 : ℝ) ^ 42 := by
      rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide : 42 ≠ 0)
    have hnum : (27183 / 10000 : ℝ) ^ 42 < 4 * 10 ^ 18 := by norm_num
    linarith
  exact ⟨hQ_ge, hQ_le, hH_ge_sqrt, hH_le, hH_ge_1e9, hQ_ge_20, hlog_ge_42⟩

private theorem major_arc_subset_fund {Q H q a : ℕ} (hQ : 4 ≤ Q) (hH : 2 * H ≤ Q)
    (hq1 : 1 ≤ q) (hqH : q ≤ H) (ha : a < q) (hcop : Nat.Coprime a q) :
    -(1 / (2 * (Q : ℝ))) ≤ (a : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ) * (Q : ℝ)) ∧
    (a : ℝ) / (q : ℝ) + 1 / (2 * (q : ℝ) * (Q : ℝ)) ≤ -(1 / (2 * (Q : ℝ))) + 1 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2qQ_pos : (0 : ℝ) < 2 * (q : ℝ) * (Q : ℝ) := by positivity
  constructor
  · by_cases ha0 : a = 0
    · subst ha0
      have hq1_eq : q = 1 := by simpa using hcop
      subst hq1_eq
      simp
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have h1 : (1 : ℝ) / (2 * (q : ℝ) * (Q : ℝ)) ≤ (a : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ h2qQ_pos hq_pos]
        have hQ2 : (1 : ℝ) ≤ 2 * (Q : ℝ) := by
          have : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
          linarith
        nlinarith
      have hneg : -(1 / (2 * (Q : ℝ))) ≤ 0 := by
        have : (0 : ℝ) ≤ 1 / (2 * (Q : ℝ)) := by positivity
        linarith
      linarith
  · by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have ha0 : a = 0 := by omega
      subst ha0
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add, mul_one]
      have h1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one hQ_pos]; exact_mod_cast (by omega : 1 ≤ Q)
      have h2 : (1 : ℝ) / (2 * (Q : ℝ)) + 1 / (2 * (Q : ℝ)) = 1 / (Q : ℝ) := by ring
      linarith
    · have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
        have : a + 1 ≤ q := by omega
        have hr : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hq_le_Q : (q : ℝ) + 1 ≤ 2 * (Q : ℝ) := by
        have : q + 1 ≤ 2 * Q := by omega
        exact_mod_cast this
      have hstep : (1 : ℝ) / (2 * (q : ℝ) * (Q : ℝ)) + 1 / (2 * (Q : ℝ)) ≤ 1 / (q : ℝ) := by
        have hlhs : (1 : ℝ) / (2 * (q : ℝ) * (Q : ℝ)) + 1 / (2 * (Q : ℝ)) =
            ((q : ℝ) + 1) / (2 * (q : ℝ) * (Q : ℝ)) := by
          field_simp [ne_of_gt hq_pos, ne_of_gt hQ_pos]; ring
        rw [hlhs, div_le_div_iff₀ h2qQ_pos hq_pos]
        nlinarith
      have hdiv : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        rw [show (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [ne_of_gt hq_pos]]
        exact div_le_div_of_nonneg_right ha_le (le_of_lt hq_pos)
      linarith

private theorem major_arc_disjoint {Q H q₁ a₁ q₂ a₂ : ℕ} (hQ : 1 ≤ Q) (hH : 2 * H ≤ Q)
    (hq₁1 : 1 ≤ q₁) (hq₁H : q₁ ≤ H) (hcop₁ : Nat.Coprime a₁ q₁)
    (hq₂1 : 1 ≤ q₂) (hq₂H : q₂ ≤ H) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) (α : ℝ)
    (h1 : |α - (a₁ : ℝ) / (q₁ : ℝ)| ≤ 1 / (2 * (q₁ : ℝ) * (Q : ℝ)))
    (h2 : |α - (a₂ : ℝ) / (q₂ : ℝ)| ≤ 1 / (2 * (q₂ : ℝ) * (Q : ℝ))) : False := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
  have hfrac_ne : a₁ * q₂ ≠ a₂ * q₁ := by
    intro heq
    have hd1 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have hd2 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hd1 hd2
    subst hqeq
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega) heq
    subst haeq
    exact hne rfl
  have hdist_ge : (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have hnum : (1 : ℝ) ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| := by
      have hint : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| := by
        have hneZ : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
          intro h0
          have : (a₁ : ℤ) * (q₂ : ℤ) = (a₂ : ℤ) * (q₁ : ℤ) := sub_eq_zero.mp h0
          exact hfrac_ne (by exact_mod_cast this)
        exact Int.one_le_abs hneZ
      exact_mod_cast hint
    have heq : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos]
    rw [heq, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    exact div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hq₁_pos hq₂_pos))
  have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤
      1 / (2 * (q₁ : ℝ) * (Q : ℝ)) + 1 / (2 * (q₂ : ℝ) * (Q : ℝ)) := by
    have hsplit : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        -(α - (a₁ : ℝ) / (q₁ : ℝ)) + (α - (a₂ : ℝ) / (q₂ : ℝ)) := by ring
    calc
      |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)|
          ≤ |-(α - (a₁ : ℝ) / (q₁ : ℝ))| + |α - (a₂ : ℝ) / (q₂ : ℝ)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ = |α - (a₁ : ℝ) / (q₁ : ℝ)| + |α - (a₂ : ℝ) / (q₂ : ℝ)| := by rw [abs_neg]
      _ ≤ 1 / (2 * (q₁ : ℝ) * (Q : ℝ)) + 1 / (2 * (q₂ : ℝ) * (Q : ℝ)) := add_le_add h1 h2
  have hsum_lt : 1 / (2 * (q₁ : ℝ) * (Q : ℝ)) + 1 / (2 * (q₂ : ℝ) * (Q : ℝ)) <
      1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hsum_eq : 1 / (2 * (q₁ : ℝ) * (Q : ℝ)) + 1 / (2 * (q₂ : ℝ) * (Q : ℝ)) =
        ((q₁ : ℝ) + (q₂ : ℝ)) / (2 * (q₁ : ℝ) * (q₂ : ℝ) * (Q : ℝ)) := by
      field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos, ne_of_gt hQ_pos]; ring
    rw [hsum_eq, div_lt_div_iff₀ (by positivity) (mul_pos hq₁_pos hq₂_pos)]
    have hqq : (q₁ : ℝ) + (q₂ : ℝ) ≤ (Q : ℝ) := by
      have : q₁ + q₂ ≤ Q := by omega
      exact_mod_cast this
    nlinarith [mul_pos hq₁_pos hq₂_pos]
  linarith

private theorem intervalIntegral_ite_abs_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c center w : ℝ} (hw : 0 < w)
    (hlo : c ≤ center - w) (hhi : center + w ≤ c + 1)
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (center - w) (center + w))) :
    intervalIntegral (fun α : ℝ => if |α - center| ≤ w then g α else 0) c (c + 1) volume =
      intervalIntegral (fun β : ℝ => g (center + β)) (-w) w volume := by
  let h : ℝ → E := fun α => if |α - center| ≤ w then g α else 0
  have h1_ae : Set.EqOn h (fun _ => 0) (Set.Ioo c (center - w)) := by
    intro α hα
    simp only [h]
    have hgt : w < |α - center| := by
      rw [lt_abs]; right; linarith [hα.2]
    rw [if_neg (not_le.mpr hgt)]
  have h1_int : IntervalIntegrable h volume c (center - w) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlo]
    exact (integrableOn_zero (s := Set.Ioo c (center - w))).congr_fun h1_ae.symm measurableSet_Ioo
  have h1_eq : intervalIntegral h c (center - w) volume = 0 := by
    rw [intervalIntegral.integral_of_le hlo, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun α hα => h1_ae hα
  have h2_eqOn : Set.EqOn h g (Set.Icc (center - w) (center + w)) := by
    intro α hα
    simp only [h]
    have hle : |α - center| ≤ w := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    rw [if_pos hle]
  have h2_int : IntervalIntegrable h volume (center - w) (center + w) := by
    have hg_int : IntervalIntegrable g volume (center - w) (center + w) :=
      hg.intervalIntegrable_of_Icc (by linarith)
    exact hg_int.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => by
      have hmem : α ∈ Set.Icc (center - w) (center + w) := by
        rw [Set.uIoc_of_le (by linarith)] at hα
        exact ⟨le_of_lt hα.1, hα.2⟩
      exact (h2_eqOn hmem).symm)
  have h2_eq : intervalIntegral h (center - w) (center + w) volume =
      intervalIntegral (fun β : ℝ => g (center + β)) (-w) w volume := by
    have hcongr : intervalIntegral h (center - w) (center + w) volume =
        intervalIntegral g (center - w) (center + w) volume := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Eventually.of_forall fun α hα => ?_
      rw [Set.uIoc_of_le (by linarith)] at hα
      exact h2_eqOn ⟨le_of_lt hα.1, hα.2⟩
    rw [hcongr]
    have hshift := intervalIntegral.integral_comp_add_left g center (a := -w) (b := w)
    have ha : center + (-w) = center - w := by ring
    rw [ha] at hshift
    exact hshift.symm
  have h3_ae : Set.EqOn h (fun _ => 0) (Set.Ioc (center + w) (c + 1)) := by
    intro α hα
    simp only [h]
    have hgt : w < |α - center| := by
      rw [lt_abs]; left; linarith [hα.1]
    rw [if_neg (not_le.mpr hgt)]
  have h3_int : IntervalIntegrable h volume (center + w) (c + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    exact (integrableOn_zero (s := Set.Ioc (center + w) (c + 1))).congr_fun h3_ae.symm measurableSet_Ioc
  have h3_eq : intervalIntegral h (center + w) (c + 1) volume = 0 := by
    rw [intervalIntegral.integral_of_le hhi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun α hα => h3_ae hα
  have h12_int : IntervalIntegrable h volume c (center + w) := h1_int.trans h2_int
  have h12_eq : intervalIntegral h c (center + w) volume =
      intervalIntegral h c (center - w) volume + intervalIntegral h (center - w) (center + w) volume :=
    (intervalIntegral.integral_add_adjacent_intervals h1_int h2_int).symm
  have h123_eq : intervalIntegral h c (c + 1) volume =
      intervalIntegral h c (center + w) volume + intervalIntegral h (center + w) (c + 1) volume :=
    (intervalIntegral.integral_add_adjacent_intervals h12_int h3_int).symm
  rw [h123_eq, h12_eq, h1_eq, h2_eq, h3_eq, zero_add, add_zero]

private theorem major_arc_term_integrable {X Q H q a : ℕ} (hX : 1 ≤ X) (hQ : 4 ≤ Q) (hH : 2 * H ≤ Q)
    (hq1 : 1 ≤ q) (hqH : q ≤ H) (ha : a < q) (hcop : Nat.Coprime a q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) (hg : Continuous g) :
    let c : ℝ := -(1 / (2 * (Q : ℝ)))
    IntervalIntegrable
      (fun α : ℝ => if |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) then g α else 0)
      volume c (c + 1) := by
  intro c
  set center : ℝ := (a : ℝ) / (q : ℝ)
  set w : ℝ := 1 / (2 * (q : ℝ) * (Q : ℝ))
  have hw : 0 < w := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    positivity
  obtain ⟨hlo, hhi⟩ := major_arc_subset_fund hQ hH hq1 hqH ha hcop
  let h : ℝ → E := fun α => if |α - center| ≤ w then g α else 0
  have h1_int : IntervalIntegrable h volume c (center - w) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlo]
    refine (integrableOn_zero (s := Set.Ioo c (center - w))).congr_fun ?_ measurableSet_Ioo
    intro α hα; simp only [h]
    have : w < |α - center| := by rw [lt_abs]; right; linarith [hα.2]
    exact (if_neg (not_le.mpr this)).symm
  have h2_int : IntervalIntegrable h volume (center - w) (center + w) := by
    refine (hg.intervalIntegrable (center - w) (center + w)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hα
    simp only [h]
    have : |α - center| ≤ w := abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩
    exact (if_pos this).symm
  have h3_int : IntervalIntegrable h volume (center + w) (c + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    refine (integrableOn_zero (s := Set.Ioc (center + w) (c + 1))).congr_fun ?_ measurableSet_Ioc
    intro α hα; simp only [h]
    have : w < |α - center| := by rw [lt_abs]; left; linarith [hα.1]
    exact (if_neg (not_le.mpr this)).symm
  exact (h1_int.trans h2_int).trans h3_int

private theorem finset_sum_sq_of_pairwise_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hcross : f a * ∑ i ∈ t, f i = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero; intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rcases hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) hne with h1 | h2
      · simp [h1]
      · simp [h2]
    have hiht := ih (fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    rw [hiht]
    linear_combination 2 * hcross

private theorem finset_sum_norm_sq_of_pairwise_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = 0 ∨ f j = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  by_cases hall : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero hall, Finset.sum_eq_zero (fun i hi => by simp [hall i hi])]
    simp
  · push Not at hall
    rcases hall with ⟨i₀, hi₀s, hne₀⟩
    have hrest : ∀ i ∈ s, i ≠ i₀ → f i = 0 := by
      intro i his hne
      rcases hdisj i his i₀ hi₀s hne with h1 | h2
      · exact h1
      · exact absurd h2 hne₀
    have hsum1 : ∑ i ∈ s, f i = f i₀ :=
      Finset.sum_eq_single i₀ (fun i his hne => hrest i his hne) (fun h => absurd hi₀s h)
    have hsum2 : ∑ i ∈ s, ‖f i‖ ^ 2 = ‖f i₀‖ ^ 2 :=
      Finset.sum_eq_single i₀ (fun i his hne => by simp [hrest i his hne]) (fun h => absurd hi₀s h)
    rw [hsum1, hsum2]

private theorem card_units_eq_totient (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1; ext a; simp [Nat.coprime_comm]

private theorem continuous_arc_kernel {X q a : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q) :
    Continuous (fun α : ℝ =>
      (ArithmeticFunction.moebius q : ℂ) /
        ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have htot_ne : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hz_cont : Continuous (fun α : ℝ => zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))) := by
    unfold zKernel
    exact continuous_const.sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hinv_cont : Continuous (fun α : ℝ =>
      ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))⁻¹) :=
    (continuous_const.mul hz_cont).inv₀
      (fun α => mul_ne_zero htot_ne (zKernel_ne_zero hX_pos _))
  simp_rw [div_eq_mul_inv]
  exact continuous_const.mul hinv_cont

private theorem M_arcs_norm_sq_and_fourier (X : ℕ) (hX : 4 * 10 ^ 18 < X) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let H := Q / 2
    let c : ℝ := -(1 / (2 * (Q : ℝ)))
    (IntervalIntegrable (M_arcs X) volume c (c + 1) ∧
     IntervalIntegrable (fun α => ‖M_arcs X α‖ ^ 2) volume c (c + 1) ∧
     IntervalIntegrable (fun α => M_arcs X α ^ 2) volume c (c + 1) ∧
     IntervalIntegrable (fun α => ‖M_arcs X α ^ 2‖ ^ 2) volume c (c + 1)) ∧
    intervalIntegral (fun α : ℝ => ‖M_arcs X α‖ ^ 2) c (c + 1) volume ≤
      (X : ℝ) * Real.exp 1 * (1 + Real.log (H : ℝ)) / 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      ‖intervalIntegral
          (fun α : ℝ =>
            M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume -
        (∑ q ∈ Finset.Icc 1 H,
          if Squarefree q then
            (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
              ((Nat.totient q : ℂ) ^ 2)
          else 0) * (((n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤
        ∑ q ∈ Finset.Icc 1 H,
          (if Squarefree q then
            ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
              ((Nat.totient q : ℂ) ^ 2)‖
          else 0) * ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2) := by
  intro Q H c
  obtain ⟨_, _, _, _, hH_ge_1e9, hQ_ge_20, _⟩ := Q_H_bounds_cm hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQ4 : 4 ≤ Q := by omega
  have h2H : 2 * H ≤ Q := by omega
  have hH1 : 1 ≤ H := by omega
  let pairsSigma : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 H).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
  let arcTerm : (Σ _ : ℕ, ℕ) → ℝ → ℂ := fun p α =>
    if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
      (ArithmeticFunction.moebius p.1 : ℂ) /
        ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))
    else 0
  have hM_eq : ∀ α : ℝ, M_arcs X α = ∑ p ∈ pairsSigma, arcTerm p α := by
    intro α
    rw [Finset.sum_sigma]
    rfl
  have hdisj : ∀ α : ℝ, ∀ p₁ ∈ pairsSigma, ∀ p₂ ∈ pairsSigma, p₁ ≠ p₂ →
      arcTerm p₁ α = 0 ∨ arcTerm p₂ α = 0 := by
    intro α p₁ hp₁ p₂ hp₂ hne
    by_contra hboth
    push Not at hboth
    have h1 : |α - (p₁.2 : ℝ) / (p₁.1 : ℝ)| ≤ 1 / (2 * (p₁.1 : ℝ) * (Q : ℝ)) := by
      by_contra hnot
      exact hboth.1 (by dsimp only [arcTerm]; rw [if_neg hnot])
    have h2 : |α - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ 1 / (2 * (p₂.1 : ℝ) * (Q : ℝ)) := by
      by_contra hnot
      exact hboth.2 (by dsimp only [arcTerm]; rw [if_neg hnot])
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have hpair_ne : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := by
      intro heq; apply hne
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    exact major_arc_disjoint (by omega) h2H hp₁.1.1 hp₁.1.2 hp₁.2.2 hp₂.1.1 hp₂.1.2 hp₂.2.2 hpair_ne α h1 h2
  have hM_sq : ∀ α : ℝ, M_arcs X α ^ 2 = ∑ p ∈ pairsSigma, (arcTerm p α) ^ 2 := fun α => by
    rw [hM_eq α]; exact finset_sum_sq_of_pairwise_zero pairsSigma (fun p => arcTerm p α) (hdisj α)
  have hM_norm_sq : ∀ α : ℝ, ‖M_arcs X α‖ ^ 2 = ∑ p ∈ pairsSigma, ‖arcTerm p α‖ ^ 2 := fun α => by
    rw [hM_eq α]; exact finset_sum_norm_sq_of_pairwise_zero pairsSigma (fun p => arcTerm p α) (hdisj α)
  have hcont_z : ∀ p ∈ pairsSigma, Continuous (fun α : ℝ =>
      (ArithmeticFunction.moebius p.1 : ℂ) /
        ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))) := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact continuous_arc_kernel (by omega) hp.1.1
  have hint_M : IntervalIntegrable (M_arcs X) volume c (c + 1) := by
    have heq : M_arcs X = fun α => ∑ p ∈ pairsSigma, arcTerm p α := funext hM_eq
    rw [heq]
    apply intervalIntegrable_finset_sum
    intro p hp
    have hp' := hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
    exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _ (hcont_z p hp)
  have hint_norm_sq : IntervalIntegrable (fun α => ‖M_arcs X α‖ ^ 2) volume c (c + 1) := by
    have heq : (fun α => ‖M_arcs X α‖ ^ 2) = fun α => ∑ p ∈ pairsSigma, ‖arcTerm p α‖ ^ 2 :=
      funext hM_norm_sq
    rw [heq]
    apply intervalIntegrable_finset_sum
    intro p hp
    have hp' := hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
    have hite : (fun α => ‖arcTerm p α‖ ^ 2) =
        fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
          ‖(ArithmeticFunction.moebius p.1 : ℂ) /
            ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 else 0 := by
      ext α; simp only [arcTerm]; split_ifs <;> simp
    rw [hite]
    exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _
      ((hcont_z p hp).norm.pow 2)
  have hint_sq : IntervalIntegrable (fun α => M_arcs X α ^ 2) volume c (c + 1) := by
    have heq : (fun α => M_arcs X α ^ 2) = fun α => ∑ p ∈ pairsSigma, (arcTerm p α) ^ 2 :=
      funext hM_sq
    rw [heq]
    apply intervalIntegrable_finset_sum
    intro p hp
    have hp' := hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
    have hite : (fun α => (arcTerm p α) ^ 2) =
        fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
          ((ArithmeticFunction.moebius p.1 : ℂ) /
            ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))) ^ 2 else 0 := by
      ext α; simp only [arcTerm]; split_ifs <;> simp
    rw [hite]
    exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _
      ((hcont_z p hp).pow 2)
  have hint_sq_norm_sq : IntervalIntegrable (fun α => ‖M_arcs X α ^ 2‖ ^ 2) volume c (c + 1) := by
    have heq : (fun α => ‖M_arcs X α ^ 2‖ ^ 2) = fun α => ∑ p ∈ pairsSigma, ‖(arcTerm p α) ^ 2‖ ^ 2 := by
      ext α
      rw [hM_sq α]
      exact finset_sum_norm_sq_of_pairwise_zero pairsSigma (fun p => (arcTerm p α) ^ 2)
        (fun p₁ hp₁ p₂ hp₂ hne => by
          rcases hdisj α p₁ hp₁ p₂ hp₂ hne with h1 | h2
          · left; simp [h1]
          · right; simp [h2])
    rw [heq]
    apply intervalIntegrable_finset_sum
    intro p hp
    have hp' := hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
    have hite : (fun α => ‖(arcTerm p α) ^ 2‖ ^ 2) =
        fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
          ‖((ArithmeticFunction.moebius p.1 : ℂ) /
            ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))) ^ 2‖ ^ 2 else 0 := by
      ext α; simp only [arcTerm]; split_ifs <;> simp
    rw [hite]
    exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _
      (((hcont_z p hp).pow 2).norm.pow 2)
  refine ⟨⟨hint_M, hint_norm_sq, hint_sq, hint_sq_norm_sq⟩, ?_, ?_⟩
  · -- Part 4a: L2 norm of M_arcs
    have hM_int_sum : intervalIntegral (fun α : ℝ => ‖M_arcs X α‖ ^ 2) c (c + 1) volume =
        ∑ p ∈ pairsSigma, intervalIntegral (fun α : ℝ => ‖arcTerm p α‖ ^ 2) c (c + 1) volume := by
      have heq : (fun α : ℝ => ‖M_arcs X α‖ ^ 2) = fun α => ∑ p ∈ pairsSigma, ‖arcTerm p α‖ ^ 2 :=
        funext hM_norm_sq
      rw [heq, intervalIntegral_finset_sum]
      intro p hp
      have hp' := hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
      have hite : (fun α => ‖arcTerm p α‖ ^ 2) =
          fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
            ‖(ArithmeticFunction.moebius p.1 : ℂ) /
              ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 else 0 := by
        ext α; simp only [arcTerm]; split_ifs <;> simp
      rw [hite]
      exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _
        ((hcont_z p hp).norm.pow 2)
    have hterm_le : ∀ p ∈ pairsSigma,
        intervalIntegral (fun α : ℝ => ‖arcTerm p α‖ ^ 2) c (c + 1) volume ≤
          ((X : ℝ) / 2) / ((Nat.totient p.1 : ℝ) ^ 2) := by
      intro p hp
      have hp' := hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
      set w : ℝ := 1 / (2 * (p.1 : ℝ) * (Q : ℝ))
      have hw : 0 < w := by
        have h1 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
        have h2 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        positivity
      obtain ⟨hlo, hhi⟩ := major_arc_subset_fund hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2
      have hite : (fun α => ‖arcTerm p α‖ ^ 2) =
          fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ w then
            ‖(ArithmeticFunction.moebius p.1 : ℂ) /
              ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 else 0 := by
        ext α; simp only [arcTerm, w]; split_ifs <;> simp
      have hcont_sq : Continuous (fun α : ℝ =>
          ‖(ArithmeticFunction.moebius p.1 : ℂ) /
            ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) :=
        (hcont_z p hp).norm.pow 2
      rw [hite, intervalIntegral_ite_abs_sub_le hw hlo hhi hcont_sq.continuousOn]
      have hsimp : (fun β : ℝ => ‖(ArithmeticFunction.moebius p.1 : ℂ) /
          ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) ((p.2 : ℝ) / (p.1 : ℝ) + β - (p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) =
          fun β : ℝ => (‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ^ 2 / (Nat.totient p.1 : ℝ) ^ 2) *
            ‖(zKernel (X : ℝ) β)⁻¹‖ ^ 2 := by
        ext β
        rw [add_sub_cancel_left, norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow, norm_inv, inv_pow]
        ring
      rw [hsimp, intervalIntegral.integral_const_mul]
      have hmu_le : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.norm_intCast]
        have h1 : |ArithmeticFunction.moebius p.1| ≤ 1 := by
          rw [ArithmeticFunction.abs_moebius]; split_ifs <;> norm_num
        have hr : (|(ArithmeticFunction.moebius p.1 : ℝ)|) ≤ 1 := by exact_mod_cast h1
        nlinarith [abs_nonneg (ArithmeticFunction.moebius p.1 : ℝ)]
      have hint_le : intervalIntegral (fun β : ℝ => ‖(zKernel (X : ℝ) β)⁻¹‖ ^ 2) (-w) w volume ≤ (X : ℝ) / 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_norm_zKernel_inv_sq hX_pos]
        exact setIntegral_le_integral
          ((integrable_inv_sq_kernel hX_pos).congr (Eventually.of_forall fun β => (norm_zKernel_inv_sq (X : ℝ) β).symm))
          (Eventually.of_forall fun _ => by positivity)
      have hcoeff_le : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ^ 2 / (Nat.totient p.1 : ℝ) ^ 2 ≤
          1 / (Nat.totient p.1 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmu_le (sq_nonneg _)
      have hint_nn : 0 ≤ intervalIntegral (fun β : ℝ => ‖(zKernel (X : ℝ) β)⁻¹‖ ^ 2) (-w) w volume :=
        intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
      calc
        (‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ^ 2 / (Nat.totient p.1 : ℝ) ^ 2) *
            intervalIntegral (fun β : ℝ => ‖(zKernel (X : ℝ) β)⁻¹‖ ^ 2) (-w) w volume
            ≤ (1 / (Nat.totient p.1 : ℝ) ^ 2) * ((X : ℝ) / 2) :=
              mul_le_mul hcoeff_le hint_le hint_nn (by positivity)
        _ = ((X : ℝ) / 2) / ((Nat.totient p.1 : ℝ) ^ 2) := by ring
    calc
      intervalIntegral (fun α : ℝ => ‖M_arcs X α‖ ^ 2) c (c + 1) volume
          = ∑ p ∈ pairsSigma, intervalIntegral (fun α : ℝ => ‖arcTerm p α‖ ^ 2) c (c + 1) volume := hM_int_sum
      _ ≤ ∑ p ∈ pairsSigma, ((X : ℝ) / 2) / ((Nat.totient p.1 : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
      _ = ∑ q ∈ Finset.Icc 1 H, ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ((X : ℝ) / 2) / ((Nat.totient q : ℝ) ^ 2) := by
            rw [Finset.sum_sigma]
      _ = ((X : ℝ) / 2) * ∑ q ∈ Finset.Icc 1 H, (1 : ℝ) / (Nat.totient q : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have htot_ne : (Nat.totient q : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
            rw [Finset.sum_const, card_units_eq_totient, nsmul_eq_mul]
            field_simp [htot_ne]
      _ ≤ ((X : ℝ) / 2) * (Real.exp 1 * (1 + Real.log (H : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_totient_le H hH1) (by positivity)
      _ = (X : ℝ) * Real.exp 1 * (1 + Real.log (H : ℝ)) / 2 := by ring
  · -- Part 4b: Exact M₂(n) Fourier coefficient & truncation tail
    intro n hn
    have hM2_split :
        intervalIntegral
          (fun α : ℝ => M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume =
        ∑ q ∈ Finset.Icc 1 H,
          (if Squarefree q then
            (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
              ((Nat.totient q : ℂ) ^ 2)
          else 0) *
          intervalIntegral
            (fun β : ℝ => ((zKernel (X : ℝ) β) ^ 2)⁻¹ *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)))
            (-(1 / (2 * (q : ℝ) * (Q : ℝ)))) (1 / (2 * (q : ℝ) * (Q : ℝ))) volume := by
      have heq_fn : (fun α : ℝ => M_arcs X α ^ 2 *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
          fun α => ∑ p ∈ pairsSigma,
            (arcTerm p α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) := by
        ext α; rw [hM_sq α, Finset.sum_mul]
      rw [heq_fn, intervalIntegral_finset_sum]
      · rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro q hq
        have hq_mem := Finset.mem_Icc.mp hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        set w : ℝ := 1 / (2 * (q : ℝ) * (Q : ℝ))
        have hw : 0 < w := by positivity
        have hper_a : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            intervalIntegral
              (fun α : ℝ => (arcTerm ⟨q, a⟩ α) ^ 2 *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
              c (c + 1) volume =
            (((ArithmeticFunction.moebius q : ℂ) ^ 2 / ((Nat.totient q : ℂ) ^ 2)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) *
            intervalIntegral
              (fun β : ℝ => ((zKernel (X : ℝ) β) ^ 2)⁻¹ *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)))
              (-w) w volume := by
          intro a ha
          have ha_mem := Finset.mem_filter.mp ha
          have ha_lt : a < q := Finset.mem_range.mp ha_mem.1
          obtain ⟨hlo, hhi⟩ := major_arc_subset_fund hQ4 h2H hq_mem.1 hq_mem.2 ha_lt ha_mem.2
          have hp_mem : (⟨q, a⟩ : Σ _ : ℕ, ℕ) ∈ pairsSigma :=
            Finset.mem_sigma.mpr ⟨hq, ha⟩
          have hite : (fun α : ℝ => (arcTerm ⟨q, a⟩ α) ^ 2 *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
              fun α => if |α - (a : ℝ) / (q : ℝ)| ≤ w then
                ((ArithmeticFunction.moebius q : ℂ) /
                  ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))) ^ 2 *
                  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) else 0 := by
            ext α; simp only [arcTerm, w]; split_ifs <;> simp
          have hcont_g : Continuous (fun α : ℝ =>
              ((ArithmeticFunction.moebius q : ℂ) /
                ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))) ^ 2 *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) :=
            ((hcont_z ⟨q, a⟩ hp_mem).pow 2).mul (by fun_prop)
          rw [hite, intervalIntegral_ite_abs_sub_le hw hlo hhi hcont_g.continuousOn]
          have hsimp_β : (fun β : ℝ =>
              ((ArithmeticFunction.moebius q : ℂ) /
                ((Nat.totient q : ℂ) * zKernel (X : ℝ) ((a : ℝ) / (q : ℝ) + β - (a : ℝ) / (q : ℝ)))) ^ 2 *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) =
              fun β : ℝ =>
                (((ArithmeticFunction.moebius q : ℂ) ^ 2 / ((Nat.totient q : ℂ) ^ 2)) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) *
                (((zKernel (X : ℝ) β) ^ 2)⁻¹ *
                  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))) := by
            ext β
            rw [add_sub_cancel_left]
            have hexp_split :
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)) =
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ))) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp_split, div_pow, mul_pow]
            ring
          rw [hsimp_β, intervalIntegral.integral_const_mul]
        rw [Finset.sum_congr rfl hper_a, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 1
        have hmu_sq : (ArithmeticFunction.moebius q : ℂ) ^ 2 = if Squarefree q then 1 else 0 := by
          have hZ : ArithmeticFunction.moebius q ^ 2 = if Squarefree q then 1 else 0 :=
            ArithmeticFunction.moebius_sq
          have hC := congrArg (Int.cast (R := ℂ)) hZ
          push_cast at hC
          simpa using hC
        by_cases hsq : Squarefree q
        · simp only [hsq, ↓reduceIte] at hmu_sq ⊢
          rw [hmu_sq]; ring
        · simp only [hsq, ↓reduceIte] at hmu_sq ⊢
          rw [hmu_sq]; ring
      · intro p hp
        have hp' := hp
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp'
        have hite : (fun α : ℝ => (arcTerm p α) ^ 2 *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
            fun α => if |α - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / (2 * (p.1 : ℝ) * (Q : ℝ)) then
              ((ArithmeticFunction.moebius p.1 : ℂ) /
                ((Nat.totient p.1 : ℂ) * zKernel (X : ℝ) (α - (p.2 : ℝ) / (p.1 : ℝ)))) ^ 2 *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) else 0 := by
          ext α; simp only [arcTerm]; split_ifs <;> simp
        rw [hite]
        exact major_arc_term_integrable (by omega) hQ4 h2H hp'.1.1 hp'.1.2 hp'.2.1 hp'.2.2 _
          (((hcont_z p hp).pow 2).mul (by fun_prop))
    rw [hM2_split, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      ‖∑ q ∈ Finset.Icc 1 H, _‖
          ≤ ∑ q ∈ Finset.Icc 1 H,
              ‖(if Squarefree q then
                  (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
                    ((Nat.totient q : ℂ) ^ 2)
                else 0) *
                (intervalIntegral
                  (fun β : ℝ => ((zKernel (X : ℝ) β) ^ 2)⁻¹ *
                    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)))
                  (-(1 / (2 * (q : ℝ) * (Q : ℝ)))) (1 / (2 * (q : ℝ) * (Q : ℝ))) volume -
                  (((n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) : ℝ) : ℂ))‖ := by
            refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
            apply Finset.sum_congr rfl; intro q _; rw [← mul_sub]
      _ ≤ ∑ q ∈ Finset.Icc 1 H,
            (if Squarefree q then
              ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
                ((Nat.totient q : ℂ) ^ 2)‖
            else 0) * ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2) := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          rw [norm_mul]
          by_cases hsq : Squarefree q
          · simp only [hsq, ↓reduceIte]
            have hw_pos : (0 : ℝ) < 1 / (2 * (q : ℝ) * (Q : ℝ)) := by
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
              have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
              positivity
            have htail := singular_integral_tail_bound hX_pos n hn hw_pos
            have hval : 1 / (2 * Real.pi ^ 2 * (1 / (2 * (q : ℝ) * (Q : ℝ)))) =
                (q : ℝ) * (Q : ℝ) / Real.pi ^ 2 := by
              have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp
            rw [hval] at htail
            exact mul_le_mul_of_nonneg_left htail (norm_nonneg _)
          · simp [hsq]

/-! ### 5. Part 5: Real Exponential Sum `S(X, α)`, Exact `R₂(X, n)` & Parseval Bound -/

private theorem summable_nat_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℕ => (m : ℝ) * Real.exp (-a * (m : ℝ))) := by
  have hr_lt : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => (2 / a) * (Real.exp (-(a / 2))) ^ m) :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hr_lt).mul_left (2 / a)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
  have hu : ((a / 2) * (m : ℝ)) * Real.exp (-((a / 2) * (m : ℝ))) ≤ 1 :=
    real_mul_exp_neg_le (by positivity)
  have h1 : (m : ℝ) * Real.exp (-((a / 2) * (m : ℝ))) ≤ 2 / a := by
    have h := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 / a by positivity)
    have hane : a ≠ 0 := ne_of_gt ha
    have hlhs : (2 / a) * (((a / 2) * (m : ℝ)) * Real.exp (-((a / 2) * (m : ℝ)))) =
        (m : ℝ) * Real.exp (-((a / 2) * (m : ℝ))) := by field_simp
    linarith
  have hexp_eq : Real.exp (-a * (m : ℝ)) =
      Real.exp (-((a / 2) * (m : ℝ))) * (Real.exp (-(a / 2))) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (Real.exp_pos _)) m)

private theorem summable_vonMangoldt_exp {X : ℕ} (hX : 1 ≤ X) {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℕ => ArithmeticFunction.vonMangoldt m * Real.exp (-a * (m : ℝ) / (X : ℝ))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdom : Summable (fun m : ℕ => (m : ℝ) * Real.exp (-(a / (X : ℝ)) * (m : ℝ))) :=
    summable_nat_mul_exp_neg (div_pos ha hX_pos)
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt (Real.exp_pos _)))
    (fun m => ?_) hdom
  have harg : -a * (m : ℝ) / (X : ℝ) = -(a / (X : ℝ)) * (m : ℝ) := by ring
  rw [harg]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
    have h2 : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith [Real.log_le_sub_one_of_pos hm_pos]
    exact le_trans h1 h2

private theorem summable_S_term (X : ℕ) (hX : 1 ≤ X) (α : ℝ) :
    Summable (fun m : ℕ =>
      ((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) := by
  have hnorm_sum : Summable (fun m : ℕ =>
      ‖((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
       Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))‖) := by
    have h1 := summable_vonMangoldt_exp hX (show (0 : ℝ) < 1 by norm_num)
    refine h1.congr fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt (Real.exp_pos _))),
        show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I, mul_one]
    congr 2; ring
  exact Summable.of_norm hnorm_sum

private theorem continuous_S_sum (X : ℕ) (hX : 1 ≤ X) : Continuous (S_sum X) := by
  refine continuous_tsum (fun m => by fun_prop)
    (summable_vonMangoldt_exp hX (show (0 : ℝ) < 1 by norm_num)) (fun m α => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt (Real.exp_pos _))),
      show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I, mul_one]
  exact le_of_eq (by congr 2; ring)

private theorem S_sum_sq_fourier_coeff (X : ℕ) (hX : 1 ≤ X) (c : ℝ) (n : ℕ) :
    intervalIntegral
      (fun α : ℝ =>
        S_sum X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
      c (c + 1) volume =
    ((∑ j ∈ Finset.Ioo 0 n,
        Real.exp (-(n : ℝ) / (X : ℝ)) *
          ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ) := by
  let a : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ))
  have ha_nn : ∀ m, 0 ≤ a m := fun m =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt (Real.exp_pos _))
  have ha_sum : Summable a := by
    refine (summable_vonMangoldt_exp hX (show (0 : ℝ) < 1 by norm_num)).congr fun m => ?_
    simp only [a]; congr 2; ring
  have hprod_sum : Summable (fun p : ℕ × ℕ => a p.1 * a p.2) :=
    Summable.mul_of_nonneg ha_sum ha_sum ha_nn ha_nn
  let F : ℕ × ℕ → ℝ → ℂ := fun p α =>
    ((a p.1 * a p.2 : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((p.1 + p.2 : ℕ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hS2_eq : ∀ α : ℝ,
      S_sum X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) =
        ∑' p : ℕ × ℕ, F p α := by
    intro α
    rw [sq, S_sum, Summable.tsum_mul_tsum (summable_S_term X hX α) (summable_S_term X hX α)]
    · rw [← tsum_mul_right]
      refine tsum_congr fun ⟨m₁, m₂⟩ => ?_
      simp only [F]
      rw [Complex.ofReal_mul (a m₁) (a m₂)]
      have hexp :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m₁ + m₂ : ℕ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      change ((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ))) *
        ((a m₂ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) = _
      calc
        ((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ))) *
          ((a m₂ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ))) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
            = ((a m₁ : ℂ) * (a m₂ : ℂ)) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)) *
               Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) := by ring
        _ = ((a m₁ : ℂ) * (a m₂ : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m₁ + m₂ : ℕ) - (n : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
              rw [hexp]
    · refine Summable.of_norm ?_
      refine hprod_sum.congr fun ⟨m₁, m₂⟩ => ?_
      have hn1 : ‖((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)))‖ = a m₁ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn m₁),
            show 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((m₁ : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I, mul_one]
      have hn2 : ‖((a m₂ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)))‖ = a m₂ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn m₂),
            show 2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((m₂ : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I, mul_one]
      rw [norm_mul, hn1, hn2]
  simp_rw [hS2_eq]
  rw [intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Set.Ioc c (c + 1))) := by
    intro p
    exact (Continuous.intervalIntegrable (by fun_prop) c (c + 1)).1
  have hF_norm_sum : Summable (fun p : ℕ × ℕ => ∫ α in Set.Ioc c (c + 1), ‖F p α‖) := by
    refine hprod_sum.congr fun p => ?_
    have hnorm : ∀ α : ℝ, ‖F p α‖ = a p.1 * a p.2 := by
      intro α
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha_nn p.1), abs_of_nonneg (ha_nn p.2), norm_exp_two_pi_I_int, mul_one]
    simp_rw [hnorm]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm_int : ∀ p : ℕ × ℕ,
      ∫ α in Set.Ioc c (c + 1), F p α =
        if p.1 + p.2 = n then ((a p.1 * a p.2 : ℝ) : ℂ) else 0 := by
    intro p
    rw [← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
    simp only [F, intervalIntegral.integral_const_mul, integral_eChar_int]
    by_cases hsum : p.1 + p.2 = n
    · simp only [hsum, sub_self, ↓reduceIte, mul_one]
    · have hne : (((p.1 + p.2 : ℕ) : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
      simp only [hsum, hne, ↓reduceIte, mul_zero]
  simp_rw [hterm_int]
  set Sfin : Finset (ℕ × ℕ) := (Finset.Ioo 0 n).image (fun j => (j, n - j))
  rw [tsum_eq_sum (s := Sfin)]
  · have hinj : Set.InjOn (fun j : ℕ => (j, n - j)) (Finset.Ioo 0 n : Set ℕ) := by
      intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).1
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hj_mem := Finset.mem_Ioo.mp hj
    have hadd : j + (n - j) = n := by omega
    simp only [hadd, ↓reduceIte, a]
    congr 1
    have hexp : Real.exp (-(j : ℝ) / (X : ℝ)) * Real.exp (-((n - j : ℕ) : ℝ) / (X : ℝ)) =
        Real.exp (-(n : ℝ) / (X : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj_mem.2)
      rw [hcast]; ring
    calc
      ArithmeticFunction.vonMangoldt j * Real.exp (-(j : ℝ) / (X : ℝ)) *
        (ArithmeticFunction.vonMangoldt (n - j) * Real.exp (-((n - j : ℕ) : ℝ) / (X : ℝ)))
          = (Real.exp (-(j : ℝ) / (X : ℝ)) * Real.exp (-((n - j : ℕ) : ℝ) / (X : ℝ))) *
              ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) := by ring
      _ = Real.exp (-(n : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) := by rw [hexp]
  · intro ⟨m₁, m₂⟩ hnot
    by_cases hadd : m₁ + m₂ = n
    · simp only [hadd, ↓reduceIte]
      by_cases hm1 : m₁ = 0
      · subst hm1; simp [a]
      · by_cases hm2 : m₂ = 0
        · subst hm2; simp [a]
        · exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨m₁, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · simp [hadd]

private theorem S_sum_norm_sq_parseval (X : ℕ) (hX : 1 ≤ X) (c : ℝ) :
    intervalIntegral (fun α : ℝ => ‖S_sum X α‖ ^ 2) c (c + 1) volume =
      ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ)) := by
  let a : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ))
  have ha_nn : ∀ m, 0 ≤ a m := fun m =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt (Real.exp_pos _))
  have ha_sum : Summable a := by
    refine (summable_vonMangoldt_exp hX (show (0 : ℝ) < 1 by norm_num)).congr fun m => ?_
    simp only [a]; congr 2; ring
  have hprod_sum : Summable (fun p : ℕ × ℕ => a p.1 * a p.2) :=
    Summable.mul_of_nonneg ha_sum ha_sum ha_nn ha_nn
  let F : ℕ × ℕ → ℝ → ℂ := fun p α =>
    ((a p.1 * a p.2 : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hconj_S : ∀ α : ℝ,
      starRingEnd ℂ (S_sum X α) =
        ∑' m : ℕ, ((a m : ℝ) : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) := by
    intro α
    change Complex.conjCLE (S_sum X α) = _
    unfold S_sum
    rw [Complex.conjCLE.map_tsum]
    refine tsum_congr fun m => ?_
    change starRingEnd ℂ (((a m : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  have hconj_sum : ∀ α : ℝ,
      Summable (fun m : ℕ => ((a m : ℝ) : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) := by
    intro α
    refine Summable.of_norm ?_
    refine ha_sum.congr fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn m),
        norm_exp_neg_two_pi_I_nat, mul_one]
  have hS_mul_conj : ∀ α : ℝ, S_sum X α * starRingEnd ℂ (S_sum X α) = ∑' p : ℕ × ℕ, F p α := by
    intro α
    rw [hconj_S α, S_sum, Summable.tsum_mul_tsum (summable_S_term X hX α) (hconj_sum α)]
    · refine tsum_congr fun ⟨m₁, m₂⟩ => ?_
      simp only [F]
      rw [Complex.ofReal_mul (a m₁) (a m₂)]
      have hexp :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      change ((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ))) *
        ((a m₂ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ))) = _
      calc
        ((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ))) *
          ((a m₂ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)))
            = ((a m₁ : ℂ) * (a m₂ : ℂ)) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)) *
               Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ))) := by ring
        _ = ((a m₁ : ℂ) * (a m₂ : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
              rw [hexp]
    · refine Summable.of_norm ?_
      refine hprod_sum.congr fun ⟨m₁, m₂⟩ => ?_
      have hn1 : ‖((a m₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ)))‖ = a m₁ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn m₁),
            show 2 * (Real.pi : ℂ) * Complex.I * (m₁ : ℂ) * (α : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((m₁ : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I, mul_one]
      have hn2 : ‖((a m₂ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ)))‖ = a m₂ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn m₂),
            show -2 * (Real.pi : ℂ) * Complex.I * (m₂ : ℂ) * (α : ℂ) =
              -2 * (Real.pi : ℂ) * Complex.I * (((m₂ : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_two_pi_I, mul_one]
      rw [norm_mul, hn1, hn2]
  have hnorm_re : ∀ α : ℝ, ‖S_sum X α‖ ^ 2 = (S_sum X α * starRingEnd ℂ (S_sum X α)).re := by
    intro α
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Set.Ioc c (c + 1))) := fun p =>
    (Continuous.intervalIntegrable (by fun_prop) c (c + 1)).1
  have hF_norm_sum : Summable (fun p : ℕ × ℕ => ∫ α in Set.Ioc c (c + 1), ‖F p α‖) := by
    refine hprod_sum.congr fun p => ?_
    have hnorm : ∀ α : ℝ, ‖F p α‖ = a p.1 * a p.2 := by
      intro α
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ha_nn p.1), abs_of_nonneg (ha_nn p.2), norm_exp_two_pi_I_int, mul_one]
    simp_rw [hnorm]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  have hcont_S := continuous_S_sum X hX
  have hint_Sconj : Integrable (fun α => S_sum X α * starRingEnd ℂ (S_sum X α))
      (volume.restrict (Set.Ioc c (c + 1))) :=
    ((hcont_S.mul (Complex.continuous_conj.comp hcont_S)).intervalIntegrable c (c + 1)).1
  have hre_comm :
      ∫ α in Set.Ioc c (c + 1), (S_sum X α * starRingEnd ℂ (S_sum X α)).re =
        (∫ α in Set.Ioc c (c + 1), S_sum X α * starRingEnd ℂ (S_sum X α)).re :=
    Complex.reCLM.integral_comp_comm hint_Sconj
  rw [intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
  simp_rw [hnorm_re]
  rw [hre_comm]
  simp_rw [hS_mul_conj]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm_int : ∀ p : ℕ × ℕ,
      ∫ α in Set.Ioc c (c + 1), F p α = if p.1 = p.2 then ((a p.1 ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    rw [← intervalIntegral.integral_of_le (by linarith : c ≤ c + 1)]
    simp only [F, intervalIntegral.integral_const_mul, integral_eChar_int]
    by_cases heq : p.1 = p.2
    · simp only [heq, sub_self, ↓reduceIte, mul_one, sq]
    · have hne : (p.1 : ℤ) - (p.2 : ℤ) ≠ 0 := by omega
      simp only [heq, hne, ↓reduceIte, mul_zero]
  simp_rw [hterm_int]
  have hdiag_summable : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then ((a p.1 ^ 2 : ℝ) : ℂ) else 0) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => a p.1 * a p.2) hprod_sum fun p => ?_
    by_cases heq : p.1 = p.2
    · simp only [heq, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a p.2))]
      rw [sq]
    · simp only [heq, ↓reduceIte, norm_zero]; exact mul_nonneg (ha_nn p.1) (ha_nn p.2)
  have htsum_diag :
      (∑' p : ℕ × ℕ, if p.1 = p.2 then ((a p.1 ^ 2 : ℝ) : ℂ) else 0) =
        ((∑' m : ℕ, a m ^ 2 : ℝ) : ℂ) := by
    have hdiag_row : ∀ m : ℕ,
        Summable (fun c : ℕ => if (m, c).1 = (m, c).2 then ((a (m, c).1 ^ 2 : ℝ) : ℂ) else 0) :=
      fun m => summable_of_ne_finset_zero (s := {m}) (fun c hc => by
        simp only [Finset.mem_singleton] at hc
        dsimp only; rw [ite_eq_right_iff]; intro h; exact absurd h.symm hc)
    rw [hdiag_summable.tsum_prod' hdiag_row, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    dsimp only
    rw [tsum_eq_single m (fun c hc => ite_eq_right_iff.mpr (fun h => absurd h.symm hc)), if_pos rfl]
  rw [htsum_diag, Complex.ofReal_re]
  refine tsum_congr fun m => ?_
  simp only [a, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

private theorem tsum_vonMangoldt_exp_le {X : ℕ} (hX : 1 ≤ X) {a : ℝ} (ha : 0 < a)
    (hpsi : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤
      (103883 / 100000 : ℝ) * (N : ℝ)) :
    ∑' m : ℕ, ArithmeticFunction.vonMangoldt m * Real.exp (-a * (m : ℝ) / (X : ℝ)) ≤
      (103883 / 100000 : ℝ) * (X : ℝ) / a := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  set r : ℝ := Real.exp (-(a / (X : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have : 0 < a / (X : ℝ) := by positivity
    linarith
  have hr_pow : ∀ m : ℕ, Real.exp (-a * (m : ℝ) / (X : ℝ)) = r ^ m := by
    intro m; simp only [r, ← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hr_pow]
  let ψ : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m
  have hψ_step : ∀ m : ℕ, 1 ≤ m → ArithmeticFunction.vonMangoldt m = ψ m - ψ (m - 1) := by
    intro m hm
    simp only [ψ]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m * r ^ m =
        ψ M * r ^ M + ∑ m ∈ Finset.Icc 1 (M - 1), ψ m * (r ^ m - r ^ (m + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [ψ]
    | succ k hk ih =>
      have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          Nat.add_sub_cancel, hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hψ_step (k + 1) (by omega), Nat.add_sub_cancel]
      ring
  have hgeom_abel : ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) * r ^ M + ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * (r ^ m - r ^ (m + 1)) =
        ∑ m ∈ Finset.Icc 1 M, r ^ m := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih,
          Nat.add_sub_cancel, hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast; ring
  have hpart_le : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.range (M + 1), ArithmeticFunction.vonMangoldt m * r ^ m ≤
        (103883 / 100000 : ℝ) * (X : ℝ) / a := by
    intro M hM
    have hrange_eq : ∑ m ∈ Finset.range (M + 1), ArithmeticFunction.vonMangoldt m * r ^ m =
        ∑ m ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt m * r ^ m := by
      have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 M)]; simp
    rw [hrange_eq, habel M hM]
    have hdiff_nn : ∀ m : ℕ, 0 ≤ r ^ m - r ^ (m + 1) := fun m => by
      rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hr_pos) m]
    have hle1 : ψ M * r ^ M + ∑ m ∈ Finset.Icc 1 (M - 1), ψ m * (r ^ m - r ^ (m + 1)) ≤
        (103883 / 100000 : ℝ) * ∑ m ∈ Finset.Icc 1 M, r ^ m := by
      rw [← hgeom_abel M hM, mul_add, Finset.mul_sum]
      apply add_le_add
      · have h := hpsi M
        nlinarith [pow_nonneg (le_of_lt hr_pos) M]
      · apply Finset.sum_le_sum; intro m _
        have h := hpsi m
        nlinarith [hdiff_nn m]
    have hgeom_le : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ (X : ℝ) / a := by
      have hsum_eq : ∑ m ∈ Finset.Icc 1 M, r ^ m = r * ∑ k ∈ Finset.range M, r ^ k := by
        have hshift : Finset.Icc 1 M = (Finset.range M).image (fun k => k + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hshift, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; rw [pow_succ']
      rw [hsum_eq, geom_sum_eq (ne_of_lt hr_lt1)]
      have h1 : r * ((r ^ M - 1) / (r - 1)) ≤ r / (1 - r) := by
        have hden : 0 < 1 - r := by linarith
        have hrew : r * ((r ^ M - 1) / (r - 1)) = r * (1 - r ^ M) / (1 - r) := by
          have hne : r - 1 ≠ 0 := by linarith
          have hne' : 1 - r ≠ 0 := by linarith
          field_simp; ring
        rw [hrew]
        apply div_le_div_of_nonneg_right _ (le_of_lt hden)
        nlinarith [pow_nonneg (le_of_lt hr_pos) M]
      have h2 : r / (1 - r) ≤ (X : ℝ) / a := by
        have hden : 0 < 1 - r := by linarith
        have hexp_ge : 1 + a / (X : ℝ) ≤ Real.exp (a / (X : ℝ)) := by
          linarith [Real.add_one_le_exp (a / (X : ℝ))]
        have hinv : r = (Real.exp (a / (X : ℝ)))⁻¹ := by simp [r, Real.exp_neg]
        rw [div_le_div_iff₀ hden ha, hinv]
        have hpos_e : 0 < Real.exp (a / (X : ℝ)) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (inv_pos.mpr hpos_e))
        rw [inv_mul_cancel₀ (ne_of_gt hpos_e)] at hmul
        have : (Real.exp (a / (X : ℝ)))⁻¹ * a ≤ (1 - (Real.exp (a / (X : ℝ)))⁻¹) * (X : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_right hmul (le_of_lt hX_pos)
          have h4 : (Real.exp (a / (X : ℝ)))⁻¹ * (1 + a / (X : ℝ)) * (X : ℝ) =
              (Real.exp (a / (X : ℝ)))⁻¹ * (X : ℝ) + (Real.exp (a / (X : ℝ)))⁻¹ * a := by
            field_simp [ne_of_gt hX_pos]
          linarith
        linarith
      exact le_trans h1 h2
    calc
      ψ M * r ^ M + ∑ m ∈ Finset.Icc 1 (M - 1), ψ m * (r ^ m - r ^ (m + 1))
          ≤ (103883 / 100000 : ℝ) * ∑ m ∈ Finset.Icc 1 M, r ^ m := hle1
      _ ≤ (103883 / 100000 : ℝ) * ((X : ℝ) / a) :=
            mul_le_mul_of_nonneg_left hgeom_le (by norm_num)
      _ = (103883 / 100000 : ℝ) * (X : ℝ) / a := by ring
  have hsumm : Summable (fun m : ℕ => ArithmeticFunction.vonMangoldt m * r ^ m) := by
    refine (summable_vonMangoldt_exp hX ha).congr fun m => ?_
    rw [hr_pow]
  have hlim : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), ArithmeticFunction.vonMangoldt m * r ^ m)
      atTop (𝓝 (∑' m : ℕ, ArithmeticFunction.vonMangoldt m * r ^ m)) :=
    hsumm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, hpart_le⟩)

private theorem S_sum_parseval_bound (X : ℕ) (hX : 1 ≤ X) (c : ℝ)
    (hpsi : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤
      (103883 / 100000 : ℝ) * (N : ℝ)) :
    intervalIntegral (fun α : ℝ => ‖S_sum X α‖ ^ 2) c (c + 1) volume ≤
      (1039 / 1000 : ℝ) * (X : ℝ) * (Real.log (X : ℝ) / 2 + 1) := by
  rw [S_sum_norm_sq_parseval X hX c]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hterm_le : ∀ m : ℕ,
      (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ)) ≤
        Real.log (X : ℝ) * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) +
        ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ)) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlam_le : ArithmeticFunction.vonMangoldt m ≤ Real.log (X : ℝ) + (m : ℝ) / (X : ℝ) := by
        have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
        have h2 : Real.log (m : ℝ) - Real.log (X : ℝ) = Real.log ((m : ℝ) / (X : ℝ)) :=
          (Real.log_div (ne_of_gt hm_pos) (ne_of_gt hX_pos)).symm
        have h3 := Real.log_le_sub_one_of_pos (div_pos hm_pos hX_pos)
        linarith
      have hexp_le : ((m : ℝ) / (X : ℝ)) * Real.exp (-2 * (m : ℝ) / (X : ℝ)) ≤
          Real.exp (-1 * (m : ℝ) / (X : ℝ)) := by
        have hsplit : Real.exp (-2 * (m : ℝ) / (X : ℝ)) =
            Real.exp (-((m : ℝ) / (X : ℝ))) * Real.exp (-1 * (m : ℝ) / (X : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        have hu := real_mul_exp_neg_le (show (0 : ℝ) ≤ (m : ℝ) / (X : ℝ) by positivity)
        have hpos := le_of_lt (Real.exp_pos (-1 * (m : ℝ) / (X : ℝ)))
        nlinarith
      have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ)) ≤
          (Real.log (X : ℝ) + (m : ℝ) / (X : ℝ)) *
            (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right hlam_le
          (mul_nonneg hlam_nn (le_of_lt (Real.exp_pos (-2 * (m : ℝ) / (X : ℝ)))))
        linarith [show (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ)) =
            ArithmeticFunction.vonMangoldt m * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) by ring]
      have h2 : ((m : ℝ) / (X : ℝ)) * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) ≤
          ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_le hlam_nn
        linarith [show ((m : ℝ) / (X : ℝ)) * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) =
            ArithmeticFunction.vonMangoldt m * (((m : ℝ) / (X : ℝ)) * Real.exp (-2 * (m : ℝ) / (X : ℝ))) by ring]
      linarith
  have hs1 : Summable (fun m : ℕ => ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ))) :=
    summable_vonMangoldt_exp hX (by norm_num)
  have hs2 : Summable (fun m : ℕ => ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) :=
    summable_vonMangoldt_exp hX (by norm_num)
  have hs_rhs : Summable (fun m : ℕ =>
      Real.log (X : ℝ) * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) +
      ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ))) :=
    (hs2.mul_left _).add hs1
  have hs_lhs : Summable (fun m : ℕ =>
      (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hs_rhs
  have hb1 := tsum_vonMangoldt_exp_le hX (show (0 : ℝ) < 1 by norm_num) hpsi
  have hb2 := tsum_vonMangoldt_exp_le hX (show (0 : ℝ) < 2 by norm_num) hpsi
  calc
    ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m) ^ 2 * Real.exp (-2 * (m : ℝ) / (X : ℝ))
        ≤ ∑' m : ℕ, (Real.log (X : ℝ) * (ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) +
            ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ))) :=
          hs_lhs.tsum_le_tsum hterm_le hs_rhs
    _ = Real.log (X : ℝ) * (∑' m : ℕ, ArithmeticFunction.vonMangoldt m * Real.exp (-2 * (m : ℝ) / (X : ℝ))) +
          ∑' m : ℕ, ArithmeticFunction.vonMangoldt m * Real.exp (-1 * (m : ℝ) / (X : ℝ)) := by
          rw [Summable.tsum_add (hs2.mul_left _) hs1, tsum_mul_left]
    _ ≤ Real.log (X : ℝ) * ((103883 / 100000 : ℝ) * (X : ℝ) / 2) +
          (103883 / 100000 : ℝ) * (X : ℝ) / 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hb2 hlogX_nn) hb1
    _ ≤ (1039 / 1000 : ℝ) * (X : ℝ) * (Real.log (X : ℝ) / 2 + 1) := by nlinarith

/-! ### 6. Part 6: Bessel Inequality, Global `‖S - M‖` & Lemma 1 `L²` Bound -/

private theorem bessel_ineq_finset (I : Finset ℕ) (c : ℝ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume c (c + 1))
    (hf2 : IntervalIntegrable (fun α : ℝ => ‖f α‖ ^ 2) volume c (c + 1)) :
    ∑ n ∈ I,
      ‖intervalIntegral
          (fun α : ℝ => f α * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume‖ ^ 2
      ≤ intervalIntegral (fun α : ℝ => ‖f α‖ ^ 2) c (c + 1) volume := by
  let coeff : ℕ → ℂ := fun n =>
    intervalIntegral
      (fun α : ℝ => f α * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
      c (c + 1) volume
  let P : ℝ → ℂ := fun α =>
    ∑ n ∈ I, coeff n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
  have hP_cont : Continuous P := by fun_prop
  have hfP_int : IntervalIntegrable (fun α => f α * starRingEnd ℂ (P α)) volume c (c + 1) :=
    hf.mul_continuousOn (Complex.continuous_conj.comp hP_cont).continuousOn
  have hP2_int : IntervalIntegrable (fun α => ‖P α‖ ^ 2) volume c (c + 1) :=
    (hP_cont.norm.pow 2).intervalIntegrable c (c + 1)
  have hre_int : IntervalIntegrable (fun α => 2 * (f α * starRingEnd ℂ (P α)).re) volume c (c + 1) :=
    (show IntervalIntegrable (fun α => (f α * starRingEnd ℂ (P α)).re) volume c (c + 1) from
      ⟨Complex.reCLM.integrable_comp hfP_int.1, Complex.reCLM.integrable_comp hfP_int.2⟩).const_mul 2
  have hexpand : ∀ α : ℝ, ‖f α - P α‖ ^ 2 =
      ‖f α‖ ^ 2 - 2 * (f α * starRingEnd ℂ (P α)).re + ‖P α‖ ^ 2 := by
    intro α
    have h1 : ((‖f α - P α‖ ^ 2 : ℝ) : ℂ) = (f α - P α) * starRingEnd ℂ (f α - P α) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2, map_sub]
    have hmul : (f α - P α) * (starRingEnd ℂ (f α) - starRingEnd ℂ (P α)) =
        f α * starRingEnd ℂ (f α) - f α * starRingEnd ℂ (P α) -
        P α * starRingEnd ℂ (f α) + P α * starRingEnd ℂ (P α) := by ring
    rw [hmul]
    have hre_sym : (P α * starRingEnd ℂ (f α)).re = (f α * starRingEnd ℂ (P α)).re := by
      have : starRingEnd ℂ (f α * starRingEnd ℂ (P α)) = P α * starRingEnd ℂ (f α) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [← this, Complex.conj_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm, hre_sym]
    ring
  have hcross_int : intervalIntegral (fun α => f α * starRingEnd ℂ (P α)) c (c + 1) volume =
      ((∑ n ∈ I, ‖coeff n‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : (fun α => f α * starRingEnd ℂ (P α)) =
        fun α => ∑ n ∈ I, starRingEnd ℂ (coeff n) *
          (f α * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) := by
      ext α
      simp only [P, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [map_mul, ← Complex.exp_conj]
      have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) =
          -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
      rw [harg]; ring
    rw [hrew, intervalIntegral_finset_sum]
    · rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [intervalIntegral.integral_const_mul]
      change starRingEnd ℂ (coeff n) * coeff n = ((‖coeff n‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
    · intro n _
      exact (hf.mul_continuousOn (by fun_prop)).const_mul _
  have hcross_re : intervalIntegral (fun α => (f α * starRingEnd ℂ (P α)).re) c (c + 1) volume =
      ∑ n ∈ I, ‖coeff n‖ ^ 2 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hfP_int
    change intervalIntegral (fun α => Complex.reCLM (f α * starRingEnd ℂ (P α))) c (c + 1) volume = _
    rw [hcomm]
    change (intervalIntegral (fun α => f α * starRingEnd ℂ (P α)) c (c + 1) volume).re = _
    rw [hcross_int, Complex.ofReal_re]
  have hP2_eq : intervalIntegral (fun α => ‖P α‖ ^ 2) c (c + 1) volume = ∑ n ∈ I, ‖coeff n‖ ^ 2 := by
    have hPconj_int : IntervalIntegrable (fun α => P α * starRingEnd ℂ (P α)) volume c (c + 1) :=
      (hP_cont.mul (Complex.continuous_conj.comp hP_cont)).intervalIntegrable c (c + 1)
    have hPconj_eq : intervalIntegral (fun α => P α * starRingEnd ℂ (P α)) c (c + 1) volume =
        ((∑ n ∈ I, ‖coeff n‖ ^ 2 : ℝ) : ℂ) := by
      have hrew : (fun α : ℝ => P α * starRingEnd ℂ (P α)) =
          fun α : ℝ => ∑ n ∈ I, ∑ m ∈ I, (coeff n * starRingEnd ℂ (coeff m)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
        ext α
        simp only [P, map_sum]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        rw [map_mul, ← Complex.exp_conj]
        have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) =
            -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
        rw [harg]
        have hexp :
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          coeff n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) *
            (starRingEnd ℂ (coeff m) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ)))
              = (coeff n * starRingEnd ℂ (coeff m)) *
                (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) *
                 Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) := by ring
          _ = (coeff n * starRingEnd ℂ (coeff m)) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
                rw [hexp]
      rw [hrew, intervalIntegral_finset_sum]
      · rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro n hn
        rw [intervalIntegral_finset_sum]
        · have hdiag : ∀ m ∈ I,
              intervalIntegral
                (fun α => (coeff n * starRingEnd ℂ (coeff m)) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (α : ℂ)))
                c (c + 1) volume = if m = n then ((‖coeff n‖ ^ 2 : ℝ) : ℂ) else 0 := by
            intro m _
            rw [intervalIntegral.integral_const_mul, integral_eChar_int]
            by_cases hmn : m = n
            · subst hmn; simp [Complex.mul_conj, Complex.sq_norm]
            · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp [hmn, hne]
          rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' I n, if_pos hn]
        · intro m _; exact Continuous.intervalIntegrable (by fun_prop) c (c + 1)
      · intro n _; exact Continuous.intervalIntegrable (by fun_prop) c (c + 1)
    have hre_eq : (fun α => ‖P α‖ ^ 2) = fun α => (P α * starRingEnd ℂ (P α)).re := by
      ext α; rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hre_eq]
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hPconj_int
    change intervalIntegral (fun α => Complex.reCLM (P α * starRingEnd ℂ (P α))) c (c + 1) volume = _
    rw [hcomm]
    change (intervalIntegral (fun α => P α * starRingEnd ℂ (P α)) c (c + 1) volume).re = _
    rw [hPconj_eq, Complex.ofReal_re]
  have hnonneg : 0 ≤ intervalIntegral (fun α => ‖f α - P α‖ ^ 2) c (c + 1) volume :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  simp_rw [hexpand] at hnonneg
  rw [intervalIntegral.integral_add (hf2.sub hre_int) hP2_int,
      intervalIntegral.integral_sub hf2 hre_int,
      intervalIntegral.integral_const_mul, hcross_re, hP2_eq] at hnonneg
  linarith

private theorem pointwise_S_sub_M_le (X : ℕ) (hX : 4 * 10 ^ 18 < X)
    (hGRH :
      let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
      ∀ (α : ℝ) (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) →
        ‖S_sum X α - (ArithmeticFunction.moebius q : ℂ) /
          ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))‖ ≤
          15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let c : ℝ := -(1 / (2 * (Q : ℝ)))
    ∀ α ∈ Set.Icc c (c + 1),
      ‖S_sum X α - M_arcs X α‖ ≤ 20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
  intro Q c α hα
  set H := Q / 2
  obtain ⟨_, hQ_le, hH_ge_sqrt, _, hH_ge_1e9, hQ_ge_20, hlog_ge_42⟩ := Q_H_bounds_cm hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have h2H : 2 * H ≤ Q := by omega
  have hX34_pos : (0 : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hX_pos _
  have hM_def : M_arcs X α =
      ∑ q ∈ Finset.Icc 1 H, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        if |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) then
          (ArithmeticFunction.moebius q : ℂ) /
            ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))
        else 0 := rfl
  by_cases hon : ∃ q ∈ Finset.Icc 1 H, ∃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ))
  · rcases hon with ⟨q₀, hq₀, a₀, ha₀, hdist⟩
    have hq₀_mem := Finset.mem_Icc.mp hq₀
    have ha₀_mem := Finset.mem_filter.mp ha₀
    have hM_val : M_arcs X α = (ArithmeticFunction.moebius q₀ : ℂ) /
        ((Nat.totient q₀ : ℂ) * zKernel (X : ℝ) (α - (a₀ : ℝ) / (q₀ : ℝ))) := by
      rw [hM_def, Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single a₀]
        · rw [if_pos hdist]
        · intro a ha hne
          have ha' := Finset.mem_filter.mp ha
          have hnot : ¬ |α - (a : ℝ) / (q₀ : ℝ)| ≤ 1 / (2 * (q₀ : ℝ) * (Q : ℝ)) := fun h =>
            major_arc_disjoint (by omega) h2H hq₀_mem.1 hq₀_mem.2 ha'.2 hq₀_mem.1 hq₀_mem.2 ha₀_mem.2
              (fun heq => hne (Prod.mk.inj heq).2) α h hdist
          rw [if_neg hnot]
        · intro h; exact absurd ha₀ h
      · intro q hq hne
        apply Finset.sum_eq_zero; intro a ha
        have hq' := Finset.mem_Icc.mp hq
        have ha' := Finset.mem_filter.mp ha
        have hnot : ¬ |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) := fun h =>
          major_arc_disjoint (by omega) h2H hq'.1 hq'.2 ha'.2 hq₀_mem.1 hq₀_mem.2 ha₀_mem.2
            (fun heq => hne (Prod.mk.inj heq).1) α h hdist
        rw [if_neg hnot]
      · intro h; exact absurd hq₀ h
    rw [hM_val]
    have hdist' : |α - ((a₀ : ℤ) : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) * (Q : ℝ)) := by
      have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
      have hhalf : 1 / (2 * (q₀ : ℝ) * (Q : ℝ)) ≤ 1 / ((q₀ : ℝ) * (Q : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity) (by nlinarith)
      simpa using le_trans hdist hhalf
    have hcopZ : Int.gcd (a₀ : ℤ) q₀ = 1 := by simpa [Int.gcd] using ha₀_mem.2
    have hgrh := hGRH α q₀ (a₀ : ℤ) hq₀_mem.1 (by omega) hcopZ hdist'
    have hgrh' : ‖S_sum X α - (ArithmeticFunction.moebius q₀ : ℂ) /
        ((Nat.totient q₀ : ℂ) * zKernel (X : ℝ) (α - (a₀ : ℝ) / (q₀ : ℝ)))‖ ≤
        15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by simpa using hgrh
    nlinarith
  · -- Off every major arc: M_arcs X α = 0
    have hM_zero : M_arcs X α = 0 := by
      rw [hM_def]
      apply Finset.sum_eq_zero; intro q hq
      apply Finset.sum_eq_zero; intro a ha
      have hnot : ¬ |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) := fun h =>
        hon ⟨q, hq, a, ha, h⟩
      rw [if_neg hnot]
    rw [hM_zero, sub_zero]
    obtain ⟨q, a, hq1, hqQ, hcop, hdist⟩ := dirichlet_approx α Q (by omega)
    set main : ℂ := (ArithmeticFunction.moebius q : ℂ) /
      ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))
    have hgrh : ‖S_sum X α - main‖ ≤ 15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) :=
      hGRH α q a hq1 hqQ hcop hdist
    have htri : ‖S_sum X α‖ ≤ 15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) + ‖main‖ := by
      have hsplit : S_sum X α = (S_sum X α - main) + main := by ring
      have h1 : ‖S_sum X α‖ ≤ ‖S_sum X α - main‖ + ‖main‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
      linarith
    have hmu_le : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have h1 : |ArithmeticFunction.moebius q| ≤ 1 := by
        rw [ArithmeticFunction.abs_moebius]; split_ifs <;> norm_num
      have hr : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by exact_mod_cast h1
      exact hr
    have htot_ge : Real.sqrt ((q : ℝ) / 2) ≤ (Nat.totient q : ℝ) := sqrt_half_le_totient q hq1
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hmain_le : ‖main‖ ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      dsimp only [main]
      rw [norm_div, norm_mul, Complex.norm_natCast]
      by_cases hqH : H < q
      · -- Subcase 2a: q > H ≥ √X
        have hz_ge : 1 / (X : ℝ) ≤ ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ := by
          have h1 : (1 / (X : ℝ)) ^ 2 ≤ ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
            rw [norm_zKernel_sq]; linarith [sq_nonneg (2 * Real.pi * (α - (a : ℝ) / (q : ℝ)))]
          exact le_of_sq_le_sq h1 (norm_nonneg _)
        have hden_ge : Real.sqrt ((q : ℝ) / 2) * (1 / (X : ℝ)) ≤
            (Nat.totient q : ℝ) * ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ :=
          mul_le_mul htot_ge hz_ge (by positivity) (le_of_lt htot_pos)
        have hstep1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ /
            ((Nat.totient q : ℝ) * ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖) ≤
            (X : ℝ) / Real.sqrt ((q : ℝ) / 2) := by
          have h1 := div_le_div₀ (by norm_num) hmu_le (by positivity) hden_ge
          have hrew : (1 : ℝ) / (Real.sqrt ((q : ℝ) / 2) * (1 / (X : ℝ))) =
              (X : ℝ) / Real.sqrt ((q : ℝ) / 2) := by
            have : Real.sqrt ((q : ℝ) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            have : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
            field_simp
          rwa [hrew] at h1
        have hq_ge_sqrtX : Real.sqrt (X : ℝ) ≤ (q : ℝ) := by
          have hHq : (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : H ≤ q)
          linarith
        have hstep2 : (X : ℝ) / Real.sqrt ((q : ℝ) / 2) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          have hsq_lhs : ((X : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt ((q : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hpow32 : ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (X : ℝ) * Real.sqrt (X : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX_pos), Real.sqrt_eq_rpow,
                  ← Real.rpow_one_add' (le_of_lt hX_pos) (by norm_num)]
              congr 1; norm_num
            rw [hpow32]
            have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt (le_of_lt hX_pos)
            have hmul : (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ 2 := by
              rw [mul_assoc, hsqX, sq]
            have hle := mul_le_mul_of_nonneg_left hq_ge_sqrtX (show (0 : ℝ) ≤ (X : ℝ) * Real.sqrt (X : ℝ) by positivity)
            have hrew : 2 ^ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) * ((q : ℝ) / 2) =
                2 * ((X : ℝ) * Real.sqrt (X : ℝ) * (q : ℝ)) := by ring
            have hpos : (0 : ℝ) ≤ (X : ℝ) * Real.sqrt (X : ℝ) * (q : ℝ) := by positivity
            linarith
          exact le_of_sq_le_sq hsq_lhs (by positivity)
        exact le_trans hstep1 hstep2
      · -- Subcase 2b: q ≤ H, off major arcs => |α - a/q| ≥ 1/(2qQ)
        have hq_le_H : q ≤ H := by omega
        have hdist_ge : 1 / (2 * (q : ℝ) * (Q : ℝ)) ≤ |α - (a : ℝ) / (q : ℝ)| := by
          by_cases ha_neg : a < 0
          · exfalso
            have ha_le_neg1 : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
            have ha_div_le : (a : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right ha_le_neg1 (le_of_lt hq_pos)
            have hα_ge : -(1 / (2 * (Q : ℝ))) ≤ α := hα.1
            have hdiff_ge : 1 / (q : ℝ) - 1 / (2 * (Q : ℝ)) ≤ α - (a : ℝ) / (q : ℝ) := by linarith
            have hgt : 1 / ((q : ℝ) * (Q : ℝ)) < 1 / (q : ℝ) - 1 / (2 * (Q : ℝ)) := by
              have hrew : 1 / (q : ℝ) - 1 / (2 * (Q : ℝ)) =
                  (2 * (Q : ℝ) - (q : ℝ)) / (2 * (q : ℝ) * (Q : ℝ)) := by
                field_simp [ne_of_gt hq_pos, ne_of_gt hQ_pos]
              rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
              have hqQ_bound : (q : ℝ) + 2 < 2 * (Q : ℝ) := by
                have : q + 2 < 2 * Q := by omega
                exact_mod_cast this
              nlinarith [mul_pos hq_pos hQ_pos]
            have habs : α - (a : ℝ) / (q : ℝ) ≤ |α - (a : ℝ) / (q : ℝ)| := le_abs_self _
            linarith
          · by_cases ha_lt_q : a < (q : ℤ)
            · set aN : ℕ := a.toNat
              have ha_eq : (aN : ℤ) = a := Int.toNat_of_nonneg (by omega)
              have haN_lt : aN < q := by omega
              have hcopN : Nat.Coprime aN q := by
                simpa [Int.gcd, ← ha_eq] using hcop
              have hnot : ¬ |α - (aN : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) := fun h =>
                hon ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_le_H⟩, aN,
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haN_lt, hcopN⟩, h⟩
              have ha_cast : (a : ℝ) = (aN : ℝ) := by exact_mod_cast ha_eq.symm
              rw [ha_cast]
              exact le_of_not_ge hnot
            · by_cases ha_eq_q : a = (q : ℤ)
              · subst ha_eq_q
                have hq_eq1 : q = 1 := by
                  have : Int.gcd (q : ℤ) q = q := by simp [Int.gcd]
                  omega
                subst hq_eq1
                simp only [Nat.cast_one, Int.cast_one, div_one, mul_one]
                have hα_le : α ≤ -(1 / (2 * (Q : ℝ))) + 1 := hα.2
                have h1 : 1 / (2 * (Q : ℝ)) ≤ 1 - α := by linarith
                have h2 : 1 - α ≤ |α - 1| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
                linarith
              · exfalso
                have ha_ge : (q : ℝ) + 1 ≤ (a : ℝ) := by
                  have : (q : ℤ) + 1 ≤ a := by omega
                  exact_mod_cast this
                have ha_div_ge : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
                  have hrew : 1 + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) := by field_simp [ne_of_gt hq_pos]
                  rw [hrew]; exact div_le_div_of_nonneg_right ha_ge (le_of_lt hq_pos)
                have hα_le : α ≤ -(1 / (2 * (Q : ℝ))) + 1 := hα.2
                have hdiff_ge : 1 / (q : ℝ) + 1 / (2 * (Q : ℝ)) ≤ (a : ℝ) / (q : ℝ) - α := by linarith
                have hgt : 1 / ((q : ℝ) * (Q : ℝ)) < 1 / (q : ℝ) := by
                  rw [div_lt_div_iff₀ (by positivity) hq_pos]
                  have : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
                  nlinarith
                have habs : (a : ℝ) / (q : ℝ) - α ≤ |α - (a : ℝ) / (q : ℝ)| := by
                  rw [← abs_neg, neg_sub]; exact le_abs_self _
                have : (0 : ℝ) < 1 / (2 * (Q : ℝ)) := by positivity
                linarith
        have hz_ge : Real.pi / ((q : ℝ) * (Q : ℝ)) ≤ ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ := by
          have h1 : 2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| ≤ ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ := by
            have hsq : (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)|) ^ 2 ≤
                ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
              rw [norm_zKernel_sq]
              have heq : (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)|) ^ 2 = (2 * Real.pi * (α - (a : ℝ) / (q : ℝ))) ^ 2 := by
                rw [mul_pow, sq_abs]; ring
              linarith [sq_nonneg (1 / (X : ℝ))]
            exact le_of_sq_le_sq hsq (norm_nonneg _)
          have h2 : Real.pi / ((q : ℝ) * (Q : ℝ)) ≤ 2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| := by
            have hmul := mul_le_mul_of_nonneg_left hdist_ge (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
            have hrew : 2 * Real.pi * (1 / (2 * (q : ℝ) * (Q : ℝ))) = Real.pi / ((q : ℝ) * (Q : ℝ)) := by
              field_simp [ne_of_gt hq_pos, ne_of_gt hQ_pos]
            linarith
          exact le_trans h2 h1
        have hden_ge : Real.sqrt ((q : ℝ) / 2) * (Real.pi / ((q : ℝ) * (Q : ℝ))) ≤
            (Nat.totient q : ℝ) * ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖ :=
          mul_le_mul htot_ge hz_ge (by positivity) (le_of_lt htot_pos)
        have hstep1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ /
            ((Nat.totient q : ℝ) * ‖zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ))‖) ≤
            (q : ℝ) * (Q : ℝ) / (Real.pi * Real.sqrt ((q : ℝ) / 2)) := by
          have h1 := div_le_div₀ (by norm_num) hmu_le (by positivity) hden_ge
          have hrew : (1 : ℝ) / (Real.sqrt ((q : ℝ) / 2) * (Real.pi / ((q : ℝ) * (Q : ℝ)))) =
              (q : ℝ) * (Q : ℝ) / (Real.pi * Real.sqrt ((q : ℝ) / 2)) := by
            have : Real.sqrt ((q : ℝ) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            have : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [ne_of_gt hq_pos, ne_of_gt hQ_pos]
          rwa [hrew] at h1
        have hstep2 : (q : ℝ) * (Q : ℝ) / (Real.pi * Real.sqrt ((q : ℝ) / 2)) ≤
            2 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [div_le_iff₀ (by positivity)]
          have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
          have h2q_le_Q : 2 * (q : ℝ) ≤ (Q : ℝ) := by
            have : 2 * q ≤ Q := by omega
            exact_mod_cast this
          have hsq : ((q : ℝ) * (Q : ℝ)) ^ 2 ≤
              (2 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.pi * Real.sqrt ((q : ℝ) / 2))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hpow32 : ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (X : ℝ) * Real.sqrt (X : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX_pos), Real.sqrt_eq_rpow,
                  ← Real.rpow_one_add' (le_of_lt hX_pos) (by norm_num)]
              congr 1; norm_num
            rw [hpow32]
            have hQ3_le : (Q : ℝ) ^ 3 ≤ (251 / 100 : ℝ) ^ 3 * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
              have h1 : (Q : ℝ) ^ 3 ≤ ((251 / 100 : ℝ) * Real.sqrt (X : ℝ)) ^ 3 :=
                pow_le_pow_left₀ (le_of_lt hQ_pos) hQ_le 3
              have h2 : ((251 / 100 : ℝ) * Real.sqrt (X : ℝ)) ^ 3 =
                  (251 / 100 : ℝ) ^ 3 * ((X : ℝ) * Real.sqrt (X : ℝ)) := by
                rw [mul_pow, pow_succ (Real.sqrt (X : ℝ)) 2, Real.sq_sqrt (le_of_lt hX_pos)]
              linarith
            have hpi_sq : (314 / 100 : ℝ) ^ 2 < Real.pi ^ 2 :=
              pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide : 2 ≠ 0)
            have hconst : (251 / 100 : ℝ) ^ 3 ≤ 4 * (314 / 100 : ℝ) ^ 2 := by norm_num
            have hqQ2 : (q : ℝ) * (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 3 / 2 := by
              have h1 := mul_le_mul_of_nonneg_right h2q_le_Q (sq_nonneg (Q : ℝ))
              have h2 : (Q : ℝ) * (Q : ℝ) ^ 2 = (Q : ℝ) ^ 3 := by ring
              linarith
            have hmain : (Q : ℝ) ^ 3 ≤ 4 * ((X : ℝ) * Real.sqrt (X : ℝ)) * Real.pi ^ 2 := by
              have h1 : (251 / 100 : ℝ) ^ 3 * ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
                  4 * (314 / 100 : ℝ) ^ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) :=
                mul_le_mul_of_nonneg_right hconst (by positivity)
              have h2 : 4 * (314 / 100 : ℝ) ^ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) ≤
                  4 * Real.pi ^ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith
            have hlhs : (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 = (q : ℝ) * ((q : ℝ) * (Q : ℝ) ^ 2) := by ring
            have hrhs : 2 ^ 2 * ((X : ℝ) * Real.sqrt (X : ℝ)) * (Real.pi ^ 2 * ((q : ℝ) / 2)) =
                (q : ℝ) * (4 * ((X : ℝ) * Real.sqrt (X : ℝ)) * Real.pi ^ 2 / 2) := by ring
            rw [hlhs, hrhs]
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hq_pos)
            linarith
          exact le_of_sq_le_sq hsq (by positivity)
        exact le_trans hstep1 hstep2
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have h2le5 : 2 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
      have h1 : 2 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 * (X : ℝ) ^ ((3 : ℝ) / 4) := by linarith
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hlog1)
    linarith

private theorem lemma1_L2_error_bound (X : ℕ) (hX : 4 * 10 ^ 18 < X)
    (hpsi : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤
      (103883 / 100000 : ℝ) * (N : ℝ))
    (hGRH :
      let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
      ∀ (α : ℝ) (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) →
        ‖S_sum X α - (ArithmeticFunction.moebius q : ℂ) /
          ((Nat.totient q : ℂ) * zKernel (X : ℝ) (α - (a : ℝ) / (q : ℝ)))‖ ≤
          15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) :
    let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
    let c : ℝ := -(1 / (2 * (Q : ℝ)))
    ∑ n ∈ dyadicEvens X,
      ‖((∑ j ∈ Finset.Ioo 0 n,
          Real.exp (-(n : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ) -
        intervalIntegral
          (fun α : ℝ =>
            M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume‖ ^ 2
      ≤ 1600 * (X : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 3 := by
  intro Q c
  set H := Q / 2
  obtain ⟨_, _, _, hH_le, hH_ge_1e9, _, hlog_ge_42⟩ := Q_H_bounds_cm hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  obtain ⟨⟨hint_M, hint_M2, hint_Msq, hint_Msq2⟩, hM_L2, _⟩ := M_arcs_norm_sq_and_fourier X hX
  have hS_L2 := S_sum_parseval_bound X (by omega) c hpsi
  have hpt := pointwise_S_sub_M_le X hX hGRH
  have hcont_S := continuous_S_sum X (by omega)
  have hint_S2 : IntervalIntegrable (fun α => ‖S_sum X α‖ ^ 2) volume c (c + 1) :=
    (hcont_S.norm.pow 2).intervalIntegrable c (c + 1)
  have hint_Ssq : IntervalIntegrable (fun α => S_sum X α ^ 2) volume c (c + 1) :=
    (hcont_S.pow 2).intervalIntegrable c (c + 1)
  have hint_diff : IntervalIntegrable (fun α => S_sum X α ^ 2 - M_arcs X α ^ 2) volume c (c + 1) :=
    hint_Ssq.sub hint_Msq
  have hint_diff_norm2 : IntervalIntegrable (fun α => ‖S_sum X α ^ 2 - M_arcs X α ^ 2‖ ^ 2) volume c (c + 1) := by
    have hdom_int : IntervalIntegrable (fun α => 2 * (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 *
        (‖S_sum X α‖ ^ 2 + ‖M_arcs X α‖ ^ 2)) volume c (c + 1) :=
      (hint_S2.add hint_M2).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hdom_int ⊢
    refine hdom_int.mono' (hint_diff.1.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    have hα_cc : α ∈ Set.Icc c (c + 1) := ⟨le_of_lt hα.1, hα.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfac : ‖S_sum X α ^ 2 - M_arcs X α ^ 2‖ ^ 2 =
        ‖S_sum X α - M_arcs X α‖ ^ 2 * ‖S_sum X α + M_arcs X α‖ ^ 2 := by
      rw [show S_sum X α ^ 2 - M_arcs X α ^ 2 = (S_sum X α - M_arcs X α) * (S_sum X α + M_arcs X α) by ring,
          norm_mul, mul_pow]
    have hsum_sq : ‖S_sum X α + M_arcs X α‖ ^ 2 ≤ 2 * (‖S_sum X α‖ ^ 2 + ‖M_arcs X α‖ ^ 2) := by
      have h1 : ‖S_sum X α + M_arcs X α‖ ≤ ‖S_sum X α‖ + ‖M_arcs X α‖ := norm_add_le _ _
      have h2 : ‖S_sum X α + M_arcs X α‖ ^ 2 ≤ (‖S_sum X α‖ + ‖M_arcs X α‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖S_sum X α‖ - ‖M_arcs X α‖)]
    have hpt2 : ‖S_sum X α - M_arcs X α‖ ^ 2 ≤ (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpt α hα_cc) 2
    rw [hfac]
    have h1 := mul_le_mul hpt2 hsum_sq (sq_nonneg _) (sq_nonneg _)
    linarith
  have hbessel := bessel_ineq_finset (dyadicEvens X) c (fun α => S_sum X α ^ 2 - M_arcs X α ^ 2)
    hint_diff hint_diff_norm2
  have hcoeff_eq : ∀ n ∈ dyadicEvens X,
      intervalIntegral
        (fun α : ℝ => (S_sum X α ^ 2 - M_arcs X α ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
        c (c + 1) volume =
      ((∑ j ∈ Finset.Ioo 0 n,
          Real.exp (-(n : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ) -
        intervalIntegral
          (fun α : ℝ =>
            M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume := by
    intro n _
    have hrew : (fun α : ℝ => (S_sum X α ^ 2 - M_arcs X α ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) =
        fun α : ℝ =>
          S_sum X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) -
          M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) := by
      ext α; ring
    rw [hrew, intervalIntegral.integral_sub
          (hint_Ssq.mul_continuousOn (by fun_prop))
          (hint_Msq.mul_continuousOn (by fun_prop)),
        S_sum_sq_fourier_coeff X (by omega) c n]
  have hsum_eq :
      ∑ n ∈ dyadicEvens X,
        ‖((∑ j ∈ Finset.Ioo 0 n,
            Real.exp (-(n : ℝ) / (X : ℝ)) *
              ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ) -
          intervalIntegral
            (fun α : ℝ =>
              M_arcs X α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
            c (c + 1) volume‖ ^ 2 =
      ∑ n ∈ dyadicEvens X,
        ‖intervalIntegral
          (fun α : ℝ => (S_sum X α ^ 2 - M_arcs X α ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
          c (c + 1) volume‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro n hn; rw [hcoeff_eq n hn]
  have hint_le : intervalIntegral (fun α => ‖S_sum X α ^ 2 - M_arcs X α ^ 2‖ ^ 2) c (c + 1) volume ≤
      2 * (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 *
        (intervalIntegral (fun α => ‖S_sum X α‖ ^ 2) c (c + 1) volume +
         intervalIntegral (fun α => ‖M_arcs X α‖ ^ 2) c (c + 1) volume) := by
    rw [← intervalIntegral.integral_add hint_S2 hint_M2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) hint_diff_norm2
      ((hint_S2.add hint_M2).const_mul _) fun α hα => ?_
    have hfac : ‖S_sum X α ^ 2 - M_arcs X α ^ 2‖ ^ 2 =
        ‖S_sum X α - M_arcs X α‖ ^ 2 * ‖S_sum X α + M_arcs X α‖ ^ 2 := by
      rw [show S_sum X α ^ 2 - M_arcs X α ^ 2 = (S_sum X α - M_arcs X α) * (S_sum X α + M_arcs X α) by ring,
          norm_mul, mul_pow]
    have hsum_sq : ‖S_sum X α + M_arcs X α‖ ^ 2 ≤ 2 * (‖S_sum X α‖ ^ 2 + ‖M_arcs X α‖ ^ 2) := by
      have h1 : ‖S_sum X α + M_arcs X α‖ ≤ ‖S_sum X α‖ + ‖M_arcs X α‖ := norm_add_le _ _
      have h2 : ‖S_sum X α + M_arcs X α‖ ^ 2 ≤ (‖S_sum X α‖ + ‖M_arcs X α‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖S_sum X α‖ - ‖M_arcs X α‖)]
    have hpt2 : ‖S_sum X α - M_arcs X α‖ ^ 2 ≤ (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpt α hα) 2
    rw [hfac]
    have h1 := mul_le_mul hpt2 hsum_sq (sq_nonneg _) (sq_nonneg _)
    linarith
  have hnorm_sum_le :
      intervalIntegral (fun α => ‖S_sum X α‖ ^ 2) c (c + 1) volume +
      intervalIntegral (fun α => ‖M_arcs X α‖ ^ 2) c (c + 1) volume ≤
        2 * (X : ℝ) * Real.log (X : ℝ) := by
    have hlogH : Real.log (H : ℝ) ≤ Real.log (X : ℝ) / 2 + 26 / 100 := by
      have h1 : Real.log (H : ℝ) ≤ Real.log ((126 / 100 : ℝ) * Real.sqrt (X : ℝ)) :=
        Real.log_le_log hH_pos hH_le
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hX_pos)),
          Real.log_sqrt (le_of_lt hX_pos)] at h1
      have h2 : Real.log (126 / 100 : ℝ) ≤ 26 / 100 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 126 / 100)]
      linarith
    have he_hi : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hM_le2 : (X : ℝ) * Real.exp 1 * (1 + Real.log (H : ℝ)) / 2 ≤
        (X : ℝ) * (272 / 100) * (Real.log (X : ℝ) / 2 + 126 / 100) / 2 := by
      have h1 : 1 + Real.log (H : ℝ) ≤ Real.log (X : ℝ) / 2 + 126 / 100 := by linarith
      have hnn : 0 ≤ 1 + Real.log (H : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ)); linarith
      have h2 := mul_le_mul (le_of_lt he_hi) h1 hnn (by norm_num)
      nlinarith
    nlinarith
  have hpow52 : ((X : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 * (X : ℝ) = (X : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX_pos), ← Real.rpow_add_one (ne_of_gt hX_pos)]
    congr 1; norm_num
  calc
    ∑ n ∈ dyadicEvens X, _
        = ∑ n ∈ dyadicEvens X,
            ‖intervalIntegral
              (fun α : ℝ => (S_sum X α ^ 2 - M_arcs X α ^ 2) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
              c (c + 1) volume‖ ^ 2 := hsum_eq
    _ ≤ intervalIntegral (fun α => ‖S_sum X α ^ 2 - M_arcs X α ^ 2‖ ^ 2) c (c + 1) volume := hbessel
    _ ≤ 2 * (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 *
          (intervalIntegral (fun α => ‖S_sum X α‖ ^ 2) c (c + 1) volume +
           intervalIntegral (fun α => ‖M_arcs X α‖ ^ 2) c (c + 1) volume) := hint_le
    _ ≤ 2 * (20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ^ 2 * (2 * (X : ℝ) * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_sum_le (by positivity)
    _ = 1600 * (((X : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by ring
    _ = 1600 * (X : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 3 := by rw [hpow52]

end Goldbach.BinaryCircleMethodL2Proof

open Goldbach.BinaryCircleMethodL2Proof in
/-- Complete real-analysis circle-method L² engine for Lemmas 1 and 3 of
`proof/binary_goldbach_exceptional_proof.md` on Lean `v4.36.0`:
exact Fourier inversion `∫ (1/X - 2πiβ)⁻² e(-nβ) = n exp(-n/X)` and truncation tail,
exact arctangent integral `X/2`, totient reciprocal sum `≤ e(1 + log H)`, totient lower bound
`√(q/2) ≤ φ(q)`, Dirichlet approximation, major-arc disjointness & `M₂(n)` decomposition,
exact `R₂(X, n)` Fourier coefficient & Parseval bound for `S(X, α)`, pointwise `‖S - M‖` bound,
and Bessel L² error bound `≤ 1600 X^(5/2) (log X)^3`. -/
theorem Goldbach.BinaryCircleMethodL2 :
(∀ X : ℝ, 0 < X → ∀ n : ℕ, 1 ≤ n →
  MeasureTheory.integral MeasureTheory.volume
    (fun β : ℝ =>
      ((1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) ^ 2)⁻¹ *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ))) =
    (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) ∧
  ∀ w : ℝ, 0 < w →
    ‖intervalIntegral
        (fun β : ℝ =>
          ((1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) ^ 2)⁻¹ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (β : ℂ)))
        (-w) w MeasureTheory.volume -
      (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)‖ ≤
      1 / (2 * Real.pi ^ 2 * w)) ∧
(∀ X : ℝ, 0 < X →
  MeasureTheory.integral MeasureTheory.volume
    (fun β : ℝ => ‖(1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ))⁻¹‖ ^ 2) =
    X / 2) ∧
(∀ H : ℕ, 1 ≤ H →
  ∑ q ∈ Finset.Icc 1 H, (1 : ℝ) / (Nat.totient q : ℝ) ≤
    Real.exp 1 * (1 + Real.log (H : ℝ))) ∧
(∀ q : ℕ, 1 ≤ q → Real.sqrt ((q : ℝ) / 2) ≤ (Nat.totient q : ℝ)) ∧
(∀ (α : ℝ) (Q : ℕ), 1 ≤ Q →
  ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
    |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ))) ∧
(∀ X : ℕ, 4 * 10 ^ 18 < X →
  let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
  let H := Q / 2
  let c : ℝ := -(1 / (2 * (Q : ℝ)))
  let M : ℝ → ℂ := fun α =>
    ∑ q ∈ Finset.Icc 1 H, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      if |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) then
        (ArithmeticFunction.moebius q : ℂ) /
          ((Nat.totient q : ℂ) *
            (1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((α - (a : ℝ) / (q : ℝ) : ℝ) : ℂ)))
      else 0
  intervalIntegral (fun α : ℝ => ‖M α‖ ^ 2) c (c + 1) MeasureTheory.volume ≤
    (X : ℝ) * Real.exp 1 * (1 + Real.log (H : ℝ)) / 2 ∧
  ∀ n : ℕ, 1 ≤ n →
    ‖intervalIntegral
        (fun α : ℝ =>
          M α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
        c (c + 1) MeasureTheory.volume -
      (∑ q ∈ Finset.Icc 1 H,
        if Squarefree q then
          (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
            ((Nat.totient q : ℂ) ^ 2)
        else 0) * (((n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤
      ∑ q ∈ Finset.Icc 1 H,
        (if Squarefree q then
          ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((a * n : ℕ) : ℂ) / (q : ℂ)))) /
            ((Nat.totient q : ℂ) ^ 2)‖
        else 0) * ((q : ℝ) * (Q : ℝ) / Real.pi ^ 2)) ∧
(∀ X : ℕ, 1 ≤ X → ∀ c : ℝ,
  let S : ℝ → ℂ := fun α =>
    ∑' m : ℕ,
      ((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))
  (∀ n : ℕ,
    intervalIntegral
      (fun α : ℝ =>
        S α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
      c (c + 1) MeasureTheory.volume =
    ((∑ j ∈ Finset.Ioo 0 n,
        Real.exp (-(n : ℝ) / (X : ℝ)) *
          ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ)) ∧
  ((∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤
      (103883 / 100000 : ℝ) * (N : ℝ)) →
    intervalIntegral (fun α : ℝ => ‖S α‖ ^ 2) c (c + 1) MeasureTheory.volume ≤
      (1039 / 1000 : ℝ) * (X : ℝ) * (Real.log (X : ℝ) / 2 + 1))) ∧
(∀ X : ℕ, 4 * 10 ^ 18 < X →
  let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
  let H := Q / 2
  let c : ℝ := -(1 / (2 * (Q : ℝ)))
  let S : ℝ → ℂ := fun α =>
    ∑' m : ℕ,
      ((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))
  let M : ℝ → ℂ := fun α =>
    ∑ q ∈ Finset.Icc 1 H, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      if |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ) * (Q : ℝ)) then
        (ArithmeticFunction.moebius q : ℂ) /
          ((Nat.totient q : ℂ) *
            (1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((α - (a : ℝ) / (q : ℝ) : ℝ) : ℂ)))
      else 0
  (∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤
    (103883 / 100000 : ℝ) * (N : ℝ)) →
  (∀ (α : ℝ) (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Int.gcd a q = 1 →
    |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) →
    ‖S α - (ArithmeticFunction.moebius q : ℂ) /
      ((Nat.totient q : ℂ) *
        (1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((α - (a : ℝ) / (q : ℝ) : ℝ) : ℂ)))‖ ≤
      15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) →
  (∀ α ∈ Set.Icc c (c + 1), ‖S α - M α‖ ≤ 20 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) ∧
  (∑ n ∈ @Finset.filter ℕ (fun n => 4 ≤ n ∧ Even n) (Classical.decPred _) (Finset.Ioc (X / 2) X),
    ‖((∑ j ∈ Finset.Ioo 0 n,
        Real.exp (-(n : ℝ) / (X : ℝ)) *
          ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n - j) : ℝ) : ℂ) -
      intervalIntegral
        (fun α : ℝ =>
          M α ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
        c (c + 1) MeasureTheory.volume‖ ^ 2
    ≤ 1600 * (X : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 3)) := by
  refine ⟨fun X hX n hn => ⟨fourier_inversion_singular_integral hX n hn,
            fun w hw => singular_integral_tail_bound hX n hn hw⟩,
          fun X hX => integral_norm_zKernel_inv_sq hX,
          sum_inv_totient_le,
          sqrt_half_le_totient,
          dirichlet_approx,
          fun X hX => (M_arcs_norm_sq_and_fourier X hX).2,
          fun X hX c => ⟨S_sum_sq_fourier_coeff X hX c, S_sum_parseval_bound X hX c⟩,
          fun X hX hpsi hGRH => ⟨pointwise_S_sub_M_le X hX hGRH,
            lemma1_L2_error_bound X hX hpsi hGRH⟩⟩
