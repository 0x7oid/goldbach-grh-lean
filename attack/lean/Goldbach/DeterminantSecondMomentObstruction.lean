import Mathlib

/-!
# Wave 62 (Bottleneck B — Issue #9) — Formalization of the `GL₂` Determinant Phase Collapse & Cauchy–Schwarz Self-Defeat Obstruction

Formalizing in Lean 4 the four exact structural obstructions of `B012_W6_GL2_DETERMINANT_STRIKE.md`
on Bottleneck B / `B-012` (previously paper-only with no Lean verdict):

1. **Exact `GL₂` Determinant Kloosterman-Phase Collapse (`determinant_phase_collapse_eq`)**:
   On the reflected-prime determinant `q₂ p₁ - q₁ p₂ = h` with `h = N (q₂ - q₁)` and
   `Nat.Coprime q₁ q₂` (`0 < q₂`):
   - `(q₂ : ℤ) ∣ (h * Nat.gcdA q₁ q₂ + (N : ℤ))`, and therefore
   - for EVERY integer Poisson frequency `k : ℤ`,
     `e(-k * h * gcdA(q₁, q₂) / q₂) = e(k * N / q₂)`.
   The inverse `q₁⁻¹` cancels **identically** out of the direct Poisson phase, proving formally why
   Poisson summation on the `q₂ p₁ - q₁ p₂ = N (q₂ - q₁)` determinant yields no Kloosterman twist
   in `q₁` for a spectral / `GL₂` average to exploit!

2. **Exact Affine Lattice Bijection (`determinant_affine_lattice_iff`)**:
   For ANY `0 < q₁, q₂` with `Nat.Coprime q₁ q₂` and ANY `p₁ < N, p₂ < N`:
   `q₂ * p₁ + N * q₁ = q₁ * p₂ + N * q₂` (i.e., `q₂ p₁ - q₁ p₂ = N (q₂ - q₁)`) holds **if and only
   if** there exists a unique positive integer `r` (`1 ≤ r ≤ (N - 1) / max q₁ q₂`) satisfying
   `p₁ + q₁ * r = N ∧ p₂ + q₂ * r = N`.

3. **Exact Cauchy–Schwarz Second-Moment Self-Defeat Theorem (`cauchy_schwarz_second_moment_self_defeat`)**:
   For ANY finite probability measure `(I, μ)` (`∑ q ∈ I, μ q = 1`, `∀ q ∈ I, 0 ≤ μ q`) and ANY
   nonnegative row statistics `T : ι → ℝ` (`∀ q ∈ I, 0 ≤ T q`) with `s = ∑ q ∈ I, μ q * T q`,
   `m₂ = ∑ q ∈ I, μ q * (T q) ^ 2`, and overshoot `δ = √(∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2)`:
   - **Lower bound:** `s ^ 2 ≤ m₂`;
   - **Upper bound:** `m₂ ≤ 2 * s + √m₂ * δ`;
   - **Exact equivalence at the ceiling (`∀ q ∈ I, T q ≤ 2`):** `s ^ 2 ≤ m₂ ∧ m₂ ≤ 2 * s`, and
     hence **`m₂ < 4 ↔ s < 2`**!
   Proves formally why beating the Cauchy–Schwarz threshold `4` on the second moment is **strictly
   equivalent** to already beating the parity ceiling `2` on the first moment!

4. **Exact Local Second-Moment Singular-Series Square (`local_second_moment_eq_singular_series_sq`)**:
   For EVERY prime `ℓ` (including `ℓ = 2` and `ℓ ∣ N`) and ANY real `k_ℓ`:
   `((ℓ - 1) * k_ℓ ^ 2) / (ℓ ^ 3 * (1 - 1 / ℓ) ^ 5) = (ℓ * k_ℓ / (ℓ - 1) ^ 2) ^ 2`.
-/

open scoped BigOperators

namespace GoldbachWave62

/-- Rational additive character `e(m / Q) = exp(2π i m / Q)`. -/
noncomputable def eFrac (m : ℤ) (Q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / (Q : ℝ) : ℝ))

private lemma eFrac_eq_of_dvd_sub (u v : ℤ) (Q : ℕ) (hQ : 0 < Q)
    (hdvd : (Q : ℤ) ∣ (u - v)) : eFrac u Q = eFrac v Q := by
  obtain ⟨k, hk⟩ := hdvd
  unfold eFrac
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have huv : (u : ℂ) = (v : ℂ) + (Q : ℂ) * (k : ℂ) := by
    exact_mod_cast (show u = v + (Q : ℤ) * k by omega)
  push_cast; rw [huv]; field_simp [hQ0]

/-! ### Theorem 1: Exact `GL₂` Determinant Kloosterman-Phase Collapse -/

/-- **Theorem 1 (Exact `GL₂` Determinant Kloosterman-Phase Collapse)**:
For ALL `q₁, q₂, N : ℕ` with `0 < q₂` and `Nat.Coprime q₁ q₂`, setting `h = (N : ℤ) * (q₂ - q₁)`:
1. `(q₂ : ℤ) ∣ (h * Nat.gcdA q₁ q₂ + (N : ℤ))`;
2. For EVERY integer Poisson frequency `k : ℤ`:
   `eFrac (-k * h * Nat.gcdA q₁ q₂) q₂ = eFrac (k * (N : ℤ)) q₂`!
The modular inverse `q₁⁻¹` vanishes identically from the Poisson phase. -/
theorem determinant_phase_collapse_eq (q₁ q₂ N : ℕ) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    let h : ℤ := (N : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))
    (q₂ : ℤ) ∣ (h * Nat.gcdA q₁ q₂ + (N : ℤ))
    ∧ ∀ k : ℤ, eFrac (-k * h * Nat.gcdA q₁ q₂) q₂ = eFrac (k * (N : ℤ)) q₂ := by
  dsimp only
  set h : ℤ := (N : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))
  have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
    have hg := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop.gcd_eq_one] at hg
    exact_mod_cast hg
  have hdvd : (q₂ : ℤ) ∣ (h * Nat.gcdA q₁ q₂ + (N : ℤ)) := by
    have hrew : h * Nat.gcdA q₁ q₂ + (N : ℤ)
        = (q₂ : ℤ) * ((N : ℤ) * Nat.gcdA q₁ q₂ + (N : ℤ) * Nat.gcdB q₁ q₂) := by
      dsimp only [h]
      linear_combination (N : ℤ) * hbez
    rw [hrew]
    exact dvd_mul_right _ _
  refine ⟨hdvd, fun k => ?_⟩
  refine eFrac_eq_of_dvd_sub _ _ q₂ hq₂ ?_
  have hfac : -k * h * Nat.gcdA q₁ q₂ - k * (N : ℤ)
      = (-k) * (h * Nat.gcdA q₁ q₂ + (N : ℤ)) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_right hdvd (-k)

/-! ### Theorem 2: Exact Affine Lattice Bijection for `q₂ p₁ - q₁ p₂ = N (q₂ - q₁)` -/

/-- **Theorem 2 (Exact Affine Lattice Bijection)**:
For ALL `0 < q₁, q₂` with `Nat.Coprime q₁ q₂` and ALL `0 < p₁ < N`, `0 < p₂ < N`:
`q₂ * p₁ + N * q₁ = q₁ * p₂ + N * q₂` holds **if and only if** there exists a unique `r : ℕ`
satisfying `1 ≤ r ∧ r ≤ (N - 1) / max q₁ q₂ ∧ p₁ + q₁ * r = N ∧ p₂ + q₂ * r = N`. -/
theorem determinant_affine_lattice_iff (q₁ q₂ N p₁ p₂ : ℕ)
    (hq₁ : 0 < q₁) (hcop : Nat.Coprime q₁ q₂)
    (hp₁0 : 0 < p₁) (hp₁ : p₁ < N) (hp₂0 : 0 < p₂) (hp₂ : p₂ < N) :
    q₂ * p₁ + N * q₁ = q₁ * p₂ + N * q₂
      ↔ ∃! r : ℕ, 1 ≤ r ∧ r ≤ (N - 1) / max q₁ q₂ ∧ p₁ + q₁ * r = N ∧ p₂ + q₂ * r = N := by
  constructor
  · intro heq
    have hdiff : q₂ * (N - p₁) = q₁ * (N - p₂) := by
      have h1 : q₂ * p₁ + q₂ * (N - p₁) = N * q₂ := by
        rw [← mul_add, Nat.add_sub_of_le (le_of_lt hp₁), mul_comm]
      have h2 : q₁ * p₂ + q₁ * (N - p₂) = N * q₁ := by
        rw [← mul_add, Nat.add_sub_of_le (le_of_lt hp₂), mul_comm]
      omega
    have hq1_dvd : q₁ ∣ (N - p₁) := by
      have hd : q₁ ∣ q₂ * (N - p₁) := ⟨N - p₂, hdiff⟩
      exact hcop.dvd_of_dvd_mul_left hd
    set r := (N - p₁) / q₁
    have hr1 : q₁ * r = N - p₁ := Nat.mul_div_cancel' hq1_dvd
    have hp1_eq : p₁ + q₁ * r = N := by omega
    have hr2 : q₂ * r = N - p₂ := by
      have hmul : q₁ * (q₂ * r) = q₁ * (N - p₂) := by
        calc q₁ * (q₂ * r) = q₂ * (q₁ * r) := by ring
          _ = q₂ * (N - p₁) := by rw [hr1]
          _ = q₁ * (N - p₂) := hdiff
      exact Nat.eq_of_mul_eq_mul_left hq₁ hmul
    have hp2_eq : p₂ + q₂ * r = N := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · rw [hr0, mul_zero] at hr1; omega
      · exact hrp
    have hmax_pos : 0 < max q₁ q₂ := lt_of_lt_of_le hq₁ (le_max_left q₁ q₂)
    have hr_le : r ≤ (N - 1) / max q₁ q₂ := by
      rw [Nat.le_div_iff_mul_le hmax_pos]
      rcases max_choice q₁ q₂ with hmax | hmax
      · rw [hmax, mul_comm]; omega
      · rw [hmax, mul_comm]; omega
    refine ⟨r, ⟨hr_pos, hr_le, hp1_eq, hp2_eq⟩, ?_⟩
    intro r' ⟨_, _, hp1', _⟩
    have hmul : q₁ * r' = q₁ * r := by omega
    exact Nat.eq_of_mul_eq_mul_left hq₁ hmul
  · rintro ⟨r, ⟨_, _, hp1_eq, hp2_eq⟩, _⟩
    have h1 : q₂ * p₁ + q₂ * (q₁ * r) = N * q₂ := by rw [← mul_add, hp1_eq, mul_comm]
    have h2 : q₁ * p₂ + q₁ * (q₂ * r) = N * q₁ := by rw [← mul_add, hp2_eq, mul_comm]
    have hcomm : q₂ * (q₁ * r) = q₁ * (q₂ * r) := by ring
    omega

/-! ### Theorem 3: Exact Cauchy–Schwarz Second-Moment Self-Defeat Theorem -/

/-- **Theorem 3 (Exact Cauchy–Schwarz Second-Moment Self-Defeat Theorem)**:
For ANY finite probability measure `(I, μ)` (`∑ q ∈ I, μ q = 1`, `∀ q ∈ I, 0 ≤ μ q`) and ANY
nonnegative row statistics `T : ι → ℝ` (`∀ q ∈ I, 0 ≤ T q`), setting
`s = ∑ q ∈ I, μ q * T q`, `m₂ = ∑ q ∈ I, μ q * (T q) ^ 2`, and
`δ = Real.sqrt (∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2)`:
1. `s ^ 2 ≤ m₂` (Cauchy–Schwarz lower bound);
2. `m₂ ≤ 2 * s + Real.sqrt m₂ * δ` (one-sided majorization upper bound);
3. When `∀ q ∈ I, T q ≤ 2` (exact Selberg ceiling `2`): `s ^ 2 ≤ m₂ ∧ m₂ ≤ 2 * s`, and therefore
   **`m₂ < 4 ↔ s < 2`**! -/
theorem cauchy_schwarz_second_moment_self_defeat {ι : Type*} (I : Finset ι)
    (μ T : ι → ℝ) (hμ0 : ∀ q ∈ I, 0 ≤ μ q) (hμ1 : ∑ q ∈ I, μ q = 1)
    (hT0 : ∀ q ∈ I, 0 ≤ T q) :
    let s := ∑ q ∈ I, μ q * T q
    let m₂ := ∑ q ∈ I, μ q * (T q) ^ 2
    let δ := Real.sqrt (∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2)
    s ^ 2 ≤ m₂
    ∧ m₂ ≤ 2 * s + Real.sqrt m₂ * δ
    ∧ ((∀ q ∈ I, T q ≤ 2) → s ^ 2 ≤ m₂ ∧ m₂ ≤ 2 * s ∧ (m₂ < 4 ↔ s < 2)) := by
  dsimp only
  set s := ∑ q ∈ I, μ q * T q
  set m₂ := ∑ q ∈ I, μ q * (T q) ^ 2
  set δ := Real.sqrt (∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2)
  have hm2_nonneg : 0 ≤ m₂ := Finset.sum_nonneg fun q hq => mul_nonneg (hμ0 q hq) (sq_nonneg _)
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun q hq => mul_nonneg (hμ0 q hq) (hT0 q hq)
  -- 1. Cauchy-Schwarz: s^2 ≤ (∑ μ) * m₂ = m₂
  have hlo : s ^ 2 ≤ m₂ := by
    have hrew : s = ∑ q ∈ I, Real.sqrt (μ q) * (Real.sqrt (μ q) * T q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hμ0 q hq)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun q => Real.sqrt (μ q)) (fun q => Real.sqrt (μ q) * T q)
    have hL : ∑ q ∈ I, (Real.sqrt (μ q)) ^ 2 = 1 := by
      calc ∑ q ∈ I, (Real.sqrt (μ q)) ^ 2 = ∑ q ∈ I, μ q :=
            Finset.sum_congr rfl fun q hq => Real.sq_sqrt (hμ0 q hq)
        _ = 1 := hμ1
    have hR : ∑ q ∈ I, (Real.sqrt (μ q) * T q) ^ 2 = m₂ := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [mul_pow, Real.sq_sqrt (hμ0 q hq)]
    rw [← hrew, hL, hR, one_mul] at hcs
    exact hcs
  -- 2. Upper bound: T q ≤ 2 + max 0 (T q - 2) => m₂ ≤ 2 * s + ∑ μ q * T q * max 0 (T q - 2)
  have hhi : m₂ ≤ 2 * s + Real.sqrt m₂ * δ := by
    have hsplit : m₂ ≤ 2 * s + ∑ q ∈ I, μ q * T q * max 0 (T q - 2) := by
      have h2s : 2 * s = ∑ q ∈ I, 2 * (μ q * T q) := Finset.mul_sum _ _ _
      rw [h2s, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q hq => ?_
      have hle : T q ≤ 2 + max 0 (T q - 2) := by
        have := le_max_right (0 : ℝ) (T q - 2); linarith
      have hμT : 0 ≤ μ q * T q := mul_nonneg (hμ0 q hq) (hT0 q hq)
      calc μ q * (T q) ^ 2 = (μ q * T q) * T q := by ring
        _ ≤ (μ q * T q) * (2 + max 0 (T q - 2)) := mul_le_mul_of_nonneg_left hle hμT
        _ = 2 * (μ q * T q) + μ q * T q * max 0 (T q - 2) := by ring
    have hcs_err : ∑ q ∈ I, μ q * T q * max 0 (T q - 2) ≤ Real.sqrt m₂ * δ := by
      have hrew : ∑ q ∈ I, μ q * T q * max 0 (T q - 2)
          = ∑ q ∈ I, (Real.sqrt (μ q) * T q) * (Real.sqrt (μ q) * max 0 (T q - 2)) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hsq := Real.mul_self_sqrt (hμ0 q hq)
        calc μ q * T q * max 0 (T q - 2)
            = (Real.sqrt (μ q) * Real.sqrt (μ q)) * T q * max 0 (T q - 2) := by rw [hsq]
          _ = (Real.sqrt (μ q) * T q) * (Real.sqrt (μ q) * max 0 (T q - 2)) := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun q => Real.sqrt (μ q) * T q) (fun q => Real.sqrt (μ q) * max 0 (T q - 2))
      have hL : ∑ q ∈ I, (Real.sqrt (μ q) * T q) ^ 2 = m₂ := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [mul_pow, Real.sq_sqrt (hμ0 q hq)]
      have hR : ∑ q ∈ I, (Real.sqrt (μ q) * max 0 (T q - 2)) ^ 2
          = ∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [mul_pow, Real.sq_sqrt (hμ0 q hq)]
      rw [← hrew, hL, hR] at hcs
      have hsq_rhs : (Real.sqrt m₂ * δ) ^ 2 = m₂ * ∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm2_nonneg,
            Real.sq_sqrt (Finset.sum_nonneg fun q hq => mul_nonneg (hμ0 q hq) (sq_nonneg _))]
      rw [← hsq_rhs] at hcs
      have hprod_nonneg : 0 ≤ Real.sqrt m₂ * δ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact le_of_sq_le_sq hcs hprod_nonneg
    linarith
  refine ⟨hlo, hhi, ?_⟩
  intro hT2
  have hδ0 : δ = 0 := by
    have hsum0 : ∑ q ∈ I, μ q * (max 0 (T q - 2)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hmax0 : max (0 : ℝ) (T q - 2) = 0 := max_eq_left (by linarith [hT2 q hq])
      rw [hmax0]; ring
    simp [δ, hsum0]
  have hm2_le : m₂ ≤ 2 * s := by rw [hδ0, mul_zero, add_zero] at hhi; exact hhi
  refine ⟨hlo, hm2_le, ?_⟩
  constructor
  · intro hm2_lt
    by_contra hs_ge
    have hs2 : 2 ≤ s := not_lt.mp hs_ge
    nlinarith
  · intro hs_lt
    linarith

/-! ### Theorem 4: Exact Local Second-Moment Singular-Series Square -/

/-- **Theorem 4 (Exact Local Second-Moment Singular-Series Square)**:
For EVERY prime `ℓ` (including `ℓ = 2` and `ℓ ∣ N`) and ANY real `k_ℓ`, the normalized local
second-moment density equals the exact square of the Goldbach singular-series local factor
`s_ℓ = ℓ * k_ℓ / (ℓ - 1) ^ 2`:
`((ℓ - 1) * k_ℓ ^ 2) / (ℓ ^ 3 * (1 - 1 / ℓ) ^ 5) = (ℓ * k_ℓ / (ℓ - 1) ^ 2) ^ 2`. -/
theorem local_second_moment_eq_singular_series_sq (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (k_ℓ : ℝ) :
    (((ℓ : ℝ) - 1) * k_ℓ ^ 2) / ((ℓ : ℝ) ^ 3 * (1 - 1 / (ℓ : ℝ)) ^ 5)
      = ((ℓ : ℝ) * k_ℓ / ((ℓ : ℝ) - 1) ^ 2) ^ 2 := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by linarith
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h1 : 1 - 1 / (ℓ : ℝ) = ((ℓ : ℝ) - 1) / (ℓ : ℝ) := by field_simp [hℓ0]
  rw [h1]
  field_simp [hℓ0, hℓ1]

end GoldbachWave62
