import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Lean

/-!
# Kernel-Checked 2,501-Rung Proth Prime Ladder from `4 * 10^18` to `10^22`

This module formalizes from scratch in Lean 4 (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Proth's Primality Theorem** (`proth_prime`): if `p = k * 2 ^ m + 1` with
   `1 ≤ m`, `0 < k < 2 ^ m`, and `a ^ (k * 2 ^ (m - 1)) % p = p - 1`, then `Nat.Prime p`.
2. **Sound two-stage binary modular exponentiation** (`powModBits` + `sqModIter`):
   computes `a ^ (k * 2 ^ 39) % p` in 73 GMP bigint multiplications via structural
   recursion on fuel (`34` bits for `k < 2 ^ 34` plus `39` modular squarings).
3. **Chunked kernel verification of 2,501 Proth primes** spanning `4 * 10^18` to `10^22`
   with every consecutive gap at most `4 * 10^18 - 4`. Witnesses `(δ, a)` are computed
   during elaboration and packed in base `16384`; each leaf block is verified
   independently inside Lean's kernel via `mkAuxTheorem` and joined in a balanced tree.
4. **Prime-ladder gluing** (`Goldbach.ProthLadder1e22`): combines any proof of
   `BinaryGoldbachUpTo (4 * 10^18)` with the 2,501-rung ladder to prove ternary
   Goldbach for every odd `5 < n ≤ 10^22`.
-/

namespace Goldbach.ProthLadder

/-! ### 1. Proth's Primality Theorem -/

private theorem pow_two_dvd_of_dvd_mul_not_dvd_half {d k m : Nat} (hm : 1 ≤ m)
    (hdvd : d ∣ k * 2 ^ m) (hnot : ¬ d ∣ k * 2 ^ (m - 1)) : 2 ^ m ∣ d := by
  obtain ⟨t, ht⟩ := hdvd
  have hodd : ¬ 2 ∣ t := by
    intro h2t
    obtain ⟨t', rfl⟩ := h2t
    apply hnot
    refine ⟨t', ?_⟩
    have hm_eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
    have hmul : k * 2 ^ (m - 1) * 2 = d * t' * 2 := by
      calc
        k * 2 ^ (m - 1) * 2 = k * (2 ^ (m - 1) * 2) := by rw [Nat.mul_assoc]
        _ = k * 2 ^ m := by rw [← hm_eq]
        _ = d * (2 * t') := ht
        _ = d * t' * 2 := by rw [Nat.mul_comm 2 t', ← Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
  have hcop : Nat.Coprime (2 ^ m) t := by
    apply Nat.Coprime.pow_left
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr hodd
  have h2m_dvd : 2 ^ m ∣ t * d := by
    rw [Nat.mul_comm, ← ht]
    exact Nat.dvd_mul_left (2 ^ m) k
  exact hcop.dvd_of_dvd_mul_left h2m_dvd

private theorem proth_prime {k m a : Nat} (hm : 1 ≤ m) (hk0 : 0 < k) (hkm : k < 2 ^ m)
    (hwit : a ^ (k * 2 ^ (m - 1)) % (k * 2 ^ m + 1) = k * 2 ^ m) :
    Nat.Prime (k * 2 ^ m + 1) := by
  set p := k * 2 ^ m + 1 with hp_def
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hp_ge3 : 3 ≤ p := by
    have : 2 ≤ k * 2 ^ m := by
      calc
        2 = 1 * 2 := by decide
        _ ≤ k * 2 ^ m := Nat.mul_le_mul hk0 h2m_ge2
    omega
  by_contra hnotprime
  set q := p.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega : p ≠ 1)
  have hq_dvd_p : q ∣ p := Nat.minFac_dvd p
  have hq_sq_le : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega : 0 < p) hnotprime
  have h2_dvd_2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega : m ≠ 0)
  have hp_odd : ¬ 2 ∣ p := by
    intro h2p
    have h2_mul : 2 ∣ k * 2 ^ m := dvd_mul_of_dvd_right h2_dvd_2m k
    have h2_one : 2 ∣ 1 := (Nat.dvd_add_right h2_mul).mp h2p
    omega
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    rw [hq2] at hq_dvd_p
    exact hp_odd hq_dvd_p
  have hq_gt_two : 2 < q := by
    have := hq_prime.two_le
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  -- Reduce the witness congruence modulo q in the field ZMod q.
  have hp_dvd_succ : p ∣ a ^ (k * 2 ^ (m - 1)) + 1 := by
    have hdiv := Nat.div_add_mod (a ^ (k * 2 ^ (m - 1))) p
    rw [hwit] at hdiv
    refine ⟨a ^ (k * 2 ^ (m - 1)) / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq_dvd_succ : q ∣ a ^ (k * 2 ^ (m - 1)) + 1 := dvd_trans hq_dvd_p hp_dvd_succ
  set x : ZMod q := (a : ZMod q)
  have hcast_zero : (x ^ (k * 2 ^ (m - 1)) + 1 : ZMod q) = 0 := by
    have h0 : ((a ^ (k * 2 ^ (m - 1)) + 1 : Nat) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_succ
    simpa [x] using h0
  have hx_half : x ^ (k * 2 ^ (m - 1)) = -1 := eq_neg_of_add_eq_zero_left hcast_zero
  have hm_eq : k * 2 ^ m = k * 2 ^ (m - 1) * 2 := by
    rw [Nat.mul_assoc, ← Nat.pow_succ]
    congr 2
    omega
  have hx_full : x ^ (k * 2 ^ m) = 1 := by
    rw [hm_eq, pow_mul, hx_half]
    norm_num
  have hneg_one_ne_one : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2z : ((2 : Nat) : ZMod q) = 0 := by
      have h11 : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = (-1 : ZMod q) + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using h11
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hq_le_2 : q ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hq_dvd_2
    omega
  have hx_half_ne_one : x ^ (k * 2 ^ (m - 1)) ≠ 1 := by
    rw [hx_half]
    exact hneg_one_ne_one
  have hx_ne_zero : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by positivity : k * 2 ^ m ≠ 0)] at hx_full
    exact zero_ne_one hx_full
  -- Compute the multiplicative order of x in ZMod q.
  have hd_dvd_full : orderOf x ∣ k * 2 ^ m := orderOf_dvd_of_pow_eq_one hx_full
  have hd_not_half : ¬ orderOf x ∣ k * 2 ^ (m - 1) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hx_half_ne_one
  have h2m_dvd_d : 2 ^ m ∣ orderOf x :=
    pow_two_dvd_of_dvd_mul_not_dvd_half hm hd_dvd_full hd_not_half
  have hx_flt : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne_zero
  have hd_dvd_q1 : orderOf x ∣ q - 1 := orderOf_dvd_of_pow_eq_one hx_flt
  have h2m_dvd_q1 : 2 ^ m ∣ q - 1 := dvd_trans h2m_dvd_d hd_dvd_q1
  have h2m_le_q1 : 2 ^ m ≤ q - 1 := Nat.le_of_dvd (by omega : 0 < q - 1) h2m_dvd_q1
  have h2m_lt_q : 2 ^ m < q := by omega
  -- Contradiction: p = k * 2^m + 1 ≤ (2^m - 1) * 2^m + 1 < (2^m)^2 < q^2 ≤ p.
  have hp_lt_sq : p < (2 ^ m) ^ 2 := by
    have hk_le : k ≤ 2 ^ m - 1 := by omega
    have hmul : k * 2 ^ m ≤ (2 ^ m - 1) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hk_le
    have hsub : (2 ^ m - 1) * 2 ^ m + 2 ^ m = (2 ^ m) ^ 2 := by
      rw [sq, ← Nat.succ_mul]
      congr 1
      omega
    omega
  have hsq_lt : (2 ^ m) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left h2m_lt_q (by decide : 2 ≠ 0)
  omega

/-! ### 2. Sound Two-Stage Binary Modular Exponentiation -/

private def sqModIter : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | n + 1, x, m => sqModIter n ((x * x) % m) m

private theorem sqModIter_eq (n x m : Nat) :
    sqModIter n x m % m = x ^ (2 ^ n) % m := by
  induction n generalizing x with
  | zero => simp [sqModIter]
  | succ n ih =>
    simp only [sqModIter, ih]
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
    rw [show x * x = x ^ 2 by rw [sq], ← pow_mul, Nat.pow_succ']

private def powModBits : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    let acc' := if exp % 2 = 1 then (acc * base) % m else acc
    powModBits fuel ((base * base) % m) (exp / 2) m acc'

private theorem powModBits_eq (fuel base exp m acc : Nat) (h : exp < 2 ^ fuel) :
    powModBits fuel base exp m acc % m = (acc * base ^ exp) % m := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp : exp = 0 := by
      simp only [pow_zero] at h
      omega
    subst hexp
    simp [powModBits]
  | succ fuel ih =>
    have hhalf : exp / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at h
      omega
    simp only [powModBits]
    rw [ih ((base * base) % m) (exp / 2) _ hhalf]
    have hpow : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, show base * base = base ^ 2 by rw [sq],
          ← pow_mul]
    split_ifs with hbit
    · have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
      calc
        ((acc * base) % m * ((base * base) % m) ^ (exp / 2)) % m
            = (((acc * base) % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((acc * base) % m * (base ^ (2 * (exp / 2)) % m)) % m := by rw [hpow]
        _ = (acc * base * base ^ (2 * (exp / 2))) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (acc * (base ^ (2 * (exp / 2)) * base)) % m := by
              congr 1; ring
        _ = (acc * base ^ (2 * (exp / 2) + 1)) % m := by rw [← pow_succ]
        _ = (acc * base ^ exp) % m := by rw [← hexp_eq]
    · have hexp_eq : exp = 2 * (exp / 2) := by omega
      calc
        (acc * ((base * base) % m) ^ (exp / 2)) % m
            = ((acc % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := by rw [Nat.mul_mod]
        _ = ((acc % m) * (base ^ (2 * (exp / 2)) % m)) % m := by rw [hpow]
        _ = (acc * base ^ (2 * (exp / 2))) % m := by rw [← Nat.mul_mod]
        _ = (acc * base ^ exp) % m := by rw [← hexp_eq]

private abbrev M_EXP : Nat := 40
private abbrev TWO_M : Nat := 1099511627776 -- 2 ^ 40
private abbrev B_MAX : Nat := 4000000000000000000 -- 4 * 10 ^ 18
private abbrev STEP_MAX : Nat := 3999999999999999996 -- 4 * 10 ^ 18 - 4
private abbrev K0 : Nat := 3637000
private abbrev K_STEP : Nat := 3637500

private theorem two_m_eq : TWO_M = 2 ^ M_EXP := by decide

private def prothCheck (k a : Nat) : Bool :=
  let p := k * TWO_M + 1
  let r0 := powModBits 34 (a % p) k p 1
  let r := sqModIter 39 r0 p
  decide (0 < k ∧ k < 17179869184 ∧ r % p = k * TWO_M)

private theorem prothCheck_sound {k a : Nat} (h : prothCheck k a = true) :
    Nat.Prime (k * TWO_M + 1) ∧ Odd (k * TWO_M + 1) := by
  unfold prothCheck at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hk0, hk34, hr⟩ := h
  set p := k * TWO_M + 1
  have hk_lt_pow34 : k < 2 ^ 34 := by
    have : (17179869184 : Nat) = 2 ^ 34 := by decide
    omega
  have hk_lt_pow40 : k < 2 ^ M_EXP := by
    have : (17179869184 : Nat) < 2 ^ M_EXP := by decide
    omega
  have hr_eq : sqModIter 39 (powModBits 34 (a % p) k p 1) p % p = a ^ (k * 2 ^ 39) % p := by
    rw [sqModIter_eq, Nat.pow_mod, powModBits_eq 34 (a % p) k p 1 hk_lt_pow34]
    rw [one_mul, ← Nat.pow_mod, ← pow_mul, ← Nat.pow_mod]
  rw [hr_eq, two_m_eq] at hr
  have hprime : Nat.Prime (k * 2 ^ M_EXP + 1) :=
    proth_prime (by decide : 1 ≤ M_EXP) hk0 hk_lt_pow40 hr
  rw [← two_m_eq] at hprime
  refine ⟨hprime, ⟨k * 549755813888, ?_⟩⟩
  dsimp only [p, TWO_M]
  omega

/-! ### 3. Covered Intervals and Chunked Chain Verification -/

/-- Every integer `x ∈ [pLo, pHi]` has an odd prime `p` with `p ≤ x` and `x - p ≤ 4 * 10^18 - 4`. -/
private def Covered (pLo pHi : Nat) : Prop :=
  ∀ x : Nat, pLo ≤ x → x ≤ pHi →
    ∃ p : Nat, Nat.Prime p ∧ Odd p ∧ p ≤ x ∧ x - p ≤ STEP_MAX

private theorem covered_self {p : Nat} (hp : Nat.Prime p) (hodd : Odd p) : Covered p p := by
  intro x hlo hhi
  exact ⟨p, hp, hodd, hlo, by omega⟩

private theorem covered_step {p q : Nat} (hp : Nat.Prime p) (hoddP : Odd p)
    (hq : Nat.Prime q) (hoddQ : Odd q) (hle : p ≤ q) (hgap : q - p ≤ STEP_MAX) :
    Covered p q := by
  intro x hlo hhi
  by_cases hxq : x = q
  · rw [hxq]
    exact ⟨q, hq, hoddQ, le_refl _, by omega⟩
  · exact ⟨p, hp, hoddP, hlo, by omega⟩

private theorem covered_trans {a b c : Nat} (h1 : Covered a b) (h2 : Covered b c) :
    Covered a c := by
  intro x hax hxc
  by_cases hxb : x ≤ b
  · exact h1 x hax hxb
  · exact h2 x (by omega) hxc

private def checkChain : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, pPrev, pEnd, _ => decide (pPrev = pEnd)
  | len + 1, idx, pPrev, pEnd, digits =>
    let code := digits % 16384
    let δ := code % 256
    let a := code / 256
    let k := K0 + idx * K_STEP + δ
    let p := k * TWO_M + 1
    decide (pPrev ≤ p ∧ p - pPrev ≤ STEP_MAX) &&
      prothCheck k a &&
      checkChain len (idx + 1) p pEnd (digits / 16384)

private theorem checkChain_sound {len idx pPrev pEnd digits : Nat}
    (hpPrev : Nat.Prime pPrev) (hoddPrev : Odd pPrev)
    (hok : checkChain len idx pPrev pEnd digits = true) :
    Covered pPrev pEnd := by
  induction len generalizing idx pPrev digits with
  | zero =>
    simp only [checkChain, decide_eq_true_eq] at hok
    subst hok
    exact covered_self hpPrev hoddPrev
  | succ len ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hle, hgap⟩, hproth⟩, hrest⟩ := hok
    obtain ⟨hpNext, hoddNext⟩ := prothCheck_sound hproth
    have hstep := covered_step hpPrev hoddPrev hpNext hoddNext hle hgap
    have htail := ih hpNext hoddNext hrest
    exact covered_trans hstep htail

private theorem leaf (startIdx len kStart aStart pEnd digits : Nat)
    (hStart : prothCheck kStart aStart = true)
    (hChain : checkChain len (startIdx + 1) (kStart * TWO_M + 1) pEnd digits = true) :
    Covered (kStart * TWO_M + 1) pEnd := by
  obtain ⟨hpStart, hoddStart⟩ := prothCheck_sound hStart
  exact checkChain_sound hpStart hoddStart hChain

/-! ### 4. Elaboration-Time Proth Ladder Generator (2,501 Rungs, `4 * 10^18` to `10^22`) -/

private def smallOddPrimes : Array Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].toArray

private def witnessCandidates : Array Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].toArray

private def findRung (idx : Nat) : Nat × Nat := Id.run do
  let kBase := K0 + idx * K_STEP
  for δ in [0:256] do
    let k := kBase + δ
    let p := k * TWO_M + 1
    let mut divSmall := false
    for q in smallOddPrimes do
      if p % q == 0 then
        divSmall := true
        break
    if divSmall then
      continue
    for a in witnessCandidates do
      let r0 := powModBits 34 (a % p) k p 1
      let r := sqModIter 39 r0 p % p
      if r == p - 1 then
        return (δ, a)
      if r != 1 then
        break
  return (0, 2)

private def computeAllRungs (count : Nat) : Array (Nat × Nat) := Id.run do
  let mut arr := Array.mkEmpty count
  for i in [0:count] do
    arr := arr.push (findRung i)
  return arr

-- Pack rungs (lo+1 .. hi) backwards so idx = lo+1 is extracted first by (% 16384).
private def packChain (rungs : Array (Nat × Nat)) (lo hi : Nat) : Nat := Id.run do
  let mut digits := 0
  let len := hi - lo
  for j in [0:len] do
    let idx := hi - j
    let (δ, a) := rungs[idx]!
    let code := δ + 256 * a
    digits := 16384 * digits + code
  return digits

private def rungPrime (rungs : Array (Nat × Nat)) (idx : Nat) : Nat :=
  let (δ, _) := rungs[idx]!
  (K0 + idx * K_STEP + δ) * TWO_M + 1

open Lean Meta

private meta partial def certifyLadder (rungs : Array (Nat × Nat)) (lo hi : Nat) : MetaM Expr := do
  let pLo := rungPrime rungs lo
  let pHi := rungPrime rungs hi
  if hi - lo ≤ 32 then
    let (δStart, aStart) := rungs[lo]!
    let kStart := K0 + lo * K_STEP + δStart
    let digits := packChain rungs lo hi
    let ok1 ← mkEqRefl (mkConst ``Bool.true)
    let ok2 ← mkEqRefl (mkConst ``Bool.true)
    let args : Array Expr :=
      [mkNatLit lo, mkNatLit (hi - lo), mkNatLit kStart, mkNatLit aStart,
       mkNatLit pHi, mkNatLit digits, ok1, ok2].toArray
    let proof := mkAppN (mkConst ``leaf) args
    return ← mkAuxTheorem (mkApp2 (mkConst ``Covered) (mkNatLit pLo) (mkNatLit pHi)) proof
  let mid := (lo + hi) / 2
  let pMid := rungPrime rungs mid
  let left ← certifyLadder rungs lo mid
  let right ← certifyLadder rungs mid hi
  let args : Array Expr := [mkNatLit pLo, mkNatLit pMid, mkNatLit pHi, left, right].toArray
  return mkAppN (mkConst ``covered_trans) args

/-! ### 5. Gluing the Kernel-Checked Ladder to Ternary Goldbach up to `10^22` -/

private theorem weak_of_binary_and_covered {pLo pHi : Nat}
    (hcov : Covered pLo pHi)
    (hLo : pLo ≤ STEP_MAX)
    (hHi : 10 ^ 22 - 4 ≤ pHi)
    (hBG : ∀ n : Nat, 2 < n → n ≤ 4 * 10 ^ 18 → Even n →
      ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) :
    ∀ n : Nat, 5 < n → n ≤ 10 ^ 22 → Odd n →
      ∃ p q r : Nat, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  unfold STEP_MAX at hLo
  intro n h5 hle hodd
  by_cases hsmall : n ≤ B_MAX + 3
  · unfold B_MAX at hsmall
    have h2 : 2 < n - 3 := by omega
    have hB : n - 3 ≤ 4 * 10 ^ 18 := by omega
    have heven : Even (n - 3) := by
      rcases hodd with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    obtain ⟨q, r, hq, hr, hqr⟩ := hBG (n - 3) h2 hB heven
    exact ⟨3, q, r, by decide, hq, hr, by omega⟩
  · unfold B_MAX at hsmall
    have hxLo : pLo ≤ n - 4 := by omega
    have hxHi : n - 4 ≤ pHi := by omega
    obtain ⟨p, hp, hoddP, hpx, hgap⟩ := hcov (n - 4) hxLo hxHi
    unfold STEP_MAX at hgap
    have h2 : 2 < n - p := by omega
    have hB : n - p ≤ 4 * 10 ^ 18 := by omega
    have heven : Even (n - p) := by
      rcases hodd with ⟨t, rfl⟩
      rcases hoddP with ⟨s, rfl⟩
      exact ⟨t - s, by omega⟩
    obtain ⟨q, r, hq, hr, hqr⟩ := hBG (n - p) h2 hB heven
    exact ⟨p, q, r, hp, hq, hr, by omega⟩

end Goldbach.ProthLadder

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
open Goldbach.ProthLadder in
/-- Kernel-checked 2,501-rung Proth prime ladder from `4 * 10^18` to `10^22`,
reducing ternary Goldbach up to `10^22` to binary Goldbach up to `4 * 10^18`. -/
theorem Goldbach.ProthLadder1e22 :
    (∀ n : Nat, 2 < n → n ≤ 4 * 10 ^ 18 → Even n →
      ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
    ∀ n : Nat, 5 < n → n ≤ 10 ^ 22 → Odd n →
      ∃ p q r : Nat, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  have hcov : Covered 3998949078988750849 10002682830659663167489 := by_elab
    let rungs := computeAllRungs 2501
    return ← certifyLadder rungs 0 2500
  exact weak_of_binary_and_covered hcov (by decide) (by decide)
