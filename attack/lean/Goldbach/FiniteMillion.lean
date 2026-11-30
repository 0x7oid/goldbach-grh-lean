import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Lean.Elab.Tactic

/- The sieve proposes one small prime for each even number and packs the
witnesses in base 1024. The kernel checks both summands independently. For
n above 1000, coprimality with 1000! rules out every possible prime divisor
up to the square root of n throughout the stated range. -/

namespace Goldbach.FiniteCertificate

private theorem prime_of_gcd {n root : Nat}
    (cop : Nat.gcd n root.factorial = 1) (hn : 2 ≤ n)
    (hs : n.sqrt ≤ root) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hds hdn
  have small := Nat.dvd_gcd hdn
    (Nat.dvd_factorial (by omega : 0 < d) (hds.trans hs))
  rw [cop, Nat.dvd_one] at small
  omega

-- Both constants reduce to single numerals during each block check.
private def smallPrimes : Nat := by_elab
  let mask := (List.range 32).foldl (fun acc p =>
    if Nat.Prime p then acc + 2^p else acc) 0
  return Lean.mkNatLit mask

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem smallPrimes_sound :
    ∀ k : Fin 32, smallPrimes.testBit k.val = true → Nat.Prime k.val := by
  decide +kernel

private def factorialBound : Nat := by_elab return Lean.mkNatLit (Nat.factorial 1000)

private theorem factorialBound_eq : factorialBound = Nat.factorial 1000 := by decide +kernel

private def primeMark (n : Nat) : Bool :=
  if n ≤ 31 then smallPrimes.testBit n
  else if n ≤ 1000 then decide (Nat.gcd n (Nat.factorial 31) = 1)
  else decide (n ≤ 1000000 ∧ Nat.gcd n factorialBound = 1)

private theorem primeMark_sound {n : Nat} (h : primeMark n = true) : Nat.Prime n := by
  unfold primeMark at h
  split at h
  · exact smallPrimes_sound ⟨n, by omega⟩ h
  · split at h
    · apply prime_of_gcd (of_decide_eq_true h) (by omega)
      exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))
    · obtain ⟨bound, cop⟩ := of_decide_eq_true h
      rw [factorialBound_eq] at cop
      apply prime_of_gcd cop (by omega)
      exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))

private def checkBlock : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | len+1, n, digits =>
    let p := digits % 1024
    decide (p ≤ n) && primeMark p && primeMark (n-p) &&
      checkBlock len (n+2) (digits/1024)

private def Pair (n : Nat) := ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

private theorem block_sound {n len digits : Nat}
    (ok : checkBlock len n digits = true) :
    ∀ i < len, Pair (n+2*i) := by
  induction len generalizing n digits with
  | zero => omega
  | succ len ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro i hi
    cases i with
    | zero =>
      exact ⟨_, _, primeMark_sound ok.1.1.2, primeMark_sound ok.1.2, by omega⟩
    | succ i =>
      have t := ih ok.2 i (by omega)
      exact (show n+2+2*i = n+2*(i+1) by omega) ▸ t

-- The half-open interval indexes the even numbers 4 + 2*i.
private def Span (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Pair (4+2*i)

private theorem leaf (lo hi digits : Nat)
    (ok : checkBlock (hi-lo) (4+2*lo) digits = true) : Span lo hi := by
  intro i hlo hhi
  have t := block_sound ok (i-lo) (by omega)
  exact (show 4+2*lo+2*(i-lo) = 4+2*i by omega) ▸ t

private theorem join (lo mid hi : Nat) (a : Span lo mid) (b : Span mid hi) : Span lo hi := by
  intro i hlo hhi
  by_cases hmid : i < mid
  · exact a i hlo hmid
  · exact b i (by omega) hhi

private def sieve (limit : Nat) : Array Bool := Id.run do
  let mut table := (Array.replicate (limit+1) true).set! 0 false |>.set! 1 false
  for p in [2:limit.sqrt+1] do
    if table[p]! then
      for k in [p:limit/p+1] do
        table := table.set! (p*k) false
  return table

-- Pack backwards so the smallest even number is checked first.
private def packWitnesses (table : Array Bool) (lo hi : Nat) : Nat := Id.run do
  let mut digits := 0
  for j in [0:hi-lo] do
    let n := 4+2*(hi-1-j)
    let mut p := 2
    while p ≤ n/2 && !(table[p]! && table[n-p]!) do
      p := p+1
    digits := 1024*digits+p
  return digits

open Lean Meta

-- Build a balanced proof, giving each block its own kernel-checked declaration.
private meta partial def certify (table : Array Bool) (lo hi : Nat) : MetaM Expr := do
  let a := mkNatLit lo
  let b := mkNatLit hi
  if hi-lo ≤ 256 then
    let digits := packWitnesses table lo hi
    let ok ← mkEqRefl (mkConst ``Bool.true)
    let proof := mkAppN (mkConst ``leaf) #[a, b, mkNatLit digits, ok]
    return ← mkAuxTheorem (mkApp2 (mkConst ``Span) a b) proof
  let mid := (lo+hi)/2
  let left ← certify table lo mid
  let right ← certify table mid hi
  return mkAppN (mkConst ``join) #[a, mkNatLit mid, b, left, right]

end Goldbach.FiniteCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
open Goldbach.FiniteCertificate in
theorem Goldbach.FiniteMillion :
    ∀ n : Nat, 2 < n → n ≤ 1000000 → Even n →
      ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  have allPairs : Span 0 499999 := by_elab return ← certify (sieve 1000000) 0 499999
  intro n hn hbound heven
  obtain ⟨k, rfl⟩ := heven
  have t := allPairs (k-2) (Nat.zero_le _) (by omega)
  have e : 4+2*(k-2) = k+k := by omega
  exact e ▸ t
