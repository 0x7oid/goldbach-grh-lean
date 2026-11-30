# Kernel-Checked 2,501-Rung Proth Prime Ladder (`4 × 10¹⁸ → 10²²`)

[Issue #15](https://github.com/nisbenz/goldbach-grh-lean/issues/15) (`B-019`, milestone M1, companion to [Issue #6](https://github.com/nisbenz/goldbach-grh-lean/issues/6) / `B-007`) tracks independent finite-range verification and replacing the external prime-ladder axiom `certified_prime_ladder_1e22` in `lean/WeakGoldbach/Main.lean`.

`Goldbach.ProthLadder1e22` ([ProthLadder1e22.lean](../lean/Goldbach/ProthLadder1e22.lean)) proves from scratch in Lean `v4.36.0` (zero `sorry`, zero `native_decide`, standard axioms `[propext, Quot.sound, Classical.choice]` only) that **binary Goldbach up to `4 × 10¹⁸` implies ternary (weak) Goldbach for every odd `5 < n ≤ 10²²`**:

```lean
(∀ n : Nat, 2 < n → n ≤ 4 * 10 ^ 18 → Even n →
  ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
∀ n : Nat, 5 < n → n ≤ 10 ^ 22 → Odd n →
  ∃ p q r : Nat, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r
```

Together with `GoldbachAttack.WeakGoldbachFrom (10 ^ 22)` (matching `N0 = 10^22` in `lean/WeakGoldbach/Analytic.lean`), this completely eliminates the prime-ladder axiom (`certified_prime_ladder_1e22`) on Lean `v4.36.0` without depending on external Python Pratt certificates (`verify/ladder_certs.json.gz`) or external repositories.

---

## Architecture

1. **Proth's Primality Theorem (`proth_prime`):** Proved directly from Mathlib (`ZMod.pow_card_sub_one_eq_one`, `orderOf_dvd_of_pow_eq_one`, `Nat.minFac_sq_le_self`). For any `p = k * 2^m + 1` with `1 ≤ m`, `0 < k < 2^m`, and `a^(k * 2^(m-1)) % p = p - 1`, every prime factor `q ∣ p` satisfies `2^m ∣ orderOf (a : ZMod q) ∣ q - 1`, forcing `q > 2^m > √p` and hence `Nat.Prime p`.
2. **Sound two-stage binary modular exponentiation (`powModBits` + `sqModIter`):** With fixed `m = 40` (`2^40 = 1,099,511,627,776`) and `k < 2^34 < 2^40`, `a^(k * 2^39) % p` is computed in 34 bit-steps (`powModBits 34`) followed by 39 modular squarings (`sqModIter 39`) — 73 GMP bigint multiplications per rung via pure structural recursion, with full inductive soundness proofs (`powModBits_eq`, `sqModIter_eq`, `prothCheck_sound`).
3. **2,501 certified 23-digit Proth rungs (`K0 = 3,637,000`, `K_STEP = 3,637,500`, `i = 0 .. 2500`):**
   - `p_0 = 3,998,949,078,988,750,849 ≤ 4 * 10^18 - 4`
   - `p_2500 = 10,002,682,830,659,663,167,489 ≥ 10^22 - 4`
   - Maximum consecutive gap: `3,999,635,174,244,483,072 ≤ 4 * 10^18 - 4` (safety margin `364,825,755,516,924`)
   - Maximum offset `δ_i = 206 < 256`; maximum witness `a_i = 43 < 64`.
4. **Chunked kernel verification:** Elaboration computes the `(δ_i, a_i)` witnesses and packs consecutive chains of at most 32 rungs in base `16384`. Each leaf block is certified independently inside Lean's kernel via `mkAuxTheorem` + `Eq.refl true`, and leaves are combined in a balanced binary tree via `covered_trans` to yield `Covered p_0 p_2500`.
5. **Gluing (`weak_of_binary_and_covered`):** Odd `5 < n ≤ 4 * 10^18 + 3` writes `n = 3 + q + r`; odd `4 * 10^18 + 3 < n ≤ 10^22` picks a ladder prime `p ≤ n - 4` with `n - p ≤ 4 * 10^18` and writes `n = p + q + r`.

---

## Independent Numerical Cross-Check

```sh
python3 attack/src/verify_proth_ladder_1e22.py
```

Output (`1.723s`):
```text
VERIFIED 2501 Proth rungs in 1.723s
  p_0      = 3998949078988750849 (<= B - 4 = 3999999999999999996)
  p_2500   = 10002682830659663167489 (>= N0 - 4 = 9999999999999999999996)
  max_gap  = 3999635174244483072 (<= B - 4 = 3999999999999999996, margin = 364825755516924)
  max_delta = 206 (< 478)
  max_a     = 43
```

---

## Reproduce & Recorded Strict Checker Verdict

1. **Source scan:**
   ```sh
   python3 attack/checker/check.py file attack/lean/Goldbach/ProthLadder1e22.lean
   ```
   Run `8bbc68ab57974aba9661eacd9cc1542c`: `ACCEPTED` (exit 0).
2. **Lean `v4.36.0` build:**
   `(cd attack/lean && lake build Goldbach.ProthLadder1e22)` completed in `68.34s`, peak RSS `2.72 GiB`.
3. **Strict kernel replay:**
   ```sh
   python3 attack/checker/strict_check.py \
     attack/lean/Goldbach/ProthLadder1e22.lean \
     attack/audit/B019_PROTH_LADDER_1E22.statement \
     --statement-import Init \
     --statement-import Lean \
     --statement-import Mathlib.Data.Nat.Prime.Basic \
     --statement-import Mathlib.FieldTheory.Finite.Basic
   ```
   Run `a3b6ee109c454ffbaa2311f98a64d16a` (`147.02s`, peak RSS `3.00 GiB`) returned:
   ```text
   ACCEPTED (check): Goldbach.ProthLadder1e22; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 214 constants of [Goldbach.ProthLadder1e22]
   ```
   Accepted module SHA-256: `d3d6bba10bbd2b917accd95743a5046dbd4c497e8ed731df1aaa73d862ca01a1`.
   Desk submission ID: `0277cc8016bb4020abed2bd701114f47`.
4. **Independent `Goldbach.Basic` assembly & axiom check:**
   ```sh
   (cd attack/lean && lake env lean --stdin <<'LEAN'
   import Goldbach.ProthLadder1e22
   import Goldbach.Basic
   example :
       GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) →
       GoldbachAttack.WeakGoldbachFrom (10 ^ 22) →
       GoldbachAttack.WeakGoldbach := by
     intro hBG hFrom n h5 hodd
     by_cases hle : n ≤ 10 ^ 22
     · exact Goldbach.ProthLadder1e22 hBG n h5 hle hodd
     · exact hFrom n (by omega) hodd
   #print axioms Goldbach.ProthLadder1e22
   LEAN
   )
   ```
   Exited 0 and reported:
   ```text
   'Goldbach.ProthLadder1e22' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

## Honesty Note

- The finite binary range up to `4 × 10¹⁸` remains an explicit hypothesis (`BinaryGoldbachUpTo (4 * 10 ^ 18)`); our own kernel-checked finite binary range is `1,000,000` (`GB-FINITE-1000000`).
- `B-019` and `B-007` therefore remain `open`, and **pointwise Strong (Binary) Goldbach remains open**.
