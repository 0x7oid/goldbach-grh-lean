# Explicit Binary Goldbach Exceptional-Set Analytic Engine (Lean 4.36.0)

[Issue #14](https://github.com/nisbenz/goldbach-grh-lean/issues/14) (`B-018`, companion to [Issue #2](https://github.com/nisbenz/goldbach-grh-lean/issues/2) / `B-002`) identified that `lean/WeakGoldbach/BinaryExceptional.lean` (`v4.16.0`) relied on 11 custom axioms, including 6 uninterpreted opaque functions (`R2_total`, `M2_coeff`, `T_trunc`, `U_tail`, `S2_series`, `J_int`) and unproved non-GRH analytic lemmas (`binary_singular_integral_bounds`, `binary_prime_power_bound`, and Lemma 2's divisor averages).

`Goldbach.BinaryExceptionalEngine` ([BinaryExceptionalEngine.lean](../lean/Goldbach/BinaryExceptionalEngine.lean)) replaces the opaque `R2_total` and `J_int` axioms with real Mathlib definitions (`ArithmeticFunction.vonMangoldt`, `Real.exp`, `Real.log`, `Squarefree`, `Nat.divisors`, `Nat.primeFactors`) on Lean `v4.36.0` and proves from scratch — with zero `sorry`, zero `native_decide`, and zero custom axioms — all four components of `proof/binary_goldbach_exceptional_proof.md` Lemmas 2, 3a, 5, 6, and 7:

---

## What Is Proved

1. **Lemma 2 — Unconditional Divisor-Average & Euler-Product Bounds (`lemma2_divisor_averages`):**
   - Harmonic sum bound: `∑_{k=1}^N 1/k ≤ 1 + log N` (`harmonic_le_one_add_log`).
   - Hyperbola divisor-sum bounds: `∑_{m=1}^N τ(m) ≤ N(1 + log N)` (`sum_tau_le`) and `∑_{m=1}^N τ(m)/m ≤ (1 + log N)^2` (`sum_tau_div_le`).
   - Squarefree divisor bijection (`squarefree_divisors_card`) and exact multiplicative convolution (`bFunc_le_conv`): for `b(q) = μ²(q) ∏_{p∣q} 2p/(p-1)` and `g(d) = μ²(d) ∏_{p∣d} 2/(p-1)`, `b(q) ≤ ∑_{d∣q} g(d) τ(q/d)` (with equality for squarefree `q`).
   - Telescoping Euler-product bound (`sum_gFunc_div_le_exp_two`): `∑_{d=1}^N g(d)/d ≤ e^2`.
   - Both headline bounds for all `N ≥ 1`:
     - `B(N) = ∑_{q=1}^N b(q) ≤ e^2 · N · (1 + log N)`,
     - `∑_{q=1}^N b(q)/q ≤ e^2 · (1 + log N)^2`.
2. **Lemma 3a — Unconditional Real Singular Integral Bounds (`lemma3a_singular_integral_bounds`):**
   - For the defined singular integral `J(X, n) = n · exp(-n/X)`, every `X ≥ 1` and `n ∈ (X/2, X]` satisfies `X/(2e) ≤ J(X, n) ≤ X`.
3. **Lemma 5 — Real `vonMangoldt` Prime-Power Subtraction (`lemma5_unconditional_prime_power`, `lemma5_prime_power_bound`):**
   - For the defined exponential-weighted von Mangoldt convolution `R₂(X, n) = ∑_{j=1}^{n-1} exp(-n/X) Λ(j) Λ(n-j)` and strictly-prime sum `R₂_prime(X, n)`, unconditionally for all `1 ≤ X`, `4 ≤ n ≤ X`:
     `|R₂(X, n) - R₂_prime(X, n)| ≤ 2 · log X · (ψ(X) - θ(X))`.
   - Elementary fourth-root margin (`lemma5_numeric_margin`, `u = X^(1/4) > 40000`): `2.85240 √X log X < X/100` for all `X > 4 * 10^18`, discharging `binary_prime_power_bound` directly from Rosser–Schoenfeld `ψ(X) - θ(X) ≤ 1.42620 √X`.
4. **Lemmas 6 & 7 — Assembled Exceptional-Set & Density-1 Theorem (`dyadic_exceptional_bound`, `global_bound_of_dyadic`, `density_one_of_global_bound`):**
   - Wired directly to the real defined `R₂(X, n)` and `J(X, n)` (eliminating `R2_total`, `J_int`, `J_int` bounds, and `binary_prime_power_bound` as axioms): given `BinaryGoldbachUpTo (4 * 10^18)`, Rosser–Schoenfeld `ψ - θ`, and the remaining major-arc/GRH `L²` + tail bounds (Lemmas 1, 3b, 4), proves:
     - `∀ X ≥ 4, E(X) ≤ 2,000,000 · √X · (log X)^3`,
     - `Filter.Tendsto (fun X => E(X) / X) Filter.atTop (nhds 0)`.

---

## Reproduce & Recorded Strict Checker Verdict

1. **Source scan:**
   ```sh
   python3 attack/checker/check.py file attack/lean/Goldbach/BinaryExceptionalEngine.lean
   ```
   Run `b6ea7dbb6b4840f09b503dbdb37f7330`: `ACCEPTED` (exit 0).
2. **Lean `v4.36.0` build:**
   `(cd attack/lean && lake build Goldbach.BinaryExceptionalEngine)` completed in `42.68s`, peak RSS `2.74 GiB`.
3. **Strict kernel replay:**
   ```sh
   python3 attack/checker/strict_check.py \
     attack/lean/Goldbach/BinaryExceptionalEngine.lean \
     attack/audit/B018_BINARY_EXCEPTIONAL_ENGINE.statement \
     --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
     --statement-import Mathlib.NumberTheory.Divisors \
     --statement-import Mathlib.Data.Nat.Squarefree \
     --statement-import Mathlib.Data.Nat.Factorization.Basic \
     --statement-import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
     --statement-import Mathlib.Analysis.Complex.ExponentialBounds
   ```
   Run `bb2c283b75884b7aae863f4892e81160` (`129.13s`, peak RSS `2.93 GiB`) returned:
   ```text
   ACCEPTED (check): Goldbach.BinaryExceptionalEngine; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 133 constants of [Goldbach.BinaryExceptionalEngine]
   ```
   Accepted module SHA-256: `6d0a8b056e30af1bbb67d49951cb6b3ff36246e8bc74025507ef393f5b378285`.
   Desk submission ID: `c61813bd6202428fa128c3ee26ac2695`.
4. **Independent `#print axioms` check:**
   `'Goldbach.BinaryExceptionalEngine' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Honesty Note

- The remaining analytic inputs for a fully unconditional `E(X) ≤ 2,000,000 √X (log X)^3` are: Lemma 1's GRH `L²` arc bound (derivable on `v4.35.0` from `lsernau/grh-lean`), Lemmas 3b & 4's Fourier truncation and singular-series tail bounds (whose Lemma 2 divisor-average foundation is now proved above), Rosser–Schoenfeld `ψ - θ`, and `BinaryGoldbachUpTo (4 * 10^18)`.
- `B-018` remains `open`, and **pointwise Strong (Binary) Goldbach remains open**.
