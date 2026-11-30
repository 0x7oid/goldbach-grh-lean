# Binary Goldbach Singular Series, Ramanujan Sums & Truncation/Tail Bounds (Lean 4.36.0)

[Issue #14](https://github.com/nisbenz/goldbach-grh-lean/issues/14) (`B-018`, companion to [Issue #2](https://github.com/nisbenz/goldbach-grh-lean/issues/2) / `B-002`) tracks discharging the unproved analytic axioms in `lean/WeakGoldbach/BinaryExceptional.lean` (`v4.16.0`). Following [Goldbach.BinaryExceptionalEngine](B018_BINARY_EXCEPTIONAL_ENGINE.md) (which discharged Lemmas 2, 3a, 5, 6, and 7 of `proof/binary_goldbach_exceptional_proof.md` on real `vonMangoldt` and `J(X, n) = n exp(-n/X)`), `Goldbach.BinarySingularSeriesAndTails` ([BinarySingularSeriesAndTails.lean](../lean/Goldbach/BinarySingularSeriesAndTails.lean), 2,361 lines) replaces the opaque singular-series and Ramanujan-sum axioms (`S2_series`, `T_trunc`, `U_tail`, `binary_singular_series_bounds`) with real complex-exponential Ramanujan sums and proves from scratch — unconditionally, with zero `sorry`, zero `native_decide`, and zero custom axioms — all four remaining unconditional analytic lemmas (**Lemmas 2a, 3b, 4a, and 4b** of `proof/binary_goldbach_exceptional_proof.md`):

---

## What Is Proved

1. **Lemma 2a — Exact Complex Ramanujan Sums & Dyadic `|a_q(n)|` Average (`lemma2a_sum_abs_aq_le`):**
   - Defines real complex-exponential Ramanujan sums $c_q(n) = \sum_{\gcd(a,q)=1,\, a < q} \exp(-2\pi i a n / q)$ and proves CRT multiplicativity for coprime moduli (`ramanujanSumC_mul_of_coprime`), the exact prime formula $c_p(n) = p - 1$ if $p \mid n$ else $-1$ (`ramanujanSumC_prime`), and the squarefree Euler product (`ramanujanSum_re_of_squarefree`).
   - Proves for every $X \ge 1$ and every squarefree $q \ge 1$:
     $$\sum_{\substack{n \in (X/2, X] \\ 4 \le n,\; 2 \mid n}} \left|\frac{\operatorname{Re} c_q(n)}{\varphi(q)^2}\right| \le \frac{X}{q^2} \prod_{p \mid q} \frac{2p}{p - 1}.$$
2. **Lemma 3b — Major-Arc Truncation-Tail $L^1$ Bound (`lemma3b_truncation_tail_sum`):**
   - Using self-contained Lemma 2 divisor-average bounds (`lemma2_B_bounds`) and explicit $Q = \lfloor\sqrt{2\pi X}\rfloor$, $H = Q / 2$ inequalities (`Q_H_bounds`), proves for all $X > 4 \times 10^{18}$:
     $$\sum_{\substack{n \in (X/2, X] \\ 4 \le n,\; 2 \mid n}} \sum_{q=1}^{H} \mu^2(q) \left|\frac{\operatorname{Re} c_q(n)}{\varphi(q)^2}\right| \frac{q Q}{\pi^2} \le 2 X^{3/2} (\log X)^2.$$
3. **Lemma 4a — Absolute Summability & Kernel-Verified Lower Bound $S_2(n) > 1.32032$ (`lemma4a_singular_series`):**
   - Proves for every even $n \ge 2$ that the singular series $a_q(n) = \mu^2(q)\,\operatorname{Re} c_q(n)/\varphi(q)^2$ is absolutely summable (`summable_abs_aTerm`) and equals the infinite Euler product $2 \prod_{p \ge 3} (1 + \text{localFactor}(n, p)) \ge 2 \prod_{p \ge 3} (1 - 1/(p-1)^2)$.
   - Establishes the twin-prime constant lower bound $2 C_2 > 1.3203205 > 1.32032$ completely inside the Lean kernel (zero `native_decide`):
     - Covers all 7,836 odd primes $3 \le p \le 80{,}009$ via a sound 284-bit mask (`smallPrimeMask283_cover`) plus a wheel-30 / 117-digit primorial gcd sieve (`primGt5`, 11 chunked `decide +kernel` checkpoints `twin_v0..twin_v10` yielding $1.320324976814$ at scale $10^{12}$).
     - Bounds the infinite prime tail $p \ge 80{,}010$ via Weierstrass's inequality (`weierstrass_prod_one_sub_ge`) and mod-30 residue counting ($\le 8$ primes per block of 30) to $\ge 299{,}924 / 299{,}925$, giving $S_2(n) \ge 1.3203205 > 1.32032$.
4. **Lemma 4b — Infinite Singular-Series Tail $L^1$ Bound (`lemma4b_singular_series_tail_sum`):**
   - Proves a discrete Abel summation identity and exact telescoping step (`abel_telescoping_step`, `sum_bFunc_div_sq_partial`) for $\sum_{q=H+1}^{M} b(q)/q^2$, passes to the infinite limit $M \to \infty$, and proves for all $X > 4 \times 10^{18}$ and $H = \lfloor\sqrt{2\pi X}\rfloor / 2$:
     $$\sum_{\substack{n \in (X/2, X] \\ 4 \le n,\; 2 \mid n}} \sum_{\substack{q > H \\ \mu^2(q) = 1}} \left|\frac{\operatorname{Re} c_q(n)}{\varphi(q)^2}\right| \le 15 \sqrt{X} \log X.$$

---

## Reproduce & Recorded Strict Checker Verdict

1. **Source scan:**
   ```sh
   python3 attack/checker/check.py file attack/lean/Goldbach/BinarySingularSeriesAndTails.lean
   ```
   Run `cedc9343fae84e02a5f9fdb1bbb6b9b1`: `ACCEPTED` (exit 0).
2. **Lean `v4.36.0` build:**
   `(cd attack/lean && lake build Goldbach.BinarySingularSeriesAndTails)` completed in `120.22s`, peak RSS `3.70 GiB` (4,623 jobs).
3. **Strict kernel replay:**
   ```sh
   python3 attack/checker/strict_check.py \
     attack/lean/Goldbach/BinarySingularSeriesAndTails.lean \
     attack/audit/B018_BINARY_SINGULAR_SERIES_TAILS.statement \
     --statement-import Mathlib.Data.Nat.Totient \
     --statement-import Mathlib.Data.Nat.Squarefree \
     --statement-import Mathlib.Data.Nat.Factorization.Basic \
     --statement-import Mathlib.Data.ZMod.Basic \
     --statement-import Mathlib.NumberTheory.Divisors \
     --statement-import Mathlib.Analysis.Real.Pi.Bounds \
     --statement-import Mathlib.Analysis.Complex.ExponentialBounds \
     --statement-import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
     --statement-import Mathlib.Topology.Algebra.InfiniteSum.Order
   ```
   Run `e65f1741c1414f4182fb1358e9edb2f5` (`182.79s`, peak RSS `3.70 GiB`) returned:
   ```text
   ACCEPTED (check): Goldbach.BinarySingularSeriesAndTails; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 359 constants of [Goldbach.BinarySingularSeriesAndTails]
   ```
   Accepted module SHA-256: `8018d5c6b9ff5756a8e039fdd67dc82dc5bd7bdaf08cd0a3d0f8dc37bce14f3c`.
   Statement SHA-256: `47c4d378d4867abea5e9905ecb104579c362c6700d9832947b0260d02bb64e44`.
   Desk submission ID: `25d49902ccfa4b38827e8b542fbf42cf`.
4. **Independent `#print axioms` check:**
   `'Goldbach.BinarySingularSeriesAndTails' depends on axioms: [propext, Classical.choice, Quot.sound]`.

---

## Honesty Note

- Together, `Goldbach.BinaryExceptionalEngine` (Lemmas 2, 3a, 5, 6, 7) and `Goldbach.BinarySingularSeriesAndTails` (Lemmas 2a, 3b, 4a, 4b) unconditionally prove **every non-GRH analytic lemma** of `proof/binary_goldbach_exceptional_proof.md` on real Mathlib definitions in Lean `v4.36.0` with zero custom axioms.
- What still remains open for a fully axiom-free unconditional binary exceptional-set theorem $E(X) \le 2{,}000{,}000 \sqrt{X} (\log X)^3$ is:
  1. **Lemma 1 (GRH $L^2$ arc bound):** connecting `lsernau/grh-lean`'s Dirichlet-zero theorem to the exponential-sum major-arc $L^2$ error bound and Fourier inversion of $J(X, n) = \int_{-\infty}^{\infty} \widehat{w}_X(\beta)^2 e(-n\beta)\,d\beta$,
  2. **Rosser–Schoenfeld $\psi(X) - \theta(X) \le 1.42620\sqrt{X}$** (formalized unconditionally or from `lsernau/grh-lean` / `calr3/ternary-goldbach`), and
  3. **`BinaryGoldbachUpTo (4 * 10^18)`** (external computational verification).
- `B-018` remains `open`, and **pointwise Strong (Binary) Goldbach remains open** (even under GRH/ERH).
