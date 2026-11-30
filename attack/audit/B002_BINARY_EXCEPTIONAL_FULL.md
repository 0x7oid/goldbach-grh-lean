# Audit: `Goldbach.BinaryExceptionalFull` (`GB-B002-BINARY-EXCEPTIONAL-FULL`, Issue #2 / `B-002`)

**Date:** 2026-11-30  
**Blocker:** `B-002` (GitHub Issue #2 — remains **OPEN**; pointwise Strong Goldbach $E(X) = 0$ is open even under GRH/ERH)  
**Lean module:** `attack/lean/Goldbach/BinaryExceptionalFull.lean` (2,797 lines, Lean `v4.36.0`)  
**Statement file:** `attack/audit/B002_BINARY_EXCEPTIONAL_FULL.statement`  
**SHA-256 (`BinaryExceptionalFull.lean`):** `3b323b2d434768b55e8f1a3a7d1154294d0964e7c38f80d42933d05298fbb187`  
**SHA-256 (`B002_BINARY_EXCEPTIONAL_FULL.statement`):** `cfd0b20bf488d2721f4fc6723eec3d4d6c2db2285a48a0e40f4f3d66808917c7`  
**Desk lease / submission:** lease `7a668b357a1544c2bef3836b94a7d5ea` (`antigravity-b002-full`), submission `52b9771e47c54ee2b0e0605cdea932cb`

---

## 1. Strict Checker & Kernel Verification Verdicts

1. **Banned-token / source scan (`attack/checker/check.py file`):**
   - Run ID: `15bd3ed18b524f95ad53df21c8921265` — `PASS` / `ACCEPTED` (exit 0; zero `sorry`, zero `axiom`, zero `native_decide`).
2. **Standalone build (`lake build Goldbach.BinaryExceptionalFull`):**
   - `Build completed successfully (5687 jobs).`
   - Runtime: `256.40s`, peak RSS: `2.71 GiB` (`2837240` KB).
3. **Vendored Apache-2.0 strict kernel replay (`attack/checker/strict_check.py`):**
   - Run ID: `9ecfa72e7d5442c1a55dbecdb0938eca` — **`STRICT VERDICT: ACCEPTED`** (exit 0).
   - Kernel re-checked **290 constants** of `[Goldbach.BinaryExceptionalFull]`, `defs = []`.
   - Axioms: `[propext, Classical.choice, Quot.sound]` (zero custom axioms).
   - Peak RSS: `2.91 GiB` (`3050496` KB); active runtime ~`200s` on the single-file fast path (wall time `772.64s` included an initial wait on a stale `.lake/check.lock` left by a killed multi-module attempt; see `attack/failures.md`).
4. **End-to-end 4-module instantiation check (`lake env lean --stdin`, `28.68s`, `2.29 GiB` peak RSS):**
   - Directly instantiates `Goldbach.BinaryExceptionalFull.2.2.2.2` with the exact already-strict-checked theorems of:
     - **PR #20** `Goldbach.BinaryExceptionalEngine` (`bb2c283b75884b7aae863f4892e81160`)
     - **PR #21** `Goldbach.BinarySingularSeriesAndTails` (`e65f1741c1414f4182fb1358e9edb2f5`)
     - **PR #22** `Goldbach.BinaryCircleMethodL2` (`7fd1fd23e2c14cb6ba25ca4ac0d9b44c`)
   - Produces `end_to_end_binary_exceptional` taking **only** `h4e18` (`BinaryGoldbachUpTo (4 * 10^18)`) and `hGRH` (pointwise rational-arc GRH approximation, eq. (1) of `proof/binary_goldbach_exceptional_proof.md`), with `#print axioms end_to_end_binary_exceptional` = `[propext, Classical.choice, Quot.sound]`.

---

## 2. What Is Kernel-Checked Here

`Goldbach.BinaryExceptionalFull` proves a 5-conjunct theorem on real Mathlib definitions (`ArithmeticFunction.vonMangoldt`, `ArithmeticFunction.moebius`, `Nat.totient`, `Squarefree`, `Complex.exp`, `intervalIntegral`, `MeasureTheory.volume`):

1. **Unconditional Chebyshev–Erdős $\theta$ bound:**
   $$\forall N : \mathbb{N},\quad \sum_{\substack{1 \le p \le N \\ p \text{ prime}}} \log p \le (\log 4)\, N,$$
   proved from scratch by strong induction on $N$ using the middle binomial divisibility $\prod_{m+1 < p \le 2m+1} p \mid \binom{2m+1}{m} \le 4^m$.
2. **Unconditional Chebyshev $\psi$ bound:**
   $$\forall N : \mathbb{N},\quad \sum_{1 \le m \le N} \Lambda(m) \le \frac{3}{2}(\log 4)\, N \quad (< 2.08\, N),$$
   proved by decomposing $\psi(N) = \sum_{k \ge 1} \theta(\lfloor N^{1/k}\rfloor)$ with geometric decay in $k$.
3. **Unconditional prime-power subtraction (discharging Rosser–Schoenfeld without zeta zeros):**
   $$\forall X > 4 \cdot 10^{18},\quad \psi(X) - \theta(X) = \sum_{\substack{1 \le m \le X \\ m \text{ not prime}}} \Lambda(m) \le 1.4262\,\sqrt{X},$$
   proved unconditionally from the elementary $\theta(\lfloor\sqrt{X}\rfloor) \le (\log 4)\sqrt{X} < 1.3863\sqrt{X}$ plus the $k \ge 3$ tail bounded by $O(X^{1/3}\log X) \ll 0.0399\sqrt{X}$ for $X > 4 \cdot 10^{18}$. This eliminates the Rosser–Schoenfeld `psi_sub_theta` and `psi_bound` axioms entirely without requiring explicit zeta-zero tables.
4. **Unconditional reality of complex Ramanujan sums:**
   $$\forall q, n : \mathbb{N},\quad \operatorname{Im}\!\left(\sum_{\substack{0 \le a < q \\ \gcd(a,q)=1}} e\!\left(-\frac{an}{q}\right)\right) = 0,$$
   proved via the unit-group conjugation involution $a \mapsto q - a$.
5. **Master end-to-end exceptional-set composition (`binary_exceptional_full`):**
   - Replaces the Rosser–Schoenfeld Parseval constant (`1.03883`) in Lemma 1 with our unconditional Chebyshev Parseval bound $\int_c^{c+1} \|S(X,\alpha)\|^2\,d\alpha \le \frac{3}{2}(\log 4)\, X \left(\frac{\log X}{2} + 1\right) \le 1.1\,X\log X$ (for $X > 4 \cdot 10^{18}$), which still fits inside the $2 X \log X$ budget alongside $\int_c^{c+1} \|M(X,\alpha)\|^2\,d\alpha \le \frac{e}{2} X (1 + \log H) \le 0.9\,X\log X$, yielding the exact Lemma 1 Bessel $L^2$ error bound $\le 1600\,X^{5/2}(\log X)^3$ with **zero** Chebyshev/Rosser–Schoenfeld hypothesis.
   - Composes the exact strict-checked projections of PR #20 (`BinaryExceptionalEngine`), PR #21 (`BinarySingularSeriesAndTails`), and PR #22 (`BinaryCircleMethodL2`) to prove
     $$\forall X \ge 4,\quad E(X) \le 2{,}000{,}000\,\sqrt{X}\,(\log X)^3 \qquad\text{and}\qquad \lim_{X\to\infty} \frac{E(X)}{X} = 0$$
     from **only two** remaining explicit real-Mathlib hypotheses:
     1. `BinaryGoldbachUpTo (4 * 10^18)` (Oliveira e Silva–Herzog–Pardi 2014 finite range), and
     2. Pointwise rational-arc GRH approximation (eq. (1) of `proof/binary_goldbach_exceptional_proof.md`):
        $$\left\|S(X,\alpha) - \frac{\mu(q)}{\varphi(q)\,(1/X - 2\pi i(\alpha - a/q))}\right\| \le 15\,X^{3/4}\log X$$
        for $1 \le q \le Q = \lfloor\sqrt{2\pi X}\rfloor$, $\gcd(a,q) = 1$, $|\alpha - a/q| \le 1/(qQ)$.

---

## 3. Why Single-File Fast Path + Separate 4-Module Check

`attack/checker/goldbach_adapter.py` uses a single-file fast path in `CheckLemma.lean` (`readModuleData` only, loading Mathlib **once**, ~2.9–3.4 GiB RAM) whenever all imports of the candidate file are pinned Mathlib modules listed in `--statement-import`. Importing sibling `Goldbach.*` modules directly triggers `CheckLemma`'s multi-module `importModules` branch, which loads Mathlib a second time on top of `stmtEnv` (>12 GiB RAM, saturating swap on this 15 GiB host; logged in `attack/failures.md`).

Therefore `Goldbach.BinaryExceptionalFull` imports only 13 pinned Mathlib modules and accepts the exact already-strict-checked projections of PRs #20/#21/#22 as explicit hypotheses (matching `Goldbach.GrhPlattBridge`), while the 4-module `lake env lean --stdin` check verifies in `28.68s` (`2.29 GiB` RAM) that those three strict-checked theorems plug in definitionally with zero glue lemmas and axioms `[propext, Classical.choice, Quot.sound]`.

---

## 4. Exact Reproduction Commands

```bash
# 1. Banned-token scan
python3 attack/checker/check.py file attack/lean/Goldbach/BinaryExceptionalFull.lean

# 2. Strict kernel replay (single-file fast path, ~3 GiB RAM)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/BinaryExceptionalFull.lean \
  attack/audit/B002_BINARY_EXCEPTIONAL_FULL.statement check \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  --statement-import Mathlib.MeasureTheory.Integral.DominatedConvergence \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Squarefree \
  --statement-import Mathlib.Data.Nat.Choose.Sum \
  --statement-import Mathlib.Data.Nat.Log \
  --statement-import Mathlib.Analysis.Real.Pi.Bounds \
  --statement-import Mathlib.Analysis.Complex.ExponentialBounds \
  --statement-import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  --statement-import Mathlib.Topology.Algebra.InfiniteSum.Order

# 3. 4-module end-to-end definitional instantiation & axiom audit (~30s, ~2.3 GiB RAM)
cd attack/lean && lake env lean --stdin <<'EOF'
import Goldbach.BinaryExceptionalEngine
import Goldbach.BinarySingularSeriesAndTails
import Goldbach.BinaryCircleMethodL2
import Goldbach.BinaryExceptionalFull
#print axioms Goldbach.BinaryExceptionalFull
theorem end_to_end_binary_exceptional
    (h4e18 : ∀ n : ℕ, 2 < n → n ≤ 4 * 10 ^ 18 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
    (hGRH : ∀ X : ℕ, 4 * 10 ^ 18 < X →
      let Q := Nat.floor (Real.sqrt (2 * Real.pi * (X : ℝ)))
      let S : ℝ → ℂ := fun α =>
        ∑' m : ℕ,
          ((ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))
      ∀ (α : ℝ) (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) →
        ‖S α - (ArithmeticFunction.moebius q : ℂ) /
          ((Nat.totient q : ℂ) *
            (1 / (X : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * ((α - (a : ℝ) / (q : ℝ) : ℝ) : ℂ)))‖ ≤
          15 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) :
    (∀ X : ℕ, 4 ≤ X →
      ((@Finset.filter ℕ
        (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
        (Classical.decPred _) (Finset.Icc 4 X)).card : ℝ)
        ≤ 2000000 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((@Finset.filter ℕ
          (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q)
          (Classical.decPred _) (Finset.Icc 4 X)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) :=
  Goldbach.BinaryExceptionalFull.2.2.2.2
    Goldbach.BinaryExceptionalEngine.2.2.2
    Goldbach.BinarySingularSeriesAndTails.2
    Goldbach.BinaryCircleMethodL2.2.2.2.1
    Goldbach.BinaryCircleMethodL2.2.2.2.2.1
    Goldbach.BinaryCircleMethodL2.2.2.2.2.2.1
    (fun X hX c => (Goldbach.BinaryCircleMethodL2.2.2.2.2.2.2.1 X hX c).1)
    h4e18 hGRH
#print axioms end_to_end_binary_exceptional
EOF
```

---

## 5. Honest Remaining Gaps (What Is Still OPEN)

- **Pointwise rational-arc GRH approximation (eq. (1)):** remains an explicit hypothesis (`hGRH`) — discharging it requires an explicit Dirichlet $L$-function / Perron–Mellin explicit formula under GRH (e.g., connecting to `lsernau/grh-lean` under `B-018`).
- **Finite binary verification up to $4 \cdot 10^{18}$:** remains an explicit hypothesis (`h4e18`, `B-007` / `B-019`); our kernel-checked binary range is currently $10^6$ (`GB-FINITE-1000000`).
- **Pointwise Strong Goldbach ($E(X) = 0$):** **OPEN**, even under GRH/ERH. This result establishes only the density-one exceptional-set bound $E(X) \le 2{,}000{,}000\sqrt{X}(\log X)^3$ and $E(X)/X \to 0$. Therefore `B-002` stays **`open`**.
