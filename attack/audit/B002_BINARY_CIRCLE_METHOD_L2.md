# B-002 / B-018 Audit: Binary Goldbach Circle-Method L² Engine, Real Fourier Inversion & Major-Arc Decomposition

- **Claim ID:** `GB-B002-BINARY-CIRCLE-METHOD-L2`
- **Blocker:** `B-002` (Issue `#2`, companion to `B-018` / Issue `#14`) — **B-002 remains OPEN** (pointwise Strong / Binary Goldbach remains open even under GRH/ERH)
- **Lean file:** `attack/lean/Goldbach/BinaryCircleMethodL2.lean` (3,077 lines, Lean `v4.36.0`)
- **Statement file:** `attack/audit/B002_BINARY_CIRCLE_METHOD_L2.statement` (105 lines, SHA-256 `9b7bcd2e6b92dbfafffbf541c22f2f5ba18547e95926cb5ccf34a8139af3dfae`)
- **Desk lease / submission:** lease `417cc7c0dce542598f1c3d4bd52a7202`, submission `eb874a2e7ada46c191d668444de051e2`

## 1. Strict Checker Verdict

| Check | Verdict | Run ID / Details |
|---|---|---|
| Source banned-token scan (`check.py file`) | `ACCEPTED` | `run_id=b591f68b39374ef598c3b757803c95af` |
| Independent `lake build Goldbach.BinaryCircleMethodL2` | `PASS` (exit 0) | 213.83s, peak RSS 3.43 GiB (3,593,428 KB) |
| Independent `#print axioms Goldbach.BinaryCircleMethodL2` | `PASS` | `[propext, Classical.choice, Quot.sound]` |
| Strict kernel replay (`strict_check.py`) | **`ACCEPTED`** (exit 0) | `run_id=7fd1fd23e2c14cb6ba25ca4ac0d9b44c`, 211.68s, peak RSS 3.38 GiB (3,539,548 KB), **270 kernel-replayed constants**, `defs: []`, Lean file SHA-256 `2543e4d5ad2ad9d0efc3f3c8e4afb392dc5c681f6bd8b2cad3d2c6e743b93df6` |

## 2. What Is Kernel-Checked (`Goldbach.BinaryCircleMethodL2`)

This module formalizes the complete real-analysis circle-method $L^2$ engine of **Lemmas 1 and 3** of `proof/binary_goldbach_exceptional_proof.md` on Lean `v4.36.0` using real Mathlib definitions (`MeasureTheory.integral`, `intervalIntegral`, `Complex.exp`, `ArithmeticFunction.vonMangoldt`, `ArithmeticFunction.moebius`, `Nat.totient`, `Squarefree`) with zero `sorry`, zero `native_decide`, and zero custom axioms:

1. **Exact real Fourier inversion & truncation tail (Lemma 3, unconditional):**
   For every real $X > 0$ and integer $n \ge 1$:
   $$\int_{-\infty}^{\infty} \frac{e^{-2\pi i n \beta}}{(1/X - 2\pi i\beta)^2}\, d\beta = n e^{-n/X},$$
   proved via Mathlib's `Continuous.fourier_fourierInv_eq` and explicit improper-integral antiderivative $F(t) = -((tz + 1)/z^2) e^{-zt}$ on $(0, \infty)$; together with the exact truncation tail bound for all $w > 0$:
   $$\left\|\int_{-w}^{w} \frac{e^{-2\pi i n \beta}}{(1/X - 2\pi i\beta)^2}\, d\beta - n e^{-n/X}\right\| \le \frac{1}{2\pi^2 w}.$$
2. **Exact arctangent $L^2$ norm & totient reciprocal sum (Lemma 1, unconditional):**
   For every $X > 0$,
   $$\int_{-\infty}^{\infty} \left\|(1/X - 2\pi i\beta)^{-1}\right\|^2 d\beta = \frac{X}{2},$$
   via explicit antiderivative $\frac{X}{2\pi} \arctan(2\pi X \beta)$; and for every $H \ge 1$,
   $$\sum_{q=1}^{H} \frac{1}{\varphi(q)} \le e(1 + \log H),$$
   via Euler-product expansion over squarefree $q$, $1/\varphi(q) = \frac{1}{q} \prod_{p \mid q} (1 + \frac{1}{p-1})$, and harmonic upper bound $H_H \le 1 + \log H$.
3. **Euler totient lower bound & Dirichlet approximation (Lemma 1, unconditional):**
   - $\sqrt{q/2} \le \varphi(q)$ for every $q \ge 1$ (exact odd-part squaring $q_{\mathrm{odd}} \le \varphi(q_{\mathrm{odd}})^2$ via prime-power product).
   - Pigeonhole Dirichlet approximation: for every $\alpha \in \mathbb{R}$ and $Q \ge 1$, there exist $1 \le q \le Q$ and $a \in \mathbb{Z}$ with $\gcd(a, q) = 1$ and $|\alpha - a/q| \le 1/(qQ)$.
4. **Piecewise major-arc approximant $M(X, \alpha)$ on $[c, c+1]$ ($c = -1/(2Q)$, Lemmas 1 & 3, unconditional for $X > 4 \times 10^{18}$):**
   - Proves major arcs $\mathfrak{M}(q, a) = \{\alpha : |\alpha - a/q| \le 1/(2qQ)\}$ for $1 \le q \le H = \lfloor Q/2 \rfloor$, $0 \le a < q$, $\gcd(a, q) = 1$ are pairwise disjoint and strictly contained inside $[c, c+1]$ (eliminating modular wraparound).
   - Proves the exact major-arc $L^2$ bound:
     $$\int_{c}^{c+1} \|M(X, \alpha)\|^2\, d\alpha \le \frac{X e(1 + \log H)}{2}.$$
   - Proves the exact $M_2(X, n)$ Fourier coefficient decomposition and truncation-tail inequality for every $n \ge 1$:
     $$\left\|\int_{c}^{c+1} M(X, \alpha)^2 e(-n\alpha)\, d\alpha - \left(\sum_{q=1}^{H} \frac{\mu(q)^2 c_q(n)}{\varphi(q)^2}\right) n e^{-n/X}\right\| \le \sum_{q=1}^{H} \mu(q)^2 \left\|\frac{c_q(n)}{\varphi(q)^2}\right\| \frac{qQ}{\pi^2}.$$
5. **Real exponential sum $S(X, \alpha) = \sum_{m=0}^{\infty} \Lambda(m) e^{-m/X} e(m\alpha)$ (Lemma 1):**
   - Exact Fourier coefficient (unconditional for all $X \ge 1$, $c \in \mathbb{R}$, $n \in \mathbb{N}$):
     $$\int_{c}^{c+1} S(X, \alpha)^2 e(-n\alpha)\, d\alpha = \sum_{0 < j < n} e^{-n/X} \Lambda(j) \Lambda(n - j) = R_2(X, n).$$
   - Exact Parseval identity + Abel-summation bound (assuming $\psi(N) \le 1.03883 N$):
     $$\int_{c}^{c+1} \|S(X, \alpha)\|^2\, d\alpha \le \frac{1039}{1000} X \left(\frac{\log X}{2} + 1\right).$$
6. **Complete Lemma 1 circle-method $L^2$ error bound (for $X > 4 \times 10^{18}$):**
   Assuming Chebyshev's bound $\psi(N) \le 1.03883 N$ and the pointwise rational-arc GRH approximation (eq. (1) of `proof/binary_goldbach_exceptional_proof.md`, $\|S(X, \alpha) - \frac{\mu(q)}{\varphi(q)(1/X - 2\pi i(\alpha - a/q))}\| \le 15 X^{3/4} \log X$ for $1 \le q \le Q$, $\gcd(a,q)=1$, $|\alpha - a/q| \le 1/(qQ)$):
   - Global pointwise bound on the full fundamental domain:
     $$\forall \alpha \in [c, c+1], \quad \|S(X, \alpha) - M(X, \alpha)\| \le 20 X^{3/4} \log X.$$
   - Bessel $L^2$ Fourier error bound on dyadic evens $I = \{n \in (X/2, X] : 4 \le n \text{ even}\}$:
     $$\sum_{n \in I} \|R_2(X, n) - M_2(X, n)\|^2 \le 1600 X^{5/2} (\log X)^3.$$

## 3. Connection to Prior Checked Modules & Honest Remaining Gap

Together with:
- `Goldbach.BinaryExceptionalEngine` (`GB-B018-BINARY-EXCEPTIONAL-ENGINE`, PR #20 — Lemmas 2, 3a, 5, 6, 7), and
- `Goldbach.BinarySingularSeriesAndTails` (`GB-B018-BINARY-SINGULAR-SERIES-TAILS`, PR #21 — Lemmas 2a, 3b, 4a, 4b),

**every single analytic and circle-method bridge lemma (Lemmas 1–7) of `proof/binary_goldbach_exceptional_proof.md` is now kernel-checked on real Mathlib definitions in Lean `v4.36.0` with zero custom axioms.**

What remains open — and is NOT claimed proved here:
1. **Pointwise GRH rational-arc bound (eq. (1)):** proving $\|S(X, \alpha) - \frac{\mu(q)}{\varphi(q) z}\| \le 15 X^{3/4} \log X$ directly from `lsernau/grh-lean` (Dirichlet explicit formula + Mellin inversion under GRH).
2. **Explicit Chebyshev / Rosser–Schoenfeld prime bounds:** $\psi(N) \le 1.03883 N$ and $|\psi(x) - \theta(x)| \le 1.4262 \sqrt{x}$ on Lean `v4.36.0`.
3. **Finite verification up to $4 \times 10^{18}$:** `BinaryGoldbachUpTo (4 * 10^18)` (our locally kernel-checked binary range is `1,000,000`, `GB-FINITE-1000000`).
4. **Pointwise Strong / Binary Goldbach ($E(X) = 0$):** The circle-method $L^2$ bound here yields $E(X) \le 2{,}000{,}000 \sqrt{X} (\log X)^3$ (density one, $E(X)/X \to 0$), NOT $E(X) = 0$. Closing the exceptional-set gap to pointwise Strong Goldbach remains **OPEN** even under GRH/ERH (`B-002`, `B-010`, `B-011`).

## 4. Exact Reproduction Command

```bash
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/BinaryCircleMethodL2.lean \
  attack/audit/B002_BINARY_CIRCLE_METHOD_L2.statement \
  --statement-import Mathlib.Analysis.Fourier.Inversion \
  --statement-import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic \
  --statement-import Mathlib.MeasureTheory.Integral.IntegralEqImproper \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  --statement-import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv \
  --statement-import Mathlib.Data.Nat.Totient \
  --statement-import Mathlib.Data.Nat.Squarefree \
  --statement-import Mathlib.Analysis.Real.Pi.Bounds \
  --statement-import Mathlib.Analysis.Complex.ExponentialBounds
```
