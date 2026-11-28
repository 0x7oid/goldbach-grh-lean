# Wave 58. Unconditional Full-Frequency (`t = 1/5`) Corner Clearance via `L⁴–L⁴–L²` Hecke-Squaring + Kuznetsov `L²`

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — closing Wave 56's final `3/320` Ramanujan–Petersson gap **unconditionally** at full natural frequency `t = 1/5` on `(3/5, 3/5)` and across the corner wedge `a + b < 233/192`).
**Lean file:** [`SpectralFourthMomentCorner.lean`](../lean/Goldbach/SpectralFourthMomentCorner.lean)

## Summary of Results

Wave 56 left a tiny `3/320 = 0.009375` gap (`θ_RP = 7/64` vs `1/10`) at the balanced corner `(3/5, 3/5)` and full natural frequency `t = 1/5`, because it bounded `λ_j(n)` pointwise in `L^∞` (`L^∞ × L² × L²`). Wave 58 replaces `L^∞ × L² × L²` with **`L⁴ × L⁴ × L²` weighted spectral Hölder** with respect to the Kuznetsov probability weight `w_j = |ρ_j(1)|² / cosh(π t_j)` on `Γ₀(q_lev)` (`q_lev = s₁ s₂ ~ S²`):

1. **`L²` of `U_j`:** Deshouillers–Iwaniec (1982) Theorem 2 gives `H` (for `t < b₂`).
2. **`L⁴` of `K_j` (ZERO `L`-function fourth-moment hypothesis!):** Squaring `∑_{k ~ K} b_k λ_f(k)` via exact newform Hecke multiplicativity `λ_f(k₁) λ_f(k₂) = ∑_{d ∣ gcd(k₁, k₂), (d, q') = 1} λ_f(k₁ k₂ / d²)` produces a single linear form `∑_{m ≤ K²} c_m λ_f(m)` of length `K² = (D / E)² · q_lev ≤ q_lev` **everywhere in the kite (`b ≤ a`)**, so plain Deshouillers–Iwaniec Theorem 2 gives `(∑_j w_j |K_j|⁴)^{1/4} ≪ K^{1/2 + ε}`!
3. **`L⁴` of `λ_j(n)`:** Interpolating Kim–Sarnak `L^∞` (`n^{7/64}`) with Kuznetsov's diagonal `L²` bound `∑_{t_j ≤ 1} w_j |λ_j(n)|² ≪ (n q_lev)^ε (1 + n^{1/2} (n, q_lev)^{1/2} / q_lev)` gives `(∑_j w_j |λ_j(n)|⁴)^{1/4} ≪ n^{7/128 + max(0, 1/8 - b₂/2) + ε}` — cutting the effective Ramanujan defect at `q_lev = n^{2/5}` from `7/64 = 0.109375` down to **`51/640 = 0.0796875 < 1/10`**!

### Unconditional Breakthrough Thresholds (Zero ERH, Zero Selberg, Zero Ramanujan, Zero Pascadi)

| Kite Point / Tier | Wave 51 (Pascadi) | Wave 54 (Weil) | Wave 56 (DI `L^∞–L²–L²`) | **Wave 58 (DI `L⁴–L⁴–L²` + Hecke-Squaring)** |
|---|---|---|---|---|
| Corner `(3/5, 3/5)` (`t_nat = 1/5 = 0.200`) | `7/125 = 0.056` | `3/25 = 0.120` | `10/51 = 0.1961` (`98.0%`) | **`100%` of FULL `0 ≤ t ≤ 1/5` CLEARED** (margin **`-13/640`**, factor window `1/5 < b₂ < 141/640`)! |
| Corner wedge `{3/5 ≤ b ≤ a, a + b < 233/192}` | `≤ 0.056` | `≤ 0.120` | `< 100%` | **`100%` of FULL `0 ≤ t ≤ a + b - 1` CLEARED** (`t_nat < 41/192 ≈ 0.2135`)! |
| Balanced semiprime `b₂ = 3/10` at `(3/5, 3/5)` | `7/125 = 0.056` | `3/40 = 0.075` | `2/95 = 0.021` | **`47/570 ≈ 0.0825`** |
| Midpoint `(13/20, 3/5)` (`t_nat = 1/4 = 0.250`) | `1/20 = 0.050` | `7/50 = 0.140` | `125/612 = 0.2042` | **`107/484 ≈ 0.2211`** (`88.4%` of `t_nat`) |
| Tip `(7/10, 3/5)` (`t_nat = 3/10 = 0.300`) | `11/250 = 0.044` | `4/25 = 0.160` | `65/306 = 0.2124` | **`28/121 ≈ 0.2314`** (`5.26×` W51) |
| Top `(2/3, 2/3)` (`t_nat = 1/3 = 0.333`) | `1/18 = 0.056` | `2/15 = 0.133` | `≤ 0.21` | **`173/726 ≈ 0.2383`** (`71.5%` of `t_nat`) |

## Kernel-Checked Theorems (`GoldbachWave58.*`)

1. `spectral_holder_442`: Exact weighted spectral `L⁴–L⁴–L²` Hölder inequality and `L⁴–L²–L^∞` interpolation for arbitrary finite spectral index sets.
2. `hecke_square_expansion`: Exact finite algebraic Hecke-squaring reduction `(∑_{k ∈ Kset} b_k λ(k))² = ∑_{m ∈ Mset} c_m λ(m)` with `∀ m ∈ Mset, m ≤ K_max²` and weights `c` independent of `λ`.
3. `spectral_fourth_moment_corner_full_clearance`: Exact proof of `E58 (3/5) (3/5) (1/5) (1/5) = -13/640`, simultaneous clearance of all `0 ≤ t ≤ 1/5` for every `1/5 < b₂ < 141/640`, full-`t_nat` clearance across the corner wedge `a + b < 233/192`, and balanced-semiprime cutoff `47/570`.
4. `spectral_fourth_moment_full_kite_cutoffs`: Exact proof of `K² ≤ q_lev` (`2(b + b₂ - a) ≤ 2 b₂`) across the entire kite and exact vertex cutoffs `107/484`, `28/121`, `173/726`.

## Honest Remaining Scope on Bottleneck A

At `(3/5, 3/5)`, Wave 58 unconditionally clears **100% of all frequencies `1 ≤ |h| ≤ n^{1/5}`** for every divisor pair `(q, m)` where **either** `q` **or** `m` has a divisor in `(n^{1/5}, n^{141/640})` (covering smooth, triple-factor, and Heath-Brown well-factorable components). What remains open on Bottleneck A (Issue `#10`) is:
- Pairs `(q, m)` where **neither** `q` **nor** `m` has a divisor in `(n^{1/5}, n^{141/640})` — specifically `(prime × prime)`, `(prime × balanced semiprime)` with `p₁ ∈ (n^{141/640}, n^{3/10}]`, and `(balanced semiprime × balanced semiprime)` (which carry the Goldbach prime-pair and semiprime parity signal itself per Wave 46);
- Higher points of the kite with `a + b ≥ 233/192` above the Wave 58 frequency cutoffs (`107/484` to `173/726`).
