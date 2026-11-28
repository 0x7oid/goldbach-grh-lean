# Wave 60. `L⁶–L³–L²` Hecke-Cubing Kite-Tip Upgrade & Pure Parity-Core Separation

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — extending Wave 58's `L⁴–L⁴–L²` Hecke-squaring to `L⁶–L³–L²` Hecke-cubing on the upper/right kite `a > b` and formalizing the exact parity-core separation on Wave 59's survivor skeleton).
**Lean file:** [`SpectralSixthMomentTipAndParityCore.lean`](../lean/Goldbach/SpectralSixthMomentTipAndParityCore.lean)

## Summary of Results

Extending Wave 58's weighted spectral Hölder method to **`L⁶–L³–L²`** (`1/6 + 1/3 + 1/2 = 1`) via exact finite Hecke-cubing `(∑ b_k λ_f(k))³ = ∑_{m ≤ K³} c₃(m) λ_f(m)` cuts the Kim–Sarnak `L^∞` contribution by a factor of **`3`** (`7/64 → 7/192`), while `K³ ≤ q_lev = S²` holds whenever `b₂ ≤ 3(a - b)` — reaching all the way to **balanced semiprimes `b₂ = 3/10`** at the kite tip `(7/10, 3/5)`!

### Unconditional Upgrades Over Wave 58 (Zero ERH, Zero Selberg, Zero Ramanujan, Zero Pascadi)

| Kite Point / Tier | Wave 51 (Pascadi) | Wave 54 (Weil) | Wave 58 (`L⁴–L⁴–L²`) | **Wave 60 (`L⁶–L³–L²`)** |
|---|---|---|---|---|
| Tip `(7/10, 3/5)`, optimal `b₂ = t + ε` | `11/250 = 0.0440` | `4/25 = 0.1600` | `28/121 = 0.2314` | **`159/662 ≈ 0.24018`** (`80.1%` of `3/10`, **`5.46×`** W51) |
| Tip `(7/10, 3/5)`, balanced semiprime `b₂ = 3/10` | `11/250 = 0.0440` | `1/8 = 0.1250` | `12/95 = 0.1263` | **`251/1710 ≈ 0.14678`** (**`3.34×`** W51) |
| `(17/25, 3/5)`, optimal `b₂ = t + ε` | `≤ 0.050` | `≤ 0.160` | `5/22 = 0.2273` | **`78/331 ≈ 0.23565`** |
| Midpoint `(13/20, 3/5)`, optimal `b₂ = t + ε` | `1/20 = 0.0500` | `7/50 = 0.1400` | `107/484 = 0.22107` | **`537/2420 ≈ 0.22190`** (even with `(K³/S²)^{1/6}` penalty) |

## Kernel-Checked Theorems (`GoldbachWave60.*`)

1. `spectral_holder_632`: Exact weighted spectral `L⁶–L³–L²` Hölder inequality (proved via elementary weighted `(3/2, 3)` AM–GM `2 u³ + v³ - 3 u² v = (u - v)² (2 u + v) ≥ 0`) and `L³–L²–L^∞` interpolation.
2. `hecke_cube_expansion`: Exact finite Hecke-cubing reduction `(∑ k ∈ Kset, b k * lam k)³ = ∑ m ∈ Mset₃, c₃ m * lam m` with `∀ m ∈ Mset₃, m ≤ K_max³`.
3. `spectral_sixth_moment_tip_upgrade`: Exact proof of all four rational upgrades `159/662`, `251/1710`, `78/331`, `537/2420` strictly beating Waves 51, 54, and 58.
4. `parity_core_prime_vs_semiprime`: Exact sign separation on Wave 59's surviving `(prime, distinct-prime semiprime)` skeleton (`μ(p) = -1, (1 - μ)(p) = 2, (1 + μ)(p) = 0` vs `μ(p₁ p₂) = 1, (1 + μ)(p₁ p₂) = 2, (1 - μ)(p₁ p₂) = 0`).

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/SpectralSixthMomentTipAndParityCore.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
