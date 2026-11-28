# Wave 59. Well-Factorable & Smooth Full-Corner Bridge + Exact Survivor Classification at `(3/5, 3/5)`

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — bridging Wave 28 well-factorable weights and smooth/triple-factor integers to Wave 58's unconditional full-`t = 1/5` clearance at `(3/5, 3/5)`).
**Lean file:** [`WellFactorableFullCornerBridge.lean`](../lean/Goldbach/WellFactorableFullCornerBridge.lean)

## Summary of Results

Bridging Wave 28 (`HeathBrownWellFactorable.lean`), Wave 55, Wave 56, and Wave 58 (`SpectralFourthMomentCorner.lean`) into an exact structural classification at the balanced corner `(3/5, 3/5)`, FULL natural frequency `0 ≤ t ≤ 1/5`:

1. **All `n^{13/640 - ε}`-smooth moduli `q ~ n^{3/5}` (and by reciprocity smooth `m`) are 100% cleared unconditionally:** Every positive integer `q > L` whose prime factors all satisfy `p ≤ U / L` has a divisor `d ∣ q` in `(L, U]` (`greedy_window_divisor_exists`), automatically hitting Wave 58's clearance window `(n^{1/5}, n^{141/640})`.
2. **All well-factorable weights of level `D = n^{3/5}` against arbitrary `β_m` (including prime `m`) are 100% cleared unconditionally across ALL `0 ≤ t ≤ 1/5`:** Taking the admissible split `R = n^{27/128}` (`135/640`) and `S = n^{249/640}` (`27/128 + 249/640 = 3/5`) pins `b₂ = 27/128` strictly inside `(1/5, 141/640)` with simultaneous margins `t - 27/128 ≤ -7/640 < 0` and `E58(3/5, 3/5, 27/128, t) ≤ -3/320 < 0` for all `0 ≤ t ≤ 1/5` (`well_factorable_pins_corner_window`).
3. **Exact `Ω(q) = 3` Escape-Simplex Classification (`three_prime_escape_classification`):** Any three-prime product `x₁ ≤ x₂ ≤ x₃`, `x₁ + x₂ + x₃ = 3/5` avoiding Wave 58's window `(1/5, 141/640)` must lie in one of four exact pockets: `x₃ ≥ 2/5`, `(x₂ ≥ 141/640, x₁ ≤ 51/320)`, `(x₂ ≤ 1/5, x₁ + x₂ ≥ 141/640, x₃ ≥ 141/640)` (balanced two-factor split with both factors `≥ n^{141/640}`), or the boundary point `(1/5, 1/5, 1/5)`.
4. **Balanced-Semiprime Reduced-Conductor Upgrade (`balanced_semiprime_w58_reduced_conductor`):** On the surviving balanced semiprimes `b₂ = (3/5 - (g₁ + g₂)) / 2` (`g₁ + g₂ ≤ 1/10`), `q_lev = n^{3/5 - g} ≥ n^{1/2}` gives **zero** Kuznetsov `L²` loss, slashing Wave 55's `1/11 ≈ 0.0909` down to **`g₁ + g₂ > 67/800 = 0.08375`** (`gcd(q, n h)`) and **`g₁ > 67/1475 ≈ 0.04542`** (**`2.00×` sharper than Wave 55**, **`2.94×` sharper than Wave 48**) for `gcd(q, n)`!

## Kernel-Checked Theorems (`GoldbachWave59.*`)

1. `greedy_window_divisor_exists`: Exact divisor-window existence for smooth integers `q` with `p ≤ U / L`.
2. `well_factorable_pins_corner_window`: Exact well-factorable pinning at `b₂ = 27/128` with simultaneous margins `-7/640` and `-3/320` across all `0 ≤ t ≤ 1/5`.
3. `three_prime_escape_classification`: Exact 4-way classification of escaping `Ω(q) = 3` triples at `(3/5, 3/5)`.
4. `balanced_semiprime_w58_reduced_conductor`: Exact Wave 58 balanced-semiprime reduced-conductor thresholds `67/800` and `67/1475` at full `t = 1/5`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/WellFactorableFullCornerBridge.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
