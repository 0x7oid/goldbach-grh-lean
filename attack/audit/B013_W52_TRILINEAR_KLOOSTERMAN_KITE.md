# Wave 52 (Bottleneck A — Issue #10) Audit — Trilinear `(h', u)`-vs-`v` Cyclic Kloosterman Grouping & Kite Cutoff Upgrade (`GB-W52-TRILINEAR-KLOOSTERMAN-KITE`)

**Date:** 2026-11-28
**Lean file:** `attack/lean/Goldbach/TrilinearKloostermanKite.lean`
**Verification environment:** Lean 4.33.1 + Mathlib

## Honest Status Statement

**Pointwise Strong Goldbach remains OPEN.** Wave 52 advances Bottleneck A (Issue `#10` / `B-013`) by strictly sharpening BOTH Wave 48's reduced-conductor threshold at the full natural frequency `H = n^{1/5}` AND Wave 51's low-frequency kite cutoff on factored weights (completely elementarily, with zero spectral theory, zero Pascadi preprint, zero Selberg, and zero ERH). The high-frequency full-conductor range `n^{1/20} ≤ |h| ≤ n^{1/5}` (especially at the balanced corner `(3/5, 3/5)` where `n^{7/125} ≤ |h| ≤ n^{1/5}` and `gcd(q, nh) < n^{1/10}`) remains OPEN.

## Mechanism & Quantitative Gains

Instead of fixing `h` and taking absolute values over `h` (Wave 48), or leaving `m` unfactored (Wave 51), write `g₁ = gcd(q, n)`, `g₂ = gcd(q / g₁, h)`, `s = q / (g₁ g₂)`, `h' = h / g₂`, and group `(h', u)` together into the cyclic residue bucket
$$A(x) := \sum_{\substack{h' \sim H / g_2,\, u \sim U \\ (n/g_1) h' u^{-1} \equiv x \pmod s}} c_{g_2 h'}\, a_u, \qquad B(y) := \sum_{\substack{v \sim V \\ v^{-1} \equiv y \pmod s}} b_v.$$

By `cyclic_bilinear_parseval_sq` + `trilinear_collision_mod_dvd` + `mod_class_Icc_card_le`, every colliding quadruple satisfies `s ∣ (h₁ u₂ - h₂ u₁)`, yielding bucket energy `∑ |A(x)|² ≤ n^{o(1)} (H' U + (H' U)² / s)` and normalized squared error
$$\frac{D H}{G_1^3 G_2^2 E} + \frac{H}{G_1^2 G_2 U} + \frac{H^2}{G_1^2 G_2^2 V} + \frac{H^2}{G_1 G_2 D}.$$

### Exact Improvements Proved in Lean 4

1. **Beats Wave 48 at Full Natural Frequency `H = n^{1/5}` on the Balanced Corner `(3/5, 3/5)` (`trilinear_reduced_conductor_beats_w48`):**
   - **General reduced conductor:** clears **`gcd(q, n h) > n^{1/10 + δ}`** for ANY `U, V ≥ n^{1/5}` — **25% sharper** than Wave 48's `2/15` (`0.1333 → 0.1000`).
   - **Target-divisor conductor:** clears **`gcd(q, n) > n^{1/15 + δ}`** whenever `V ≥ n^{4/15}` — **50% sharper** (half of Wave 48's `2/15`, `0.1333 → 0.0667`).
2. **Beats Wave 51 at Full Conductor `gcd(q, n h) = 1` on Factored Weights — Completely Elementarily (`trilinear_full_conductor_kite_upgrade`):**
   - Clears `1 ≤ |h| ≤ n^t` for **every `0 ≤ t < a - b`** across the entire kite `{3/5 ≤ b ≤ a, 2a + b ≤ 2}` for ANY split `a₁, a₂ ≥ 1/5` (`a₁ + a₂ = a`), using zero spectral theory, zero Pascadi, zero ERH.
   - At the kite tip `(7/10, 3/5)`: reaches **`t < 1/10 = 0.100`** — **`2.27×` higher** than Wave 51's `11/250 = 0.044`.
   - Combined with Wave 51 (`max(w51Cutoff, a - b)`): raises the **uniform kite minimum** across the entire kite from **`11/250 = 0.044`** to **`1/20 = 0.050` (`+13.6%`)**, attained sharply at `(a, b) = (13/20, 3/5)`.

## Numerical 3-Model Verification (Python)

Verified exact cyclic Parseval inequality and 3-model evaluations at `n = 2020, q = s = 61, H = 6, U = 8, V = 10` (plus 401×401 kite grid check):
- `μ`: `|S|² = 306.70 ≤ s E_A E_B = 13176.00` (ratio `0.0233`)
- `1 + λ`: `|S|² = 1081.09 ≤ s E_A E_B = 117120.00` (ratio `0.0092`)
- `1 - λ`: `|S|² = 1842.79 ≤ s E_A E_B = 136640.00` (ratio `0.0135`)
- Uniform kite minimum: `W51 = 0.044000` (`11/250`), `max(W51, W52) = 0.050000` (`1/20`) at `(0.65, 0.60)`.
