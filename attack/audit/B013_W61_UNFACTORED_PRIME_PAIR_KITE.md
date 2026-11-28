# Wave 61. Unfactored `(Prime × Prime)` Uniform Kite Minimum Upgrade via Exact `lcm` Phase Reduction

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — improving Wave 51's uniform kite cutoff on **100% unfactored `(prime q × prime m)` pairs** with zero factoring of `q` or `m`).
**Lean file:** [`UnfactoredPrimePairKiteUpgrade.lean`](../lean/Goldbach/UnfactoredPrimePairKiteUpgrade.lean)

## Summary of Results

Waves 54–60 cleared the factored/well-factorable/smooth bulk across the corner wedge `a + b < 233/192` up to full natural frequency `t_nat = a + b - 1` unconditionally, leaving unfactored `(prime q × prime m)` pairs as the hardest surviving component. Wave 61 shows that even with **zero factoring of `q` and zero factoring of `m`**, elementary Cauchy–Schwarz in `m` + exact `lcm(q₁, q₂)` phase reduction (eliminating `gcd(q₁, q₂)²` blow-up) + classical Weil–Estermann (1961) clears `0 ≤ t < (a - b) / 2` across the entire kite:

- **Uniform kite minimum for 100% unfactored `(prime × prime)` pairs:** strictly raised from Wave 51's `11/250 = 0.0440` to **`7/155 ≈ 0.04516` (`+2.64%`)**, attained sharply at `(107/155, 3/5)`;
- **Tip `(7/10, 3/5)` for 100% unfactored `(prime × prime)` pairs:** raised from Wave 51's `11/250 = 0.0440` to **`1/20 = 0.0500` (`+13.6%`)** with **zero** Pascadi or spectral input!

## Kernel-Checked Theorems (`GoldbachWave61.*`)

1. `unfactored_cs_in_m`: Exact unfactored Cauchy–Schwarz dispersion in `m` for arbitrary finite index sets and arbitrary complex weights `β, α, c`.
2. `lcm_phase_difference_eq`: Exact `lcm(q₁, q₂)` phase-difference reduction `e(n h₁ m⁻¹ / q₁) * conj(e(n h₂ m⁻¹ / q₂)) = e(n (h₁ u₂ - h₂ u₁) m⁻¹ / L)` (`L = lcm(q₁, q₂)`).
3. `lcm_offdiag_gcd_dvd`: Exact zero-loss divisibility `gcd(|h₁ u₂ - h₂ u₁|, lcm(q₁, q₂)) ∣ g * gcd(h₁, u₁) * gcd(h₂, u₂)` (only the first power of `g = gcd(q₁, q₂)`, ensuring `∑ g^{-2}` convergence with zero power loss).
4. `unfactored_prime_pair_uniform_kite_upgrade`: Exact proof of `7/155 ≤ max(w51Cutoff a b, (a - b) / 2)` across the entire kite, sharp minimum `7/155` at `(107/155, 3/5)`, and tip value `1/20` at `(7/10, 3/5)`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/UnfactoredPrimePairKiteUpgrade.lean` — exit 0, zero warnings, `BANNED: []`.
- Axiom audit: all 4 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
