# Wave 54. Factored-Modulus Cauchy–Schwarz + Pólya–Vinogradov–Kloosterman Completion on the Kite

**Status:** Kernel-checked (Lean 4.33.1 + Mathlib, exit 0, zero warnings, zero banned tokens, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
**Target Blocker:** `B-013` / Issue `#10` (Bottleneck A — high-frequency full-conductor signed CRT discrepancy across the kite `{3/5 ≤ b ≤ a, 2a + b ≤ 2}`).
**Lean file:** [`FactoredWeilKloostermanKite.lean`](../lean/Goldbach/FactoredWeilKloostermanKite.lean)

## Summary of Results

On every factored modulus `q = r · s` (`r ~ n^{b - b₂}`, `s ~ n^{b₂}`, `0 < b₂ ≤ b`) — and by exact additive reciprocity on every factored `m = u · v`, covering 100% of `(composite × any)` and `(any × composite)` divisor pairs in the kite — applying **Cauchy–Schwarz in `(r, m)`** eliminates both arbitrary arithmetic weights `α_r` and `β_m` simultaneously, leaving a completely smooth inner double sum over `(r, m)` modulo `Q = r s₁ s₂ ~ D S`. Completing the `m`-sum via exact finite Pólya–Vinogradov–Kloosterman completion and applying classical **Weil–Estermann (1961)** (with **zero** Pascadi preprint, **zero** spectral theory, **zero** Selberg conjecture, and **zero** ERH) produces normalized squared exponents:

- Diagonal (`h₁ s₂ = h₂ s₁`): `t - b₂`
- Zero frequency (`k = 0` Ramanujan sum): `2 t - b - b₂`
- Nonzero frequencies (Weil–Estermann): `b / 2 + b₂ / 2 + 2 t - a`

with zero power loss from `gcd(A, Q)^{1/2}` via the exact divisibility `gcd(h₁ s₂ - h₂ s₁, s₁ s₂) ∣ gcd(h₁, s₁) gcd(h₂, s₂) gcd(s₁, s₂)²`.

### Kite-Wide Thresholds (Unconditional, Classical Weil Only)

| Factorization tier | Uniform kite min (at `(3/5, 3/5)`) | Tip `(7/10, 3/5)` | Gain over Wave 51 (`11/250 = 0.044`, `7/125 = 0.056`) |
|---|---|---|---|
| Balanced semiprime `b₂ = b / 2` | `t < 3/40 = 0.075` | `t < 1/8 = 0.125` | `+70.5%` uniform / `2.84×` tip |
| Heath-Brown factor `b₂ = 1/5` | `t < 1/10 = 0.100` | `t < 3/20 = 0.150` | `2.27×` uniform / `3.41×` tip |
| Small factor `b₂ = t + ε` | `t < 3/25 = 0.120` | `t < 4/25 = 0.160` | `2.14×` corner / `3.64×` tip |
| Single-Kloosterman Kuznetsov `Γ₀(s₁ s₂)` (conditional) | `t < (3 - θ) / (5(4 - θ))` (`3/20 = 0.150` at `θ = 0`, `185/1245 ≈ 0.1486` at `θ = 7/64`) | — | Bessel parameter `X = n^{(1 + t - a - b)/2} < 1` for all `t < a + b - 1` |

## Kernel-Checked Theorems (`GoldbachWave54.*`)

1. `factored_modulus_cauchy_schwarz`: Exact finite Cauchy–Schwarz dispersion inequality in `(r, m)` for arbitrary `Rset, Mset, Sset, Hset : Finset ℕ` and arbitrary complex weights `α, β, γ, c` and kernel `Φ`.
2. `polya_vinogradov_kloosterman_completion`: Exact finite identity
   `∑ m ∈ I.filter (Nat.Coprime · Q), eFrac (A * Nat.gcdA m Q) Q = (1 / Q) * ∑ k < Q, (∑ m ∈ I, eFrac (-k m) Q) * kloostermanSum A k Q`.
3. `offdiag_kloosterman_gcd_dvd`: Exact divisibility `Nat.gcd ((h₁ : ℤ) * s₂ - (h₂ : ℤ) * s₁).natAbs (s₁ * s₂) ∣ Nat.gcd h₁ s₁ * Nat.gcd h₂ s₂ * (Nat.gcd s₁ s₂) ^ 2`.
4. `factored_weil_kite_exponents_exact`: Exact rational feasibility and sharp endpoint bounds across the entire kite for balanced semiprime, Heath-Brown (`b₂ = 1/5`), and optimal small-factor tiers.
5. `kuznetsov_favorable_regime_exact`: Exact verification that `X < 1` for all `t < a + b - 1` and exact single-Kloosterman Kuznetsov corner cutoff `(3 - θ) / (5(4 - θ))`.

## Verification Log

- Build: `lake env lean attack/lean/Goldbach/FactoredWeilKloostermanKite.lean` — exit 0, zero warnings.
- Banned-token scan: clean (`BANNED_NONE`).
- Axiom audit (`#print axioms` on all 5 public theorems): `[propext, Classical.choice, Quot.sound]`.
- What remains open: frequencies `(3/25, 1/5]` with classical Weil alone, and unfactored `(prime q × prime m)` pairs (which carry the prime-pair signal itself per Wave 46).
