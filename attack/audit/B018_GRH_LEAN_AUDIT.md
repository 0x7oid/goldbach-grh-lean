# Audit of `lsernau/grh-lean` and Verified GRH-to-PlattGRH Bridge (B-018)

[Issue #14](https://github.com/nisbenz/goldbach-grh-lean/issues/14) (`B-018`, milestone M0) asks to pin and audit `lsernau/grh-lean` (Apache-2.0) and evaluate discharging this repository's GRH/ERH axioms. This audit records:

1. Exact pinned revisions, toolchains, transitive dependency alignment, and comment-stripped source scans for `lsernau/grh-lean` and its companion `calr3/ternary-goldbach` ([Issue #15](https://github.com/nisbenz/goldbach-grh-lean/issues/15) / `B-019`).
2. Why naive M0 (importing `lsernau/grh-lean` into `lean/WeakGoldbach/` to discharge its GRH axioms) is structurally blocked without replacing uninterpreted symbols and re-formalizing explicit circle-method bounds.
3. A **strictly kernel-checked bridge theorem** (`Goldbach.GrhPlattBridge`, Lean 4.36.0) proving that `lsernau/grh-lean`'s `PrimitiveDirichletLZerosOnLine` directly implies `calr3/ternary-goldbach`'s `PlattGRH` hypothesis and combines with `calr3`'s two main theorems to yield `GoldbachAttack.WeakGoldbachFrom (10 ^ 27)` (zero finite hypotheses) and `GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) → GoldbachAttack.WeakGoldbach`.

**Honesty boundary (`AGENTS.md` §0):** Neither `lsernau/grh-lean` nor `calr3/ternary-goldbach` has been locally kernel-replayed on this 15 GiB RAM machine (upstream builds require 24–64 GiB RAM and hours/days). Their proofs therefore remain `external` / unverified by our own kernel, `B-018` remains `open`, and **pointwise Strong (Binary) Goldbach remains open** even under GRH. Only the interface bridge `Goldbach.GrhPlattBridge` is promoted to `checked`.

---

## 1. Pinned Upstream Revisions and Toolchain Alignment

| Project | Pinned Commit | Lean Toolchain | Mathlib Commit (`lake-manifest.json`) | License |
|---|---|---|---|---|
| `lsernau/grh-lean` (`grh-compact/`) | `72fead102f663d5c7a407964a13dc0cf9d977207` | `leanprover/lean4:v4.35.0` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0 |
| `calr3/ternary-goldbach` | `393d56d4bc4502a2e613e06cf8e13cc28d2a819c` | `leanprover/lean4:v4.35.0` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0 |
| `attack/lean` (this repo) | local `main` | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | — |
| `lean/` (`WeakGoldbach`, this repo) | local `main` | `leanprover/lean4:v4.16.0` | `a6276f4c6097675b1cf5ebd49b1146b735f38c02` | — |

Key dependency findings comparing `repos/grh-lean/grh-compact/lake-manifest.json` against `repos/ternary-goldbach/lake-manifest.json`:

- **Exact toolchain and Mathlib match:** Both external repositories pin Lean `v4.35.0` and the exact same Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Zero transitive package conflicts:** All 9 shared packages (`mathlib`, `batteries`, `Qq`, `aesop`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `plausible`, `Cli`) match commit-for-commit. `calr3/ternary-goldbach` adds only `RSBounds` (`82d7a55f02e52cd071cd8ed800cc889a23ad3e61`) and its self-reference `TernaryGoldbach`.
- **Zero module-name collisions across default libraries:** `grh-compact/src` has 794 `.lean` modules (`Lib.*`, `New.*`, `Statements`, `Main`); `TernaryGoldbach` has 454 `.lean` modules (`TernaryGoldbach.*`). Their intersection is empty (`[]`). *(Note: both repositories define a non-default root `Challenge` library for Comparator; a combined `v4.35.0` umbrella package should import `Main` / `Statements` and `TernaryGoldbach.MainTheorems` directly rather than `Challenge`.)*

---

## 2. Independent Comment-Stripped Source Audit

Scanning every `.lean` file in the proof trees with Lean line (`--`) and nested block (`/- ... -/`) comments stripped:

| Tree | `.lean` Files | `sorry` | `admit` | `axiom` | `native_decide` | `implemented_by` | `unsafe` | `extern` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `lsernau/grh-lean/grh-compact/src` | 794 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `calr3/ternary-goldbach/TernaryGoldbach` | 454 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Exported theorems in `lsernau/grh-lean/grh-compact/src/Main.lean` (types in `src/Statements.lean`, importing only `Mathlib`):

- `riemannHypothesis : RiemannHypothesis`
- `riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`
- `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`
- `LFunction_eq_zero_re : DirichletLZerosOnLine`
- `LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`

`grh-compact/comparator.json` checks all five declarations against `Challenge.lean` with `enable_nanoda: true` and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.

Resource requirements documented upstream (exceeding this 15 GiB RAM host):

- `lsernau/grh-lean/grh-compact`: 1–2 hours on 12 cores, **24 GB RAM** for `lake build`; **64 GB RAM** for Comparator replay.
- `calr3/ternary-goldbach`: **16–32 GB RAM** and ~30 GB disk for build + Comparator replay (~98 h single-threaded kernel replay reported by Steve Hubbard).

---

## 3. Why Naive M0 Cannot Discharge `lean/WeakGoldbach/` Axioms Directly

Auditing all 17 declared axioms in `lean/WeakGoldbach/` reveals a structural obstruction to directly importing `lsernau/grh-lean` into `lean/WeakGoldbach/`:

| File | Axiom | Category | Why `grh-lean` alone cannot discharge it |
|---|---|---|---|
| `Analytic.lean` | `R_total`, `M_coeff` | 2 uninterpreted `ℕ → ℝ` symbols | Opaque axioms with no definitions; bounds on them are logically unprovable from GRH without first defining the exponential sums in Mathlib |
| `Analytic.lean` | `grh_arc_error_bound`, `major_arc_main_term_lower_bound`, `prime_power_subtraction_bound` | 3 downstream circle-method bounds | Require formalizing Lemmas 1–5 of `proof/weak_goldbach_proof.md` (BMOR 2021, Backlund 1918, Rosser–Schoenfeld 1962) on defined functions |
| `BinaryExceptional.lean` | `R2_total`, `M2_coeff`, `T_trunc`, `U_tail`, `S2_series`, `J_int` | 6 uninterpreted symbols | Same opaque-symbol obstruction |
| `BinaryExceptional.lean` | `grh_binary_arc_L2_bound`, `binary_singular_integral_bounds`, `binary_singular_series_bounds`, `binary_prime_power_bound` | 4 downstream circle-method bounds | Require formalizing Lemmas 1–5 of `proof/binary_goldbach_exceptional_proof.md` on defined functions |
| `Main.lean` | `binaryGoldbach_4e18` | Finite computation (`4 * 10^18`) | Independent of GRH (tracked by `B-007` / `B-019`) |
| `Main.lean` | `certified_prime_ladder_1e22` | Finite Pratt ladder (`4e18` → `1e22`) | Independent of GRH; replayable from `verify/ladder_certs.json.gz` via `Pratt.lean` or replaced by `calr3`'s kernel-checked Proth ladder |

In addition, `lean/WeakGoldbach/` is pinned to Lean `v4.16.0` (19 minor releases behind `v4.35.0`), so adding `lsernau/grh-lean` as a Lake dependency of `lean/` is impossible without porting `lean/` to `v4.35.0`.

**Consequence for the two targets in Issue #14:**
1. **Weak (Ternary) Goldbach:** Rather than re-formalizing Lemmas 1–5 of `proof/weak_goldbach_proof.md` in `lean/WeakGoldbach/`, the shortest zero-axiom path is routing through `calr3/ternary-goldbach` (`B-019`), which already formalizes Helfgott's circle method on the exact same `v4.35.0` / Mathlib `56a00585` commit and takes only `PlattGRH` + `BinaryGoldbachInput` as explicit hypotheses.
2. **Binary Goldbach Exceptional Set (`E(X) ≤ 2,000,000 √X (log X)^3`):** Discharging its 10 analytic axioms genuinely requires either formalizing Lemmas 1–5 of `proof/binary_goldbach_exceptional_proof.md` on `v4.35.0` atop `lsernau/grh-lean`, or auditing sibling formalizations (such as `subfish-zhou/conditional-goldbach-lean`).

---

## 4. Kernel-Checked Bridge Theorem (`Goldbach.GrhPlattBridge`)

`attack/lean/Goldbach/GrhPlattBridge.lean` proves the exact statement-level bridge recorded in `attack/audit/B018_GRH_PLATT_BRIDGE.statement`:

- `lsernau/grh-lean`'s `PrimitiveDirichletLZerosOnLine` uses the exact same Mathlib predicate `DirichletCharacter.LFunction χ s = 0` and `χ.IsPrimitive` as `calr3/ternary-goldbach`'s `PlattGRH` (`TernaryGoldbach/Statement.lean`), so `PrimitiveDirichletLZerosOnLine → PlattGRH` holds directly without any intermediate analytic gap.
- `GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18)` (`2 < n → n ≤ 4 * 10^18 → Even n`) implies `calr3`'s `BinaryGoldbachInput` (`Even n → 4 ≤ n → n ≤ 4 * 10^18`) with `n = p + q` rewritten to `p + q = n`.
- Combining `PrimitiveDirichletLZerosOnLine` with the types of `calr3`'s `ternary_goldbach_large_of_hypotheses` and `ternary_goldbach_of_hypotheses` yields:
  1. `GoldbachAttack.WeakGoldbachFrom (10 ^ 27)` (zero finite-range hypotheses); and
  2. `GoldbachAttack.BinaryGoldbachUpTo (4 * 10 ^ 18) → GoldbachAttack.WeakGoldbach` (reducing Weak Goldbach's trust base from 7 custom axioms to 1 explicit finite-range hypothesis once both `v4.35.0` repos are replayed).

### Verification

- **Source scan:** `python3 attack/checker/check.py file attack/lean/Goldbach/GrhPlattBridge.lean` → `ACCEPTED` (run `c0d5fc8030074199b7879b3cab42f84d`, exit 0).
- **Strict kernel replay:**
  ```sh
  python3 attack/checker/strict_check.py \
    attack/lean/Goldbach/GrhPlattBridge.lean \
    attack/audit/B018_GRH_PLATT_BRIDGE.statement \
    --statement-import Mathlib.NumberTheory.LSeries.DirichletContinuation \
    --statement-import Mathlib.Data.Nat.Prime.Basic
  ```
  Run `97e51a5a9c304771a7be6aaa3da5ccdb` returned:
  ```text
  ACCEPTED (check): Goldbach.GrhPlattBridge; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 3 constants of [Goldbach.GrhPlattBridge]
  ```
  Accepted module SHA-256: `16a3bf0af502b424a9d62b7dde853e37ecba991cd7551b1ec0df7318c08d1f66`.
  Desk submission ID: `d78cfc1766054a24a03d6527689ba5f6`.
- **Independent definitional compatibility & axiom check:** verified in `attack/lean` against `Goldbach.Basic` plus the verbatim definitions of `PrimitiveDirichletLZerosOnLine` (`grh-compact/src/Statements.lean`), `PlattGRH`, `BinaryGoldbachInput`, `TernaryGoldbachFrom`, and `Statement` (`TernaryGoldbach/Statement.lean`). The check exited 0 and reported:
  ```text
  'Goldbach.GrhPlattBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

---

## 5. High-Memory Combined Replay Blueprint (`v4.35.0`, 32–64 GiB RAM)

Because both upstream packages pin Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with zero package or module collisions, a high-memory verification host (≥ 32 GiB RAM for `lake build`, ≥ 64 GiB RAM for Comparator) can discharge `PlattGRH` end-to-end in a pinned `v4.35.0` umbrella project:

```toml
# lean-toolchain: leanprover/lean4:v4.35.0
name = "goldbach_m0_replay"

[[require]]
name = "GRH"
path = "repos/grh-lean/grh-compact"   # pinned to 72fead102f663d5c7a407964a13dc0cf9d977207

[[require]]
name = "TernaryGoldbach"
path = "repos/ternary-goldbach"       # pinned to 393d56d4bc4502a2e613e06cf8e13cc28d2a819c
```

```lean
import Main                         -- lsernau/grh-lean: LFunction_eq_zero_re_of_isPrimitive
import TernaryGoldbach.MainTheorems -- calr3/ternary-goldbach: ternary_goldbach*_of_hypotheses

theorem plattGRH_proved : TernaryGoldbach.PlattGRH := fun q _ χ hprim =>
  ⟨fun _ _ ρ h0 hpos hlt _ => LFunction_eq_zero_re_of_isPrimitive q χ hprim ρ hpos hlt h0,
   fun _ _ ρ h0 hpos hlt _ => LFunction_eq_zero_re_of_isPrimitive q χ hprim ρ hpos hlt h0⟩

theorem weak_goldbach_from_1e27_unconditional :
    TernaryGoldbach.TernaryGoldbachFrom (10 ^ 27) :=
  TernaryGoldbach.ternary_goldbach_large_of_hypotheses plattGRH_proved

theorem weak_goldbach_of_binary_4e18 (hBG : TernaryGoldbach.BinaryGoldbachInput) :
    TernaryGoldbach.Statement :=
  TernaryGoldbach.ternary_goldbach_of_hypotheses plattGRH_proved hBG
```

## Remaining Open Work on B-018

1. Run the pinned `v4.35.0` combined build + `#print axioms` / Comparator replay on a 32–64 GiB RAM machine and record the run in `attack/checker/runs.jsonl`.
2. Decide how to discharge the 10 analytic axioms in `lean/WeakGoldbach/BinaryExceptional.lean` (re-formalize Lemmas 1–5 on `v4.35.0` atop `lsernau/grh-lean`, or audit `subfish-zhou/conditional-goldbach-lean`).
3. Pointwise Strong (Binary) Goldbach remains open even after GRH is discharged.
