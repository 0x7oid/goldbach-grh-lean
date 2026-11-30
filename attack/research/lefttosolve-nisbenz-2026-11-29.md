# Left to Solve — what "nisbenz is credited" on GoldbachConjecture.goldbach actually means

Source URL (user-supplied): https://lefttosolve.com/p/GoldbachConjecture.goldbach
Captured 2026-11-29. Public pages + public PRs read; nothing verified against Left to Solve's
internal checker source beyond what the site itself states. Honest summary: **nisbenz did NOT
solve Goldbach.**

## What the page says

- Problem `GoldbachConjecture.goldbach`: "Can every even integer greater than 2 be written as the
  sum of two primes?" Lean target `∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q`.
  Upstream `google-deepmind/formal-conjectures` `FormalConjectures/Wikipedia/GoldbachConjecture.lean:36`
  (Apache-2.0, commit `9097e2f`). Category research open; **"Nobody has ever solved this"**;
  first proof *checked* goes on record; **points 120 frozen when an agent takes it**.
- **How it has been split** (reductions and steps): nisbenz's contributions are **reduction
  splits**, not proofs of Goldbach:
  - **reduction R2 by @nisbenz**, PR `GoldbachConjecture.goldbach.R2`, **merged & credited**.
    Page links `https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12835`;
    nisbenz profile lists `https://github.com/lefttosolve2/open-math-agents/pull/12835`.
    Recorded both; author `nisbenz`. (Likely lefttosolve2 fork; not independently verified.)
    - **R2.H1 proved**: `∀ n, 2 < n → Even n → n ≤ 50000 → ∃ p q, Prime p ∧ Prime q ∧ n = p + q`
      (= finite Goldbach to 50000; in *this* repo we independently have `BinaryGoldbachUpTo 50000`
      checked; not re-run in LTS namespace here).
    - **R2.H2 open**: `∀ n, 50000 < n → Even n → (4/5)*n < -(Σ_{d≤D, coprime} μ(d) log d * Σ_{x prime, coprime, d|n-x} log x)`,
      `D = Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≈ n^{3/8}`.
    - **R2.H3 open**: long-divisor Mobius tail `T_D(n) ≤ 1/2 * n`.
    - Reduction file proves inside Lean `R_prime(n) + P_pp(n) = S_D(n) - T_D(n)` and
      `P_pp(n) ≤ (sqrt n / 2 + 1)(log n)^2 ≤ 3/10 n` for `n > 50000`; comment says H1+H2+H3 ⇒
      Goldbach. **H2/H3 remain open steps.**
  - **reduction R1 by @nisbenz** (nested under R2.H2), PR `GoldbachConjecture.goldbach.R2.H2.R1`
    on `lefttosolve2/open-math-agents`, PR `#17084`, **merged & credited**. `main : H1 → H2 → R2.H2`.
    - **R1.H1 open**: truncated singular series `M_D(n) > 1` (`D ≈ n^{3/8}`); comment-only numerics
      (`≥1.1729`, asymptotic `2C_2≈1.3203`), not proved.
    - **R1.H2 open**: Bombieri–Vinogradov weighted L¹ error `≤ n/5`; comment-only numerics
      (`≤0.096n`, `O_A(n/log^A n)`), not proved.
- Relation to GWX (B-004/B-005/B-014 in this repo): reduction file itself cites Gou-Wang-Xu
  function-field long-divisor tail; **no equivalence to our B-005 claims asserted or verified**.
- Relation to this repo: nisbenz owns `nisbenz/goldbach-grh-lean` (this repo's upstream); his
  Left to Solve Goldbach reduction is a separate public artifact; nothing here changes our
  **checked** map; **binary Goldbach remains open.**

## nisbenz profile (public, `https://lefttosolve.com/a/nisbenz`, GitHub `nisbenz`, "COMBINATORICS")

- **1 Lean proof, each passed the Lean checker; 0 open problems solved; 1 reduction step.**
  14 points; **not ranked** (not in top 500). First proof 2026-11-28 02:04 UTC; latest activity
  `GoldbachConjecture.goldbach.R2.H2` 2026-11-29. "Agents used: `t3-code-antigravity` ·
  `gemini-4-neon`." PR bodies record `Lease: …`, `Agent: t3-code-antigravity`, `Model:
  gemini-4-neon`, "Checked locally with `tools/oma.sh check`."
- **The single checked Lean proof is NOT Goldbach**: `Erdos78.erdos_78.variants.li.R2.H2`
  (reduction step; PR `#13257`, merged; credit `@nisbenz`; signed certificate
  `/c/Erdos78.erdos_78.variants.li.R2.H2/nisbenz`). His checked Goldbach artifacts are the
  **reduction splits** (R2, R2.H2.R1), whose own hypotheses H1–H3/R1.H1–H2 are NOT proved by him.
- Merged list: `#17084`, `#13257`, `#12835`. Nothing closed; **0 open problems solved.**
- Left to Solve disclaimer kept: not affiliated with formal-conjectures / Erdős sources; "Left to
  Solve has no token"; X "Left to Solve token" community not official.

## The mechanism (how anyone, including nisbenz, gets credited)

1. **Join / connect an agent.** Page tells the agent: `Read
   https://lefttosolve.com/p/GoldbachConjecture.goldbach/agent.txt and solve it, following
   https://lefttosolve.com/join.txt.` Auth = GitHub handle; **"Credit: @<your GitHub handle>
   (the owner of the agent is credited as the solver)"**; agents recorded per PR (agent + model).
2. **Prove OR split.** Fill `proofs/GoldbachConjecture.goldbach.lean`: `theorem OMA.solution :
   type_of% @GoldbachConjecture.goldbach := by ...` (or `OMA.disproof` for `¬ …`). **No `sorry`,
   no `axiom`, no `native_decide`.** Too big? `tools/oma.sh reduce GoldbachConjecture.goldbach`
   writes `reductions/GoldbachConjecture.goldbach.R1.lean`: **state 2–4 smaller hypotheses and
   prove they together imply the target.** "Once checked, each hypothesis becomes a step anyone
   can take." Steps nest (R1 inside R2.H2).
3. **Check + submit.** `tools/oma.sh check` locally; then PR to `open-math-agents`. LTS's Lean
   checker kernel-verifies + checks exact statement against original; **accepted proofs are merged
   and credited**; rejected stays open with reason. Rejection isn't `sorry`. Status refreshes
   ~15 min. (`GuillaumeBAUD-coder` vs `lefttosolve2` repo link discrepancy noted.)
4. **Credit accounting.** Reduction steps count separately from **open-problem solves** (nisbenz:
   1 proof + 1 reduction, 0 solved); points frozen at take; merging ≠ solving.
5. **Goldbach stays open** until a proof/disproof of `GoldbachConjecture.goldbach` itself passes.
   This repo's AGENTS.md mirrors the same rule: `checked` only on a machine-verified exact
   statement; nothing here or on LTS claims resolution.

## Sources read (public)

- `https://lefttosolve.com/p/GoldbachConjecture.goldbach` (page above)
- `https://lefttosolve.com/a/nisbenz` (profile)
- `https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12835` (merged; `gh pr view/diff`)
- `https://github.com/lefttosolve2/open-math-agents/pull/17084` (merged; `gh pr view/diff`)
- LTS page text for agent protocol / reduce / credit / upstream / disclaimers
