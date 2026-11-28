# checker — local proof checker and run log

`checker/check.py` is stdlib-only Python 3. It checks submitted files, runs
Lean builds and independent Python verifiers, and records every run in an
append-only JSONL log. It never claims a result the underlying command did not
produce.

## Verdicts

- `ACCEPTED` — command exited 0 (or format check passed). For `lean` this means
  only "lake build exited 0"; run `file` too for the token/axiom audit.
- `REJECTED` — command ran and failed (nonzero exit or format violation).
- `FAULT` — the check could not run: missing script, missing toolchain (also
  detected from `lake`/elan error output), missing Python dependency, timeout,
  bad cwd, etc. A FAULT is **not** evidence against a proof or a claim.

Exit codes: `0` ACCEPTED, `1` REJECTED, `2` FAULT / usage error.

## Commands

```sh
# 1. cheap local format check (PASS/FAIL + reasons)
python3 checker/check.py file goldbach-grh-lean/lean/WeakGoldbach.lean

# 2. kernel check of a Lean module; lake is found via ~/.elan/bin on PATH
python3 checker/check.py lean WeakGoldbach \
    --cwd /home/eequaled/goldbach/goldbach-grh-lean/lean

# 3. independent verifier (any args after the script go to the script)
python3 checker/check.py verifier goldbach-grh-lean/verify/verify_bounds.py --help

# 4. replay a logged run by full id or unique prefix
python3 checker/check.py verdict 29232622dcd14735a7d1f4108e551bf2
```

`file` rejects `sorry`, `axiom`, `native_decide`, `unsafe` and `admit` (word
matches, Lean comments stripped first). For `*.lean` files it additionally
rejects double quotes, line-initial `#` commands (`#check`, `#eval`, ...) and
`import` statements after the first non-import line. Scans are conservative:
a forbidden token in a Python string or comment also counts.

`lean` runs `lake build <module>` with a 20 minute timeout. `verifier` runs
`python3 <script> [args...]` with a 10 minute timeout. Both capture combined
stdout/stderr and record the **last 20 lines** in the log.

## Log format

`checker/runs.jsonl` (created on first run), one JSON object per line:

```json
{"run_id": "<uuid4 hex>", "kind": "lean|verifier|file", "command": "...",
 "cwd": "...", "exit": 0, "started": "...Z", "ended": "...Z",
 "output_tail": "<last 20 lines>", "verdict": "ACCEPTED", "reason": "..."}
```

`verdict <run_id>` prints that object pretty-printed. Set `GOLDBACH_RUNS_LOG`
to redirect the log for isolated testing.

## Honesty rules

1. A passing `lake build` does not by itself mean "no sorry / allowed axioms only":
   run `file` on the relevant sources and record both runs.
2. Timeout, missing `lake`, missing verifier or bad cwd produce `FAULT`, never
   `REJECTED`. Do not turn a FAULT into a claim either way.
3. Every submission from `desk` must be re-verified here by the parent before
   it is marked `checked` in `map/claims.json`.

## Strict checks for Goldbach modules

From the repository root, prepare the pinned toolchain and Mathlib cache with
`cd attack/lean && lake exe cache get Mathlib`. Then run from the repository root:

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/ClippedCofactorRows.lean attack/audit/W39_CLIPPED_ROWS.statement
```

The theorem has the name of its Lake module, here `Goldbach.ClippedCofactorRows`.
The statement file contains one Lean term giving the expected type. Its names
must resolve in Mathlib and `Goldbach.Basic`. Source screening is a separate
command, `python3 attack/checker/check.py file <lean-file>`.

For the attack project the wrapper builds a private instance of the vendored
Apache-2.0 verifier. It binds the library to `Goldbach`, the definitions root
to `Goldbach.Basic`, and the launcher to Lake on the pinned toolchain. The
vendored driver retains the project lock, committed configuration checks,
verifier hash, second kernel pass, axiom walk and statement check. The run log
records the statement digest and, on acceptance, the source manifest.

Standalone statements can declare a smaller pinned library context using repeated
`--statement-import MODULE` arguments. The checker elaborates the recorded
type in that context and replays the project declarations against it. Select
these imports when recording the statement and preserve their order with the
audit. Include `Init` for the usual Lean prelude. Definitions from the project
are outside the standalone statement vocabulary. The run log records the
exact import list, statement digest and accepted source manifest. For example:

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/ClippedCofactorRows.lean attack/audit/W39_CLIPPED_ROWS.statement --statement-import Init --statement-import Std
```

The run log contains end-to-end controls for this adapter. Run
`79fd3b9e0a1940c5bdacd14f6ab5d1c7` accepted the recorded Wave 39 theorem.
Run `99fd282db5204bc4b48651034e0230d8` supplied the same proof with the
recorded type `False` and returned `REJECTED (statement)`.
Run `86330eaa823c4c278cd0461e163bb6cb` tested a theorem relying on a fresh
axiom and returned `REJECTED (axiom)`.

For a single unsplit proof module whose direct imports are already in the
trusted statement environment and are external to the project, the adapter
reads the module's complete Lean artifact once. The same kernel replay,
axiom walk and exact-statement checks then operate on its constants. For
a split module or a proof with further dependencies the verifier loads the
full import graph.

With single-file import reuse enabled, run `08acb852bfa5405c97144f57987ed9a9`
accepted the Wave 39 statement. Control `41814bb4346b4e1cbcb40c80c669986a`
imported that theorem from a separate project module and replayed both
modules. Wrong-statement control `497c7b58b4b84291b023d3bc6b6dbf7d` and
forbidden-axiom control `2d890ce9deb245c7acaff69ace0e19fa` were rejected.
These controls use the recorded standalone library context.
