#!/usr/bin/env python3
"""Strict checker wrapper — uses the VENDORED Apache-2.0 pequalnp checker.

This is the real check: kernel re-check of every declaration, banned-axiom audit, and exact
statement match. The local checker/check.py handles quick format checks; this wrapper runs the
vendored tools/check-lean.mjs against a submitted Lean file + statement file.

Attribution: brilliant-hq/pequalnp-proofs, Apache 2.0 (see vendor/pequalnp/README.md + LICENSE).
Do NOT modify the vendored checker — adapt inputs around it instead.

Usage:
  python3 checker/strict_check.py <lean_file> <statement_file> [check|refute]
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import shlex
import subprocess
import sys
import tempfile
import uuid

from goldbach_adapter import prepare

ROOT = pathlib.Path(__file__).resolve().parent.parent
CHECKER = ROOT / "vendor/pequalnp/tools/check-lean.mjs"
RUNS = ROOT / "checker/runs.jsonl"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_file")
    ap.add_argument("statement_file")
    ap.add_argument("kind", nargs="?", default="check", choices=["check", "refute"])
    ap.add_argument("--statement-import", action="append", default=[], metavar="MODULE",
                    help="pinned library import for a standalone Goldbach statement (repeatable)")
    a = ap.parse_args()

    if not CHECKER.exists():
        print(f"FAULT: vendored checker missing: {CHECKER}"); return 2
    if not pathlib.Path(a.lean_file).exists():
        print(f"FAULT: lean file missing: {a.lean_file}"); return 2
    if not pathlib.Path(a.statement_file).exists():
        print(f"FAULT: statement file missing: {a.statement_file}"); return 2

    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    proof = pathlib.Path(a.lean_file).resolve()
    statement = pathlib.Path(a.statement_file).resolve()
    command = shlex.join([sys.executable, str(pathlib.Path(__file__).resolve()),
                          str(proof), str(statement), a.kind,
                          *(arg for m in a.statement_import for arg in ("--statement-import", m))])
    print("RUN:", command, flush=True)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    run_id = uuid.uuid4().hex
    metadata = {}
    try:
        with tempfile.TemporaryDirectory(prefix="goldbach-check-") as temp:
            directory = pathlib.Path(temp)
            # Keep the input that the run record identifies, even if the caller
            # updates their statement file while Lake is building.
            snapshot = directory / "statement"
            snapshot.write_bytes(statement.read_bytes())
            metadata["statement_sha256"] = hashlib.sha256(snapshot.read_bytes()).hexdigest()
            driver = CHECKER
            if proof.is_relative_to(ROOT / "lean/Goldbach"):
                driver = prepare(directory, ROOT, a.statement_import)
                env["PEQUALNP_REPO_ROOT"] = str(ROOT)
                metadata["project"] = "Goldbach"
                metadata["statement_imports"] = a.statement_import or ["Mathlib", "Goldbach.Basic"]
            elif a.statement_import:
                raise ValueError("--statement-import requires a Goldbach module")
            cmd = ["node", str(driver), str(proof), str(snapshot), a.kind]
            r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True,
                               text=True, timeout=1800)
            code = r.returncode
            out = r.stdout + r.stderr
            if code == 0:
                manifest = next(line[9:] for line in r.stdout.splitlines()
                                if line.startswith("MANIFEST "))
                metadata["manifest"] = json.loads(manifest)
    except (OSError, ValueError, StopIteration, subprocess.TimeoutExpired) as exc:
        code, out = 3, f"CHECKER FAULT: {exc}"
    verdict = "ACCEPTED" if code == 0 else ("REJECTED" if code == 1 else "FAULT")
    print(out[-4000:])
    print(f"STRICT VERDICT: {verdict} (exit {code}; run {run_id})")
    with RUNS.open("a") as f:
        f.write(json.dumps({
            "run_id": run_id, "kind": "strict_" + a.kind,
            "command": command, "cwd": str(ROOT), "exit": code,
            "verdict": verdict, "started": started, "output_tail": out[-3000:], **metadata,
        }) + "\n")
    return 0 if verdict == "ACCEPTED" else (1 if verdict == "REJECTED" else 2)

if __name__ == "__main__":
    sys.exit(main())
