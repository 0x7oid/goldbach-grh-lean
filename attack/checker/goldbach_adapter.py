"""Instantiate the Apache-2.0 pequalnp checker for the Goldbach Lake project.

The adapter binds the project and trusted statement imports, selects the Lake
launcher, and avoids loading shared libraries twice for single-file proofs.
The vendored kernel replay, axiom walk, statement comparison and build
integrity checks run in a private instance outside the tree it judges.
"""
from pathlib import Path
import re


def replace_binding(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"vendored checker binding changed: {old}")
    return source.replace(old, new)


def prepare(instance: Path, attack: Path, imports=()) -> Path:
    vendor = attack / "vendor/pequalnp"
    lean_dir = instance / "lean"
    tools_dir = instance / "tools"
    lean_dir.mkdir()
    tools_dir.mkdir()
    driver = (vendor / "tools/check-lean.mjs").read_text()
    for old, new in (
        ("const DEFS_ROOT = 'PEqualNP.Defs'", "const DEFS_ROOT = 'Goldbach.Basic'"),
        ("const LIBRARIES = ['PEqualNP', 'CheckerSuite']", "const LIBRARIES = ['Goldbach']"),
        # This repository has no pequalnp fleet queue. The driver's per-tree
        # lock still serializes the complete build and verification transaction.
        ("const SHIM = join(dirname(CHECKER_LEAN_DIR), 'tools', 'bin', 'lake')",
         "const SHIM = 'lake'"),
    ):
        driver = replace_binding(driver, old, new)
    verifier = (vendor / "lean/CheckLemma.lean").read_text()
    verifier = replace_binding(verifier, "[`PEqualNP, `CheckerSuite]", "[`Goldbach]")
    verifier = replace_binding(verifier, "def defsRoot : Name := `PEqualNP.Defs",
                               "def defsRoot : Name := `Goldbach.Basic")
    if imports:
        # These imports belong to the recorded specification. Never infer them
        # from the submission; it cannot supply notation or instances here.
        for module in imports:
            if module in {"Init", "Std", "Lean"}:
                continue
            if not re.fullmatch(r"Mathlib(?:\.[A-Za-z][A-Za-z0-9_]*)+", module):
                raise ValueError(f"expected a pinned library module, got {module}")
            source = attack / "lean/.lake/packages/mathlib" / (module.replace(".", "/") + ".lean")
            if not source.is_file():
                raise ValueError(f"missing pinned library module: {module}")
        array = "#[" + ", ".join("{ module := `" + m + " }" for m in imports) + "]"
        verifier = replace_binding(verifier,
            "#[{ module := statementLibrary }, { module := defsRoot }]", array)
        # In standalone mode even the project's definitions root is outside
        # the statement vocabulary; anything imported by the proof is replayed.
        verifier = replace_binding(verifier,
            "def isDefs (m : Name) : Bool := m == defsRoot || defsRoot.isPrefixOf m",
            "def isDefs (_ : Name) : Bool := false")
    # In a single-file submission whose entire import closure already belongs
    # to the trusted statement environment, only the new module contributes
    # project constants. Read its complete, unsplit .olean. Split-module
    # artifacts and submissions with further dependencies use the upstream load.
    verifier = replace_binding(verifier,
        "  let full ← importModules #[{ module := mod }] {} (trustLevel := 0)\n"
        "  let names := full.header.moduleNames",
        """  let (candidate, _region) ← readModuleData (← findOLean mod)
  let (names, proofData) ← do
    if !candidate.isModule && !stmtModules.contains mod &&
        candidate.imports.all (fun i => !isProject i.module && stmtModules.contains i.module) then
      pure (#[mod], #[candidate])
    else
      let full ← importModules #[{ module := mod }] {} (trustLevel := 0)
      pure (full.header.moduleNames, full.header.moduleData)""")
    verifier = replace_binding(verifier, "let d := full.header.moduleData[i]!",
                               "let d := proofData[i]!")
    (lean_dir / "CheckLemma.lean").write_text(verifier)
    (lean_dir / "lakefile.toml").write_text(
        'name = "goldbach_verifier"\n[[lean_exe]]\nname = "checklemma"\n'
        'root = "CheckLemma"\nsupportInterpreter = true\n'
    )
    (lean_dir / "lean-toolchain").write_bytes((attack / "lean/lean-toolchain").read_bytes())
    (instance / "LICENSE").write_bytes((vendor / "LICENSE").read_bytes())
    script = tools_dir / "check-lean.mjs"
    script.write_text(driver)
    return script
