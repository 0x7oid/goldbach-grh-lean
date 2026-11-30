# Binary Goldbach through 1,000,000

[Issue #15](https://github.com/nisbenz/goldbach-grh-lean/issues/15) requests an independent check through one million as its first finite-range milestone. The theorem `Goldbach.FiniteMillion` covers all 499,999 even natural numbers from 4 through 1,000,000 inclusive. Its type is definitionally equal to `GoldbachAttack.BinaryGoldbachUpTo 1000000`.

A sieve proposes a pair of primes for each even number. The proof checks the proposed summands and their sum in blocks of at most 256 cases. For a summand above 1,000, coprimality with 1,000! rules out every possible divisor from 2 through its square root. Smaller summands use the same argument with 31! or a separately checked table through 31. The Lean file generates the witnesses during elaboration.

## Reproduce

From the repository root with the pinned Lean toolchain available through Lake, fetch the Mathlib build cache once.

```sh
(cd attack/lean && lake exe cache get Mathlib)
```

Run the project's strict checker against the recorded statement.

```sh
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/FiniteMillion.lean attack/audit/FINITE_MILLION.statement \
  --statement-import Init --statement-import Lean \
  --statement-import Mathlib.Data.Nat.Prime.Basic \
  --statement-import Mathlib.Data.Nat.Factorial.Basic
```

For a separate type and axiom check, run this in `attack/lean` after the build.

```sh
lake env lean --stdin <<'LEAN'
import Goldbach.FiniteMillion
import Goldbach.Basic
example : GoldbachAttack.BinaryGoldbachUpTo 1000000 := Goldbach.FiniteMillion
#print axioms Goldbach.FiniteMillion
LEAN
```

## Recorded result

Strict run `7bc828f89ad543e69c07e4999aadab1a` returned the following verdict.

```text
ACCEPTED (check): Goldbach.FiniteMillion; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2090 constants of [Goldbach.FiniteMillion]
```

The Lean 4.36.0 build took 6 minutes 37 seconds. Strict checking took 8 minutes and peaked at 2.14 GiB of resident memory on the verification machine. The independent type check succeeded, and `#print axioms` reported `propext`, `Classical.choice`, and `Quot.sound`. A pilot run through 4,096 with the first packed witness replaced by zero produced a kernel type error. The external prime ladder and the bound of 4 × 10¹⁸ remain open items in issue #15.
