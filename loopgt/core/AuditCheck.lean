import Lean

/-!
# The audit's check of one target

Frozen: only a human changes this file. `loopgt/core/lean_audit.py` runs it
at the repository root, after the modules are built:

    lake env lean --run <this file> <theorem> <statement> <module>...

It loads the modules as data and reads two things from the declarations they
hold:

* whether the type of `<theorem>` is `<statement>`, a proposition, up to
  unfolding of definitions, as Lean's kernel decides it;
* the axioms that `<theorem>` depends on, with the module that declares each.

This file imports nothing but Lean, so the audited files cannot change how it
is read: none of their notation, macros or elaborators applies here, and no
coercion of theirs can be inserted. None of their code runs either: the
modules are loaded without their environment extensions, so no initializer
runs, and the axioms are collected from the declarations themselves, not
from what the modules recorded about them.

The kernel does not check the loaded declarations again. A module built with
the kernel switched off is caught by the Lean lint in CI, not here
(`docs/verification.md`).

It prints exactly one line: `loopgt-audit: ` and a JSON object, either

* `{"status": "checked", "axioms": [{"name": ..., "module": ...}, ...]}`, or
* `{"status": "mismatch", "reason": ...}`, when the modules do not load
  together, a declaration is missing, unsafe or universe-polymorphic, the
  statement is not a proposition, or the theorem's type is not the statement.
-/

open Lean

/-- The least monad that `collectAxioms` runs in: state over an environment. -/
abbrev EnvM := StateM Environment

instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv := modify

/-- Prints the one line of output. -/
def report (fields : List (String × Json)) : IO Unit :=
  IO.println s!"loopgt-audit: {(Json.mkObj fields).compress}"

/-- Reports that the theorem does not prove the statement. -/
def mismatch (reason : String) : IO Unit :=
  report [("status", "mismatch"), ("reason", reason)]

/-- The module that declares `name`, or `""` if no loaded module does. -/
def moduleOf (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name with
  | some idx => (env.allImportedModuleNames[idx.toNat]?.map toString).getD ""
  | none => ""

/-- Checks `theoremName` against `statementName` and reports the result. -/
def check (env : Environment) (theoremName statementName : Name) : IO Unit := do
  let some proof := env.find? theoremName
    | mismatch s!"no declaration {theoremName}"
  let some statement := env.find? statementName
    | mismatch s!"no declaration {statementName}"
  if proof.isUnsafe || statement.isUnsafe then
    return ← mismatch "an unsafe declaration"
  unless proof.levelParams.isEmpty && statement.levelParams.isEmpty do
    return ← mismatch "a declaration with universe parameters"
  unless Kernel.isDefEqGuarded env {} statement.type (.sort .zero) do
    return ← mismatch s!"{statementName} is not a proposition"
  unless Kernel.isDefEqGuarded env {} proof.type (.const statementName []) do
    return ← mismatch s!"the type of {theoremName} is not {statementName}"
  let axioms := (collectAxioms theoremName : EnvM (Array Name)).run' env
  let entries := axioms.map fun name =>
    Json.mkObj [("name", toString name), ("module", moduleOf env name)]
  report [("status", "checked"), ("axioms", Json.arr entries)]

def main (args : List String) : IO UInt32 := do
  let theoremArg :: statementArg :: modules@(_ :: _) := args
    | IO.eprintln "usage: AuditCheck.lean <theorem> <statement> <module>..."
      return 2
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  try
    let env ← importModules imports {}
    check env theoremArg.toName statementArg.toName
  catch error =>
    mismatch s!"the modules do not load together: {error}"
  return 0
