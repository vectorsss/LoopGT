import Lean

/-!
# The audit's check of one target

Frozen: only a human changes this file. `loopgt/core/lean_audit.py` runs it
at the repository root, after the modules are built:

    lake env lean --run <this file> [--claim] <theorem> <statement> <module>...

It loads the modules as data and reads from the declarations they hold:

* whether the type of `<theorem>` is `<statement>`, a proposition, up to
  unfolding of definitions, as Lean's kernel decides it;
* with `--claim`, whether the statement could hold vacuously (below);
* the axioms that `<theorem>` depends on, with the module that declares each;
* the module that declares `<statement>`, so that the audit can require it
  to be the sealed module that states the target, and not a proof module
  that brings in a statement of its own under a name that the sealed module
  does not declare.

## Statements that could hold vacuously

`Holds`, `Bounded`, `Weaker`, `NeverExceeds` and `LowersUpperBound` of
`LoopGT.Core` say something of every valid instance that satisfies a
condition. If no valid instance satisfies it, they hold, whatever they say. So
the statement of a claim that uses one states, as a conjunct beside it, that
some valid instance satisfies that condition: `Witness F cond ∧ Bounded F cond
quantity bound`, for the same family and condition, as the kernel decides.

The check splits the statement into its conjuncts, unfolding at their heads
the definitions of the library outside its Core: the Setup's, a challenge's
and the claim's own. Each conjunct that applies one of those five predicates
needs a conjunct `Witness` of its family and condition. Any other conjunct but
such a `Witness` may apply one of them only where its holding vacuously cannot
make the statement true: under `¬`, or left of an implication, an odd number
of times. A refutation, the negation of such a statement, passes. The check
reads every definition of the library that the conjunct uses, and reports a
declaration of the library whose value it cannot read, and an occurrence under
any other constant than `¬`, `∧`, `∨`, `∃` and those definitions, as though it
were in the wrong place. Otherwise it reports the statement as vacuous.

This file imports nothing but Lean, so the audited files cannot change how it
is read: none of their notation, macros or elaborators applies here, and no
coercion of theirs can be inserted. None of their code runs either: the
modules are loaded without their environment extensions, so no initializer
runs, and the axioms are collected from the declarations themselves, not
from what the modules recorded about them.

The kernel does not check the loaded declarations again. A module built with
the kernel switched off is caught by the Lean lint in CI, not here
(`docs/verification.md`).

It prints exactly one line: `loopgt-audit: ` and a JSON object, one of

* `{"status": "checked", "axioms": [{"name": ..., "module": ...}, ...],
  "statement_module": ...}`;
* `{"status": "mismatch", "reason": ...}`, when the modules do not load
  together, a declaration is missing, unsafe or universe-polymorphic, the
  statement is not a proposition, or the theorem's type is not the statement;
* `{"status": "vacuous", "reason": ...}`, with `--claim`, when the statement
  could hold vacuously.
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

/-- The predicates of `LoopGT.Core` that hold vacuously where no valid instance satisfies their
condition: each with the positions of its family and of that condition among its arguments. -/
def universals : List (Name × Nat × Nat) :=
  [(`LoopGT.Holds, 0, 1), (`LoopGT.Bounded, 2, 3), (`LoopGT.Weaker, 0, 2),
   (`LoopGT.NeverExceeds, 1, 2), (`LoopGT.LowersUpperBound, 2, 3)]

/-- Whether `name` is declared in the library outside its Core: by a Setup, a challenge or a
claim, which is where a statement could hide a predicate of the Core. -/
def inLibrary (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    match env.allImportedModuleNames[idx.toNat]? with
    | some module => module.getRoot == `LoopGT && module != `LoopGT.Core
    | none => false
  | none => false

/-- What the check makes of a constant that it meets in a statement. -/
inductive Unfolding where
  /-- A definition of the library, with its value at the given universe levels. -/
  | value (expr : Expr)
  /-- A declaration of the library whose value the check cannot read. -/
  | hidden
  /-- Anything else: a declaration outside the library, or a theorem or a type of it. -/
  | leaf

/-- How the check unfolds the constant `name` at the universe levels `levels`. -/
def unfolding (env : Environment) (name : Name) (levels : List Level) : Unfolding :=
  if !inLibrary env name then .leaf else
  match env.find? name with
  | some (.defnInfo info) => .value (info.value.instantiateLevelParams info.levelParams levels)
  | some (.thmInfo _) | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => .leaf
  | _ => .hidden

/-- The conjuncts of a proposition: its `∧`-parts, after unfolding the library's definitions at
their heads, at most `fuel` times. -/
partial def conjuncts (env : Environment) (fuel : Nat) (e : Expr) : List Expr :=
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``And 2 then
    conjuncts env fuel (e.getArg! 0) ++ conjuncts env fuel (e.getArg! 1)
  else
    match e.getAppFn with
    | .const name levels =>
      match unfolding env name levels with
      | .value value =>
        if fuel == 0 then [e] else conjuncts env (fuel - 1) (value.beta e.getAppArgs)
      | _ => [e]
    | _ => [e]

/-- Where a proposition sits in a statement: where its holding makes the statement true
(`positive`), where it makes the statement stronger (`negative`), or where the check does not
tell (`both`). -/
inductive Polarity where
  | positive
  | negative
  | both
  deriving BEq, Hashable

/-- The polarity under `¬` and left of an implication. -/
def Polarity.flip : Polarity → Polarity
  | .positive => .negative
  | .negative => .positive
  | .both => .both

/-- Whether any of `es` satisfies `p`, in order. -/
def anyM {m : Type → Type} [Monad m] (p : Expr → m Bool) (es : List Expr) : m Bool := do
  for e in es do
    if ← p e then return true
  return false

/-- Whether `e`, at `polarity`, applies a predicate of `universals` other than negatively, or
mentions a declaration of the library whose value the check cannot read (module docstring). It
unfolds the library's definitions on the way, each once at each polarity. -/
partial def hides (env : Environment) (polarity : Polarity) (e : Expr) :
    StateM (Std.HashSet (Name × Polarity)) Bool := do
  let e := e.headBeta
  match e.getAppFn with
  | .const name levels =>
    let args := e.getAppArgs.toList
    if universals.any (·.1 == name) then
      if polarity != .negative then return true
      return ← anyM (hides env .both) args
    match name, args with
    | ``Not, [a] => hides env polarity.flip a
    | ``And, [a, b] | ``Or, [a, b] =>
      return (← hides env polarity a) || (← hides env polarity b)
    | ``Exists, [α, p] => return (← hides env .both α) || (← hides env polarity p)
    | _, _ =>
      let inside ← match unfolding env name levels with
        | .value value =>
          if (← get).contains (name, polarity) then pure false else do
            modify (·.insert (name, polarity))
            hides env polarity value
        | .hidden => pure true
        | .leaf => pure false
      if inside then return true
      anyM (hides env .both) args
  | .forallE _ t b _ => return (← hides env polarity.flip t) || (← hides env polarity b)
  | .lam _ t b _ => return (← hides env .both t) || (← hides env polarity b)
  | .letE _ t v b _ =>
    return (← hides env .both t) || (← hides env .both v) || (← hides env polarity b)
  | .mdata _ b => hides env polarity b
  | .proj _ _ b => hides env .both b
  | .app f a => return (← hides env .both f) || (← hides env .both a)
  | _ => return false

/-- The name, the family and the condition of an application of a predicate of `universals`. -/
def universal? (e : Expr) : Option (Name × Expr × Expr) := do
  let .const name _ := e.getAppFn | none
  let (_, family, condition) ← universals.find? (·.1 == name)
  let args := e.getAppArgs
  guard (condition < args.size)
  return (name, args[family]!, args[condition]!)

/-- Why the statement `statementName` could hold vacuously, or `none` (module docstring). -/
def vacuity (env : Environment) (statementName : Name) : Option String := Id.run do
  let parts := conjuncts env 64 (.const statementName [])
  let witnesses := parts.filterMap fun part =>
    if part.isAppOfArity `LoopGT.Witness 2 then some (part.getArg! 0, part.getArg! 1) else none
  for part in parts do
    match universal? part with
    | some (name, family, condition) =>
      let shown := witnesses.any fun (family', condition') =>
        Kernel.isDefEqGuarded env {} family family' &&
          Kernel.isDefEqGuarded env {} condition condition'
      unless shown do
        return some s!"{name} holds vacuously where no valid instance satisfies its \
          condition, and no conjunct LoopGT.Witness of the same family and condition shows \
          one that does"
    | none =>
      if !part.isAppOfArity `LoopGT.Witness 2 &&
          Id.run ((hides env .positive part).run' {}) then
        return some s!"{statementName} uses a predicate that holds vacuously where no valid \
          instance satisfies its condition, or a declaration whose value cannot be read, \
          where its holding could make the statement true, and not as a conjunct beside its \
          LoopGT.Witness"
  return none

/-- Checks `theoremName` against `statementName` and reports the result; with `claim`, also
whether the statement could hold vacuously (module docstring). -/
def check (env : Environment) (claim : Bool) (theoremName statementName : Name) :
    IO Unit := do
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
  if claim then
    if let some reason := vacuity env statementName then
      return ← report [("status", "vacuous"), ("reason", reason)]
  let axioms := (collectAxioms theoremName : EnvM (Array Name)).run' env
  let entries := axioms.map fun name =>
    Json.mkObj [("name", toString name), ("module", moduleOf env name)]
  report [("status", "checked"), ("axioms", Json.arr entries),
    ("statement_module", moduleOf env statementName)]

def main (args : List String) : IO UInt32 := do
  let (claim, args) := match args with
    | "--claim" :: rest => (true, rest)
    | _ => (false, args)
  let theoremArg :: statementArg :: modules@(_ :: _) := args
    | IO.eprintln "usage: AuditCheck.lean [--claim] <theorem> <statement> <module>..."
      return 2
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  try
    let env ← importModules imports {}
    check env claim theoremArg.toName statementArg.toName
  catch error =>
    mismatch s!"the modules do not load together: {error}"
  return 0
