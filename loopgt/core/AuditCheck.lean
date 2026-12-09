import Lean

/-!
# The audit's check of one target

Frozen: only a human changes this file. `loopgt/core/lean_audit.py` runs it
at the repository root, after the modules are built:

    lake env lean --run <this file> [--claim] <theorem> <statement> <module>...

or, for several targets that load the same modules, once for all of them:

    lake env lean --run <this file> --group ([--claim] <theorem> <statement>)... \
        --modules <module>...

It then loads the modules once and, for each target in turn, prints the line
`loopgt-audit-target: <n>`, with `<n>` counted from 0, and after it the target's
one line of output: the line that the first form prints for that target and
those modules.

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

`Holds`, `Bounded`, `Weaker`, `StrictlyWeaker`, `NeverExceeds` and
`LowersUpperBound` of `LoopGT.Core` say something of every valid instance that
satisfies a condition. If no valid instance satisfies it, they hold, whatever
they say (`StrictlyWeaker F new old` then says no more than `Witness F new`). So
the statement of a claim that uses one states, as a conjunct beside it, that
some valid instance satisfies that condition: `Witness F cond ∧ Bounded F cond
quantity bound`, for the same family and condition, written alike (below). The condition of `Weaker F new old` and of `StrictlyWeaker F new old` is
the baseline `old`: a generalisation of a condition that no valid instance meets
is no generalisation.

The check reads the statement place by place, with the polarity of each place:
positive where its holding makes the statement true, negative where it makes the
statement stronger, both where the check cannot tell. The statement itself is
positive; the body of a `∀`, a `∃` or a `fun`, the right of an implication and
each side of `∨` keep the polarity of where they sit; `¬` and the left of an
implication turn it around (the domain of a `∀` counts as the left of an
implication only where the check can tell from declarations that it is a
proposition, and as a place of both otherwise); `a ↔ b` is read as
`(a → b) ∧ (b → a)`; and the arguments of any other constant, and of a
variable or a projection at the head of an application, are places of both. It
unfolds the definitions of the library outside its Core (the Setup's, a
challenge's and the claim's own) with their arguments, and takes away the
metadata, the beta-redexes and the `let`s at the head of each place, so that
the value of a `let` is read where the `let` uses it.

*   A conjunction at a positive place asserts each of its conjuncts, after
    unfolding definitions at their heads. Each conjunct `Witness F cond` of it
    guards `F` and `cond` everywhere inside that conjunction.
*   One of those six predicates at a positive place needs a guard of the same
    family and condition; at a negative place it may stand; at a place of both
    it may not. The family and the condition are compared once the metadata and
    the beta-, eta- and `let`-redexes are taken away and the definitions of the
    library unfolded, at their heads and at the heads of the bodies of their
    `fun`s, in at most 64 steps. Nothing else is unfolded and the kernel is not
    asked, so a `Witness` writes them as the predicate does. Under a binder they
    are compared with the binder's variable as a free variable, so a `Witness`
    whose family or condition mentions the variable of one binder never guards a
    predicate whose family or condition mentions the variable of another.
*   Where a predicate may stand, and wherever `Witness` stands, the check reads
    it through its definition in the Core, so that its arguments are read at
    their own places: the property of `Holds` and of `Witness`, the bound of
    `Bounded`, and so on. A statement cannot hide a predicate in them.
*   The constructors' types of an inductive type or a structure of the library,
    the type and the value of an opaque declaration of the library, and the type
    of an axiom of the library, are read at places of both. So a predicate in a
    field of a structure counts wherever the structure stands: a result is
    stated with `∧`, not as a structure.
*   A partial application of one of those six predicates, a declaration of the
    library the check does not know how to read, and a statement too large to
    read within the check's budget count as vacuous. Every step of the reading
    is charged to that budget: taking away metadata and redexes, unfolding a
    definition, splitting a conjunction, comparing a guard, and telling whether
    the domain of a `∀` is a proposition. So is every copy the reading makes of
    a part of the statement or of a declaration, a step for each of its nodes,
    so that the budget bounds the memory the reading takes as well as its time.
*   `Witness` and the six predicates must be the declarations of `LoopGT.Core`;
    a statement whose modules declare others under those names is a mismatch.

A refutation, the negation of such a statement, passes. The check does not
judge whether the hypothesis of an implication can hold, or whether the type of
a bound variable has an element: `False → (Witness F cond ∧ Holds F cond P)` and
`∀ _ : Empty, Witness F cond ∧ Holds F cond P` pass, as `False → 1 = 2` does.
That is the review's to judge.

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
condition: each with the positions of its family and of that condition among its arguments, and
the number of its arguments. -/
def universals : List (Name × Nat × Nat × Nat) :=
  [(`LoopGT.Holds, 0, 1, 3), (`LoopGT.Bounded, 2, 3, 6), (`LoopGT.Weaker, 0, 2, 3),
   (`LoopGT.StrictlyWeaker, 0, 2, 3), (`LoopGT.NeverExceeds, 1, 2, 5),
   (`LoopGT.LowersUpperBound, 2, 3, 7)]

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
  /-- A definition of the library: the check reads its value. -/
  | value (info : DefinitionVal)
  /-- An inductive type or a structure of the library: the check reads the types of its
  constructors where it does not tell polarities. -/
  | inductive (info : InductiveVal)
  /-- An opaque declaration or an axiom of the library: the check reads its type and, for an
  opaque, its value where it does not tell polarities, since the kernel unfolds neither. -/
  | typeOnly (info : ConstantInfo)
  /-- A declaration of the library that the check does not know how to read. -/
  | hidden
  /-- Anything else: a declaration outside the library, or a theorem, a constructor or a
  recursor of it. -/
  | leaf

/-- How the check unfolds the constant `name`. -/
def unfolding (env : Environment) (name : Name) : Unfolding :=
  if !inLibrary env name then .leaf else
  match env.find? name with
  | some (.defnInfo info) => .value info
  | some (.inductInfo info) => .inductive info
  | some info@(.opaqueInfo _) | some info@(.axiomInfo _) => .typeOnly info
  | some (.thmInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) => .leaf
  | _ => .hidden

/-- The definition `name` of the Core: how the check reads a predicate of `universals`, or
`Witness`, where it may. -/
def coreDefinition (env : Environment) (name : Name) : Option DefinitionVal :=
  match env.find? name with
  | some (.defnInfo info) => some info
  | _ => none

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

/-- The name, the family and the condition of an application of a predicate of `universals`;
`none` for anything else, a partial application of one included. -/
def universal? (e : Expr) : Option (Name × Expr × Expr) := do
  let .const name _ := e.getAppFn | none
  let (_, family, condition, arity) ← universals.find? (·.1 == name)
  let args := e.getAppArgs
  guard (args.size == arity)
  return (name, args[family]!, args[condition]!)

/-- Whether `e` applies a predicate of `universals` to fewer arguments than it takes. -/
def partialUniversal (e : Expr) : Bool :=
  match e.getAppFn with
  | .const name _ =>
    match universals.find? (·.1 == name) with
    | some (_, _, _, arity) => e.getAppNumArgs < arity
    | none => false
  | _ => false

/-- What the reading of a statement remembers: the definitions and types it read where it does
not tell polarities, each at its universe levels; how many free variables it made for the
binders it entered; and how many more steps it may take. -/
structure ReadState where
  seen : Std.HashSet (Name × List Level) := {}
  next : Nat := 0
  budget : Nat := 5000000

/-- The reading of a statement. It runs in `BaseIO` only to count the nodes of a term in memory
(`nodes`). -/
abbrev ReadM := StateT ReadState BaseIO

/-- Spends `n` steps of the budget; `false`, with the budget spent, if fewer are left. -/
def spendMany (n : Nat) : ReadM Bool := do
  let state ← get
  if state.budget < n then
    set { state with budget := 0 }
    return false
  set { state with budget := state.budget - n }
  return true

/-- Spends one step of the budget; `false` once it is spent. -/
def spend : ReadM Bool := spendMany 1

/-- The number of distinct nodes of `e` in memory, which is what a copy of `e` costs; more than
the budget left if Lean cannot count them. -/
def nodes (e : Expr) : ReadM Nat := do
  match ← e.numObjs.toBaseIO with
  | .ok count => return count
  | .error _ => return (← get).budget + 1

/-- Spends a step for each distinct node of `e`, before the reading copies it, so that the budget
bounds the memory the reading takes as well as its time; `false` once it is spent. -/
def copied (e : Expr) : ReadM Bool := do spendMany (← nodes e)

/-- `e`, a part of a declaration with the universe parameters `params`, at `levels`, its copy
charged to the budget; `none` once the budget is spent. -/
def instantiated (params : List Name) (levels : List Level) (e : Expr) : ReadM (Option Expr) := do
  unless ← copied e do return none
  return some (e.instantiateLevelParams params levels)

/-- `e` without the metadata, the beta-redexes and the `let`s at its head, each step charged to
the budget; `none` once the budget is spent. -/
partial def headNormal (e : Expr) : ReadM (Option Expr) := do
  match e with
  | .mdata _ b =>
    unless ← spend do return none
    headNormal b
  | .letE _ _ value body _ =>
    unless ← copied body do return none
    headNormal (body.instantiate1 value)
  | _ =>
    match e.getAppFn with
    | .mdata _ f =>
      unless ← spendMany e.getAppNumArgs do return none
      headNormal (mkAppN f e.getAppArgs)
    | f@(.lam ..) =>
      if !e.isApp then return some e
      unless ← copied f do return none
      headNormal e.headBeta
    | .letE _ _ value body _ =>
      unless ← copied body do return none
      unless ← spendMany e.getAppNumArgs do return none
      headNormal (mkAppN (body.instantiate1 value) e.getAppArgs)
    | _ => return some e

/-- The form in which the check compares the family or the condition of a predicate with those
of a `Witness`: `e` without metadata, beta-, eta- and `let`-redexes, and with the definitions of
the library unfolded, at its head and at the head of the body of each `fun`, in at most `fuel`
steps, each charged to the budget with the copies it makes; `none` once the budget is spent. Each
step is a definitional one, so two equal forms are definitionally equal. -/
partial def guardForm (env : Environment) (fuel : Nat) (e : Expr) : ReadM (Option Expr) := do
  if fuel == 0 then return some e
  let some e ← headNormal e | return none
  match e with
  | .lam n t b bi =>
    unless ← spend do return none
    let some b ← headNormal b | return none
    if let .app f (.bvar 0) := b then
      if !f.hasLooseBVar 0 then
        -- `fun x => f x`, with `x` not in `f`, is `f`.
        unless ← copied f do return none
        return ← guardForm env (fuel - 1) (f.lowerLooseBVars 1 1)
    let some b ← guardForm env (fuel - 1) b | return none
    return some (.lam n t b bi)
  | _ =>
    let .const name levels := e.getAppFn | return some e
    let .value info := unfolding env name | return some e
    let some value ← instantiated info.levelParams levels info.value | return none
    guardForm env (fuel - 1) (value.beta e.getAppArgs)

/-- The family and the condition of each conjunct `Witness F cond` among `parts`, in the form in
which the check compares them; `none` once the budget is spent. -/
def witnessesOf (env : Environment) (parts : Array Expr) :
    ReadM (Option (List (Expr × Expr))) := do
  let mut found := []
  for part in parts do
    unless ← spend do return none
    if part.isAppOfArity `LoopGT.Witness 2 then
      let some family ← guardForm env 64 (part.getArg! 0) | return none
      let some condition ← guardForm env 64 (part.getArg! 1) | return none
      found := (family, condition) :: found
  return some found

/-- Whether one of `guards` is of `family` and `condition`, compared in the form of `guardForm`;
`none` once the budget is spent. -/
def guarded (env : Environment) (guards : List (Expr × Expr)) (family condition : Expr) :
    ReadM (Option Bool) := do
  let some family ← guardForm env 64 family | return none
  let some condition ← guardForm env 64 condition | return none
  unless ← spendMany guards.length do return none
  return some (guards.contains (family, condition))

/-- A fresh free variable for a binder that the reading enters. -/
def freshVar : ReadM FVarId := do
  let state ← get
  set { state with next := state.next + 1 }
  return ⟨.num `_loopgt_audit state.next⟩

/-- Whether `(name, levels)` was read already where the check does not tell polarities; marks it
read. -/
def readBefore (name : Name) (levels : List Level) : ReadM Bool := do
  if (← get).seen.contains (name, levels) then return true
  modify fun state => { state with seen := state.seen.insert (name, levels) }
  return false

/-- The first reason that `read` gives for any of `es`, in order. -/
def firstReason (read : Expr → ReadM (Option String)) (es : List Expr) :
    ReadM (Option String) := do
  for e in es do
    if let some reason ← read e then return some reason
  return none

/-- Why a statement too large to read counts as vacuous. -/
def tooLarge : String :=
  "the check ran out of its budget before it read the whole statement, so it cannot tell that \
    no predicate in it could make the statement true by holding vacuously"

/-- Why a predicate of `universals` without its `Witness` makes a statement vacuous. -/
def unguarded (name : Name) : String :=
  s!"{name} holds vacuously where no valid instance satisfies its condition, and no conjunct \
    LoopGT.Witness of the same family and condition beside it shows one that does, where its \
    holding could make the statement true"

/-- Why the declaration `name`, which the check cannot read, or a partial application of a
predicate of `universals`, makes a statement vacuous. -/
def unreadable (name : Name) : String :=
  s!"{name} is a predicate that holds vacuously where no valid instance satisfies its condition, \
    applied to fewer arguments than it takes, or a declaration whose value the check cannot read, \
    where its holding could make the statement true"

/-- `type` with the definitions at its head unfolded until it is a `∀`, in at most `fuel`
unfoldings, each step charged to the budget; `none` if it does not become one, or once the budget
is spent. -/
partial def piHead (env : Environment) (fuel : Nat) (type : Expr) : ReadM (Option Expr) := do
  let some type ← headNormal type | return none
  if type.isForall then return some type
  if fuel == 0 then return none
  let .const name levels := type.getAppFn | return none
  let some (.defnInfo info) := env.find? name | return none
  let some value ← instantiated info.levelParams levels info.value | return none
  piHead env (fuel - 1) (value.beta type.getAppArgs)

/-- Whether `type`, with the definitions at its head unfolded in at most `fuel` steps, each
charged to the budget, is `Prop`; `false` once the budget is spent. -/
partial def isPropType (env : Environment) (fuel : Nat) (type : Expr) : ReadM Bool := do
  let some type ← headNormal type | return false
  if let .sort level := type then return level.normalize.isZero
  if fuel == 0 then return false
  let .const name levels := type.getAppFn | return false
  let some (.defnInfo info) := env.find? name | return false
  let some value ← instantiated info.levelParams levels info.value | return false
  isPropType env (fuel - 1) (value.beta type.getAppArgs)

/-- The type of `e`, from the declared type of the constant or free variable at its head and
its arguments alone; `none` where the check cannot tell that way, or once the budget is spent. -/
def headType (env : Environment) (lctx : LocalContext) (e : Expr) : ReadM (Option Expr) := do
  let some declared ← (match e.getAppFn with
    | .const name levels => do
      let some info := env.find? name | return none
      instantiated info.levelParams levels info.type
    | .fvar id => return (lctx.find? id).map (·.type)
    | _ => return none) | return none
  let mut type := declared
  for arg in e.getAppArgs do
    unless ← spend do return none
    let some (.forallE _ _ body _) ← piHead env 64 type | return none
    unless ← copied body do return none
    type := body.instantiate1 arg
  return some type

/-- Whether `t` is a proposition, as far as declarations alone tell; `false` where they do not,
or once the budget is spent. The check reads the domain of a `∀` as a hypothesis only when it is
one. -/
partial def isProp (env : Environment) (lctx : LocalContext) (fuel : Nat) (t : Expr) :
    ReadM Bool := do
  if fuel == 0 then return false
  unless ← spend do return false
  let some t ← headNormal t | return false
  match t with
  | .forallE n d b bi =>
    unless ← copied b do return false
    let var : FVarId := ⟨.num `_loopgt_prop lctx.numIndices⟩
    isProp env (lctx.mkLocalDecl var n d bi) (fuel - 1) (b.instantiate1 (.fvar var))
  | t =>
    match ← headType env lctx t with
    | some type => isPropType env 64 type
    | none => return false

/-- The conjuncts of a proposition, after `found`: its `∧`-parts, after unfolding the library's
definitions at their heads, with their arguments, each step charged to the budget; `none` once
the budget is spent. -/
partial def conjuncts (env : Environment) (e : Expr) (found : Array Expr := #[]) :
    ReadM (Option (Array Expr)) := do
  unless ← spend do return none
  let some e ← headNormal e | return none
  if e.isAppOfArity ``And 2 then
    let some found ← conjuncts env (e.getArg! 0) found | return none
    return ← conjuncts env (e.getArg! 1) found
  let .const name levels := e.getAppFn | return some (found.push e)
  let .value info := unfolding env name | return some (found.push e)
  let some value ← instantiated info.levelParams levels info.value | return none
  conjuncts env (value.beta e.getAppArgs) found

mutual

/-- Why `e`, at `polarity`, could make the statement true by a predicate of `universals` holding
vacuously, or `none` (module docstring). `guards` are the family and condition of each `Witness`
that a conjunction around `e` asserts; `lctx` declares the free variables of the binders around
`e`. -/
partial def hides (env : Environment) (lctx : LocalContext) (polarity : Polarity)
    (guards : List (Expr × Expr)) (e : Expr) : ReadM (Option String) := do
  unless ← spend do return some tooLarge
  let some e ← headNormal e | return some tooLarge
  match e with
  | .forallE n t b bi =>
    -- The domain is a hypothesis only if it is a proposition; data is a place of both.
    let place := if ← isProp env lctx 64 t then polarity.flip else .both
    if let some reason ← hides env lctx place guards t then return some reason
    unless ← copied b do return some tooLarge
    let var ← freshVar
    hides env (lctx.mkLocalDecl var n t bi) polarity guards (b.instantiate1 (.fvar var))
  | .lam n t b bi =>
    if let some reason ← hides env lctx .both guards t then return some reason
    unless ← copied b do return some tooLarge
    let var ← freshVar
    hides env (lctx.mkLocalDecl var n t bi) polarity guards (b.instantiate1 (.fvar var))
  | .letE _ _ v b _ =>
    -- Not reached, since `headNormal` takes `let`s away; read as it does.
    unless ← copied b do return some tooLarge
    hides env lctx polarity guards (b.instantiate1 v)
  | .proj _ _ s => hides env lctx .both guards s
  | .const .. | .app .. =>
    match e.getAppFn with
    | .const name levels => constant env lctx polarity guards name levels e.getAppArgs
    | head =>
      -- A variable or a projection at the head: the check reads the head and every argument
      -- where it does not tell polarities.
      firstReason (hides env lctx .both guards) (head :: e.getAppArgs.toList)
  | .mdata _ b => hides env lctx polarity guards b
  | .mvar _ => return some (unreadable `_metavariable)
  | .fvar _ | .bvar _ | .sort _ | .lit _ => return none

/-- `hides` for the application of the constant `name` at `levels` to `args`. -/
partial def constant (env : Environment) (lctx : LocalContext) (polarity : Polarity)
    (guards : List (Expr × Expr)) (name : Name) (levels : List Level) (args : Array Expr) :
    ReadM (Option String) := do
  let e := mkAppN (.const name levels) args
  if partialUniversal e then return some (unreadable name)
  if let some (_, family, condition) := universal? e then
    match polarity with
    | .both => return some (unguarded name)
    | .positive =>
      let some found ← guarded env guards family condition | return some tooLarge
      unless found do return some (unguarded name)
      return ← core env lctx polarity guards name levels args
    | .negative => return ← core env lctx polarity guards name levels args
  if name == `LoopGT.Witness then
    return ← core env lctx polarity guards name levels args
  match name, args.toList with
  | ``Not, [a] => hides env lctx polarity.flip guards a
  | ``And, [a, b] =>
    if polarity == .positive then
      -- A conjunction that the statement asserts: its Witnesses guard what it asserts.
      let some parts ← conjuncts env e | return some tooLarge
      let some added ← witnessesOf env parts | return some tooLarge
      firstReason (hides env lctx .positive (added ++ guards)) parts.toList
    else
      firstReason (hides env lctx polarity guards) [a, b]
  | ``Or, [a, b] => firstReason (hides env lctx polarity guards) [a, b]
  | ``Iff, [a, b] =>
    if polarity == .both then
      firstReason (hides env lctx .both guards) [a, b]
    else
      -- `a ↔ b` is `(a → b) ∧ (b → a)`.
      for (side, place) in [(a, polarity.flip), (b, polarity), (b, polarity.flip),
          (a, polarity)] do
        if let some reason ← hides env lctx place guards side then return some reason
      return none
  | ``Exists, [α, p] =>
    if let some reason ← hides env lctx .both guards α then return some reason
    hides env lctx polarity guards p
  | _, _ =>
    match unfolding env name with
    | .value info =>
      if polarity == .both then
        unless ← readBefore name levels do
          let some value ← instantiated info.levelParams levels info.value | return some tooLarge
          if let some reason ← hides env lctx .both guards value then return some reason
        firstReason (hides env lctx .both guards) args.toList
      else
        let some value ← instantiated info.levelParams levels info.value | return some tooLarge
        hides env lctx polarity guards (value.beta args)
    | .inductive induct =>
      unless ← readBefore name levels do
        for ctor in induct.ctors do
          if let some (.ctorInfo info) := env.find? ctor then
            let some type ← instantiated info.levelParams levels info.type
              | return some tooLarge
            if let some reason ← hides env lctx .both guards type then return some reason
      firstReason (hides env lctx .both guards) args.toList
    | .typeOnly info =>
      unless ← readBefore name levels do
        let parts := match info with
          | .opaqueInfo val => [info.type, val.value]
          | _ => [info.type]
        for part in parts do
          let some part ← instantiated info.levelParams levels part | return some tooLarge
          if let some reason ← hides env lctx .both guards part then return some reason
      firstReason (hides env lctx .both guards) args.toList
    | .hidden => return some (unreadable name)
    | .leaf => firstReason (hides env lctx .both guards) args.toList

/-- Reads a predicate of `universals`, or `Witness`, through its definition in the Core, once a
predicate at a positive place has its `Witness`. -/
partial def core (env : Environment) (lctx : LocalContext) (polarity : Polarity)
    (guards : List (Expr × Expr)) (name : Name) (levels : List Level) (args : Array Expr) :
    ReadM (Option String) := do
  let some info := coreDefinition env name | return some (unreadable name)
  let some value ← instantiated info.levelParams levels info.value | return some tooLarge
  hides env lctx polarity guards (value.beta args)

end

/-- Why the statement `statementName` could hold vacuously, or `none` (module docstring). -/
def vacuity (env : Environment) (statementName : Name) : BaseIO (Option String) :=
  (hides env {} .positive [] (.const statementName [])).run' {}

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
    for name in `LoopGT.Witness :: universals.map (·.1) do
      if env.contains name && moduleOf env name != "LoopGT.Core" then
        return ← mismatch s!"{name} is not the one of LoopGT.Core"
    if let some reason ← vacuity env statementName then
      return ← report [("status", "vacuous"), ("reason", reason)]
  let axioms := (collectAxioms theoremName : EnvM (Array Name)).run' env
  let entries := axioms.map fun name =>
    Json.mkObj [("name", toString name), ("module", moduleOf env name)]
  report [("status", "checked"), ("axioms", Json.arr entries),
    ("statement_module", moduleOf env statementName)]

/-- The targets of the second form and its modules (module docstring), or `none`. -/
def grouped : List String → Option (List (Bool × String × String) × List String)
  | "--modules" :: modules => some ([], modules)
  | "--claim" :: theoremArg :: statementArg :: rest =>
    (grouped rest).map fun (targets, modules) =>
      ((true, theoremArg, statementArg) :: targets, modules)
  | theoremArg :: statementArg :: rest =>
    (grouped rest).map fun (targets, modules) =>
      ((false, theoremArg, statementArg) :: targets, modules)
  | _ => none

/-- Loads the modules once and checks each target against them; with `marked`, prints before each
target's line of output the line that says which target it is (module docstring). -/
def checkAll (targets : List (Bool × String × String)) (modules : List String) (marked : Bool) :
    IO Unit := do
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  let loaded ← try
      pure (Except.ok (← importModules imports {}))
    catch error =>
      pure (Except.error s!"the modules do not load together: {error}")
  let out ← IO.getStdout
  let mut index := 0
  for (claim, theoremArg, statementArg) in targets do
    if marked then
      IO.println s!"loopgt-audit-target: {index}"
    match loaded with
    | .error reason => mismatch reason
    | .ok env =>
      try
        check env claim theoremArg.toName statementArg.toName
      catch error =>
        mismatch s!"the modules do not load together: {error}"
    out.flush
    index := index + 1

def main (args : List String) : IO UInt32 := do
  if let "--group" :: rest := args then
    let some (targets@(_ :: _), modules@(_ :: _)) := grouped rest
      | IO.eprintln ("usage: AuditCheck.lean --group ([--claim] <theorem> <statement>)... " ++
          "--modules <module>...")
        return 2
    checkAll targets modules true
    return 0
  let (claim, args) := match args with
    | "--claim" :: rest => (true, rest)
    | _ => (false, args)
  let theoremArg :: statementArg :: modules@(_ :: _) := args
    | IO.eprintln "usage: AuditCheck.lean [--claim] <theorem> <statement> <module>..."
      return 2
  checkAll [(claim, theoremArg, statementArg)] modules false
  return 0
