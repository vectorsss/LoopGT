module

/-!
# LoopGT core: result classes

Frozen: only a human changes this file. A target that no predicate below
fits may be stated directly, provided every definition it uses is in a
frozen file and a human signs the statement off.

Every research claim should be an instance of one predicate, so that "better"
is machine-checkable rather than a matter of presentation:

| class        | predicate                   | better means                     |
|--------------|-----------------------------|----------------------------------|
| property     | `Holds`                     | holds under a weaker condition   |
| bound        | `Bounded`                   | a tighter bound (`Tighter`)      |
| construction | `Witness`                   | an explicit, checkable instance  |
| comparison   | `Weaker`, `StrictlyWeaker`  | a machine-checked generalisation |

The complexity class (oracle calls needed to reach a target accuracy) is not
covered yet.

This file deliberately imports nothing, so it builds without Mathlib.
-/

@[expose] public section

namespace LoopGT

/-- A family of problem instances together with its standing assumptions. -/
structure Family where
  /-- The instances, for example games together with their parameters. -/
  Inst : Type
  /-- The standing assumptions every result about the family may use. -/
  valid : Inst → Prop

/-- A condition on instances: the extra hypothesis of one particular result. -/
abbrev Condition (F : Family) : Type := F.Inst → Prop

/-- Property class: `P` holds for every valid instance satisfying `cond`. -/
def Holds (F : Family) (cond : Condition F) (P : F.Inst → Prop) : Prop :=
  ∀ i, F.valid i → cond i → P i

/-- Bound class: `quantity` is at most `bound` on every valid instance satisfying `cond`. -/
def Bounded {β : Type} [LE β] (F : Family) (cond : Condition F)
    (quantity bound : F.Inst → β) : Prop :=
  ∀ i, F.valid i → cond i → quantity i ≤ bound i

/-- Construction class: some valid instance has the property `P`. -/
def Witness (F : Family) (P : F.Inst → Prop) : Prop :=
  ∃ i, F.valid i ∧ P i

/-- `new` is implied by `old` on valid instances, so a theorem under `new` covers every case
covered by a theorem under `old`. -/
def Weaker (F : Family) (new old : Condition F) : Prop :=
  ∀ i, F.valid i → old i → new i

/-- `new` is weaker than `old` and the inclusion is strict: an explicit valid instance satisfies
`new` but not `old`. Required for every claimed generalisation. -/
def StrictlyWeaker (F : Family) (new old : Condition F) : Prop :=
  Weaker F new old ∧ ∃ i, F.valid i ∧ new i ∧ ¬ old i

/-- The bound `new` is never worse than `old` under `cond`, and strictly better on some valid
instance. Required for every claimed improvement of a bound. -/
def Tighter {β : Type} [LE β] [LT β] (F : Family) (cond : Condition F)
    (new old : F.Inst → β) : Prop :=
  (∀ i, F.valid i → cond i → new i ≤ old i) ∧
    ∃ i, F.valid i ∧ cond i ∧ new i < old i

/-!
## Worst cases over a family

`Bounded` and `Tighter` also state lower bounds per instance; only the order of the arguments
changes. `Bounded F cond lower quantity` says that `quantity` is at least `lower` on every valid
instance satisfying `cond`, and `Tighter F cond old new` says that the lower bound `new` is never
below `old` and above it on some valid instance.

A worst case is not a bound per instance but a single value for the whole family: a supremum
over its instances. For example, the price of anarchy of a class of games is the largest ratio
between the cost of an equilibrium and the cost of another profile. The predicates below state a
worst case without `sSup`, through a relation `exceeds i b`: "the instance `i` has a value above
`b`". For a price of anarchy, `exceeds G r` says that some equilibrium of `G` costs more than `r`
times some profile of `G`.

| claim                          | predicate        | better means                             |
|--------------------------------|------------------|------------------------------------------|
| the worst case is above `b`    | `Exceeds`        | a larger `b` (`RaisesLowerBound`)        |
| the worst case is at least `b` | `ExceedsInLimit` | a larger `b` (`RaisesLowerBoundInLimit`) |
| the worst case is at most `b`  | `NeverExceeds`   | a smaller `b` (`LowersUpperBound`)       |

In the three comparisons, `old` is the baseline: the strongest published bound. Lean
checks that the new bound improves on it. That `old` is the strongest published bound is the
Reviewer's literature search, as for every other baseline.

A worst-case statement is only meaningful if `exceeds i b` gets weaker as `b` decreases: an
instance above `b` is above every `b' < b`. The predicates do not require a proof of it; the
review of the statement checks it.
-/

/-- Worst-case class: some valid instance satisfying `cond` has a value above `bound`, so the
worst case over these instances is above `bound`. -/
def Exceeds {β : Type} (F : Family) (cond : Condition F) (exceeds : F.Inst → β → Prop)
    (bound : β) : Prop :=
  ∃ i, F.valid i ∧ cond i ∧ exceeds i bound

/-- Worst-case class, in the limit: every value below `bound` is exceeded by some valid instance
satisfying `cond`, so the worst case is at least `bound` even if no instance attains it. -/
def ExceedsInLimit {β : Type} [LT β] (F : Family) (cond : Condition F)
    (exceeds : F.Inst → β → Prop) (bound : β) : Prop :=
  ∀ b, b < bound → Exceeds F cond exceeds b

/-- Worst-case class, from above: no valid instance satisfying `cond` has a value above `bound`,
so the worst case is at most `bound`. -/
def NeverExceeds {β : Type} (F : Family) (cond : Condition F) (exceeds : F.Inst → β → Prop)
    (bound : β) : Prop :=
  Holds F cond (fun i => ¬ exceeds i bound)

/-- A better lower bound on a worst case: `new` is above the baseline `old`, and an explicit valid
instance satisfying `cond` has a value above `new`. Required for every claimed improvement of a
lower bound that an instance attains. -/
def RaisesLowerBound {β : Type} [LT β] (F : Family) (cond : Condition F)
    (exceeds : F.Inst → β → Prop) (new old : β) : Prop :=
  old < new ∧ Exceeds F cond exceeds new

/-- A better lower bound on a worst case, reached in the limit: `new` is above the baseline `old`,
and every value below `new` is exceeded. Required for every claimed improvement of a lower bound
that no single instance attains. -/
def RaisesLowerBoundInLimit {β : Type} [LT β] (F : Family) (cond : Condition F)
    (exceeds : F.Inst → β → Prop) (new old : β) : Prop :=
  old < new ∧ ExceedsInLimit F cond exceeds new

/-- A better upper bound on a worst case: `new` is below the baseline `old`, and no valid instance
satisfying `cond` has a value above `new`. Required for every claimed improvement of an upper
bound on a worst case. -/
def LowersUpperBound {β : Type} [LT β] (F : Family) (cond : Condition F)
    (exceeds : F.Inst → β → Prop) (new old : β) : Prop :=
  new < old ∧ NeverExceeds F cond exceeds new

end LoopGT
