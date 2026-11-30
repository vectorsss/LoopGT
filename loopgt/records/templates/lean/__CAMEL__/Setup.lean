module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `__NAME__`: Setup

Definitions only: the games, their parameters and standing assumptions, and
the quantities results are about. No theorems.

DRAFT until the human review in `domains/__NAME__/setup_review.md` is
complete. After the review this file is listed in `FROZEN`.
-/

@[expose] public section

namespace LoopGT.__CAMEL__

/-- TODO: replace with the real instance type of the domain. -/
structure Instance where
  /-- TODO: placeholder field. -/
  size : ℕ

/-- TODO: the standing assumptions of the domain. They must exclude every
instance the source's model does not have: no players, a player without
strategies, a parameter of the wrong sign. -/
def valid (_ : Instance) : Prop := True

/-- The domain as a `Family`, so results can be stated through `LoopGT.Core`. -/
def family : LoopGT.Family where
  Inst := Instance
  valid := valid

end LoopGT.__CAMEL__
