module

public import LoopGT.Domains.__CAMEL__.Setup

/-!
# Domain `__NAME__`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof
against these definitions. New statements enter this file only after Reviewer
approval and a human sign-off. Listed in `FROZEN` after the Setup review.
-/

@[expose] public section

namespace LoopGT.__CAMEL__

/-- Non-emptiness: some instance satisfies the standing assumptions, so results about the family
are not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- TODO: a known result from the literature, restated here to calibrate the pipeline. -/
def Stmt_calibrationExample : Prop :=
  LoopGT.Holds family (fun _ => True) (fun _ => True)

end LoopGT.__CAMEL__
