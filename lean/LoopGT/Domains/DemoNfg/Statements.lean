module

public import LoopGT.Domains.DemoNfg.Setup

/-!
# Demo domain: target statements

Each `Stmt_*` is a `Prop`. The audit checks every proof against these
definitions, so a proof file cannot weaken what it proves. Like the Setup,
this file is neither in `FROZEN` nor sealed yet: it is listed in `FROZEN`
after the human review in `domains/demo_nfg/setup_review.md`.
-/

@[expose] public section

namespace LoopGT.DemoNfg

/-- Non-emptiness: the family has a valid instance, so results about it are not vacuously true. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- Calibration: the prisoner's dilemma has a pure Nash equilibrium. -/
def Stmt_prisonersDilemmaHasPureNash : Prop :=
  ∃ i j, IsPureNash prisonersDilemma i j

/-- Calibration: matching pennies has no pure Nash equilibrium. -/
def Stmt_matchingPenniesNoPureNash : Prop :=
  ¬ ∃ i j, IsPureNash matchingPennies i j

end LoopGT.DemoNfg
