module

public import LoopGT.Domains.DemoNfg.Statements

/-!
# Demo domain: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Every target is proved: `python -m loopgt audit demo_nfg` checks the
proofs against the statements, and `domains/demo_nfg/calibration.md` explains
them.
-/

@[expose] public section

namespace LoopGT.DemoNfg

theorem familyNonempty : Stmt_nonempty :=
  ⟨prisonersDilemma, trivial, trivial⟩

/-- Mutual defection `(1, 1)` is a pure Nash equilibrium of the prisoner's dilemma. -/
theorem prisonersDilemma_isPureNash_defect : IsPureNash prisonersDilemma 1 1 := by
  unfold IsPureNash
  decide

theorem prisonersDilemmaHasPureNash : Stmt_prisonersDilemmaHasPureNash :=
  ⟨1, 1, prisonersDilemma_isPureNash_defect⟩

/-- No action pair of matching pennies is a pure Nash equilibrium: at every pair one player
gains by switching. -/
theorem matchingPennies_not_isPureNash : ∀ i j, ¬ IsPureNash matchingPennies i j := by
  unfold IsPureNash
  decide

theorem matchingPenniesNoPureNash : Stmt_matchingPenniesNoPureNash := by
  rintro ⟨i, j, h⟩
  exact matchingPennies_not_isPureNash i j h

end LoopGT.DemoNfg
