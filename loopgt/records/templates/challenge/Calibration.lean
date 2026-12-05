module

public import __CHALLENGE_MODULE__

/-!
# Calibration of the challenge `__QUESTION__`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that `domains/__DOMAIN__/challenges/__QUESTION__/calibration.json`
lists names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries: no helper module of its own, which would belong to no unit.

For example, a `floor` target of an upper side, with a cited instance that attains `c₀`:

    /-- No upper bound at or below `c₀`: the instance of <source> attains it. -/
    def Stmt_upperFloor : Prop := ∀ c : Rat, c ≤ c₀ → ¬ upper c
-/

@[expose] public section

noncomputable section

namespace __NAMESPACE__

end __NAMESPACE__
