module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Challenge `proportional_unanimous_l2_every_size`

The question (`domains/budget_aggregation/questions.json`, Q31): is it true that, for the Euclidean
norm, for every number of voters `n ≥ 2` and every number of projects `m ≥ 3`, no mechanism is
strategy-proof, unanimous and proportional? A proof for all these `n` and `m` answers it, and so
does a refutation: some `n ≥ 2` and `m ≥ 3` for which there is such a mechanism.

It is a yes-or-no question about all these environments at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, there is none, or `¬ stmt`, the answer no.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
  proportionality in budget aggregation with strictly convex norm-induced preferences: An
  impossibility result*, Games and Economic Behavior 162 (2027) 104086,
  https://doi.org/10.1016/j.geb.2026.104086, the source of the sealed Setup: the model (Section 2),
  strategy-proofness (Definition 2), unanimity (Definition 4) and proportionality (Definition 7).
  For the `ℓ_2` norm, `m ≥ 3` and `n ≥ 2` there is no such mechanism if one of the properties is
  strengthened: unanimity to Pareto efficiency (Corollary 1) or strategy-proofness to weak group
  strategy-proofness (Corollary 3).
* [FPPV21] R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, *Truthful aggregation of
  budget proposals*, Journal of Economic Theory 193 (2021) 105234, read as
  https://arxiv.org/abs/1905.00457v2, which introduces proportionality (Definition 2.3). For the
  `ℓ_1` norm it has mechanisms with the three properties for all `n` and `m`: moving phantom
  mechanisms are strategy-proof (Theorem 4.4), and some are proportional and range respecting
  (Section 6), hence unanimous. Section 7 leaves open "whether there exist incentive-compatible
  aggregation mechanisms when we define preferences with respect to the `ℓ_2` or the `ℓ_∞`
  distance".

Neither source asks for the three properties together with the `ℓ_2` norm, and neither answers the
question for any `n ≥ 2` and `m ≥ 3`. The owner asks it in
`domains/budget_aggregation/statements/`.

The challenge `proportional_unanimous_l2` of this domain asked whether there is such a mechanism for
all of these `n` and `m`. The answer is no, and its solution shows it for `n = 2` and `m = 3`. The
present `stmt` is stronger than the negation of that conjecture: it says that there is none for each
of these `n` and `m`.

## The statement

`stmt` is built from the Setup alone, through two named parts, so that the calibration can state
facts about each: `environmentClass`, the environments that it quantifies over, and
`IsCounterexample`, the mechanisms that it says do not exist.

* `Witness`: some valid environment is in `environmentClass`, so that the `Holds` part is not
  vacuous (`AGENTS.md`, rule 2). This part is true, so it is no way to refute `stmt`.
* `Holds`: in every valid environment of `environmentClass`, no mechanism is a counterexample.

A mechanism is any function from the profiles of one environment to the divisions: it is
deterministic, and not assumed continuous, anonymous or neutral. `¬ stmt` says that for some
`n ≥ 2` and some `m ≥ 3` some mechanism is strategy-proof, unanimous and proportional.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize

open LoopGT.BudgetAggregation

/-- The environments of the question: the norm is the `ℓ_2` norm, there are at least three
projects, `m ≥ 3`, and at least two voters, `n ≥ 2`. `stmt` passes it to both `Witness` and
`Holds`. -/
def environmentClass : LoopGT.Condition family :=
  fun E => E.IsLp 2 ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters

/-- The mechanism `A` of the environment `E` is strategy-proof ([BXL27], Definition 2), unanimous
([BXL27], Definition 4) and proportional ([BXL27], Definition 7). It is defined for every
environment; only one that is valid and in `environmentClass` refutes `stmt`. -/
def IsCounterexample (E : Environment) (A : E.Mechanism) : Prop :=
  E.StrategyProof A ∧ E.Unanimous A ∧ E.Proportional A

/-- The conjecture: with the `ℓ_2` norm, for all `m ≥ 3` and `n ≥ 2`, no mechanism is
strategy-proof, unanimous and proportional. Some valid environment is in `environmentClass`; and in
every one that is, no mechanism has all three properties. -/
def stmt : Prop :=
  LoopGT.Witness family environmentClass ∧
    LoopGT.Holds family environmentClass (fun E => ∀ A : E.Mechanism, ¬ IsCounterexample E A)

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousL2EverySize
