module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Challenge `every_norm_proportional`

The question (`domains/budget_aggregation/questions.json`, Q22): for every norm, with at least
three projects (`m ≥ 3`) and at least three voters (`n ≥ 3`), is there no mechanism that is
strategy-proof, Pareto efficient and proportional? A proof for all norms answers it, and so does
one norm with such a mechanism, for some such `n` and `m`.

It is a yes-or-no question about all these environments at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, there is none, or `¬ stmt`, the answer no.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
  proportionality in budget aggregation with strictly convex norm-induced preferences: An
  impossibility result*, Games and Economic Behavior 162 (2027) 104086,
  https://doi.org/10.1016/j.geb.2026.104086, the source of the sealed Setup: the model with one
  common norm (Section 2), Pareto efficiency (Definition 1), strategy-proofness (Definition 2) and
  proportionality (Definition 7). Its Theorem 1 gives the answer yes for every strictly convex norm,
  and for `n = 2` as well, even with sign proportionality in place of proportionality.
* [BGSS25] F. Brandt, M. Greger, E. Segal-Halevi and W. Suksompong, *Optimal budget aggregation with
  star-shaped preference domains*, Mathematics of Operations Research (2025),
  https://doi.org/10.1287/moor.2024.0723, read as https://arxiv.org/abs/2402.15904v3, whose
  numbering is used. Theorems 1 and 2 give the answer yes for the `ℓ_1` and the `ℓ_∞` norm, "when
  m ≥ 3 and n ≥ 3", and Remark 1 says that the two bounds are tight for the `ℓ_1` norm. Section 8
  asks "to pinpoint domain conditions that cause impossibilities similar to Theorems 1 and 2".

Neither source answers the question for the other norms that are not strictly convex, and neither
poses it in these words.

## The statement

`stmt` is built from the Setup alone, through two named parts, so that the calibration can state
facts about each: `environmentClass`, the environments that it quantifies over, and
`IsCounterexample`, the mechanisms that it says do not exist.

* `Witness`: some valid environment is in `environmentClass`, so that the `Holds` part is not
  vacuous (`AGENTS.md`, rule 2). This part is true, so it is no way to refute `stmt`.
* `Holds`: in every valid environment of `environmentClass`, no mechanism is a counterexample. An
  environment is a triple of `n`, `m` and a norm, so this is "for every `n ≥ 3`, every `m ≥ 3` and
  every norm". That the norm is a norm and not only a seminorm is part of validity,
  `Environment.Valid`, which `Holds` assumes.

A mechanism is any function from the profiles of one environment to the divisions: it may depend on
`n`, on `m` and on the norm, and it is not assumed continuous, anonymous or neutral. `¬ stmt` says
that some `n ≥ 3`, some `m ≥ 3` and some norm together have a counterexample.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EveryNormProportional

open LoopGT.BudgetAggregation

/-- The environments of the question: at least three projects, `m ≥ 3`, and at least three voters,
`n ≥ 3`. There is no condition on the norm. `stmt` passes it to both `Witness` and `Holds`. -/
def environmentClass : LoopGT.Condition family :=
  fun E => 3 ≤ E.numProjects ∧ 3 ≤ E.numVoters

/-- The mechanism `A` of the environment `E` is strategy-proof ([BXL27], Definition 2), Pareto
efficient ([BXL27], Definition 1) and proportional ([BXL27], Definition 7). It is defined for every
environment; only one that is valid and in `environmentClass` refutes `stmt`. -/
def IsCounterexample (E : Environment) (A : E.Mechanism) : Prop :=
  E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.Proportional A

/-- The conjecture: for every norm, `m ≥ 3` and `n ≥ 3`, no mechanism is strategy-proof, Pareto
efficient and proportional. Some valid environment is in `environmentClass`; and in every one that
is, no mechanism has all three properties. -/
def stmt : Prop :=
  LoopGT.Witness family environmentClass ∧
    LoopGT.Holds family environmentClass (fun E => ∀ A : E.Mechanism, ¬ IsCounterexample E A)

end LoopGT.BudgetAggregation.Challenges.EveryNormProportional
