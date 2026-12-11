module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Challenge `mean_distance_l1_many_projects`

The question (`domains/budget_aggregation/questions.json`, Q21): with the `ℓ_1` norm, is there a
constant `ε > 0` such that for every `n` and `m` some strategy-proof mechanism `A` has
`‖A(P) - (1/n) ∑_i p_i‖_1 ≤ 2 - ε` at every profile `P`? A proof or a refutation answers it.

It is a yes-or-no question about all `n` and `m` at once, so the challenge is a conjecture: a
solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no.

## Sources

* [CCP24] I. Caragiannis, G. Christodoulou and N. Protopapas, *Truthful aggregation of budget
  proposals with proportionality guarantees*, Artificial Intelligence 335 (2024) 104178,
  https://doi.org/10.1016/j.artint.2024.104178, read as https://arxiv.org/abs/2203.09971v1, whose
  numbering is used. Section 5 poses the question: "The most interesting open question is whether
  there exists any (2 − ε)-approximate mechanism, for some constant ε > 0, with an arbitrary number
  of projects." Section 2 defines the terms. The disutility of a voter is the `ℓ_1` distance, the
  loss at a profile is the `ℓ_1` distance between the outcome and the mean of the profile
  (equation (3)), and a mechanism is `α`-approximate "when the `ℓ_1`-loss for any preference
  profile is no larger than `α`". Truthful is strategy-proof (Definition 1).
* [FS24] R. Freeman and U. Schmidt-Kraepelin, *Project-fair and truthful mechanisms for budget
  aggregation*, AAAI 2024, 9704-9712, https://doi.org/10.1609/aaai.v38i9.28828, read as
  https://arxiv.org/abs/2309.02613v2. Corollary 10 gives a mechanism within `5/3` for `3 ≤ m ≤ 6`;
  for `m > 6` its method gives no better bound than the trivial one, `2`.
* [BXL27] X. Bai, G. Xu and W. Li, https://doi.org/10.1016/j.geb.2026.104086, the source of the
  sealed Setup: the model (Section 2) and strategy-proofness (Definition 2).

[CCP24] has `n ≥ 2` and `m ≥ 2`, and the Setup `n ≥ 1` and `m ≥ 1`. The answer is the same: with
one voter a dictatorship is at distance `0` from the mean, and with one project there is only one
division.

## The statement

`stmt` is built from the Setup alone, through named parts, so that the calibration can state facts
about each: `lOneEnvironments`, the environments it quantifies over; `distanceToMean`, the distance
it bounds; `StaysWithin`, what it asks of a mechanism; and `exceedsDistance`, the value of an
environment as a worst-case predicate of the Core reads it.

* `Witness`: some valid environment is in `lOneEnvironments`, so that the `NeverExceeds` part is
  not vacuous (`AGENTS.md`, rule 2). This part is true, so it is no way to refute `stmt`.
* `∃ ε > 0` stands outside `NeverExceeds`, so that one `ε` serves all `n` and `m`. The mechanism
  may depend on the environment, that is on `n` and `m`, and must not depend on the profile.

The trivial bound is `2`, the largest `ℓ_1` distance of two divisions. A mechanism is any function
from the profiles of one environment to the divisions: it is deterministic, and not assumed
proportional, anonymous, neutral, continuous, unanimous or Pareto efficient. `¬ stmt` says that for
every `ε > 0` there are `n` and `m` such that every strategy-proof mechanism is farther than
`2 - ε` from the mean at some profile.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects

open LoopGT.BudgetAggregation

/-- The environments of the question: the norm is the `ℓ_1` norm. The numbers `n ≥ 1` of voters and
`m ≥ 1` of projects are free. `stmt` passes it to both `Witness` and `NeverExceeds`. -/
def lOneEnvironments : LoopGT.Condition family :=
  fun E => E.IsLp 1

/-- The `ℓ_1` distance between the division `q` and the mean of the profile `P`,
`∑_j |q_j - (1/n) ∑_i p_{ij}|` ([CCP24], Section 2, equation (3)). -/
def distanceToMean (E : Environment) (P : E.Profile) (q : Division E.numProjects) : ℝ :=
  ∑ j, |q.share j - 1 / (E.numVoters : ℝ) * ∑ i, (P i).share j|

/-- The mechanism `A` is strategy-proof ([BXL27], Definition 2; [CCP24], Definition 1), and at every
profile its outcome is within `r` of the mean of the profile: in the words of [CCP24], Section 2, it
is a truthful `r`-approximate mechanism. -/
def StaysWithin (E : Environment) (A : E.Mechanism) (r : ℝ) : Prop :=
  E.StrategyProof A ∧ ∀ P, distanceToMean E P (A P) ≤ r

/-- The environment `E` has a value above `r`: no strategy-proof mechanism stays within `r` of the
mean. That is, every strategy-proof mechanism is farther than `r` from the mean at some profile.

It gets weaker as `r` decreases, as a worst-case predicate of the Core must: a mechanism that stays
within `r' < r` stays within `r`. -/
def exceedsDistance (E : Environment) (r : ℝ) : Prop :=
  ¬ ∃ A : E.Mechanism, StaysWithin E A r

/-- The conjecture: with the `ℓ_1` norm, there is one `ε > 0` such that for all `n ≥ 1` and `m ≥ 1`
some strategy-proof mechanism is within `2 - ε` of the mean at every profile. Some valid environment
is in `lOneEnvironments`; and for some `ε > 0` no such environment has a value above `2 - ε`. -/
def stmt : Prop :=
  LoopGT.Witness family lOneEnvironments ∧
    ∃ ε : ℝ, 0 < ε ∧ LoopGT.NeverExceeds family lOneEnvironments exceedsDistance (2 - ε)

end LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects
