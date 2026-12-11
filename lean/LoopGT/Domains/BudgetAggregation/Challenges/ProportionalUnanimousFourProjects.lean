module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Challenge `proportional_unanimous_four_projects`

The question (`domains/budget_aggregation/questions.json`, Q32): are both of the following true?

1. For the Euclidean norm, three projects and every even number `n ≥ 2` of voters, no mechanism is
   strategy-proof, unanimous and proportional.
2. For four projects, every symmetric norm and every number `n ≥ 1` of voters, some mechanism is
   strategy-proof, unanimous, anonymous and proportional.

A proof of both answers it, and so does a refutation of one of them. It is a yes-or-no question
about all of these environments at once, so the challenge is a conjecture: a solution proves
`stmt`, the answer yes, or `¬ stmt`, the answer no. `¬ stmt` says that some even `n ≥ 2` has a
strategy-proof, unanimous and proportional mechanism for the `ℓ_2` norm and three projects, or that
some symmetric norm on four projects and some `n ≥ 1` have no strategy-proof, unanimous, anonymous
and proportional mechanism.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
  proportionality in budget aggregation with strictly convex norm-induced preferences: An
  impossibility result*, Games and Economic Behavior 162 (2027) 104086,
  https://doi.org/10.1016/j.geb.2026.104086, the source of the sealed Setup: the model (Section 2),
  strategy-proofness (Definition 2), unanimity (Definition 4), proportionality (Definition 7) and
  anonymity (footnote 2). With Pareto efficiency in place of unanimity there is no such mechanism
  for `ℓ_p` norms, `1 < p < ∞`, `m ≥ 3` and `n ≥ 2` (Corollary 1), and none with weak group
  strategy-proofness in place of strategy-proofness for strictly convex norms (Corollary 3).
* [FPPV21] R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, *Truthful aggregation of
  budget proposals*, Journal of Economic Theory 193 (2021) 105234, read as
  https://arxiv.org/abs/1905.00457v2. For the `ℓ_1` norm, a symmetric norm, moving phantom
  mechanisms are incentive compatible (Theorem 4.4), anonymous, and some are proportional and range
  respecting (Sections 5.3 and 6), hence unanimous: part 2 holds for `ℓ_1`. Section 7 leaves open
  "whether there exist incentive-compatible aggregation mechanisms when we define preferences with
  respect to the `ℓ_2` or the `ℓ_∞` distance".

Neither source asks the question, and neither answers it for any environment of part 1 or for any
norm of part 2 other than `ℓ_1`. The owner asks it in `domains/budget_aggregation/statements/`.
The repository's claim `proportional_unanimous_l2_refutation` settles part 1 for `n = 2`, and
`unanimity_restores_possibility` proves part 2 with sign proportionality in place of
proportionality; neither is a publication, and this file imports neither.

## The statement

`stmt` is built from the Setup alone, through named parts, so that the calibration can state facts
about each:

* `partOneClass` and `IsProportionalRule`: the environments of part 1 and the mechanisms that it
  says do not exist;
* `ProjectSymmetric`, `partTwoClass` and `IsAnonymousProportionalRule`: the environments of part 2
  and the mechanisms that it says exist;
* `partOne` and `partTwo`: each `Holds` over its class, with the `Witness` of that class
  (`AGENTS.md`, rule 2). The witnesses are true, so they are no way to refute `stmt`.

A mechanism is any function from the profiles of one environment to the divisions: deterministic,
and not assumed continuous, anonymous or neutral. It may depend on the environment, that is on `n`,
on `m` and on the norm, since part 2 asks for one in each environment.

No certificate module: a solution of either direction is not finite data. A refutation of part 1
is a mechanism, a function on a continuum of profiles; a refutation of part 2 is an environment in
which no mechanism exists.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects

open LoopGT.BudgetAggregation

/-! ## Part 1 -/

/-- The environments of part 1: the norm is the `ℓ_2` norm (`Environment.IsLp E 2`), there are
exactly three projects, and the number of voters is even and at least `2`. -/
def partOneClass : LoopGT.Condition family :=
  fun E => E.IsLp 2 ∧ E.numProjects = 3 ∧ Even E.numVoters ∧ 2 ≤ E.numVoters

/-- The mechanism `A` of the environment `E` is strategy-proof ([BXL27], Definition 2), unanimous
([BXL27], Definition 4) and proportional ([BXL27], Definition 7). No anonymity: part 1 asks about
every mechanism. It is defined for every environment. -/
def IsProportionalRule (E : Environment) (A : E.Mechanism) : Prop :=
  E.StrategyProof A ∧ E.Unanimous A ∧ E.Proportional A

/-- Part 1: some valid environment is in `partOneClass`, and in every one that is, no mechanism is
strategy-proof, unanimous and proportional. -/
def partOne : Prop :=
  LoopGT.Witness family partOneClass ∧
    LoopGT.Holds family partOneClass (fun E => ∀ A : E.Mechanism, ¬ IsProportionalRule E A)

/-! ## Part 2 -/

/-- The norm is symmetric: it does not change when the coordinates of a vector are permuted. For
every permutation `σ` of the projects and all `v` and `w` of the domain of the norm with
`w_j = v_{σ(j)}` for every `j`, `‖w‖ = ‖v‖`. Every `ℓ_p` norm, `ℓ_1` and `ℓ_∞` included, is
symmetric. It is the definition `ProjectSymmetric` of the claim `unanimity_restores_possibility`,
copied here word for word because a challenge imports no claim. -/
def ProjectSymmetric (E : Environment) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (v w : diffSpace E.numProjects),
    (∀ j, w.1 j = v.1 (σ j)) → E.norm w = E.norm v

/-- The environments of part 2: exactly four projects and a symmetric norm. Every number of voters:
`Environment.Valid` already asks for `n ≥ 1`. -/
def partTwoClass : LoopGT.Condition family :=
  fun E => E.numProjects = 4 ∧ ProjectSymmetric E

/-- The mechanism `A` of the environment `E` is strategy-proof, unanimous and proportional, and
anonymous ([BXL27], footnote 2). -/
def IsAnonymousProportionalRule (E : Environment) (A : E.Mechanism) : Prop :=
  IsProportionalRule E A ∧ E.Anonymous A

/-- Part 2: some valid environment is in `partTwoClass`, and every one that is has a mechanism that
is strategy-proof, unanimous, anonymous and proportional. The mechanism is chosen for each
environment, so it may depend on `n` and on the norm. -/
def partTwo : Prop :=
  LoopGT.Witness family partTwoClass ∧
    LoopGT.Holds family partTwoClass (fun E => ∃ A : E.Mechanism, IsAnonymousProportionalRule E A)

/-! ## The conjecture -/

/-- The conjecture: both parts hold. -/
def stmt : Prop :=
  partOne ∧ partTwo

end LoopGT.BudgetAggregation.Challenges.ProportionalUnanimousFourProjects
