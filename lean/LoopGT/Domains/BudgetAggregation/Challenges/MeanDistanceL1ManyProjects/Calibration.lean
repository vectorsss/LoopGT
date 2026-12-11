module

public import LoopGT.Domains.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects

/-!
# Calibration of the challenge `mean_distance_l1_many_projects`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/mean_distance_l1_many_projects/calibration.json` lists names
one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: `lOneEnvironments` (`Stmt_witness`, `Stmt_lOneOnly`),
`distanceToMean` (`Stmt_fullDistance`, `Stmt_meanOfReports`), `StaysWithin` and `exceedsDistance`
(`Stmt_oneMechanism`, `Stmt_someMechanism`, `Stmt_onlyStrategyProof`, `Stmt_twoProjects`) and the
whole (`Stmt_oneConstant`, `Stmt_noDegenerate`). No target assumes or asserts an answer to the
question.

Voters and projects are numbered from `0`, and `e_j` is `unitDivision j`. All examples have two
voters and two projects. There a division is `(x, 1 - x)`, the `ℓ_1` distance of two divisions is
twice the distance of their shares of project `0`, and the *uniform phantom mechanism* gives the
project `0` the median of the two reported shares and `1/2`. It is strategy-proof, since a voter
cannot move the median closer to her own share.

## Source

* [CCP24] I. Caragiannis, G. Christodoulou and N. Protopapas, as cited in the challenge: Theorems 2
  and 6, for `Stmt_twoProjects`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration

open LoopGT.BudgetAggregation

/-! ## The environments and the mechanisms -/

/-- The environment with `n` voters, `m` projects and the `ℓ_1` norm: Mathlib's norm of
`PiLp 1 (fun _ : Fin m => ℝ)`, restricted to the differences of divisions. -/
abbrev taxicab (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (PiLp 1 fun _ : Fin m => ℝ)).comp
    ((WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The `ℓ_1` distance `∑_j |p_j - q_j|` of two divisions, written out. -/
def lOneDist {m : ℕ} (p q : Division m) : ℝ :=
  ∑ j, |p.share j - q.share j|

/-- The division `(1/2, 1/2)` of two projects. -/
def half : Division 2 where
  share := fun _ => 1 / 2
  share_nonneg := fun _ => by norm_num
  sum_share := by simp

/-- Two voters and two projects: the unit division that is nearer to the report of voter `0`, and
`e_0` if both are equally near. The report of voter `1` is ignored. -/
def nearerUnit : (taxicab 2 2).Mechanism :=
  fun P => if 1 / 2 ≤ (P 0).share 0 then unitDivision 0 else unitDivision 1

/-! ## Two properties that the question does not name -/

/-- The mechanism is neutral ([CCP24], Section 2): if the projects are permuted in all reports, they
are permuted in the outcome in the same way. -/
def Neutral (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (P Q : E.Profile),
    (∀ i j, (Q i).share j = (P i).share (σ j)) → ∀ j, (A Q).share j = (A P).share (σ j)

/-- The mechanism is continuous ([CCP24], Section 2) as a function of the shares of all reports,
written out with `ε` and `δ`. -/
def ContinuousInShares (E : Environment) (A : E.Mechanism) : Prop :=
  ∀ P : E.Profile, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Q : E.Profile,
    (∀ i j, |(Q i).share j - (P i).share j| < δ) → ∀ j, |(A Q).share j - (A P).share j| < ε

/-! ## The environments of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, the `ℓ_1` environment
with two voters and two projects. -/
def Stmt_witness : Prop :=
  family.valid (taxicab 2 2) ∧ lOneEnvironments (taxicab 2 2)

/-- `distinguish`, misreading 3: the norm of the environment not fixed to `ℓ_1`. For all `n ≥ 1` and
`m ≥ 1` the class has a valid environment; in every environment of the class the disutility is the
`ℓ_1` distance; and valid environments with the `ℓ_2` norm (two voters, three projects) and with the
norms `4 ‖·‖_1` and `(1/4) ‖·‖_1` (two voters, two projects) are outside. Misread forms that make it
false: no condition on the norm, `E.IsLp p` for some `p`, or a norm that is `ℓ_1` up to a factor.
That the solver does not choose the norm is in the second part, which fixes it. -/
def Stmt_lOneOnly : Prop :=
  (∀ n m : ℕ, 0 < n → 0 < m → family.valid (taxicab n m) ∧ lOneEnvironments (taxicab n m)) ∧
    (∀ E : Environment, E.Valid → lOneEnvironments E →
      ∀ p q : Division E.numProjects, E.disutility p q = lOneDist p q) ∧
    LoopGT.Witness family (fun E => E.IsLp 2 ∧ E.numVoters = 2 ∧ E.numProjects = 3 ∧
      ¬ lOneEnvironments E) ∧
    LoopGT.Witness family (fun E => (∀ v, E.norm v = 4 * ∑ j, |v.1 j|) ∧ E.numVoters = 2 ∧
      E.numProjects = 2 ∧ ¬ lOneEnvironments E) ∧
    LoopGT.Witness family (fun E => (∀ v, E.norm v = 1 / 4 * ∑ j, |v.1 j|) ∧ E.numVoters = 2 ∧
      E.numProjects = 2 ∧ ¬ lOneEnvironments E)

/-! ## The whole statement -/

/-- `distinguish`, misreading 1: the constant chosen after `n` and `m`, or one of these fixed.
`stmt` holds if and only if there is one `r < 2` such that for all `n ≥ 1` and `m ≥ 1` some function
from the `n`-tuples of divisions to the divisions is strategy-proof and within `r` of the mean, all
of it written out here without the predicates of the Setup and the challenge. So `stmt` implies that
one `r < 2`, bound before `n` and `m`, works for all of them.

The misreading "for all `n` and `m` there is an `ε > 0`" is an easy theorem, since a dictatorship
is within `2 - 2/n` of the mean, and with it, or with `n` or `m` fixed, this equivalence would have
no proof short of an answer to the question. The same goes for a mechanism chosen after the profile
(misreading 4), for every strategy-proof mechanism (misreading 5) and for `n = 0` or `m = 0`
(misreading 8) in `stmt`: each is settled at once, and the right side is the question. -/
def Stmt_oneConstant : Prop :=
  stmt ↔ ∃ r : ℝ, r < 2 ∧ ∀ n m : ℕ, 0 < n → 0 < m →
    ∃ A : (Fin n → Division m) → Division m,
      (∀ (P : Fin n → Division m) (i : Fin n) (q : Division m),
        lOneDist (P i) (A P) ≤ lOneDist (P i) (A (Function.update P i q))) ∧
      ∀ P : Fin n → Division m, ∑ j, |(A P).share j - (∑ i, (P i).share j) / (n : ℝ)| ≤ r

/-- `distinguish`, misreading 8: degenerate instances let in. The environment with no voter, no
project and the `ℓ_1` norm has a value above every bound, since it has no mechanism at all: there
is one profile, the empty one, and no division. It is not valid. And no environment of the question
has a value above `2`, the trivial bound: a constant mechanism is strategy-proof, and two divisions
are never farther apart. Misread form that makes the last part false: `NeverExceeds` over
environments that need not be valid, as "for every `n` and `m` in `ℕ`" would be. The first part,
`Witness`, says that the last is not vacuous (`AGENTS.md`, rule 2). -/
def Stmt_noDegenerate : Prop :=
  LoopGT.Witness family lOneEnvironments ∧
    (lOneEnvironments (taxicab 0 0) ∧ ¬ family.valid (taxicab 0 0) ∧
      ∀ r, exceedsDistance (taxicab 0 0) r) ∧
    LoopGT.NeverExceeds family lOneEnvironments exceedsDistance 2

/-! ## The distance -/

/-- `distinguish`, misreading 2: a distance that is not the full `ℓ_1` distance. With two voters and
two projects, if both voters report `e_1`, then `e_0` is at distance exactly `2` from the mean, so
the constant mechanism `e_0` stays within no `r < 2`. Misread forms that make it false: Mathlib's
norm of `Fin m → ℝ`, the maximum norm, and half the `ℓ_1` distance, which give `1`, and the `ℓ_2`
distance, which gives `√2`. Under each of them every constant mechanism would prove the
statement. -/
def Stmt_fullDistance : Prop :=
  distanceToMean (taxicab 2 2) (fun _ => unitDivision 1) (unitDivision 0) = 2 ∧
    ∀ r : ℝ, r < 2 → ¬ StaysWithin (taxicab 2 2) (fun _ => unitDivision 0) r

/-- `distinguish`, misreading 7: the distance to something else than the mean of the profile. With
two voters and two projects, at the profile `(e_0, e_1)` the division `(1/2, 1/2)` is at distance
`0`. Misread forms that make it false, all with the value `1`: the distance to the sum of the
reports, the distance to the zero vector (`1 / n` in `ℕ`), and the mean of the distances to the
reports. -/
def Stmt_meanOfReports : Prop :=
  distanceToMean (taxicab 2 2) (fun i => unitDivision i) half = 0

/-! ## The mechanisms -/

/-- `distinguish`, misreading 4: the bound not asked of one mechanism at all profiles. With two
voters and two projects no strategy-proof mechanism stays within any `r < 1/2`. And yet

* for every profile some strategy-proof mechanism, a constant one, selects the mean there;
* some strategy-proof mechanism, the uniform phantom mechanism, selects the mean at every
  single-minded profile;
* some mechanism, not strategy-proof, selects the mean at every profile.

So the first part is false under each misreading: the mechanism chosen after the profile, the bound
asked at single-minded profiles only, and strategy-proofness forgotten. Proof of the first part: let
`x = A(e_0, e_1)`. By strategy-proofness `A(x, e_1) = x` and `A(e_0, x) = x`, at distances `x_0` and
`x_1` from the mean, whose sum is `1`. -/
def Stmt_oneMechanism : Prop :=
  (∀ r : ℝ, r < 1 / 2 → exceedsDistance (taxicab 2 2) r) ∧
    (∀ P, ∃ A : (taxicab 2 2).Mechanism,
      (taxicab 2 2).StrategyProof A ∧ distanceToMean (taxicab 2 2) P (A P) = 0) ∧
    (∃ A : (taxicab 2 2).Mechanism, (taxicab 2 2).StrategyProof A ∧
      ∀ P, (taxicab 2 2).SingleMinded P → distanceToMean (taxicab 2 2) P (A P) = 0) ∧
    ∃ A : (taxicab 2 2).Mechanism, ∀ P, distanceToMean (taxicab 2 2) P (A P) = 0

/-- `distinguish`, misreading 5: every strategy-proof mechanism instead of some. With two voters and
two projects the constant mechanism `e_0` is strategy-proof and does not stay within `1`, as it is
at distance `2` at `(e_1, e_1)`; the environment has no value above `1` all the same, because the
dictatorship of voter `0` stays within `1`. Misread form that makes it false: `exceedsDistance E r`
as "some strategy-proof mechanism is farther than `r` from the mean at some profile". -/
def Stmt_someMechanism : Prop :=
  ((taxicab 2 2).StrategyProof (fun _ => unitDivision 0) ∧
      ¬ StaysWithin (taxicab 2 2) (fun _ => unitDivision 0) 1) ∧
    StaysWithin (taxicab 2 2) (fun P => P (0 : Fin 2)) 1 ∧
    ¬ exceedsDistance (taxicab 2 2) 1

/-- `distinguish`, misreading 6: more than strategy-proofness asked of the mechanism. With two
voters and two projects `nearerUnit` stays within `3/2`, and it has none of the properties that
could be added.

* Not proportional, anonymous or neutral: it selects `e_0` at `(e_0, e_1)`, `e_1` at `(e_1, e_0)`,
  and `e_0` at `((1/2, 1/2), (1/2, 1/2))`, a profile that does not change if the projects are
  exchanged. No moving phantom mechanism, as those are anonymous.
* Not unanimous or Pareto efficient: at `((1/2, 1/2), (1/2, 1/2))` it selects `e_0`.
* Not continuous: it jumps from `e_0` to `e_1` as the report of voter `0` passes `(1/2, 1/2)`.

It is within `3/2`: if voter `0` gives project `0` at least `1/2`, the mean gives it at least `1/4`
and the outcome `1`; the other case is alike. Misread forms that make it false: `StaysWithin` with
any of these properties added. -/
def Stmt_onlyStrategyProof : Prop :=
  StaysWithin (taxicab 2 2) nearerUnit (3 / 2) ∧
    ¬ (taxicab 2 2).Proportional nearerUnit ∧ ¬ (taxicab 2 2).Anonymous nearerUnit ∧
    ¬ Neutral (taxicab 2 2) nearerUnit ∧ ¬ ContinuousInShares (taxicab 2 2) nearerUnit ∧
    ¬ (taxicab 2 2).Unanimous nearerUnit ∧ ¬ (taxicab 2 2).ParetoEfficient nearerUnit

/-! ## A known case -/

/-- `known`, [CCP24], Theorems 2 and 6: with two projects the uniform phantom mechanism stays within
`1/2` of the mean, and no strategy-proof mechanism does better. Here for two voters, which is the
number of voters in the proof of Theorem 6: the environment has a value above `r` exactly if
`r < 1/2`. -/
def Stmt_twoProjects : Prop :=
  ∀ r : ℝ, exceedsDistance (taxicab 2 2) r ↔ r < 1 / 2

end LoopGT.BudgetAggregation.Challenges.MeanDistanceL1ManyProjects.Calibration
