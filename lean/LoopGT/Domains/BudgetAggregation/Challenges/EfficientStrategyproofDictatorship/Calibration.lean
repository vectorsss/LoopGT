module

public import LoopGT.Domains.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship

/-!
# Calibration of the challenge `efficient_strategyproof_dictatorship`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/budget_aggregation/challenges/efficient_strategyproof_dictatorship/calibration.json`
lists names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only.

The targets test the parts of `stmt`: `environmentClass` (`Stmt_witness`, `Stmt_range`,
`Stmt_euclideanOnly`, `Stmt_distanceFormula`), `IsCounterexample` (`Stmt_twoVoters`,
`Stmt_singleVoterDeviations`, `Stmt_efficiencyNotUnanimity`, `Stmt_oneDictator`,
`Stmt_onlyDictatorship`) and the whole (`Stmt_everyPair`). `IsCounterexample` is defined for every
environment, so its targets use the smallest environment that has the mechanism they need, inside
`environmentClass` or not. No target assumes or asserts an answer to the question.

Three mechanisms occur.

* The *rotated median* `M` of three reports on three projects: `M(p, p', p'')` is the division `q`
  for which `q_2` is the median of `p_2, p'_2, p''_2`, and `q_0 - q_1` is the median of
  `p_0 - p_1, p'_0 - p'_1, p''_0 - p''_1`. It is a division: with `s = q_2` and `t = q_0 - q_1`,
  two of the three reports have a third share at least `s`, and two have a difference at least `t`,
  so one has both and `t ≤ 1 - s`; likewise `-t ≤ 1 - s`. Since the shares of a division sum to
  `1`, the squared `ℓ_2` distance of two divisions is `(3/2) Δs² + (1/2) Δt²`, so `M` is the
  coordinate-wise median in an orthogonal system. A voter cannot move either median closer to her
  own value, so `M` is strategy-proof. And if `q ≠ M`, then in each of the two coordinates two of
  the three voters are either strictly farther from `q` than from `M` or see no change, so one
  voter is in both pairs and is strictly worse off at `q`: `M` is Pareto efficient.
* `M` with one report fixed, as a mechanism for two voters.
* `lowerReport`, on two projects (below).

## Source

* [BBGPSS26] X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong,
  *Individual fairness in budget aggregation*, https://arxiv.org/abs/2608.01228v1, 2026,
  Theorem 5.3(b), for `Stmt_twoVoters`.

[BXL27] is the source of the Setup, as cited in the challenge.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration

open LoopGT.BudgetAggregation

/-! ## The environments and a mechanism -/

/-- The environment with `n` voters, `m` projects and the `ℓ_2` norm: Mathlib's norm of
`EuclideanSpace ℝ (Fin m)`, restricted to the differences of divisions. -/
abbrev euclidean (n m : ℕ) : Environment where
  numVoters := n
  numProjects := m
  norm := (normSeminorm ℝ (EuclideanSpace ℝ (Fin m))).comp
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ (diffSpace m).subtype)

/-- The squared `ℓ_2` distance `∑_j (p_j - q_j)²` of two divisions, written out. -/
def sqDist {m : ℕ} (p q : Division m) : ℝ :=
  ∑ j, (p.share j - q.share j) ^ 2

/-- Three voters and two projects: of the reports of the voters `0` and `1`, the one that gives less
to the project `0`. The report of the voter `2` is ignored. On two projects the divisions are a
line, and the outcome is the leftmost of two reports. So the mechanism is strategy-proof and Pareto
efficient; it is no dictatorship. -/
def lowerReport : (euclidean 3 2).Mechanism :=
  fun P => if (P 0).share 0 ≤ (P 1).share 0 then P 0 else P 1

/-! ## The environments of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, the `ℓ_2` environment
with three voters and four projects, the smallest pair of the question. -/
def Stmt_witness : Prop :=
  family.valid (euclidean 3 4) ∧ environmentClass (euclidean 3 4)

/-- `distinguish`, misreading 1: a wrong range of `n` and `m`. The `ℓ_2` environment is in the
class exactly if `n ≥ 3` and `m ≥ 4`. So `(n, m) = (3, 4)` is in it and `(3, 3)`, `(4, 3)` and
`(2, 4)` are not. Misread forms that make it false: `3 ≤ numProjects` (at `(3, 3)`), `n` and `m`
exchanged (at `(3, 4)` and `(4, 3)`), `2 ≤ numVoters` (at `(2, 4)`), or a strict inequality (at
`(3, 4)`). -/
def Stmt_range : Prop :=
  ∀ n m : ℕ, environmentClass (euclidean n m) ↔ 3 ≤ n ∧ 4 ≤ m

/-- `distinguish`, misreading 2: a class with other norms than the `ℓ_2` norm, such as every
strictly convex norm, every `ℓ_p` norm or every norm. In each environment of the class any two unit
divisions are at distance `√2`. And there are valid environments with three voters and four
projects outside the class: one with the `ℓ_3` norm, which is strictly convex (distance `2^(1/3)`),
and one with the `ℓ_1` norm (distance `2`). Misread forms that make it false: `E.StrictlyConvex`,
or `E.IsLp p` for some `p > 1` (at the `ℓ_3` norm); no condition on the norm (at both). -/
def Stmt_euclideanOnly : Prop :=
  (∀ E : Environment, E.Valid → environmentClass E →
    ∀ j k : Fin E.numProjects, j ≠ k →
      E.disutility (unitDivision j) (unitDivision k) = Real.sqrt 2) ∧
    LoopGT.Witness family (fun E => E.IsLp 3 ∧ E.numVoters = 3 ∧ E.numProjects = 4 ∧
      E.StrictlyConvex ∧ ¬ environmentClass E) ∧
    LoopGT.Witness family (fun E => E.IsLp 1 ∧ E.numVoters = 3 ∧ E.numProjects = 4 ∧
      ¬ environmentClass E)

/-- `distinguish`, misreading 3: the `ℓ_2` norm written wrongly, as the norm of `Fin m → ℝ`, which
in Mathlib is the maximum norm, or with the exponent `1 / 2` of natural numbers, which is `0`. In
every environment of the class the squared disutility is `∑_j (p_j - q_j)²`; the class is not
empty; and a valid environment with three voters, four projects and the maximum norm is outside it.
Misread forms that make it false: the maximum norm (the squared distance of two unit divisions is
`1`, not `2`), and the exponent `0` (the class is empty). -/
def Stmt_distanceFormula : Prop :=
  (∀ E : Environment, E.Valid → environmentClass E →
    ∀ p q : Division E.numProjects, E.disutility p q ^ 2 = sqDist p q) ∧
    LoopGT.Witness family environmentClass ∧
    LoopGT.Witness family (fun E => (∀ v, E.norm v = ‖(v : Fin E.numProjects → ℝ)‖) ∧
      E.numVoters = 3 ∧ E.numProjects = 4 ∧ ¬ environmentClass E)

/-! ## The whole statement -/

/-- `distinguish`, misreading 4: a wrong quantifier over the instances, such as one pair `(n, m)`
only, or "for some `n` and `m`". `stmt` holds if and only if for all `n ≥ 3` and `m ≥ 4` every
function `A` from the `n`-tuples of divisions to the divisions that is strategy-proof and Pareto
efficient for the squared Euclidean distance is the report of one fixed voter. Both notions are
written out here, without the Setup's predicates; squaring changes no comparison of distances. So
`stmt` settles `(4, 5)`, for example, and one counterexample at `(4, 5)` refutes it. Misread forms
for which this equivalence has no proof short of settling cases of the question: the statement for
`(3, 4)` alone, the statement for some pair (`Witness` for `Holds`), or a negation that needs a
counterexample for every pair. -/
def Stmt_everyPair : Prop :=
  stmt ↔ ∀ n m : ℕ, 3 ≤ n → 4 ≤ m → ∀ A : (Fin n → Division m) → Division m,
    (∀ (P : Fin n → Division m) (i : Fin n) (r : Division m),
      sqDist (P i) (A P) ≤ sqDist (P i) (A (Function.update P i r))) →
    (∀ P : Fin n → Division m, ¬ ∃ q : Division m,
      (∀ i, sqDist (P i) q ≤ sqDist (P i) (A P)) ∧ ∃ i, sqDist (P i) q < sqDist (P i) (A P)) →
    ∃ D : Fin n, ∀ P, A P = P D

/-! ## Counterexamples -/

/-- `known`, [BBGPSS26], Theorem 5.3(b): with the `ℓ_2` norm, two voters and at least three
projects, every strategy-proof and Pareto efficient mechanism is a dictatorship. -/
def Stmt_twoVoters : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ A : (euclidean 2 m).Mechanism, ¬ IsCounterexample (euclidean 2 m) A

/-- `distinguish`, misreading 5: weak group strategy-proofness in place of strategy-proofness. With
three voters and three projects some counterexample is not weakly group strategy-proof: the rotated
median `M`. It is no dictatorship, since `M(e_0, e_1, e_2) = (1/2, 1/2, 0)`. At that profile the
voters `0` and `2` can both report `(3/4, 0, 1/4)`, which is then the outcome: the squared distance
of voter `0` falls from `1/2` to `1/8` and that of voter `2` from `3/2` to `9/8`. Misread form that
makes it false: `IsCounterexample` with `WeaklyGroupStrategyProof`. -/
def Stmt_singleVoterDeviations : Prop :=
  ∃ A : (euclidean 3 3).Mechanism,
    IsCounterexample (euclidean 3 3) A ∧ ¬ (euclidean 3 3).WeaklyGroupStrategyProof A

/-- `distinguish`, misreading 6: unanimity in place of Pareto efficiency. With two voters and three
projects some mechanism is strategy-proof and unanimous and no dictatorship, and still no
counterexample: `A(p, p') = M(p, p', e_1)`, for the rotated median `M`. It is unanimous, since the
median of `x, x, y` is `x`. At `(e_0, e_2)` the outcome is `(1/2, 1/2, 0)`, the report of neither
voter, at squared distances `(1/2, 3/2)`, and `(3/4, 0, 1/4)` gives `(1/8, 9/8)`, so `A` is not
Pareto efficient. Misread form that makes it false: `IsCounterexample` with `Unanimous`. -/
def Stmt_efficiencyNotUnanimity : Prop :=
  ∃ A : (euclidean 2 3).Mechanism,
    (euclidean 2 3).StrategyProof A ∧ (euclidean 2 3).Unanimous A ∧
      ¬ (euclidean 2 3).Dictatorship A ∧ ¬ IsCounterexample (euclidean 2 3) A

/-- `distinguish`, misreading 7: a conclusion weaker than a dictatorship, such as "at every profile
the outcome is the report of some voter", or "some group of voters that is not everybody determines
the outcome whenever its members agree" ([BBGPSS26], Lemma 5.2). `lowerReport` has both properties,
the second one for the voters `0` and `1`, and is a counterexample all the same: at `(e_0, e_1, p)`
and at `(e_1, e_0, p)` the outcome is `e_1`, so neither voter `0` nor voter `1` is a dictator, and
nor is voter `2`, whom it ignores. Misread form that makes it false: `IsCounterexample` with the
negation of either weaker conclusion in place of `¬ Dictatorship`. -/
def Stmt_oneDictator : Prop :=
  IsCounterexample (euclidean 3 2) lowerReport ∧
    (∀ P, ∃ D, lowerReport P = P D) ∧
    ∀ P, P 0 = P 1 → lowerReport P = P 0

/-- `distinguish`, misreading 8: an impossibility in the pattern of [BXL27], Theorem 1, "no
mechanism is strategy-proof and Pareto efficient", or "none is so and also anonymous" or "also sign
proportional". With three voters and four projects, the dictatorship of voter `0` is strategy-proof
and Pareto efficient and no counterexample. And `lowerReport` is a counterexample that is neither
anonymous (it ignores voter `2` alone) nor sign proportional (at `(e_1, e_0, e_0)` the outcome is
`e_1`). Misread forms that make it false: `IsCounterexample` without `¬ Dictatorship` (first part),
or with `Anonymous` or `SignProportional` in its place or added to it (second part). -/
def Stmt_onlyDictatorship : Prop :=
  ((euclidean 3 4).StrategyProof (fun P => P 0) ∧ (euclidean 3 4).ParetoEfficient (fun P => P 0) ∧
      ¬ IsCounterexample (euclidean 3 4) (fun P => P 0)) ∧
    IsCounterexample (euclidean 3 2) lowerReport ∧
    ¬ (euclidean 3 2).Anonymous lowerReport ∧ ¬ (euclidean 3 2).SignProportional lowerReport

end LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration
