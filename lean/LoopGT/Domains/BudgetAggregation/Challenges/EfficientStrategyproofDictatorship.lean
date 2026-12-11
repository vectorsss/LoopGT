module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Challenge `efficient_strategyproof_dictatorship`

The question (`domains/budget_aggregation/questions.json`, Q19): with the `ℓ_2` norm, at least
four projects (`m ≥ 4`) and at least three voters (`n ≥ 3`), is every strategy-proof and Pareto
efficient mechanism a dictatorship? A proof for all such `n` and `m` answers it, and so does, for
some such `n` and `m`, a mechanism that is strategy-proof and Pareto efficient and not a
dictatorship.

It is a yes-or-no question about all these environments at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no.

## Sources

* [BXL27] X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
  proportionality in budget aggregation with strictly convex norm-induced preferences: An
  impossibility result*, Games and Economic Behavior 162 (2027) 104086,
  https://doi.org/10.1016/j.geb.2026.104086, the source of the sealed Setup: the model (Section 2),
  Pareto efficiency (Definition 1), strategy-proofness (Definition 2) and dictatorship
  (Definition 5). Its Proposition 1 proves the conclusion, for every strictly convex norm, `m ≥ 3`
  and `n ≥ 2`, under unanimity and weak group strategy-proofness (Definitions 4 and 3) in place of
  Pareto efficiency and strategy-proofness.
* [BBGPSS26] X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong,
  *Individual fairness in budget aggregation*, https://arxiv.org/abs/2608.01228v1, 2026. For the
  `ℓ_2` norm:
  * Theorem 5.3(b): "for n = 2 and m ≥ 3, a rule satisfies strategyproofness and Pareto efficiency
    if and only if it is a dictatorship";
  * Lemma 5.2: "for any n ≥ 2 and m ≥ 3 and any strategyproof and efficient rule f, there exists a
    non-empty group of agents N' ⊊ N such that whenever p_i = p_0 for all i ∈ N' and some
    p_0 ∈ Δ^m, we have f(p_1, ..., p_n) = p_0". For `n ≥ 3` this is weaker than a dictatorship.

Neither source poses the question or answers it for any `n ≥ 3`. With three projects the answer is
no: `Calibration.lean` has a counterexample with `n = m = 3`, the coordinate-wise median in an
orthonormal basis of the plane of the simplex.

## The statement

`stmt` is built from the Setup alone, through two named parts, so that the calibration can state
facts about each: `environmentClass`, the environments that it quantifies over, and
`IsCounterexample`, the mechanisms that it says do not exist.

* `Witness`: some valid environment is in `environmentClass`, so that the `Holds` part is not
  vacuous (`AGENTS.md`, rule 2). This part is true, so it is no way to refute `stmt`.
* `Holds`: in every valid environment of `environmentClass`, no mechanism is a counterexample.

A mechanism is any function from the profiles of one environment to the divisions, not assumed
continuous, anonymous or onto. `¬ stmt` says that some `n ≥ 3` and some `m ≥ 4` have a
counterexample.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship

open LoopGT.BudgetAggregation

/-- The environments of the question: the norm is the `ℓ_2` norm, there are at least four projects,
`m ≥ 4`, and at least three voters, `n ≥ 3`. `stmt` passes it to both `Witness` and `Holds`. -/
def environmentClass : LoopGT.Condition family :=
  fun E => E.IsLp 2 ∧ 4 ≤ E.numProjects ∧ 3 ≤ E.numVoters

/-- The mechanism `A` of the environment `E` is strategy-proof ([BXL27], Definition 2) and Pareto
efficient ([BXL27], Definition 1), and it is not a dictatorship ([BXL27], Definition 5). It is
defined for every environment; only one in `environmentClass` refutes `stmt`. -/
def IsCounterexample (E : Environment) (A : E.Mechanism) : Prop :=
  E.StrategyProof A ∧ E.ParetoEfficient A ∧ ¬ E.Dictatorship A

/-- The conjecture: with the `ℓ_2` norm, `m ≥ 4` and `n ≥ 3`, every strategy-proof and Pareto
efficient mechanism is a dictatorship. Some valid environment is in `environmentClass`; and in
every one that is, no mechanism is strategy-proof and Pareto efficient and not a dictatorship. -/
def stmt : Prop :=
  LoopGT.Witness family environmentClass ∧
    LoopGT.Holds family environmentClass (fun E => ∀ A : E.Mechanism, ¬ IsCounterexample E A)

end LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship
