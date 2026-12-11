module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Claim `unanimity_restores_possibility`

Let Pareto efficiency be weakened to unanimity. Then strategy-proof mechanisms with the fairness
conditions of [BXL27] exist, where [BXL27] prove that there are none with Pareto efficiency: for
three projects with every norm, strictly convex or not, and for four projects with every norm that
treats the projects alike, for example every `ℓ_p` norm. They are also anonymous. With the `ℓ_2`
norm there are strategy-proof, unanimous and anonymous mechanisms for any number of projects.

[BXL27] is X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
proportionality in budget aggregation with strictly convex norm-induced preferences: An
impossibility result*, Games and Economic Behavior 162 (2027) 104086,
https://doi.org/10.1016/j.geb.2026.104086, the source of the sealed Setup. Its Theorem 1 and
Corollary 4: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, no mechanism is strategy-proof,
Pareto efficient and sign proportional, and none is strategy-proof and Pareto efficient with
single-minded positive share. Its Corollaries 2 and 3: none is weakly group strategy-proof, unanimous
and anonymous, or sign proportional, or with single-minded positive share. Its Section 5 proposes to
weaken Pareto efficiency.

Definitions and the statement only. The proof is `unanimityRestoresPossibility` in
`UnanimityRestoresPossibility/Proof.lean`, which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.BudgetAggregation.UnanimityRestoresPossibility

open LoopGT.BudgetAggregation

/-- The norm treats the projects alike: it does not change when the coordinates of a vector are
permuted. Every `ℓ_p` norm is such a norm. -/
def ProjectSymmetric (E : Environment) : Prop :=
  ∀ (σ : Equiv.Perm (Fin E.numProjects)) (v w : diffSpace E.numProjects),
    (∀ j, w.1 j = v.1 (σ j)) → E.norm w = E.norm v

/-- The mechanism is strategy-proof, unanimous and anonymous ([BXL27], Definitions 2 and 4 and
footnote 2). -/
def IsUnanimousRule (E : Environment) (A : E.Mechanism) : Prop :=
  E.StrategyProof A ∧ E.Unanimous A ∧ E.Anonymous A

/-- The mechanism is strategy-proof, unanimous and anonymous, it is sign proportional ([BXL27],
Definition 8), and it satisfies single-minded positive share ([BXL27], Section 2.1). -/
def IsFairRule (E : Environment) (A : E.Mechanism) : Prop :=
  IsUnanimousRule E A ∧ E.SignProportional A ∧ E.SingleMindedPositiveShare A

/-- Four parts, each with the witness that its environments exist:

1. for three projects and any norm, every environment has a fair rule; some of these environments
   have a strictly convex norm and at least two voters, the case of [BXL27], Theorem 1;
2. for four projects and a norm that treats the projects alike, every environment has a fair rule;
3. in particular it has one for four projects and the `ℓ_p` norm, for every real `p ≥ 1`;
4. for the `ℓ_2` norm and any number of projects, every environment has a strategy-proof, unanimous
   and anonymous mechanism; some of these environments have at least five projects and two voters.
-/
def Stmt_unanimityRestoresPossibility : Prop :=
  (LoopGT.Witness family (fun E => E.numProjects = 3) ∧
    LoopGT.Holds family (fun E => E.numProjects = 3) (fun E => ∃ A : E.Mechanism, IsFairRule E A) ∧
    LoopGT.Witness family (fun E => E.numProjects = 3 ∧ E.StrictlyConvex ∧ 2 ≤ E.numVoters)) ∧
  (LoopGT.Witness family (fun E => E.numProjects = 4 ∧ ProjectSymmetric E) ∧
    LoopGT.Holds family (fun E => E.numProjects = 4 ∧ ProjectSymmetric E)
      (fun E => ∃ A : E.Mechanism, IsFairRule E A)) ∧
  (∀ p : ℝ, 1 ≤ p →
    LoopGT.Witness family (fun E => E.numProjects = 4 ∧ E.IsLp p) ∧
      LoopGT.Holds family (fun E => E.numProjects = 4 ∧ E.IsLp p)
        (fun E => ∃ A : E.Mechanism, IsFairRule E A)) ∧
  (LoopGT.Witness family (fun E => E.IsLp 2) ∧
    LoopGT.Holds family (fun E => E.IsLp 2) (fun E => ∃ A : E.Mechanism, IsUnanimousRule E A) ∧
    LoopGT.Witness family (fun E => E.IsLp 2 ∧ 5 ≤ E.numProjects ∧ 2 ≤ E.numVoters))

end LoopGT.BudgetAggregation.UnanimityRestoresPossibility
