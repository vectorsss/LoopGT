module

public import LoopGT.Domains.BudgetAggregation.Setup

/-!
# Domain `budget_aggregation`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof against these
definitions. New statements enter this file only after Reviewer approval and a human sign-off.
Sealed or listed in `FROZEN` after the Setup review.

The calibration targets are results of [BXL27] (X. Bai, G. Xu and W. Li, *Strategy-proofness,
Pareto efficiency, and sign proportionality in budget aggregation with strictly convex norm-induced
preferences: An impossibility result*, Games and Economic Behavior 162 (2027) 104086,
https://doi.org/10.1016/j.geb.2026.104086): the facts that its Sections 1 and 2 state about the
definitions, Lemmas 2 and 3, Proposition 1, Theorem 1 and Corollaries 1 to 5. Lemmas 1, 4 and 5 are
steps of the proofs and no targets: Lemma 5 is the case `n = 2` of Proposition 1.

"No mechanism satisfies ..." is stated for every environment on its own: in no environment with the
stated properties does such a mechanism exist, although it may depend on the environment.

Every statement through `Holds` states `Witness` beside it for the same condition (`AGENTS.md`,
rule 2).
-/

@[expose] public section

namespace LoopGT.BudgetAggregation

open Environment

/-- Non-emptiness: some environment satisfies the standing assumptions, so results about the family
are not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-! ## The definitions -/

/-- Calibration, the domain of the norm ([BXL27], Section 2): the space spanned by the differences
of divisions consists of the vectors whose coordinates sum to `0`. The proof of Lemma 1 uses its
dimension, `m - 1`. -/
def Stmt_memDiffSpaceIff : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun E =>
      ∀ v : Fin E.numProjects → ℝ, v ∈ diffSpace E.numProjects ↔ ∑ j, v j = 0)

/-- Calibration, [BXL27], Section 2, the display before the definition of a mechanism: for a
strictly convex norm, `‖x - z‖ + ‖z - y‖ ≥ ‖x - y‖` for all divisions `x`, `y` and `z`, with
equality if and only if `z ∈ [x, y]`. -/
def Stmt_triangleEquality : Prop :=
  LoopGT.Witness family StrictlyConvex ∧
    LoopGT.Holds family StrictlyConvex (fun E =>
      ∀ x y z : Division E.numProjects,
        E.disutility x y ≤ E.disutility x z + E.disutility z y ∧
          (E.disutility x z + E.disutility z y = E.disutility x y ↔
            z.share ∈ segment ℝ x.share y.share))

/-- Calibration, [BXL27], before Corollary 1: "the `ℓ_p` norm is strictly convex when
`1 < p < ∞`". For every such `p` some valid environment has the `ℓ_p` norm. -/
def Stmt_lpStrictlyConvex : Prop :=
  ∀ p : ℝ, 1 < p →
    LoopGT.Witness family (fun E => E.IsLp p) ∧
      LoopGT.Holds family (fun E => E.IsLp p) StrictlyConvex

/-- Calibration, [BXL27], Section 1, on the "flat faces of the `ℓ_1`" unit sphere: with at least
three projects the `ℓ_1` norm is not strictly convex. With two projects the domain of the norm is a
line, and every norm on it is strictly convex. -/
def Stmt_l1NotStrictlyConvex : Prop :=
  LoopGT.Witness family (fun E => E.IsLp 1 ∧ 3 ≤ E.numProjects) ∧
    LoopGT.Holds family (fun E => E.IsLp 1 ∧ 3 ≤ E.numProjects) (fun E => ¬ E.StrictlyConvex)

/-- Calibration, the implications that [BXL27] states in Section 2.1, for any norm: weak group
strategy-proofness implies strategy-proofness (after Definition 3), Pareto efficiency implies
unanimity (after Definition 4), and proportionality implies sign proportionality (after
Definition 8). -/
def Stmt_implications : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun E =>
      ∀ A : E.Mechanism,
        (E.WeaklyGroupStrategyProof A → E.StrategyProof A) ∧
          (E.ParetoEfficient A → E.Unanimous A) ∧
            (E.Proportional A → E.SignProportional A))

/-- Calibration, the "if" direction of [BXL27], Proposition 1, for any norm and any numbers of
voters and projects: a dictatorship is unanimous and weakly group strategy-proof. It is also
strategy-proof and Pareto efficient, and dictatorships exist. So the mechanisms that Theorem 1 is
about, without its sign proportionality, do exist: the theorem is not true for a trivial reason. -/
def Stmt_dictatorshipProperties : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun E =>
      (∃ A : E.Mechanism, E.Dictatorship A) ∧
        ∀ A : E.Mechanism, E.Dictatorship A →
          E.Unanimous A ∧ E.WeaklyGroupStrategyProof A ∧ E.StrategyProof A ∧ E.ParetoEfficient A)

/-! ## The results -/

/-- Calibration, [BXL27], Lemma 2: if a strategy-proof mechanism selects `q` at a profile and one
voter changes her report to `q`, it still selects `q`. The lemma holds for any norm. -/
def Stmt_reportOutcome : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun E =>
      ∀ A : E.Mechanism, E.StrategyProof A →
        ∀ P i, A (Function.update P i (A P)) = A P)

/-- Calibration, [BXL27], Lemma 3: with two voters, at least two projects and a strictly convex
norm, a unanimous and weakly group strategy-proof mechanism selects a division on the segment
between the two reports. Here `i` and `j` are the two voters, in either order. -/
def Stmt_twoVoterSegment : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 2 ≤ E.numProjects ∧ E.numVoters = 2) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 2 ≤ E.numProjects ∧ E.numVoters = 2)
      (fun E => ∀ A : E.Mechanism, E.Unanimous A → E.WeaklyGroupStrategyProof A →
        ∀ P i j, i ≠ j → (A P).share ∈ segment ℝ (P i).share (P j).share)

/-- Calibration, [BXL27], Proposition 1: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, a
mechanism is unanimous and weakly group strategy-proof if and only if it is a dictatorship. -/
def Stmt_dictatorshipIff : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
      (fun E => ∀ A : E.Mechanism,
        (E.Unanimous A ∧ E.WeaklyGroupStrategyProof A) ↔ E.Dictatorship A)

/-- Calibration, [BXL27], Theorem 1: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, no mechanism
is strategy-proof, Pareto efficient and sign proportional. -/
def Stmt_impossibility : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
      (fun E => ¬ ∃ A : E.Mechanism,
        E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.SignProportional A)

/-- Calibration, [BXL27], Corollary 1: with the `ℓ_p` norm for any `1 < p < ∞`, `m ≥ 3` and
`n ≥ 2`, no mechanism is strategy-proof, Pareto efficient and sign proportional, or strategy-proof,
Pareto efficient and proportional. -/
def Stmt_lpImpossibility : Prop :=
  ∀ p : ℝ, 1 < p →
    LoopGT.Witness family (fun E => E.IsLp p ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
      LoopGT.Holds family (fun E => E.IsLp p ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
        (fun E =>
          (¬ ∃ A : E.Mechanism,
            E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.SignProportional A) ∧
          ¬ ∃ A : E.Mechanism,
            E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.Proportional A)

/-- Calibration, [BXL27], Corollary 2: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, no
mechanism is weakly group strategy-proof, unanimous and anonymous. -/
def Stmt_anonymousImpossibility : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
      (fun E => ¬ ∃ A : E.Mechanism,
        E.WeaklyGroupStrategyProof A ∧ E.Unanimous A ∧ E.Anonymous A)

/-- Calibration, [BXL27], Corollary 3: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, no
mechanism is weakly group strategy-proof, unanimous and sign proportional; nor is one weakly group
strategy-proof, unanimous and proportional; nor does one that is weakly group strategy-proof and
unanimous satisfy single-minded positive share. -/
def Stmt_groupImpossibility : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
      (fun E =>
        (¬ ∃ A : E.Mechanism,
          E.WeaklyGroupStrategyProof A ∧ E.Unanimous A ∧ E.SignProportional A) ∧
        (¬ ∃ A : E.Mechanism,
          E.WeaklyGroupStrategyProof A ∧ E.Unanimous A ∧ E.Proportional A) ∧
        ¬ ∃ A : E.Mechanism,
          E.WeaklyGroupStrategyProof A ∧ E.Unanimous A ∧ E.SingleMindedPositiveShare A)

/-- Calibration, [BXL27], Corollary 4: with a strictly convex norm, `m ≥ 3` and `n ≥ 2`, no
mechanism is strategy-proof and Pareto efficient and satisfies single-minded positive share. -/
def Stmt_positiveShareImpossibility : Prop :=
  LoopGT.Witness family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
    LoopGT.Holds family (fun E => E.StrictlyConvex ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
      (fun E => ¬ ∃ A : E.Mechanism,
        E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.SingleMindedPositiveShare A)

/-- Calibration, [BXL27], Corollary 5: with the `ℓ_p` norm for any `1 < p < ∞`, `m ≥ 3` and
`n ≥ 2`, no mechanism is strategy-proof and Pareto efficient and satisfies single-minded positive
share. -/
def Stmt_lpPositiveShareImpossibility : Prop :=
  ∀ p : ℝ, 1 < p →
    LoopGT.Witness family (fun E => E.IsLp p ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters) ∧
      LoopGT.Holds family (fun E => E.IsLp p ∧ 3 ≤ E.numProjects ∧ 2 ≤ E.numVoters)
        (fun E => ¬ ∃ A : E.Mechanism,
          E.StrategyProof A ∧ E.ParetoEfficient A ∧ E.SingleMindedPositiveShare A)

end LoopGT.BudgetAggregation
