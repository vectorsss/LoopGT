module

public import LoopGT.Domains.MaximinShare.Setup

/-!
# Domain `maximin_share`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof against these
definitions. New statements enter this file only after Reviewer approval and a human sign-off.
Sealed or listed in `FROZEN` after the Setup review.

The calibration targets are known facts about the definitions of the Setup. [S] is the owner's
statement, quoted in `domains/maximin_share/setup_review.md`. The other sources are

* [FST21]: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  WINE 2021, https://arxiv.org/abs/2104.04977;
* [FN22]: U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to three
  agents*, 2022, https://arxiv.org/abs/2205.05363.

The literature's lower bound, an `11/12`-MMS allocation for every instance ([FN22], Theorem 12), is
no target: its proof is the output of a solver of mixed integer programs.

A statement through `Holds` states `Witness` beside it for the same condition (`AGENTS.md`,
rule 2).
-/

@[expose] public section

namespace LoopGT.MaximinShare

/-- Non-emptiness: some instance satisfies the standing assumptions, so results about the family
are not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- Calibration, the definition of the maximin share in words ([S]; [FN22], Definition 1; [FST21],
Definition 6): `MMS_i` is the largest value `x` that agent `i` can secure by splitting the items
into three bundles and receiving a bundle of least value, that is, the largest `x` for which some
partition has three bundles worth at least `x` to her. So the supremum and the infimum in
`Instance.mms` are a maximum and a minimum. -/
def Stmt_mmsIsGreatest : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun I =>
      ∀ i, IsGreatest {x : ℝ | ∃ B : I.Partition, ∀ k, x ≤ I.bundleValue i (I.bundle B k)}
        (I.mms i))

/-- Calibration, [FN22], Proposition 7, for goods and three agents: the maximin share is at most the
proportional share, `MMS_i ≤ v_i(M) / 3`. -/
def Stmt_mmsLeProportional : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun I =>
      ∀ i, I.mms i ≤ I.bundleValue i Finset.univ / 3)

/-- Calibration, small instances: with fewer items than agents every maximin share is `0`, whatever
the values of the items, because one of the three bundles is empty; so every `r` has an `r`-MMS
allocation. The proportional share is positive as soon as an item has a positive value ([FN22],
Section 1, names this case), and no partition would exist if a bundle could not be empty. -/
def Stmt_fewItems : Prop :=
  LoopGT.Witness family (fun I => I.numItems < 3) ∧
    LoopGT.Holds family (fun I => I.numItems < 3) (fun I =>
      (∀ i, I.mms i = 0) ∧ ∀ r : ℝ, I.HasMMSAllocation r)

/-- Calibration, [FST21], Proposition 7, for three agents: an instance in which all agents, or all
agents but one, have the same valuation has an MMS allocation, that is a `1`-MMS allocation. Here
`a` is the agent whose valuation may differ. -/
def Stmt_allButOneSame : Prop :=
  LoopGT.Witness family (fun I => ∃ a, ∀ i j, i ≠ a → j ≠ a → I.value i = I.value j) ∧
    LoopGT.Holds family (fun I => ∃ a, ∀ i j, i ≠ a → j ≠ a → I.value i = I.value j)
      (fun I => I.HasMMSAllocation 1)

/-- Calibration, [FST21], Theorem 1 and its proof in Section 2: some instance with three agents and
nine items, in which every agent has the maximin share `40`, has no `r`-MMS allocation for any
`r > 39/40`. It has a `39/40`-MMS allocation, as every instance with nine items does ([FST21],
Theorem 3), so its largest `r` is exactly `39/40`. This is the upper bound `39/40` of [S]. -/
def Stmt_nineItems : Prop :=
  LoopGT.Witness family (fun I => I.numItems = 9 ∧ (∀ i, I.mms i = 40) ∧
    I.HasMMSAllocation (39 / 40) ∧ ∀ r : ℝ, 39 / 40 < r → ¬ I.HasMMSAllocation r)

/-- Calibration, [FST21], Theorem 1 in the form `Gap(n = 3, m = 9) ≥ 1/40`: every value below `1/40`
is exceeded by the gap of a valid instance with nine items. -/
def Stmt_nineItemsGap : Prop :=
  LoopGT.ExceedsInLimit family (fun I => I.numItems = 9) exceedsGap (1 / 40 : ℝ)

/-- Calibration, the condition that `LoopGT.Core` puts on a worst case: on every valid instance, a
gap above `δ` is a gap above every `δ' ≤ δ`. -/
def Stmt_exceedsGapMonotone : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun I =>
      ∀ δ δ' : ℝ, δ' ≤ δ → exceedsGap I δ → exceedsGap I δ')

end LoopGT.MaximinShare
