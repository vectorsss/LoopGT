module

public import LoopGT.Domains.MaximinShare.Challenges.MmsThreeAgentsGoods

/-!
# Calibration of the challenge `mms_three_agents_goods`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/maximin_share/challenges/mms_three_agents_goods/calibration.json` lists names one `Prop`
here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in `Calibration/Proof.lean`.
This file holds statements only, from the challenge, the Setup, the Core and libraries.

The sources are those of the challenge:

* [FST21]: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  WINE 2021, https://arxiv.org/abs/2104.04977v2;
* [FN22]: U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to three
  agents*, 2022, https://arxiv.org/abs/2205.05363v1.

## The instances

Agents and items are numbered from `0`. The agents R, C and U of the sources are `0`, `1` and `2`.

* `unitItems m`: `m` items, each worth `1` to each of the three agents. Every maximin share is
  `⌊m / 3⌋`.
* `nineItems`: the instance of [FST21], Section 2, which proves its Theorem 1.
* `tenItems`: `nineItems` and a tenth item, worth `0` to everyone.
* `choreItem`: one item worth `-1` to each of the three agents. It is not valid.
* `proportionalItems`: the instance of [FN22], Proposition 13, with every value times `3` and
  without its item `e_1`, which is worth `0` to everyone.

## Misreadings

Each `distinguish` target rules out the misreading that its `note` names, numbered as in the list
of misreadings given for this challenge (1 to 8); every misreading of the list has a target.

Three targets say what `upper` and `lower` are in terms of the Setup's `HasMMSAllocation` alone:
`Stmt_gapSides` for `upper`, `Stmt_inLimit` for `lower`, and `Stmt_everyInstance`, the negation of
`lower`. Through them the facts about `exceedsGap` in the other targets, which is the negation of
`HasMMSAllocation` by the Setup's definition, are facts about the challenge. They are equivalences,
so they assume nothing about the answer to the question: whether some `c` satisfies `lower c` or
`upper c` is open.
-/

@[expose] public section

noncomputable section

namespace LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Calibration

open LoopGT.MaximinShare

/-- `m` items, each worth `1` to each of the three agents. -/
abbrev unitItems (m : ℕ) : Instance 3 where
  numItems := m
  value := fun _ _ => 1

/-- The instance of [FST21], Section 2, the proof of Theorem 1. Its items `e_1, ..., e_9` are the
items `0, ..., 8`, and its agents R, C and U are `0`, `1` and `2`. -/
abbrev nineItems : Instance 3 where
  numItems := 9
  value :=
    ![![1, 16, 23, 26, 4, 10, 12, 19, 9],
      ![1, 16, 22, 26, 4, 9, 13, 20, 9],
      ![1, 15, 23, 25, 4, 10, 13, 20, 9]]

/-- The nine items of `nineItems` and a tenth, worth `0` to everyone. -/
abbrev tenItems : Instance 3 where
  numItems := 10
  value :=
    ![![1, 16, 23, 26, 4, 10, 12, 19, 9, 0],
      ![1, 16, 22, 26, 4, 9, 13, 20, 9, 0],
      ![1, 15, 23, 25, 4, 10, 13, 20, 9, 0]]

/-- One item worth `-1` to each of the three agents: a chore, which `Instance.Valid` excludes. -/
abbrev choreItem : Instance 3 where
  numItems := 1
  value := fun _ _ => -1

/-- The instance of [FN22], Proposition 13 (Section 3.3), with every value times `3` and without
its item `e_1`, worth `0` to everyone: its items `e_2, ..., e_9` are the items `0, ..., 7`, and its
agents R, C and U are `0`, `1` and `2`. The proportional share of every agent is `36`; the maximin
shares are `36`, `36` and `33`. -/
abbrev proportionalItems : Instance 3 where
  numItems := 8
  value :=
    ![![18, 18, 30, 3, 3, 12, 12, 12],
      ![22, 20, 25, 3, 5, 11, 11, 11],
      ![22, 22, 31, 0, 0, 11, 11, 11]]

/-- `monotone`, lower side: on every valid instance, a gap above `δ` is a gap above every
`δ' ≤ δ`, so the relation `exceedsGap` of `lower` gets weaker as the bound decreases. -/
def Stmt_lowerMonotone : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun I =>
      ∀ δ δ' : ℝ, δ' ≤ δ → exceedsGap I δ → exceedsGap I δ')

/-- `monotone`, upper side: the relation of `upper` is the same `exceedsGap`, and an upper bound
`δ` on the gap of a valid instance stays one when it grows: an instance with no gap above `δ` has
none above any `δ' ≥ δ`. -/
def Stmt_upperMonotone : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun I =>
      ∀ δ δ' : ℝ, δ ≤ δ' → ¬ exceedsGap I δ → ¬ exceedsGap I δ')

/-- `floor`, upper side: no value below `1/40` is an upper bound on the gap, by the instance of
[FST21], Theorem 1, which exceeds every gap below `1/40`. The value `1/40` itself is left out: the
instance attains it and does not exceed it, and `¬ upper (1 / 40)` would say that `39/40` is not a
guarantee for every instance, which is open. -/
def Stmt_upperFloor : Prop :=
  ∀ c : ℚ, c < 1 / 40 → ¬ upper c

/-- `baseline`, lower side: the bound of [FST21], Theorem 1, in the challenge's terms. Every gap
below `lowerBaseline = 1/40` is exceeded by some valid instance. -/
def Stmt_lowerBaselineHolds : Prop :=
  lowerBaseline = 1 / 40 ∧
    LoopGT.ExceedsInLimit family (fun _ => True) exceedsGap lowerBaseline

/-- `known`: the instance of [FST21], Section 2. It is valid, every maximin share is `40`, and its
largest `r` is exactly `39/40`: it has a gap above `δ` exactly when `δ < 1/40`. That no `r > 39/40`
is possible is [FST21], Theorem 1; that `39/40` is, is an instance of its Theorem 3. -/
def Stmt_knownNineItems : Prop :=
  nineItems.Valid ∧ (∀ i, nineItems.mms i = 40) ∧
    ∀ δ : ℝ, exceedsGap nineItems δ ↔ δ < 1 / 40

/-- `distinguish`, misreading 1 (the bounds on `r` put into the worst-case predicates without
passing to the gap, or with only half of the passage).

* `¬ upper (-1)`: the gap `-1`, that is `r = 2`, is no guarantee. With "no `r`-MMS allocation" in
  place of "no `(1 - δ)`-MMS allocation", and the baseline `39/40`, `c = -1` would win the side,
  since every valid instance has a `(-1)`-MMS allocation.
* `¬ lower 2`: no instance has a gap above `1`. With the same relation and the baseline `11/12`,
  `c = 2` would win the side, since three items worth `1` to everyone have no `2`-MMS allocation.
* `upper c` says that `c < 1/12`, not `c < 11/12`, and that every valid instance has a
  `(1 - c)`-MMS allocation. With the baseline `11/12`, the published gap `1/12` would win. -/
def Stmt_gapSides : Prop :=
  ¬ upper (-1) ∧ ¬ lower 2 ∧
    ∀ c : ℚ, upper c ↔
      (c < 1 / 12 ∧ ∀ I : Instance 3, I.Valid → I.HasMMSAllocation (1 - (c : ℝ)))

/-- `distinguish`, misreading 2 (an upper bound `u` on `r` taken to need an instance with no
`u`-MMS allocation).

* `lower c` says that `c > 1/40`, and that for every `r > 1 - c`, but not for `r = 1 - c`, some
  valid instance with three agents has no `r`-MMS allocation.
* The two differ: `nineItems` exceeds every gap below `1/40` and not the gap `1/40`, and it is what
  shows the published bound `39/40`. -/
def Stmt_inLimit : Prop :=
  (∀ c : ℚ, lower c ↔
      (1 / 40 < c ∧
        ∀ r : ℝ, 1 - (c : ℝ) < r → ∃ I : Instance 3, I.Valid ∧ ¬ I.HasMMSAllocation r)) ∧
    (∀ δ : ℝ, δ < 1 / 40 → exceedsGap nineItems δ) ∧ ¬ exceedsGap nineItems (1 / 40)

/-- `distinguish`, misreading 3 (the wrong quantifier over the instances).

* `¬ upper 0`: a guarantee is for every instance. Three items worth `1` to everyone have a `1`-MMS
  allocation, so "some instance has a `1`-MMS allocation" would make the gap `0` win; `nineItems`
  has none.
* Above the baseline, `lower c` fails exactly when some `r > 1 - c` is a guarantee for every valid
  instance. Were `lower c` about every instance, it would fail as soon as one valid instance has an
  `r`-MMS allocation, as `unitItems 1` has for every real `r`. -/
def Stmt_everyInstance : Prop :=
  ¬ upper 0 ∧
    ((unitItems 1).Valid ∧ ∀ r : ℝ, (unitItems 1).HasMMSAllocation r) ∧
    ∀ c : ℚ, 1 / 40 < c →
      (¬ lower c ↔
        ∃ r : ℝ, 1 - (c : ℝ) < r ∧ ∀ I : Instance 3, I.Valid → I.HasMMSAllocation r)

/-- `distinguish`, misreading 4 (the number of items restricted, for example to nine or to at most
27).

* `upper c` is about every number of items `m` and all nonnegative values `v` of `m` items to three
  agents. Restricted to nine items, the gap `1/40` would win the side by [FST21], Theorem 3, and
  restricted to at most eight the gap `0` would, by its Theorem 2.
* An instance with ten items is in the class, and has every gap below `1/40`. -/
def Stmt_anyNumberOfItems : Prop :=
  (∀ c : ℚ, upper c ↔
      (c < 1 / 12 ∧
        ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ), (∀ i j, 0 ≤ v i j) →
          ({ numItems := m, value := v } : Instance 3).HasMMSAllocation (1 - (c : ℝ)))) ∧
    family.valid tenItems ∧ ∀ δ : ℝ, δ < 1 / 40 → exceedsGap tenItems δ

/-- `distinguish`, misreading 5 (instances that are too general: chores, or any number of agents).

* `choreItem` exceeds every positive gap, so it would win the side `lower` with any `c` above the
  baseline, if it were in the class. It is not valid.
* No `c > 1` is a lower bound on the gap: with goods and three agents every instance has a `0`-MMS
  allocation. One chore, or one item and no agent, would exceed every such gap. -/
def Stmt_goodsThreeAgents : Prop :=
  ¬ family.valid choreItem ∧ (∀ δ : ℝ, 0 < δ → exceedsGap choreItem δ) ∧
    ∀ c : ℚ, 1 < c → ¬ lower c

/-- `distinguish`, misreading 6 (the condition `v_i(A_i) ≥ r * MMS_i` restated so that it breaks
at `MMS_i = 0`).

* One item worth `1` to everyone: every maximin share is `0`, so the instance exceeds no gap. The
  ratio `v_i(A_i) / MMS_i` and the supremum of the set of all `r`, which is unbounded, are `0` in
  Lean, which would make its gap `1`; with the strict inequality no allocation would do.
* Three items worth `1` to everyone have a `1`-MMS allocation, which the strict inequality would
  exclude. -/
def Stmt_zeroShare : Prop :=
  (unitItems 1).Valid ∧ (∀ i, (unitItems 1).mms i = 0) ∧
    (∀ δ : ℝ, ¬ exceedsGap (unitItems 1) δ) ∧ ¬ exceedsGap (unitItems 3) 0

/-- `distinguish`, misreading 7 (another share in place of the maximin share over three bundles).

* Four items worth `1` to everyone have a gap above `δ` exactly when `δ < 0`: the largest `r` is
  `1`. With the proportional share `4/3` it would be `3/4`; with the minimax share, or the maximin
  share over two bundles, both `2`, it would be `1/2`.
* Three items worth `1` to everyone have no `2`-MMS allocation. Over four bundles the maximin share
  would be `0`, and every `r` would do.
* `proportionalItems` has a `1`-MMS allocation. With the proportional share of the one agent U in
  place of her maximin share, the largest `r` would be `11/12` ([FN22], Proposition 13). -/
def Stmt_maximinShare : Prop :=
  (∀ δ : ℝ, exceedsGap (unitItems 4) δ ↔ δ < 0) ∧ exceedsGap (unitItems 3) (-1) ∧
    proportionalItems.Valid ∧ ¬ exceedsGap proportionalItems 0

/-- `distinguish`, misreading 8 (the agents need not be satisfied by one allocation together: some
agent in place of every agent, an allocation for each agent, or an item given to two agents).

* Three items worth `1` to everyone have an `r`-MMS allocation exactly when `r ≤ 1`. Under each of
  the three misreadings they would have a `2`-MMS allocation.
* `¬ upper 0`: under each of the three every instance would have a `1`-MMS allocation, so the gap
  `0` would win the side. -/
def Stmt_oneAllocation : Prop :=
  (∀ r : ℝ, (unitItems 3).HasMMSAllocation r ↔ r ≤ 1) ∧ ¬ upper 0

end LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Calibration
