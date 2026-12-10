module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `maximin_share`: Setup

Definitions only: the allocation of indivisible goods to three agents with additive valuations,
the maximin share, and allocations that give every agent a fraction of it.

The source is the owner's statement of the question `mms_three_agents_goods`, "The maximin share
guarantee for three agents with goods" (cited below as [S]). It is quoted in full in
`domains/maximin_share/setup_review.md`, under "The source". Its definitions agree with those of

* U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, WINE 2021,
  https://arxiv.org/abs/2104.04977 (cited below as [FST21]), Section 1.3 and Definition 6;
* U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to three agents*,
  2022, https://arxiv.org/abs/2205.05363 (cited below as [FN22]), Section 1.2 and Definitions 1
  and 3.

The question of [S]: what is the largest `r` such that every instance with three agents has an
`r`-MMS allocation?

[S] defines its terms for `n` agents and then sets `n = 3`. So do the definitions here: an instance
has the number of agents `n` as a parameter, and the domain, `family`, contains the instances with
`n = 3` alone.

Degenerate instances (`domains/maximin_share/setup_review.md`):

* a number of agents other than three, in particular none, is excluded by the type of the instances
  of `family`;
* a negative value of an item, that is a chore, is excluded by `Instance.Valid`: [S] has
  `v_i(j) ≥ 0`.

DRAFT until the review in `domains/maximin_share/setup_review.md` is complete. After the review
this file is sealed or listed in `FROZEN`.
-/

@[expose] public section

namespace LoopGT.MaximinShare

/-- An instance of [S] with `n` agents: a finite set `M` of items and, for every agent `i` and item
`j`, the value `v_i(j)`. The agents are `Fin n` and the items are `Fin numItems`, both numbered from
`0`. The number of items is any natural number: [S] allows "any finite number of items". -/
structure Instance (n : ℕ) where
  /-- The number of items `|M|`. -/
  numItems : ℕ
  /-- `value i j` is the value `v_i(j)` of the item `j` to the agent `i`. -/
  value : Fin n → Fin numItems → ℝ

namespace Instance

variable {n : ℕ}

/-- The standing assumption of [S]: the items are goods, `v_i(j) ≥ 0` for every agent `i` and item
`j`. -/
structure Valid (I : Instance n) : Prop where
  /-- `v_i(j) ≥ 0`. -/
  value_nonneg : ∀ i j, 0 ≤ I.value i j

/-- A partition of the items into `n` bundles, numbered by `Fin n`: the function that maps every
item to the number of its bundle. So every item is in exactly one bundle, and a bundle may be empty.

It is both the allocation `A_1, ..., A_n` of [S], where the bundle `i` is the one that the agent `i`
receives, and the partition `B_1, ..., B_n` in the definition of the maximin share. -/
abbrev Partition (I : Instance n) : Type := Fin I.numItems → Fin n

/-- The bundle `k` of the partition `B`: the set of the items that `B` maps to `k`. -/
def bundle (I : Instance n) (B : I.Partition) (k : Fin n) : Finset (Fin I.numItems) :=
  Finset.univ.filter fun j => B j = k

/-- The value `v_i(S) = ∑_{j ∈ S} v_i(j)` of a set `S` of items to the agent `i`: the valuations are
additive. -/
def bundleValue (I : Instance n) (i : Fin n) (S : Finset (Fin I.numItems)) : ℝ :=
  ∑ j ∈ S, I.value i j

/-- The maximin share of the agent `i`, `MMS_i = max_B min_k v_i(B_k)`, where the maximum is over
the partitions `B` of all the items into `n` bundles and the minimum over the `n` bundles of `B`.

For `n ≥ 1` there are finitely many partitions and at least one, and finitely many bundles and at
least one, so the supremum is a maximum and the infimum a minimum. -/
noncomputable def mms (I : Instance n) (i : Fin n) : ℝ :=
  ⨆ B : I.Partition, ⨅ k : Fin n, I.bundleValue i (I.bundle B k)

/-- The allocation `A` is `r`-MMS: `v_i(A_i) ≥ r * MMS_i` for every agent `i`. Here `r` is any
real. -/
def IsMMSAllocation (I : Instance n) (r : ℝ) (A : I.Partition) : Prop :=
  ∀ i, r * I.mms i ≤ I.bundleValue i (I.bundle A i)

/-- The instance has an `r`-MMS allocation. -/
def HasMMSAllocation (I : Instance n) (r : ℝ) : Prop :=
  ∃ A, I.IsMMSAllocation r A

end Instance

/-- The domain as a `Family`: the instances with three agents, under the standing assumption
`Instance.Valid` that the items are goods. -/
def family : LoopGT.Family where
  Inst := Instance 3
  valid := Instance.Valid

/-!
## The quantity of the question

[S] asks for the largest `r` such that every instance with three agents has an `r`-MMS allocation.
Call it `ρ`. It is a worst case over the instances, but a smallest value, while the worst cases of
`LoopGT.Core` are largest values. So it is stated here through the gap `δ = 1 - ρ`, as in [FST21]:
`Gap(n, m)` in Section 1.1, and `δ_3` in Section 7.

`exceedsGap I δ` says that the instance `I` has a gap above `δ`: it has no `(1 - δ)`-MMS allocation.
The two sides of the question change places:

* `ℓ` is a lower bound of [S], that is, every instance has an `ℓ`-MMS allocation, when `1 - ℓ` is
  an upper bound on the gap: `NeverExceeds family (fun _ => True) exceedsGap (1 - ℓ)`.
* `u` is an upper bound, `ρ ≤ u`, when `1 - u` is a lower bound on the gap:
  `ExceedsInLimit family (fun _ => True) exceedsGap (1 - u)`, which says that for every `r > u` some
  instance has no `r`-MMS allocation. [S] shows an upper bound by one instance that serves every
  `r > u`, which implies it.
-/

/-- The instance `I` has a gap above `δ`: no allocation of `I` is `(1 - δ)`-MMS.

It gets weaker as `δ` decreases, as `LoopGT.Core` asks of a worst case: on a valid instance every
maximin share is nonnegative, so for `δ' ≤ δ` a `(1 - δ')`-MMS allocation is also `(1 - δ)`-MMS. -/
def exceedsGap (I : Instance 3) (δ : ℝ) : Prop :=
  ¬ I.HasMMSAllocation (1 - δ)

end LoopGT.MaximinShare
