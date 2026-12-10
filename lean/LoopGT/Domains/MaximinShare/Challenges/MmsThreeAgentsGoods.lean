module

public import LoopGT.Domains.MaximinShare.Setup

/-!
# Challenge `mms_three_agents_goods`

The question: what is the largest `r` such that every instance with three agents with additive
valuations over indivisible goods, with any finite number of items, has an `r`-MMS allocation?
Call it `ρ`.

## The value of a solution is a gap

`ρ` is a worst case over the instances, but a smallest value, while the worst cases of
`LoopGT.Core` are largest values. So both sides are stated through the gap `δ = 1 - ρ`, with the
relation `exceedsGap` of the Setup: `exceedsGap I δ` says that the instance `I` has no
`(1 - δ)`-MMS allocation. **The two sides of the question change places:**

* an **upper** bound `u < 39/40` on `ρ` is `lower c` with `c = 1 - u`: the gap is at least `c`,
  and `c > 1/40`;
* a **lower** bound `ℓ > 11/12` on `ρ` is `upper c` with `c = 1 - ℓ`: the gap is at most `c`, and
  `c < 1/12`.

The exact value `ρ` is given by `lower (1 - ρ)` and `upper (1 - ρ)` together.

## Published bounds

* [FST21]: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  WINE 2021, https://arxiv.org/abs/2104.04977v2 (proceedings:
  https://doi.org/10.1007/978-3-030-94676-0_20), Theorem 1: `ρ ≤ 39/40`, so the gap is at least
  `1/40`.
* [FN22]: U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to three
  agents*, 2022, https://arxiv.org/abs/2205.05363v1, Theorem 12: `ρ ≥ 11/12`, so the gap is at
  most `1/12`.

Why the worst-case relation is meaningful (`LoopGT.Core`): `exceedsGap I δ` gets weaker as `δ`
decreases. On a valid instance every maximin share is nonnegative, so for `δ' ≤ δ` a
`(1 - δ')`-MMS allocation is also `(1 - δ)`-MMS; an instance without a `(1 - δ)`-MMS allocation
therefore has no `(1 - δ')`-MMS allocation.
-/

@[expose] public section

noncomputable section

namespace LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods

/-- The published lower bound on the gap: `1/40 = 1 - 39/40`. [FST21], Theorem 1: there is an
instance with three agents and nine items for which in every allocation at least one of the agents
does not get more than a `39/40` fraction of her maximin share. -/
def lowerBaseline : ℝ := 1 / 40

/-- The published upper bound on the gap: `1/12 = 1 - 11/12`. [FN22], Theorem 12: every instance
with three agents with additive valuations over goods has a `ρ`-MMS allocation with `ρ ≥ 11/12`.
The proof is computer assisted. -/
def upperBaseline : ℝ := 1 / 12

/-- `c` is a lower bound on the gap above `lowerBaseline`, that is, `u = 1 - c` is an **upper**
bound on the quantity of the question below `39/40` ([FST21], Theorem 1): `c > 1/40`, and for
every `b < c` some valid instance with three agents has no `(1 - b)`-MMS allocation. In other
words, for every `r > u` some instance has no `r`-MMS allocation.

The question shows `u` by one instance that has no `r`-MMS allocation for any `r > u`. Such an
instance serves every `b < c`, so it proves `lower c`; it need not exceed the gap `c` itself, since
its best allocation may be exactly `u`-MMS. So the side is stated in the limit. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBoundInLimit family (fun _ => True) exceedsGap (c : ℝ) lowerBaseline

/-- `c` is an upper bound on the gap below `upperBaseline`, that is, `ℓ = 1 - c` is a **lower**
bound on the quantity of the question above `11/12` ([FN22], Theorem 12): `c < 1/12`, and every
valid instance with three agents, with any finite number of items, has a `(1 - c)`-MMS allocation.

The conjunct `Witness` says that a valid instance exists, so that the bound is not vacuous
(`AGENTS.md`, rule 2); it holds, by the Setup's target `Stmt_nonempty`. -/
def upper (c : Rat) : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.LowersUpperBound family (fun _ => True) exceedsGap (c : ℝ) upperBaseline

end LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods
