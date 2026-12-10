# Calibration of `maximin_share`

The source is the owner's statement of the question `mms_three_agents_goods`
([S], quoted in `setup_review.md`): the largest `r` such that every instance
with three agents and additive valuations over indivisible goods has an `r`-MMS
allocation. The targets restate known facts about its definitions, from

*   [FST21]: U. Feige, A. Sapir and L. Tauber, *A tight negative example for
    MMS fair allocations*, WINE 2021, https://arxiv.org/abs/2104.04977v2;
*   [FN22]: U. Feige and A. Norkin, *Improved maximin fair allocation of
    indivisible items to three agents*, 2022,
    https://arxiv.org/abs/2205.05363v1.

The audit (`python -m loopgt audit maximin_share`) is what certifies the
proofs; this file only explains them. Sections follow the order of
`domain.json`. Every lemma named without a file is in `Proofs.lean`, and the
standing assumption `Instance.Valid` has one field, `value_nonneg`.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that some instance with three agents satisfies the
standing assumption that the items are goods, so results about the family are
not vacuously true.

*   **Proof idea.** The instance with no items: it has no value that could be
    negative.
*   **Helper lemmas.** `emptyInstance` and `emptyInstance_valid`: that instance,
    and that it is valid.
*   **Hypotheses found unused.** None (the condition of the `Witness` is
    `True`).

## `mmsIsGreatest` (calibration)

`Stmt_mmsIsGreatest` is the definition of the maximin share in words ([S];
[FN22], Definition 1; [FST21], Definition 6): `MMS_i` is the largest `x` for
which some partition of the items has three bundles worth at least `x` to the
agent `i`. The `Witness` conjunct is `familyNonempty`.

*   **Proof idea.** There are finitely many partitions and at least one, so the
    supremum over the partitions is attained, at some `B`; every bundle of `B`
    is worth at least the infimum over its bundles. Conversely, a partition
    with three bundles worth at least `x` has an infimum of at least `x`, and
    the supremum is at least that.
*   **Helper lemmas.** `Instance.isGreatest_mms`: the statement for any
    instance with three agents. From Mathlib, `exists_eq_ciSup_of_finite` (a
    supremum over a finite nonempty type is attained).
*   **Hypotheses found unused.** `value_nonneg`.

## `mmsLeProportional` (calibration)

`Stmt_mmsLeProportional` is the part about goods of [FN22], Proposition 7, for
three agents: the maximin share is at most the proportional share,
`MMS_i ≤ v_i(M) / 3`. The `Witness` conjunct is `familyNonempty`.

*   **Proof idea.** The three bundles of a maximin partition of the agent are
    each worth at least `MMS_i`, and their values sum to `v_i(M)`.
*   **Helper lemmas.** `Instance.mms_le_proportional`: the statement for any
    instance with three agents; `Instance.sum_bundleValue`: the values of the
    bundles of a partition sum to the value of all the items (Mathlib's
    `Finset.sum_fiberwise`); `Instance.isGreatest_mms`, for the maximin
    partition.
*   **Hypotheses found unused.** `value_nonneg`.

## `fewItems` (calibration)

`Stmt_fewItems` is about small instances: with fewer than three items every
maximin share is `0`, so every real `r` has an `r`-MMS allocation ([FN22],
Section 1, names the case of fewer goods than agents). The `Witness` conjunct
is the instance with no items.

*   **Proof idea.** A map from fewer than three items to three bundles is not
    onto, so every partition has an empty bundle, worth `0`, and the maximin
    share is at most `0`. It is at least `0` because every bundle of goods is
    worth at least `0`. Then `v_i(A_i) ≥ r * 0` holds for every allocation.
*   **Helper lemmas.** `Instance.Valid.mms_eq_zero`: the maximin share is `0`
    with fewer than three items; `Instance.Valid.bundleValue_nonneg` and
    `Instance.Valid.mms_nonneg`: a set of goods and a maximin share are worth
    at least `0`; `Instance.isGreatest_mms`.
*   **Hypotheses found unused.** None.

## `allButOneSame` (calibration)

`Stmt_allButOneSame` is [FST21], Proposition 7, for three agents: an instance in
which all agents, or all agents but one, have the same valuation has a `1`-MMS
allocation. The agent whose valuation may differ is `a`. The `Witness` conjunct
is the instance with no items.

*   **Proof idea.** The proof of [FST21]. Take a maximin partition `B` of an
    agent `b ≠ a`. The agent `a` gets the bundle `k` of `B` that `a` values
    most, worth at least `v_a(M) / 3 ≥ MMS_a`. The other agents get the other
    bundles, in Lean by exchanging the numbers `a` and `k`; all of them value
    every bundle of `B` as `b` does, at `MMS_b` or more, and their maximin
    share is `MMS_b`.
*   **Helper lemmas.** `Instance.isGreatest_mms`, for the partition `B`;
    `Instance.sum_bundleValue` and `Instance.mms_le_proportional`, for the
    agent `a`.
*   **Hypotheses found unused.** `value_nonneg`.

## `nineItems` (calibration)

`Stmt_nineItems` is [FST21], Theorem 1 and its proof in Section 2: some
instance with nine items, in which every maximin share is `40`, has no `r`-MMS
allocation for any `r > 39/40`. It also says that this instance has a
`39/40`-MMS allocation, which [FST21] has from Theorem 3.

*   **Proof idea.** The instance of [FST21], Section 2. The partition that the
    paper gives for each agent has three bundles worth `40`, and `40` is a
    third of the value `120` of all the items, so every maximin share is `40`.
    In every allocation some agent receives a bundle worth at most `39`, which
    the kernel checks on all `3^9` allocations, in natural numbers; the proof
    does not use the case analysis of the paper, which shows that no allocation
    gives every agent `40` or more. The two agree because the values are
    integers. The allocation that gives `e_1 e_2 e_3 e_5` to `R`, `e_4 e_7` to
    `C` and `e_6 e_8 e_9` to `U`, worth `44`, `39` and `39`, is `39/40`-MMS, so
    Theorem 3 is not needed.
*   **Helper lemmas.** `nineValue` and `nineInstance`: the values and the
    instance, with `nineInstance_valid`; `nineInstance_bundleValue`: the value
    of a bundle as a natural number; `ninePartition` and `nineInstance_mms`:
    the maximin partitions, and that every maximin share is `40`, by
    `Instance.isGreatest_mms` and `Instance.mms_le_proportional`; `nine_check`
    and `nine_exists_le`: the check of the allocations;
    `nineInstance_not_hasMMSAllocation` and `nineInstance_hasMMSAllocation`:
    the two halves of the statement.
*   **Hypotheses found unused.** None (the statement is about one instance).

## `nineItemsGap` (calibration)

`Stmt_nineItemsGap` is [FST21], Theorem 1, in the form
`Gap(n = 3, m = 9) ≥ 1/40`: every value below `1/40` is exceeded by the gap of
a valid instance with nine items.

*   **Proof idea.** The instance of `nineItems` serves every `b < 1/40`: it has
    no `(1 - b)`-MMS allocation, since `1 - b > 39/40`.
*   **Helper lemmas.** `nineInstance_valid` and
    `nineInstance_not_hasMMSAllocation`.
*   **Hypotheses found unused.** None.

## `exceedsGapMonotone` (calibration)

`Stmt_exceedsGapMonotone` is the condition that `lean/LoopGT/Core.lean`,
"Worst cases over a family", puts on a worst case: on a valid instance, a gap
above `δ` is a gap above every `δ' ≤ δ`. The `Witness` conjunct is
`familyNonempty`.

*   **Proof idea.** A `(1 - δ')`-MMS allocation is `(1 - δ)`-MMS, because
    `1 - δ ≤ 1 - δ'` and the maximin shares are at least `0`.
*   **Helper lemmas.** `Instance.Valid.mms_nonneg`.
*   **Hypotheses found unused.** None.
