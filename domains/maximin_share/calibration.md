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
