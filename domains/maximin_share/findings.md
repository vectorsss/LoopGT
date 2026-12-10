Written by agents, not reviewed by a human.

# Findings on the source of `maximin_share`

Source: the owner's statement of the question `mms_three_agents_goods` ([S],
quoted in `setup_review.md`). It is not a paper, and the entries are about the
two papers that the calibration targets come from: U. Feige, A. Sapir and
L. Tauber, *A tight negative example for MMS fair allocations*, WINE 2021
([FST21]), and U. Feige and A. Norkin, *Improved maximin fair allocation of
indivisible items to three agents*, 2022 ([FN22]). Entries come from
`setup_review.md`, `setup_review_agent.md` and `calibration.md`.

## The gap of an agent whose maximin share is `0`

*   **Where**: [FST21], Section 1.1, the definition of `Gap(n, m)`.
*   **Found**: an unstated assumption. The gap is defined by an agent who "gets
    at most a `1 - δ` fraction of her MMS". Read literally, an agent whose
    maximin share is `0` does so whenever she gets nothing, for every `δ`. The
    Setup follows [S], `v_i(A_i) ≥ r * MMS_i`, which then always holds. [FN22],
    Section 3.1, assumes positive maximin shares without loss of generality.
*   **Lean target**: `fewItems`.

## Proposition 7 holds for values of any sign

*   **Where**: [FST21], Proposition 7.
*   **Found**: a statement that holds more generally. Outside Section 6,
    [FST21] is about goods. The proposition's proof, and the Lean proof, which
    follows it for three agents, do not use that the values are nonnegative.
*   **Lean target**: `allButOneSame`.

## From "no MMS allocation" to the fraction `39/40`

*   **Where**: [FST21], Theorem 1 and its proof in Section 2.
*   **Found**: a proof that differs from its statement. The theorem says that in
    every allocation some agent gets at most `39/40` of her maximin share. The
    proof shows that no allocation gives every agent her maximin share, `40`;
    that the fraction is then at most `39/40` follows because the values are
    integers, which the proof does not say.
*   **Lean target**: `nineItems`, `nineItemsGap`.
