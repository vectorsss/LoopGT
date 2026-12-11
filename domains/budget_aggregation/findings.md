Written by agents, not reviewed by a human.

# Findings on the source of `budget_aggregation`

Source: X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and
sign proportionality in budget aggregation with strictly convex norm-induced
preferences: An impossibility result*, Games and Economic Behavior 162 (2027)
104086. Entries come from `setup_review.md`, `setup_review_agent.md` and
`calibration.md`.

## The flat faces of the `ℓ_1` unit sphere

*   **Where**: Section 1, "flat faces of the `ℓ_1` and `ℓ_∞` unit spheres".
*   **Found**: an unstated assumption. On the space of the differences of
    divisions the `ℓ_1` norm fails to be strictly convex from three projects
    on, the case of the paper's theorems. With two projects that space is a
    line, and every norm on it is strictly convex.
*   **Lean target**: `l1NotStrictlyConvex`.

## Lemma 3 does not need two projects

*   **Where**: Lemma 3, "Let `m ≥ 2`".
*   **Found**: a statement that holds more generally. The proof does not use
    `m ≥ 2`; with one project there is only one division.
*   **Lean target**: `twoVoterSegment`.

## Proposition 1 holds for one voter

*   **Where**: Proposition 1, "when `m ≥ 3` and `n ≥ 2`".
*   **Found**: a statement that holds more generally. The Lean proof does not
    use `n ≥ 2`; for one voter, unanimity alone says that she is the dictator.
*   **Lean target**: `dictatorshipIff`.

## One norm for all voters in the remark after Theorem 1

*   **Where**: Section 3, the remark after Theorem 1: it "already applies to
    the subdomain where each voter has some strictly convex norm-induced
    preferences".
*   **Found**: a proof that differs from its statement. Read literally, the
    remark lets every voter have a norm of her own. The model of Section 2,
    the remark's first sentence and the proofs have one norm, common to all
    voters, and so has the Lean statement.
*   **Lean target**: `impossibility`.
