# Calibration of `budget_aggregation`

The source is X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency,
and sign proportionality in budget aggregation with strictly convex
norm-induced preferences: An impossibility result*, Games and Economic
Behavior 162 (2027) 104086 ([BXL27]): `n` voters, `m` projects, divisions in
the simplex `Δ_m`, and the disutility `d(p, q) = ‖p - q‖` for one norm that is
common to all voters. The audit (`python -m loopgt audit budget_aggregation`)
is what certifies the proofs; this file only explains them. Sections follow the
order of `domain.json`. Every lemma named without a file is in `Proofs.lean`,
and the standing assumptions `Environment.Valid` have three fields,
`numVoters_pos`, `numProjects_pos` and `norm_definite`.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that some environment satisfies the standing assumptions,
so results about the family are not vacuously true.

*   **Proof idea.** One voter, one project and the norm `max_j |v_j|`.
*   **Helper lemmas.** `supEnvironment` and `supEnvironment_valid`: the
    environment with `n` voters, `m` projects and that norm, and that it is
    valid for `n, m ≥ 1`.
*   **Hypotheses found unused.** None (the condition of the `Witness` is
    `True`).

## `memDiffSpaceIff` (calibration)

`Stmt_memDiffSpaceIff` describes the domain of the norm ([BXL27], Section 2):
the differences of divisions span the vectors whose coordinates sum to `0`.
The `Witness` conjunct is `familyNonempty`.

*   **Proof idea.** The shares of both divisions sum to `1`, so those of a
    difference sum to `0`, and so do those of a combination of differences.
    Conversely, a vector `v` with coordinate sum `0` is
    `∑_k v_k (e_k - e_0)`, where `e_k` assigns the whole budget to `k`.
*   **Helper lemmas.** In `Lemmas/Geometry.lean`:
    `sum_eq_zero_of_mem_diffSpace` and `mem_diffSpace_of_sum_eq_zero`, the two
    directions.
*   **Hypotheses found unused.** `numVoters_pos` and `norm_definite`.
