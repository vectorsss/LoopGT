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
