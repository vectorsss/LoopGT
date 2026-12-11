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

## `triangleEquality` (calibration)

`Stmt_triangleEquality` is the display of [BXL27], Section 2, before the
definition of a mechanism: for a strictly convex norm,
`‖x - z‖ + ‖z - y‖ ≥ ‖x - y‖` for all divisions, with equality if and only if
`z ∈ [x, y]`. The `Witness` is the environment of `familyNonempty`: with one
project no vector of the norm's domain is a unit vector, so the norm is
strictly convex.

*   **Proof idea.** The inequality is that of the norm, and on the segment
    both distances are multiples of `‖x - y‖` that add up. For the other
    direction let `u = x - z` and `v = z - y` be nonzero with
    `a = ‖u‖ ≤ b = ‖v‖`. Then `u + v = a (u/a + v/b) + (b - a) v/b`. If the
    unit vectors `u/a` and `v/b` differed, strict convexity would give
    `‖u + v‖ < 2a + (b - a) = a + b`. So `b u = a v`, which says that
    `z = (b x + a y) / (a + b)`.
*   **Helper lemmas.** In `Lemmas/Geometry.lean`: `disutility_triangle`,
    `StrictlyConvex.sameRay` (the step with unit vectors, on
    `StrictlyConvex.sameRay_of_le`, the case `a ≤ b`),
    `StrictlyConvex.mem_segment` (equality implies `z ∈ [x, y]`) and
    `disutility_add_of_mem_segment` (the converse), with
    `Division.mix p q t`, the division `(1 - t) p + t q`, and its distances to
    `p` and `q`. `supEnvironment_one_strictlyConvex` for the witness.
*   **Hypotheses found unused.** `numVoters_pos` and `numProjects_pos`. Strict
    convexity and `norm_definite` serve only for "equality implies
    `z ∈ [x, y]`"; the inequality and its converse hold for any norm.

## `lpStrictlyConvex` (calibration)

`Stmt_lpStrictlyConvex`: for every `p > 1` some valid environment has the
`ℓ_p` norm, and that norm is strictly convex ([BXL27], Section 3, before
Corollary 1).

*   **Proof idea.** For real `a ≠ b` the function `t ↦ t^p` gives
    `|(a + b) / 2|^p < (|a|^p + |b|^p) / 2`: it is strictly convex on
    `[0, ∞)`, which settles `|a| ≠ |b|`, and for `a = -b` the left side is
    `0`. Summed over the coordinates of two distinct unit vectors, the `p`-th
    power of the norm of the midpoint is below `1`. The witness restricts
    Mathlib's norm on `PiLp` to the differences of divisions.
*   **Helper lemmas.** In `Lemmas/Lp.lean`: `lpEnvironment`,
    `lpEnvironment_isLp` and `lpEnvironment_valid` (the environment with the
    `ℓ_p` norm), `abs_midpoint_rpow` (the inequality for two numbers) and
    `IsLp.strictlyConvex`. From Mathlib, `strictConvexOn_rpow`.
*   **Hypotheses found unused.** All of `Environment.Valid`.

## `l1NotStrictlyConvex` (calibration)

`Stmt_l1NotStrictlyConvex`: with at least three projects the `ℓ_1` norm is not
strictly convex ([BXL27], Section 1, on the flat faces of its unit sphere).
[BXL27] does not name the condition `m ≥ 3`; with two projects the domain of
the norm is a line, and every norm on it is strictly convex. The witness is
the environment with three projects and the `ℓ_1` norm.

*   **Proof idea.** `(e_0 - e_1) / 2` and `(e_0 - e_2) / 2` are distinct and
    have norm `1`, and so has their midpoint `(2 e_0 - e_1 - e_2) / 4`.
*   **Helper lemmas.** In `Lemmas/Lp.lean`: `IsLp.norm_half_diff` and
    `IsLp.norm_midpoint` (these norms) and `IsLp.not_strictlyConvex_one`.
*   **Hypotheses found unused.** All of `Environment.Valid`.

## `implications` (calibration)

`Stmt_implications` collects the implications of [BXL27], Section 2.1, for any
norm: weak group strategy-proofness implies strategy-proofness, Pareto
efficiency implies unanimity, and proportionality implies sign
proportionality. The `Witness` conjunct is `familyNonempty`.

*   **Proof idea.** A single voter is a coalition. If all voters want `p`,
    every other division is dominated by `p`. The share `1/n` of a positive
    number of supporters is positive.
*   **Helper lemmas.** In `Lemmas/Mechanisms.lean`:
    `WeaklyGroupStrategyProof.strategyProof`, `ParetoEfficient.unanimous` and
    `Proportional.signProportional`.
*   **Hypotheses found unused.** `numProjects_pos`. The first implication uses
    no field of `Environment.Valid`.

## `dictatorshipProperties` (calibration)

`Stmt_dictatorshipProperties` is the "if" direction of [BXL27],
Proposition 1, for any norm and any `n` and `m`: a dictatorship is unanimous
and weakly group strategy-proof. It is also strategy-proof and Pareto
efficient, and dictatorships exist. The `Witness` conjunct is
`familyNonempty`.

*   **Proof idea.** A coalition with the dictator cannot improve on her
    disutility `0`, and one without her does not change the outcome. A
    division that is no worse for the dictator has distance `0` from her ideal
    division, so it is the outcome.
*   **Helper lemmas.** In `Lemmas/Mechanisms.lean`: `Dictatorship.unanimous`,
    `Dictatorship.weaklyGroupStrategyProof`, `Dictatorship.paretoEfficient`
    and, for strategy-proofness, `WeaklyGroupStrategyProof.strategyProof`.
*   **Hypotheses found unused.** `numProjects_pos`. `norm_definite` serves
    only for Pareto efficiency, and `numVoters_pos` only for the existence of
    a dictatorship.

## `reportOutcome` (calibration)

`Stmt_reportOutcome` is [BXL27], Lemma 2, for any norm: if a strategy-proof
mechanism selects `q` and one voter changes her report to `q`, it still selects
`q`. The `Witness` conjunct is `familyNonempty`.

*   **Proof idea.** Let the voter's ideal division be `q`. Her old report
    would give her `q`, with disutility `0`, so by strategy-proofness the
    report `q` does too.
*   **Helper lemmas.** In `Lemmas/Mechanisms.lean`:
    `StrategyProof.update_outcome`.
*   **Hypotheses found unused.** `numVoters_pos` and `numProjects_pos`.

## `twoVoterSegment` (calibration)

`Stmt_twoVoterSegment` is [BXL27], Lemma 3: with two voters, at least two
projects and a strictly convex norm, a unanimous and weakly group
strategy-proof mechanism selects a division on the segment between the two
reports. The witness has two voters, two projects and the `ℓ_2` norm.

*   **Proof idea.** The one of [BXL27]. Suppose that the outcome `x` is off
    the segment `[p, q]`. Then `A + B > ‖p - q‖` for `A = ‖p - x‖` and
    `B = ‖q - x‖`, so `z = (B p + A q) / (A + B)` is closer than `x` to both
    `p` and `q`. If both voters report `z`, unanimity gives `z`, and both
    gain.
*   **Helper lemmas.** In `Lemmas/TwoVoters.lean`:
    `StrictlyConvex.exists_better` (the division `z`, on
    `StrictlyConvex.mem_segment` of `Lemmas/Geometry.lean`),
    `WeaklyGroupStrategyProof.mem_segment` (the argument for a coalition whose
    members make two reports between them) and
    `WeaklyGroupStrategyProof.mem_segment_of_two`.
*   **Hypotheses found unused.** `2 ≤ E.numProjects`, `numVoters_pos` and
    `numProjects_pos`.

## `dictatorshipIff` (calibration)

`Stmt_dictatorshipIff` is [BXL27], Proposition 1: with a strictly convex norm,
`m ≥ 3` and `n ≥ 2`, a mechanism is unanimous and weakly group strategy-proof
if and only if it is a dictatorship. The witness is `exists_strictlyConvex`:
two voters, three projects and the `ℓ_2` norm.

*   **Proof idea.** "If" is `dictatorshipProperties`. "Only if" has two parts.

    *Two reports.* Let `f(p, q)` be on the segment `[p, q]`, and let neither
    report be replaceable to advantage. Suppose `f(u, v) = u ≠ v`. If `w` is
    closer to `v` than `u` is, every point of `[u, w]` but `u` is closer to
    `v` than `u`, so `f(u, w) = u`. Short steps along a segment that avoids
    `u`, with a detour through a point off the line if `u` is in the way,
    reach every `w`; this needs `m ≥ 3`. So a report that wins against one
    report wins against all ([BXL27], Lemma 1 and the first half of Lemma 4).
    From here the proof is not that of [BXL27]. An outcome `x = f(a, b)`
    other than `a` and `b` would win as either report, by Lemma 2. For `z` off
    the line through `a` and `x`, the outcome `f(a, z)` cannot be `a` or `z`,
    which lose against `x`, so it wins as either report too and equals `x`;
    but `x` is not on `[a, z]`. So `f(p, q)` is always `p` or `q`. If
    `f(a, b) = a ≠ b`, then `a` wins as first report against all, so no
    `q ≠ a` wins as second report, and the first report always wins.

    *Any number of voters.* If the voters in `S` report `p` and all others
    `q`, the outcome is always `p` ("`S` dictates") or always `q`. The set of
    all voters dictates. If `S` dictates and neither `{D}` nor `S \ {D}` does
    for a `D ∈ S`, fix the report `r` of the voters outside `S`: as a function
    of the reports `p` of `D` and `q` of `S \ {D}`, one of them always wins,
    but `r` wins for `q = r` and for `p = r`, a contradiction. So some `{D}`
    dictates. At any profile, let all voters but `D` report the outcome
    instead: by strategy-proofness it stays, and it is the report of `D`.
*   **Helper lemmas.** In `Lemmas/TwoVoters.lean`, for a function of two
    reports (`TwoReports`): `left_wins_of_near` and
    `left_wins_of_notMem_segment` (one step, and the walk along a segment),
    `left_wins` and `right_wins` (a report that wins once always wins),
    `eq_or_eq` (the outcome is a report), `left_dictates` and
    `TwoReports.dictatorship`. In `Lemmas/Geometry.lean`:
    `exists_notMem_line` (a point off a line) and `exists_line`. In
    `Lemmas/Dictatorship.lean`: `StrategyProof.le_of_agree` (voters with one
    ideal division do not gain by a joint misreport),
    `WeaklyGroupStrategyProof.block_dictatorship` (two blocks),
    `WeaklyGroupStrategyProof.exists_voter` (from a coalition to one voter)
    and `WeaklyGroupStrategyProof.dictatorship`.
*   **Hypotheses found unused.** `2 ≤ E.numVoters`. Strict convexity serves
    only for the segment lemma, `WeaklyGroupStrategyProof.mem_segment`.

## `impossibility` (calibration)

`Stmt_impossibility` is [BXL27], Theorem 1: with a strictly convex norm,
`m ≥ 3` and `n ≥ 2`, no mechanism is strategy-proof, Pareto efficient and sign
proportional. The witness is `exists_strictlyConvex`.

*   **Proof idea.** The one of [BXL27]. Let one voter report `p` and all
    others `q`. As a function of `p` and `q` the outcome is on `[p, q]`, as a
    division off the segment is worse for every voter than some other one. And
    neither report can be replaced to advantage: if the voters of a block
    change their reports one after the other, none of the steps helps them.
    So one of the two reports always wins (the first part of the proof of
    `dictatorshipIff`). At `p = e_0` and `q = e_1` the outcome is then `e_0`
    or `e_1`, and gives nothing to a project that a voter wants.
*   **Helper lemmas.** In `Lemmas/Fairness.lean`:
    `StrategyProof.not_signProportional`, on
    `SignProportional.not_block_dictatorship` and
    `SignProportional.ne_unitDivision`. In `Lemmas/Dictatorship.lean`:
    `StrategyProof.le_of_agree` (a block of voters does not gain) and
    `StrategyProof.block_dictatorship_of_paretoEfficient`.
*   **Hypotheses found unused.** None of the statement's; of
    `Environment.Valid`, all fields are used, though `n ≥ 2` and `m ≥ 3` imply
    `numVoters_pos` and `numProjects_pos`.

## `lpImpossibility` (calibration)

`Stmt_lpImpossibility` is [BXL27], Corollary 1: with the `ℓ_p` norm for any
`p > 1`, `m ≥ 3` and `n ≥ 2`, no mechanism is strategy-proof, Pareto efficient
and sign proportional, or strategy-proof, Pareto efficient and proportional.
The witness is `exists_isLp`: two voters, three projects and the `ℓ_p` norm.

*   **Proof idea.** The `ℓ_p` norm is strictly convex (`lpStrictlyConvex`), so
    Theorem 1 applies (`impossibility`), and proportionality implies sign
    proportionality (`implications`).
*   **Helper lemmas.** `IsLp.strictlyConvex` (`Lemmas/Lp.lean`),
    `StrategyProof.not_signProportional` (`Lemmas/Fairness.lean`) and
    `Proportional.signProportional` (`Lemmas/Mechanisms.lean`).
*   **Hypotheses found unused.** None, as for `impossibility`.

## `anonymousImpossibility` (calibration)

`Stmt_anonymousImpossibility` is [BXL27], Corollary 2: with a strictly convex
norm, `m ≥ 3` and `n ≥ 2`, no mechanism is weakly group strategy-proof,
unanimous and anonymous. The witness is `exists_strictlyConvex`.

*   **Proof idea.** The mechanism is a dictatorship (`dictatorshipIff`). Let
    the dictator report `e_0` and all others `e_1`. If the dictator and
    another voter swap their reports, the outcome changes from `e_0` to
    `e_1`.
*   **Helper lemmas.** `WeaklyGroupStrategyProof.dictatorship`
    (`Lemmas/Dictatorship.lean`) and `Dictatorship.not_anonymous`
    (`Lemmas/Fairness.lean`).
*   **Hypotheses found unused.** None. Strict convexity and `m ≥ 3` serve only
    to make the mechanism a dictatorship, and then `m ≥ 2` is enough.

## `groupImpossibility` (calibration)

`Stmt_groupImpossibility` is [BXL27], Corollary 3: with a strictly convex
norm, `m ≥ 3` and `n ≥ 2`, no weakly group strategy-proof and unanimous
mechanism is sign proportional, or proportional, or satisfies single-minded
positive share. The witness is `exists_strictlyConvex`.

*   **Proof idea.** The mechanism is a dictatorship (`dictatorshipIff`). If
    the dictator wants `e_0` and another voter `e_1`, the project `1` gets
    nothing, so the mechanism is not sign proportional, nor proportional. For
    single-minded positive share let the other voter want `e_0`, and let the
    dictator want a unit vector `e_k` farthest from `e_0`. Every division `q`
    has `e_0 - q = ∑_l q_l (e_0 - e_l)`, so `e_k` is a worst division for the
    other voter.
*   **Helper lemmas.** `WeaklyGroupStrategyProof.dictatorship`
    (`Lemmas/Dictatorship.lean`); in `Lemmas/Fairness.lean`,
    `Dictatorship.not_signProportional`,
    `Dictatorship.not_singleMindedPositiveShare` and `exists_worst` (a
    farthest unit vector is a worst division);
    `Proportional.signProportional` (`Lemmas/Mechanisms.lean`).
*   **Hypotheses found unused.** None. Strict convexity and `m ≥ 3` serve only
    to make the mechanism a dictatorship.

## `positiveShareImpossibility` (calibration)

`Stmt_positiveShareImpossibility` is [BXL27], Corollary 4: with a strictly
convex norm, `m ≥ 3` and `n ≥ 2`, no mechanism is strategy-proof and Pareto
efficient and satisfies single-minded positive share. The witness is
`exists_strictlyConvex`.

*   **Proof idea.** As for `impossibility`, if one voter reports `p` and all
    others `q`, one of the two reports always wins. Let the block that loses
    report `e_0` and the other one a unit vector farthest from `e_0`. The
    outcome is then a worst division for the block that loses, as in
    `groupImpossibility`. [BXL27] takes two unit vectors at the largest
    distance of any two instead.
*   **Helper lemmas.** In `Lemmas/Fairness.lean`:
    `StrategyProof.not_singleMindedPositiveShare`, on
    `SingleMindedPositiveShare.not_block_dictatorship` and `exists_worst`. In
    `Lemmas/Dictatorship.lean`:
    `StrategyProof.block_dictatorship_of_paretoEfficient`.
*   **Hypotheses found unused.** None, as for `impossibility`.

## `lpPositiveShareImpossibility` (calibration)

`Stmt_lpPositiveShareImpossibility` is [BXL27], Corollary 5: with the `ℓ_p`
norm for any `p > 1`, `m ≥ 3` and `n ≥ 2`, no mechanism is strategy-proof and
Pareto efficient and satisfies single-minded positive share. The witness is
`exists_isLp`.

*   **Proof idea.** The `ℓ_p` norm is strictly convex (`lpStrictlyConvex`), so
    Corollary 4 applies (`positiveShareImpossibility`).
*   **Helper lemmas.** `IsLp.strictlyConvex` (`Lemmas/Lp.lean`) and
    `StrategyProof.not_singleMindedPositiveShare` (`Lemmas/Fairness.lean`).
*   **Hypotheses found unused.** None, as for `impossibility`.
