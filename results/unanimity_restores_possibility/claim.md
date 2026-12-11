# Claim: with unanimity in place of Pareto efficiency, fair strategy-proof mechanisms exist

Model: the sealed Setup of `budget_aggregation`, unchanged. It is the model of
X. Bai, G. Xu and W. Li, Games and Economic Behavior 162 (2027) 104086
([BXL27]), Section 2: `n >= 1` voters, `m` projects, a division is a point of
the simplex, and all voters have the disutility `||p_i - q||` for one common
norm, which the designer knows. A mechanism is any function from profiles to
divisions, and it may depend on `n`, `m` and the norm.

## Statement

Call a mechanism *fair* if it is strategy-proof, unanimous, anonymous, sign
proportional (every project that some voter supports gets a positive share at
every single-minded profile) and satisfies single-minded positive share (no
voter gets a worst division at a single-minded profile).

`Stmt_unanimityRestoresPossibility` in
`lean/LoopGT/Domains/BudgetAggregation/Claims/UnanimityRestoresPossibility.lean`
says:

1.  **Three projects.** For `m = 3`, every `n >= 1` and *every norm*, strictly
    convex or not, there is a fair mechanism.
2.  **Four projects.** For `m = 4`, every `n >= 1` and every norm that treats
    the projects alike (it does not change when the coordinates of a vector
    are permuted), there is a fair mechanism.
3.  In particular there is one for `m = 4` and the `l_p` norm, for every real
    `p >= 1`.
4.  **Any number of projects.** With the `l_2` norm, for every `n >= 1` and
    `m >= 1`, there is a mechanism that is strategy-proof, unanimous and
    anonymous. Nothing is claimed about its fairness.

Each part states that its environments exist. Parts 1 and 4 also state it for
the environments of the impossibility results: `m = 3` with a strictly convex
norm and two or more voters, and `l_2` with `m >= 5` and two or more voters.

## Baseline and what is new

*   [BXL27], Theorem 1 and Corollary 4: with a strictly convex norm, `m >= 3`
    and `n >= 2`, no mechanism is strategy-proof, *Pareto efficient* and sign
    proportional, and none is strategy-proof and Pareto efficient with
    single-minded positive share. Its Corollaries 2 and 3: no mechanism is
    *weakly group* strategy-proof, unanimous and anonymous, or sign
    proportional, or with single-minded positive share. Parts 1 to 3 show that
    for `m = 3`, and for `m = 4` under the symmetry condition, these results
    fail once Pareto efficiency is weakened to unanimity, or weak group
    strategy-proofness to strategy-proofness. Part 4 shows the same of
    Corollary 2 for the `l_2` norm and every `m`.
*   [BXL27], Section 5, propose "to design concrete strategy-proof mechanisms
    with strictly convex norm-induced preferences, especially `l_2`
    preferences", and say that "it is best to start by weakening Pareto
    efficiency". The claim is a first answer, in part. It is question Q23 of this domain,
    `sign_proportional_unanimous`, answered for `m = 3`, and for `m = 4` and
    norms that treat the projects alike; it stays open otherwise.
*   Sign proportionality cannot be raised to proportionality in part 1: the
    sealed result `proportional_unanimous_l2_refutation` proves, for `l_2`,
    `n = 2` and `m = 3`, that no mechanism is strategy-proof, unanimous and
    proportional.

## What was known

*   **One norm.** For the `l_1` norm, parts 1 and 3 (`p = 1`) were known, for
    every `m`: Freeman, Pennock, Peters and Wortman Vaughan (JET 2021),
    Section 6, have a moving-phantom mechanism that is proportional and range
    respecting, so unanimous. For `m = 3` the `l_infinity` norm is half the
    `l_1` norm on differences of divisions, so it was known too.
*   **The whole plane.** Coordinate-wise medians in a basis whose two vectors
    are mutually Birkhoff-James orthogonal are strategy-proof, and every
    normed plane has such a basis: Peters, van der Stel and Storcken (1993),
    for strictly convex norms, and Gershkov, Moldovanu and Shi (JET 2020).
    Their Theorem 1, that coordinate-wise medians are strategy-proof exactly
    in a basis in which the norm is orthant-monotonic, is the incentive
    argument here. Their outcome space is all of `R^d`. The claim adds what
    the simplex needs: that the outcome is a division, and that the default
    division can be chosen so that no supported project gets nothing.

## Limits

*   The mechanisms are not claimed to be Pareto efficient, and with a strictly
    convex norm and `n >= 2` the fair ones cannot be ([BXL27], Theorem 1).
    They are not claimed to be neutral or to keep any distance to efficiency.
*   In part 1 the axes come from a compactness argument and depend on the
    norm. For `l_p` norms, and generally in part 2, they are explicit.
*   The mechanism of part 4 is not sign proportional: at a single-minded
    profile the projects numbered after the first supported one get nothing.
*   For `m >= 5`, and for `m = 4` with a norm that does not treat the projects
    alike, the existence of a fair mechanism is open here.
