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
*   Unanimity is what makes the statement hard to satisfy. For `m >= 2` and
    every norm, the mechanism that always selects the uniform division has
    every property of a fair mechanism except unanimity.
*   [BXL27], Section 5, propose "to design concrete strategy-proof mechanisms
    with strictly convex norm-induced preferences, especially `l_2`
    preferences", and say that "it is best to start by weakening Pareto
    efficiency". The claim is a first answer, in part. It is question Q23 of this domain,
    `sign_proportional_unanimous`, answered for `m = 3`, and for `m = 4` and
    norms that treat the projects alike; it stays open otherwise. The weaker
    conditions that [BXL27] give as examples, a smallest possible "maximum
    disutility improvement" and efficiency in the limit of many voters, are
    not treated.
*   The mechanisms are of a known kind, which Barberà, Massó and Serizawa
    (1998) describe: start from a default division and leave it along each
    axis only as far as all voters agree. What is new, next to the section
    "What was known":
    *   in part 1, that the default division can be chosen so that the
        mechanism is sign proportional, which for every norm gives
        single-minded positive share too;
    *   in part 2, a choice of axes and default for which the outcome is a
        division, with a proof, and that the mechanism is fair;
    *   in part 4, for `m >= 4`, a choice of axes and default for which the
        outcome is a division, with a proof.

    Barberà, Massó and Serizawa assert, without proof, that the outcome stays
    in the set for every convex set, whatever the axes and the default. For
    four projects that is false in general (below), so the choice matters.
*   Sign proportionality cannot be raised to proportionality in part 1: the
    proof of the sealed result `proportional_unanimous_l2_refutation` shows,
    for `l_2`, `n = 2` and `m = 3`, that no mechanism is strategy-proof,
    unanimous and proportional. (Its sealed statement says only that there is
    none for some `n >= 2` and `m >= 3`.)

## What was known

*   **The construction and its feasibility.** The closest known result is
    S. Barberà, J. Massó and S. Serizawa, "Strategy-proof voting on compact
    ranges", Games and Economic Behavior 25 (1998) 272-291. The outcomes form
    a compact full-dimensional set in `R^d`, the voters' ideal points lie in
    that set, and preferences are single-peaked along given axes. That is the
    situation here, with `d = m - 1`, for a norm that is strictly monotone
    along the axes, as a strictly convex norm is along the axes used here.
    *   Theorem 3.1 and Proposition 1: on the domain of all such preferences,
        the mechanisms that are strategy-proof and unanimous are the
        generalised medians along the axes that have the "intersection
        property", and that property is what keeps the outcome in the set.
    *   Section 4, Example 2: there are anonymous and unanimous ones on the
        set `{z >= 0, sum x_k z_k <= X}` in every dimension, such as the
        coordinate-wise minimum. This set is the budget simplex with one
        project as slack. Its axes are the shares of the other projects, and
        for `m >= 3` the `l_2` norm is not monotone along these, so this does
        not give part 4.
    *   Section 4, after Example 3: take a box inside the set, with any
        generalised median in it, and leave the box along an axis only as far
        as all voters agree. With the box shrunk to a point this is the rule
        of parts 1, 2 and 4. The paper says that it works for *any convex
        set*, in any dimension: that the rule is a strategy-proof social
        choice function onto the set. It gives no proof and leaves that "for
        the reader to check".

    For the rule with a point as box, the assertion is right in the plane, so
    for `m = 3` (see "Part 1 without its fairness"). For `m = 4` it is false
    as printed. Take the coordinates `k p_k - (p_0 + ... + p_(k-1))`,
    `k = 1, 2, 3`, whose axes are orthogonal, and the uniform division as the
    default. At the reports `(0, 2/3, 1/6, 1/6)` and `(0, 2/3, 0, 1/3)` the
    rule gives `(-1/36, 23/36, 5/36, 1/4)`, which is not a division, and a
    small box around the uniform division fails in the same way. (An exact
    hand computation, not part of the Lean theorem.) Part 4 uses the same axes
    with another default, the first unit division, and there the outcome is a
    division.
*   **One norm.** For the `l_1` norm, parts 1 and 3 (`p = 1`) were known, for
    every `m`: Freeman, Pennock, Peters and Wortman Vaughan (JET 2021),
    Section 6, have a moving-phantom mechanism that is proportional and range
    respecting, so unanimous. For `m = 3` the `l_infinity` norm is half the
    `l_1` norm on differences of divisions, so it was known too.
*   **The impossibility.** For the `l_2` norm, X. Bei, F. Brandt, M. Greger,
    J. Peters, E. Segal-Halevi and W. Suksompong (arXiv:2608.01228, Theorem
    5.3) prove independently of [BXL27] that no mechanism is strategy-proof and
    Pareto efficient with single-minded positive share for `m >= 3` and
    `n >= 2`. They also note (Corollary 3.12) that the constant uniform
    division is strategy-proof and fair in a stronger sense than single-minded
    positive share, for every `l_t` norm and `n >= m`; it is not unanimous.
*   **Strategy-proofness on the whole plane.** Coordinate-wise medians in a
    basis whose two vectors are mutually Birkhoff-James orthogonal are
    strategy-proof, and every normed plane has such a basis: Peters, van der
    Stel and Storcken (1993), for strictly convex norms, and Gershkov,
    Moldovanu and Shi (JET 2020). The latter's Theorem 1, that coordinate-wise
    medians are strategy-proof exactly in a basis in which the norm is
    orthant-monotonic, is the incentive argument here, and they remark that
    their results extend to medians with fixed phantom peaks. Their outcome
    space is all of `R^d`.
*   **Part 1 without its fairness.** In the plane, the coordinate-wise median
    of an odd number of points lies in their convex hull: Gershkov, Moldovanu
    and Shi, Section 2, footnote 20, and their Theorem 4, quoted from Peters,
    van der Stel and Storcken. The mechanism of part 1 is the coordinate-wise
    median of the `n` reports and `n - 1` copies of the default division.
    These are `2n - 1` divisions, so the outcome is in their hull and is
    itself a division. So the known results give at once, for three projects
    and every norm, a mechanism that is strategy-proof, unanimous and
    anonymous: part 1 without sign proportionality (and without single-minded
    positive share, which follows from it), and part 4 for `m <= 3`.
*   **Normalisation.** Of multidimensional models in which a generalised median
    in each coordinate is strategy-proof, Freeman et al. (Section 1, "Related
    Work") write that "such a strategy does not work with normalization
    constraints". Medians of all `m` shares indeed need not sum to one. But
    along `m - 1` axes generalised medians can work, and that was known:
    Example 2 of Barberà, Massó and Serizawa is a case. The mechanisms here
    are medians along `m - 1` axes of the plane of the simplex,
    so the sum is right, and what has to be shown is that no share is negative.

## Limits

*   The mechanisms are not claimed to be Pareto efficient, and with a strictly
    convex norm and `n >= 2` the fair ones cannot be ([BXL27], Theorem 1).
    They are not claimed to be neutral or to keep any distance to efficiency.
*   In part 1 the axes come from a compactness argument and depend on the
    norm. For `l_p` norms, and generally in part 2, they are explicit.
*   The mechanism of part 2 responds little to the voters: at a single-minded
    profile its outcome is the uniform division unless only one project is
    supported, or exactly the first two, or exactly the last two.
*   The mechanism of part 4 is not sign proportional if `m >= 2` and `n >= 2`:
    at a single-minded profile with two or more supported projects, those
    numbered after the first supported one get nothing. The budget is divided
    equally among the first supported one and all projects before it, which
    nobody supports.
*   For `m >= 5`, and for `m = 4` with a norm that does not treat the projects
    alike, the existence of a fair mechanism is open here.
