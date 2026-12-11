# Refutation attempt: unanimity_restores_possibility

Read: `claim.md`, the Setup and the domain pack. Not read: the claim's Lean
files, its other files, its history. The mechanisms below are rebuilt from the
English of `claim.md`, so they may differ in detail from the author's.

## Reading

An environment is `(n, m, norm)` with `n, m >= 1` and a norm on the vectors of
`R^m` with sum 0. *Fair* means strategy-proof, unanimous, anonymous, sign
proportional and with single-minded positive share, as the Setup defines them.

1.  For all `n >= 1` and every norm, with `m = 3`: some mechanism is fair.
2.  For all `n >= 1` and every norm invariant under all permutations of the
    coordinates, with `m = 4`: some mechanism is fair.
3.  Part 2 for the `l_p` norm, every real `p >= 1`.
4.  For all `n, m >= 1` and the `l_2` norm: some mechanism is strategy-proof,
    unanimous and anonymous.

The mechanism may depend on `n`, `m` and the norm. Every part asserts
existence, so refuting it needs an environment in which *no* mechanism
qualifies. No ambiguity changes the truth of a part:

*   Part 2 includes the `l_infinity` norm; part 3, as worded, does not need to.
*   With `m = 1` nothing has single-minded positive share, as there is one
    division. Only part 4 allows `m = 1`, and it does not claim fairness.

## Instances that satisfy the hypotheses

*   Part 1: `n = 2`, `m = 3`, the `l_2` norm, which is strictly convex. The
    median of the two reports and `(1/3, 1/3, 1/3)` along the axes `(1, -1, 0)`
    and `(1, 1, -2)` selects `(1/2, 1/2, 0)` at `(e_1, e_2)`,
    `(1/3, 1/3, 1/3)` at `(e_1, e_3)` and `(e_2, e_3)`, and `e_j` at
    `(e_j, e_j)`.
*   Parts 2 and 3: `n = 2`, `m = 4`, the `l_2` norm (`p = 2`). The medians of
    `q_1 + q_2`, `q_1 - q_2` and `q_3 - q_4`, with the uniform division as
    default, select `(1/2, 1/2, 0, 0)` at `(e_1, e_2)` and the uniform division
    at `(e_1, e_3)`.
*   Part 4: `n = 2`, `m = 5`, the `l_2` norm. The maxima of
    `q_1 + ... + q_k - k q_(k+1)`, `k = 1, ..., 4`, select
    `(1/2, 1/2, 0, 0, 0)` at `(e_2, e_4)`.

## Attempts

Scripts, in `runs/20261211T144818Z-explorer-claude-code-e104/scripts/`:
`refute.py` (seed 20261211) and `limits.py`, run with `python3 -B <script>`
under Python 3.14.3, standard library only, all arithmetic in exact fractions.
Norms are compared through increasing functions of them, such as the sum of
`p`-th powers. "Misreports" counts every report tried for one voter at one
profile.

*   **Part 1, fairness.** 3000 random norms on the plane: 976 polygonal, 1007
    Euclidean after a linear map, 1017 `l_3`, `l_4` or `l_5` after a linear
    map; most treat the projects differently. For each, a default division was
    searched on grids. One was found every time, and the mechanism is sign
    proportional with single-minded positive share at every single-minded
    profile with `n <= 5`. (For `n >= 2` the outcome there depends only on the
    set of supported projects.) The default does need choosing: the uniform
    division fails sign proportionality for 63 of 300 other random norms.
*   **Part 1, incentives.** 300 more norms, `n = 1, ..., 5`: 4500 random
    profiles, 378000 misreports. The outcome was always a division, and no
    misreport helped.
*   **Parts 2 and 3.** Eleven symmetric norms: `l_1`, `l_2`, `l_3`, `l_4`,
    `l_7`, `l_infinity`, max minus min, sum of the two largest absolute values,
    `l_1 + l_infinity`, and two polyhedral norms. All 1225 profiles of two
    voters in quarters, with all 35 reports for each voter (85750 misreports);
    4000 random profiles with `n <= 6` (696500 misreports); fairness at every
    single-minded profile with `n <= 7`. No failure.
*   **Part 4.** Exhaustive grids for `m <= 5`, with `n <= 3` (for `m = 4`,
    `n <= 2`), then 4000 random profiles with `m <= 9`, `n <= 6` (422292
    misreports). No failure.
*   **Section "Limits".** Its descriptions of the outcomes of parts 2 and 4 at
    single-minded profiles agree with the rebuilt rules at all 1126 profiles
    tried.
*   **Pen and paper.** I looked for a gap in each argument and found none. In
    part 1, a triangle always has a vertex at a corner of its bounding box along
    the two axes; going through the positions of the other two, some interior
    default keeps all supported shares positive. In part 2, a symmetric norm is
    unchanged when any one of the three coordinates changes sign, so it is
    monotone in each. In part 4, no share becomes negative, by induction on `k`.
*   **Controls**, which had to fail and did: the mean is manipulable; the rule
    of part 2 is manipulable for `l_2` with weights `1, 1, 1, 9`; the rule of
    part 4 is manipulable for `l_1` and for `l_4`. So the harness detects
    violations, and these rules do need a hypothesis on the norm.

Not tested: the attributions to the literature, and the statement that
proportionality is impossible for `l_2`, `n = 2`, `m = 3`.

The searches are evidence at level L5 and prove nothing. They test particular
mechanisms; norms outside the families above were covered only by the pen and
paper check.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
