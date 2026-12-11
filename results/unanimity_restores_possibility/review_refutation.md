# Attempt to refute `unanimity_restores_possibility`

No counterexample found. The report is written from `claim.md` and the sealed
Setup alone. Below, *run* stands for
`runs/20261211T142449Z-explorer-claude-code-ae41`.

## Reading

Voters `n >= 1`, projects `m`, one norm on the space of vectors with sum `0`.
Strategy-proofness (SP), unanimity, anonymity, sign proportionality and SMPS
are Definitions 2, 4, footnote 2, Definition 8 and Section 2.1 of the Setup.
The mechanism may depend on `n`, `m` and the norm.

1.  For all `n >= 1` and all norms with `m = 3` there is a mechanism with all
    five properties.
2.  The same for `m = 4` and all norms with `||v_pi|| = ||v||` for every
    permutation `pi` of the projects.
3.  The same for `m = 4` and `l_p`, all real `p >= 1`: a special case of 2.
    The `l_infinity` norm is not in 3, but it is in 2.
4.  For all `n, m >= 1` and the `l_2` norm there is a mechanism with SP,
    unanimity and anonymity.

The statement has no second reading that changes its truth. "Every norm" in
part 1 includes norms that are neither strictly convex nor symmetric in the
projects, and these were tested. For `m >= 2` sign proportionality implies
SMPS (`z_j > 0` gives `||e_j - z|| <= (1 - z_j) max_k ||e_j - e_k||`), so the
fifth property adds no restriction. For `m = 1` SMPS fails for every
mechanism, but no part claims it there.

Since every part asserts existence, a counterexample is an environment with
*no* such mechanism. A failing mechanism refutes nothing. The attempt was
therefore to rebuild a mechanism from the text and look for an environment
where the construction breaks; none was found.

## Instances that satisfy the hypotheses

All exact, and all with two voters unless stated. `n = 1` is trivial in every
part (`A(p) = p`).

*   Part 1: `m = 3`, `l_2`, which is strictly convex: axes `(1,-1,0)` and
    `(1,1,-2)`, outcome the coordinate-wise median of the reports and `n - 1`
    copies of `(1/3,1/3,1/3)`. Reports `e_1, e_2` give `(1/2,1/2,0)`; reports
    `e_1, e_3` give `(1/3,1/3,1/3)`. It is not proportional, as the sealed
    `proportional_unanimous_l2_refutation` requires.
*   Parts 2, 3: `m = 4`, `l_2`: axes `(1,1,-1,-1)`, `(1,-1,1,-1)`,
    `(1,-1,-1,1)`, default `(1/4,1/4,1/4,1/4)`. Reports `e_1, e_2` give
    `(1/2,1/2,0,0)`; three voters at `e_1, e_2, e_3` give the default.
*   Part 4: `m = 5`, `l_2`: the coordinate-wise maximum along the orthogonal
    axes `(1,1,1,1,-4)`, `(1,1,1,-3,0)`, `(1,1,-2,0,0)`, `(1,-1,0,0,0)`.
    Reports `e_2, e_3` give `(1/2,1/2,0,0,0)`.

The environments of the impossibility results, which parts 1 and 4 name, are
among these.

## Attempts

Script: `run/scripts/refute.py`. Command: `python3 -B run/scripts/refute.py`
(Python 3.14.3, standard library, seeds `20261211` to `20261213`, 86 s).
Output: `run/refute_out.txt`. Arithmetic is exact (`Fraction`) except where
marked. "Comparisons" counts pairs of a truthful report and a distinct
outcome that a misreport on the grid reaches.

| Test | Range | Comparisons | Failures |
|---|---|---|---|
| Part 1, `l_1 l_2 l_3 l_4 l_7 l_inf` | `n = 1..4`, grids `1/6` to `1/3` | 85,788 | 0 |
| Part 1, 299 random polygonal norms | `n = 2, 3` | 1,596,308 | 0 |
| Part 1, 153 random Euclidean norms | `n = 2, 3` | 820,897 | 0 |
| Part 1, default for 2,000 random pairs of axes | all supports | | 0 |
| Parts 2, 3, `l_1 l_2 l_3 l_4 l_inf` and 8 other symmetric norms | `n = 1..4` | 138,270 | 0 |
| Parts 2, 3, outcome in the simplex | 20,000 profiles, `n = 2..5` | | 0 |
| Part 4, `m = 1..7` | `n = 1..3` | 128,735 | 0 |
| Part 4, outcome in the simplex | 14,000 profiles, `n = 2..5` | | 0 |

*   The norms of rows 2 and 3 are in general not symmetric in the projects.
    For a polygonal norm the axes are two vertices of the unit ball that span
    the largest parallelogram, so they are mutually Birkhoff-James orthogonal
    and exact.
*   Four negative controls, each of which must fail, did: the mean (216
    violations of SP), medians along non-orthogonal axes (74), the default at
    a vertex (sign proportionality and SMPS) and the maximum along
    non-orthogonal axes (27).
*   Floating point, so L5 only: `l_p` for `p = 1.01, 1.5, 2.5, 20`, `m = 3, 4`,
    `n = 2`: no gain from a misreport.
*   Not tested numerically: non-symmetric norms of part 1 that are neither
    polygonal nor Euclidean, and `n >= 5` for SP.

Where the construction could have broken, and why I found no environment that
breaks it. These are arguments by hand, not checked by a machine:

*   **Axes, part 1.** Every normed plane has two mutually Birkhoff-James
    orthogonal directions. By convexity the norm then grows with the absolute
    value of each coordinate, which is all that SP of medians needs.
*   **Leaving the triangle, part 1.** A point outside is cut off by a line
    with normal `a`; every one of the `2n - 1` points then exceeds it in the
    direction of `a` in some coordinate, but at most `n - 1` do in each of
    two coordinates. So the median stays inside, in two dimensions.
*   **Sign proportionality, part 1.** With two or more supported projects the
    outcome is the default, clamped to the bounding box of the supported
    vertices. Whether one corner of the triangle's own bounding box is a
    vertex, or two opposite ones are, some interior default keeps all three
    clamped points off the wrong edges. This is the step I most expected to
    fail, hence row 4.
*   **Part 2.** The permutations and `v -> -v` generate all sign changes of
    the three axes, so a symmetric norm is orthant-monotonic there. The faces
    of the tetrahedron are `s . y >= -1` for its vertices `s`; with the centroid as
    the default a case check keeps the outcome inside.
*   **Part 4.** Each facet `q_j >= 0` involves at most one axis with a
    negative entry, so the simplex is closed under the maximum. The same
    argument works for every `m`.

The limits that `claim.md` states were also consistent with what was found:
in part 4's mechanism above the projects after the first supported one get
nothing. For `n = 1` or `m = 1`, where the mechanism is the identity, the
sentence "not sign proportional" does not apply; that is wording only.

No certificate: the domain has no checker for mechanisms, and there is no
counterexample to certify.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
