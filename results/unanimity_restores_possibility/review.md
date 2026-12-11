# Review of `unanimity_restores_possibility`, round 2

The theorem is true, machine-checked and stated as it is proved, and both changes of round 1 are
made. I ask for two more corrections of prose. The result presents its construction and its
feasibility for four and more projects without naming the paper that has the construction and
asserts the feasibility, and one source record is wrong. I grade it `INCREMENTAL`.

## My reading of the Lean statement

Written from the Setup, `Core.lean` and the statement file alone.

An environment is `n >= 1` voters, `m >= 1` projects and a norm on the vectors of `R^m` with sum 0.
A mechanism is any function from `n` reported points of the simplex to a point of the simplex,
chosen after the environment. Four parts, all of which hold together:

1.  An environment with `m = 3` exists, and one with `m = 3`, a strictly convex norm and `n >= 2`.
    Every environment with `m = 3` has a mechanism that is strategy-proof, unanimous and anonymous,
    gives each supported project a positive share at every profile of unit vectors, and leaves each
    voter there strictly better off than at some division.
2.  The same, for `m = 4` and norms that no permutation of the projects changes.
3.  For each real `p >= 1` the same, for `m = 4` and the `l_p` norm.
4.  An environment with the `l_2` norm exists, and one with `m >= 5` and `n >= 2`. Every environment
    with the `l_2` norm has a strategy-proof, unanimous and anonymous mechanism. Nothing on fairness.

The statement section of `claim.md`, the `claim` of `result.json` and the bullets of `summary.md`
say the same. The title does not name the condition on the norm for four projects. It does not say
"every norm", and what stands below it names the condition.

## Soundness

*   **Verification.** `python -m loopgt audit budget_aggregation`: all 63 theorems `proved`. The
    claim's theorem uses `propext`, `Classical.choice`, `Quot.sound` and no registry axiom. No
    certificate is cited, so there was nothing to `verify`.
*   **Faithfulness.** The sealed Setup unchanged, `Holds` with a `Witness` of the same condition
    beside each. `ProjectSymmetric` says what its name says. No generalisation is claimed in Lean.
*   **Hypotheses.** They can hold: `l_2` with `n = 2` and `m = 3`, `4`, `5`.
*   **Earlier required changes.** Both done. `claim.md` and `summary.md` no longer call the
    feasibility at three projects new and cite the hull argument; `summary.md` names two or more
    voters.
*   **Refutation.** `review_refutation.md` found no counterexample, and I have none. I recomputed
    its instances exactly: all are as it says. Since each part asserts existence, testing one
    mechanism can only fail to support it, as the report says. It covers `m = 1`, `n = 1`, ties and
    norms that are not strictly convex. I added, in exact arithmetic
    (`runs/20261211T145400Z-reviewer-claude-code-c4c2/scripts/check.py`), with about half of all
    shares zero so that most reports lie on the boundary:

    | Tried | Cases | Failures |
    |---|---|---|
    | Part 2's mechanism, misreports under eight symmetric norms, among them `l_1 + 3 l_infinity` and the largest value over all orders of the functional `(5, -1, 2, 0)` | 32,000 | 0 |
    | Part 2's mechanism, all single-minded profiles with `n <= 4` | 340 | 0 |
    | Part 4's mechanism, `m <= 8`, `n <= 4`: division, unanimity, reversed order of voters, misreports | 20,000 | 0 |

*   **Honest labelling.** Trust level, review level, limits and the inefficiency of the rules are
    stated. The defects are the two items below.

## Required changes

1.  [wording] Cite S. Barberà, J. Massó and S. Serizawa, "Strategy-proof voting on compact ranges",
    Games and Economic Behavior 25 (1998) 272-291, as the closest known result. DOI
    10.1006/game.1997.0643; open final preprint:
    https://ddd.uab.cat/pub/artpub/1998/142827/gamecobeh_a1998v25n2p272iENG.pdf. No file of the
    result names it. It treats generalised medians on a compact full-dimensional set with ideal
    points in that set, which is the claim's situation in the plane of the simplex.
    *   Theorem 3.1 and Proposition 1 say when such a scheme stays in the set (the "intersection
        property").
    *   Section 4, Example 2, has anonymous unanimous schemes on the budget simplex in any dimension
        (`{z >= 0, sum x_k z_k <= X}`, one project as slack), for example the coordinate-wise
        minimum, the kind of rule that part 4 uses in other axes. So the quotation from Freeman et
        al. under "Normalisation" does not describe the state of the literature by itself.
    *   Section 4, after Example 3, has the construction of parts 1 and 2: leave a box only as far
        as all voters agree. With the box shrunk to a point it is the claim's rule. It says, "for
        the reader to check", that this gives a strategy-proof rule onto *any convex set* in any
        dimension. Strictly convex norms along the claim's axes are in its domain. So what
        `claim.md` and `summary.md` call new for four and more projects, that the outcome is a
        division, has been asserted in print.

    The assertion has no proof there, and from dimension 3 on it is false as printed, already on the
    simplex: with `m = 4`, the coordinates `k p_k - (p_0 + ... + p_(k-1))` and the uniform division
    as the box, the reports `(0, 2/3, 1/6, 1/6)` and `(0, 2/3, 0, 1/3)` give
    `(-1/36, 23/36, 5/36, 1/4)`, and a small box around the uniform division fails too. So the claim
    keeps a novelty, but a narrower one: axes and defaults for which the assertion is true, with a
    proof.

    Done when: (a) "What was known" in `claim.md` says what these three places contain, and that the
    remark after Example 3 is asserted there for every convex set without proof; (b) wherever
    `claim.md` and `summary.md` call it new that the outcome is a division, they say what is new over
    that remark (for example, "a choice of axes for which it is true, with a proof"), and the rule
    that moves only as far as all voters agree is credited to it; (c) `sources.json` has a record of
    the paper with the role `construction` and, for that remark, the role `contains_result`, whose
    `value` says that it is asserted without proof.
2.  [wording] Correct the record of Bei et al. (arXiv:2608.01228) in `sources.json`. Its `note` says
    that the paper "has no mechanism for the l_2 norm and three or more projects". Corollary 3.12
    has one: for every `l_t`, `t >= 1`, and `n >= m`, the constant uniform division is strategy-proof
    and satisfies IFS2, hence single-minded positive share.
    Done when: the note no longer says so, and names that rule and that it is not unanimous.

## Significance

`INCREMENTAL`. Criterion 4 holds: [BXL27], Section 5, and Freeman et al., Section 7, ask for
strategy-proof mechanisms beyond `l_1`, and I found no earlier proof of a unanimous anonymous one for
a strictly convex norm on a simplex with `m >= 4`, nor of a sign proportional one for `m >= 3`.
Criterion 5 fails in part and the gain is small, against this baseline:

*   **Closest results.** Barberà, Massó and Serizawa (1998), Section 4, for the construction and its
    feasibility, with Gershkov, Moldovanu and Shi (2020), Theorem 1, for incentives under general
    norms. In the plane they give part 1 but sign proportionality. Feasibility in parts 1 and 2 comes
    from one remark: a set given by inequalities in two variables each is closed under
    coordinate-wise medians. In part 4, each share bounds one coordinate by an increasing function
    of the others, so the set is closed under coordinate-wise minima.
*   **Unanimity carries all of it.** The constant uniform rule already has every other property of a
    fair mechanism (Bei et al., Corollary 3.12). The rules here add to it only what unanimity forces.
*   **Use.** With four projects, two or more of them supported, the outcome is uniform whatever the
    numbers of supporters, unless exactly the first two or exactly the last two are supported. In
    part 4, if voters support projects 2 and 3 of five, project 3 gets nothing and project 1, which
    nobody supports, gets half. A modeller would use neither. The source's own proposals for a
    weaker efficiency, a bound on the possible gain and efficiency as `n` grows, are not touched.

**The strongest reason for a higher grade** is that the claim shows efficiency, not strategy-proofness
and unanimity, to drive the source's impossibility at `m = 3` and `l_2`. It fails: that follows from
known planar medians but for the choice of the default, which is a short argument.

**The strongest reason for `KNOWN`** is the published remark on every convex set. It fails: the remark
is unproved and false as printed for `m >= 4`, and says nothing of sign proportionality.

What would raise the grade: a fair mechanism for every `m`, or an impossibility for `m >= 5`.

## Source checks

| Source | Text read by me | Record |
|---|---|---|
| Bai, Xu, Li (2027) | the copy in `notes/sources/`: Sections 2 and 5, the statements of the results | right; both quotations are in Section 5 |
| Freeman, Pennock, Peters, Wortman Vaughan (2021) | the authors' journal version, Sections 1, 6 and 7 in part | right; the question on `l_2` and `l_infinity` is in Section 7, `answered: part` is right |
| Gershkov, Moldovanu, Shi (2020) | the authors' version, in part: Sections 1 to 3, Theorems 4, 5 and 9 | right; the link opens, footnote 20 and Theorems 1 and 5 are as named |
| Peters, van der Stel, Storcken (1993), pages 19-53 | no | bibliographic data right (Crossref); content not checked |
| Peters, van der Stel, Storcken (1993), pages 213-229 | no | bibliographic data right (Crossref); content not checked |
| Bei, Brandt, Greger, Peters, Segal-Halevi, Suksompong (2026) | yes, v1: Sections 1 and 3 to 6 | wrong: the `note` (item 2) |
| Barberà, Massó, Serizawa (1998) | the final preprint, Sections 1, 2 and 4, the statements of Section 3 | missing (item 1) |

The DOIs agree with Crossref. No `improved_to` is given and none is missing.

## Suggestions

1.  Say in `claim.md` that the constant uniform mechanism satisfies every property of a fair
    mechanism but unanimity, so that a reader sees what the theorem is about.
2.  Say that the source's own examples of a weaker efficiency are quantitative: a bound on the
    improvement, and efficiency as the number of voters grows.
3.  The proof of part 2 needs only that the norm is unchanged when the first two projects, or the
    last two, are swapped.
4.  A stronger claim: `l_2` and `m = 5`, either way. Medians in fixed axes need an intersection
    property there; a proof that no axes have it together with sign proportionality would be a start.

## Unverified sources

*   H. Peters, H. van der Stel and T. Storcken, Generalized median solutions, strategy-proofness and strictly convex norms, ZOR - Methods and Models of Operations Research 38 (1993), 19-53, https://doi.org/10.1007/BF01416005
    *   Known to me as Gershkov, Moldovanu and Shi quote it. If it treats convex subsets of the
        plane, it contains part 1 without sign proportionality, which I already count as known.
        Confidence without it: high.
*   H. Peters, H. van der Stel and T. Storcken, Range convexity, continuity, and strategy-proofness of voting schemes, ZOR - Methods and Models of Operations Research 38 (1993), 213-229, https://doi.org/10.1007/BF01414216
    *   As Jia (arXiv:2609.19394) quotes it, it shows that planar strategy-proof rules are continuous
        exactly if their range is convex. It might treat ideal points in a convex subset of the
        plane, which again is part 1 without sign proportionality. Confidence without it: high.

## Source records

none

SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
