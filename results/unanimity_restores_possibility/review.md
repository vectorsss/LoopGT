# Review of `unanimity_restores_possibility`, round 3

The theorem is true, machine-checked and stated as it is proved. Both changes of round 2 are made,
and I found nothing else that must change. I approve it and grade it `INCREMENTAL`: the mechanisms
are a known kind, and the new part is short.

## My reading of the Lean statement

Written from the Setup, `Core.lean` and the statement file alone.

An environment is `n >= 1` voters, `m >= 1` projects and one norm on the vectors of `R^m` with sum
0. A mechanism is any function from `n` points of the simplex to a point of the simplex, chosen
after `n`, `m` and the norm. The statement is a conjunction of four parts:

1.  Every environment with `m = 3` has a mechanism that is strategy-proof, unanimous, anonymous,
    sign proportional, and single-minded positive share. Nothing is assumed of the norm. Such
    environments exist, also with a strictly convex norm and `n >= 2`.
2.  Every environment with `m = 4` whose norm is unchanged by every permutation of the projects has
    such a mechanism, and such environments exist.
3.  For each real `p >= 1` the same holds for `m = 4` and the `l_p` norm.
4.  Every environment with the `l_2` norm, for any `m`, has a mechanism that is strategy-proof,
    unanimous and anonymous. Such environments exist, also with `m >= 5` and `n >= 2`. Nothing is
    said about fairness.

`claim.md`, the `claim` of `result.json` and `summary.md` say the same. The title names neither the
condition on the norm for four projects nor part 4. It does not say "every norm", and the first
lines below it state the condition.

## Soundness

*   **Verification.** `python3 -m loopgt audit budget_aggregation`: all 63 theorems `proved`. The
    claim's theorem uses `propext`, `Classical.choice` and `Quot.sound`, and no registry axiom. No
    certificate is cited, so there was nothing to `verify`. `freeze check` passes.
*   **Faithfulness.** The sealed Setup, unchanged. Each part is a `Holds` with a `Witness` of the
    same condition. `ProjectSymmetric` says what its name says. No generalisation is claimed in Lean.
*   **Hypotheses.** They can hold: `l_2` with `n = 2` and `m = 3`, `4`, `5`, the instances that
    `Proof.lean` gives.
*   **Earlier required changes.** Both done.
    *   Barberà, Massó and Serizawa (1998): I read the three places in the preprint again.
        `claim.md` describes them correctly, credits them with the construction, and calls new only
        the choice of axes and default with a proof. The record has the two roles.
    *   Bei et al.: the note now names the constant uniform division and says that it is not
        unanimous. Corollary 3.12 says so.
*   **Honest labelling.** Trust level, review level, the inefficiency of the mechanisms, the limits
    of parts 2 and 4 and the open cases are stated where a reader looks for them. The quotations
    from Section 5 of the source and from Freeman et al. are exact.

### Refutation

`review_refutation.md` reports no counterexample. I recomputed its instances in exact arithmetic
(`runs/20261211T151153Z-reviewer-claude-code-b21c/scripts/check.py`): the three outcomes for
`m = 3`, those for `m = 4`, the skewed axes with the default `(29/105, 41/105, 1/3)`, and
`(-1/36, 23/36, 5/36, 1/4)` are all right. Its hand arguments for parts 2 and 4 agree with those I
wrote in `review_literature.md` before reading it.

It chose defaults for part 1 by search, so it did not test the default that the proof uses. I did,
over all pairs of axes with entries up to 5, which include axes parallel to an edge of the triangle
of divisions, and under norms that are not strictly convex. About two thirds of all weights were
zero, so most reports are on the boundary.

| Tried | Cases | Failures |
|---|---|---|
| Part 1, the proof's default, all supports of two or three projects | 6,904 bases | 0 |
| Part 1, misreports, five norms monotone along the axes, hexagonal and square ones included | 12,990 | 0 |
| Part 2, all single-minded profiles, `n <= 5` | 1,364 | 0 |
| Part 2, misreports under six symmetric norms | 36,000 | 0 |
| Part 4, `m <= 9`, `n <= 5`: a division, unanimity, order of voters, misreports | 20,000 | 0 |
| "Limits" of `claim.md` on part 4, on the single-minded profiles among these | all | 0 |

### The strongest reason to reject

Barberà, Massó and Serizawa assert in print that the rule works on every convex set, so the claim
could be said to present a published result as its own. It fails. `claim.md` and `summary.md` now say
what that paper asserts, and the assertion is unproved there and false for four projects at the
example given, which I checked.

## Required changes

none

## Significance

`INCREMENTAL`. Criterion 4 holds narrowly: Section 5 of the source asks for strategy-proof
mechanisms under strictly convex norms with efficiency weakened, and I found no unanimous one with
positive shares in print, nor a proved one for `l_2` and `m >= 4`. Criterion 5 fails in part, and the
gain is small.

*   **Baseline.** Barberà, Massó and Serizawa (1998), Section 4, for the mechanisms, with Gershkov,
    Moldovanu and Shi (2020), Theorem 1, for incentives under a norm. For `m = 3` they give
    everything but sign proportionality at once.
*   **The step beyond it is short.** Part 4 is the coordinate-wise minimum, the rule of their
    Example 2, in orthogonal coordinates `k p_k - (p_0 + ... + p_(k-1))`. Its feasibility is one
    induction. In part 2 it is two inequalities, each inherited from one voter.
*   **Use.** With four projects the outcome at a single-minded profile is uniform whatever the
    numbers of supporters, unless one project, the first two or the last two are all that is
    supported. In part 4 supported projects can get nothing while unsupported ones are funded. The
    constant uniform division already has every property but unanimity.

**The strongest reason for a higher grade** is that the claim shows that Pareto efficiency, not
unanimity, drives the source's impossibility. It fails because for `m = 3` that is known planar
medians plus a choice of default, and for `m >= 5` the claim does not show it for fairness.

**The strongest reason for `KNOWN`** is the remark after Example 3 of Barberà, Massó and Serizawa.
It fails because the remark is unproved, false for `m = 4` as printed, and silent on positive shares.

What would raise the grade: fair mechanisms for every `m`, or an impossibility for `m >= 5`.

## Source checks

| Source | Text read by me | Record |
|---|---|---|
| Bai, Xu, Li (2027) | the copy in `notes/sources/`: Section 5, the definitions of Section 2 from unanimity on, the statements of the results | right |
| Freeman, Pennock, Peters, Wortman Vaughan (2021) | arXiv:1905.00457v2, the cited places in Sections 1, 6 and 7 | right; the question on `l_2` and `l_infinity` is at the end of the paper, and `answered: part` is fair |
| Gershkov, Moldovanu, Shi (2020) | the linked authors' version in part: Theorems 1, 4 and 5, footnote 20 and the remarks on phantom peaks | right |
| Peters, van der Stel, Storcken (1993), pages 19-53 | the abstract on the publisher's page | right, as far as the abstract shows |
| Peters, van der Stel, Storcken (1993), pages 213-229 | the abstract on the publisher's page | right; the abstract speaks of the whole Euclidean plane |
| Bei, Brandt, Greger, Peters, Segal-Halevi, Suksompong (2026) | arXiv:2608.01228: Corollary 3.12, Theorem 5.3, the future directions | right |
| Barberà, Massó, Serizawa (1998) | the linked preprint: Sections 2 and 4, the statements of Section 3 | right |

Titles, authors, venues and years agree with Crossref for the six DOIs, and every DOI and arXiv link
opens. No `improved_to` is given and none is missing. The `title` claims no more than the theorem.

## Suggestions

1.  The proof of part 2 needs less symmetry: that the norm does not change when the first two
    projects are swapped, or the last two. Stated so, part 2 covers more norms.
2.  Say in `claim.md`, as `evidence.md` does, that part 4 is the coordinate-wise minimum. It makes
    the link to Example 2 of Barberà, Massó and Serizawa plain.
3.  A stronger claim: `l_2` and `m = 5`, either way.

## Unverified sources

*   H. Peters, H. van der Stel and T. Storcken, Generalized median solutions, strategy-proofness and strictly convex norms, ZOR - Methods and Models of Operations Research 38 (1993), 19-53, https://doi.org/10.1007/BF01416005
    *   Abstract read; the text asks for a login. If it treats convex subsets of the plane, it
        contains part 1 without sign proportionality, which I already count as known. Confidence
        in the verdict and the grade without it: high.
*   H. Peters, H. van der Stel and T. Storcken, Range convexity, continuity, and strategy-proofness of voting schemes, ZOR - Methods and Models of Operations Research 38 (1993), 213-229, https://doi.org/10.1007/BF01414216
    *   Abstract read; the text asks for a login. It might treat ideal points in a convex subset of
        the plane, again part 1 without sign proportionality. Confidence in the verdict and the
        grade without it: high.

## Source records

none

SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
