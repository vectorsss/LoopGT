# Review of `unanimity_restores_possibility`

The theorem is true, machine-checked, and says what `claim.md` says it says.
I ask for two corrections of the prose: the result claims as new something
that a source it cites already has, and the summary misstates the theorem of
the source paper. I grade it `INCREMENTAL`.

## My reading of the Lean statement

Written from the Setup, `Core.lean` and the claim's statement file before
comparing it with the text.

An environment is a number `n >= 1` of voters, a number `m >= 1` of projects
and a norm on the vectors of `R^m` with sum `0`. A mechanism is any function
from `n` reported points of the simplex to a point of the simplex, chosen
after the environment. The statement is a conjunction of four parts.

1.  Some environment has `m = 3`. For every environment with `m = 3`, any
    norm and any `n >= 1`, there is a mechanism that is strategy-proof,
    unanimous, anonymous, gives every supported project a positive share at
    every single-minded profile, and at every single-minded profile leaves
    each voter strictly better off than at some division. Some environment
    with `m = 3` has a strictly convex norm and `n >= 2`.
2.  Some environment has `m = 4` and a norm invariant under all permutations
    of the projects, and every such environment has a mechanism as in 1.
3.  For every real `p >= 1`: some environment has `m = 4` and the `l_p`
    norm, and every such environment has a mechanism as in 1.
4.  Some environment has the `l_2` norm. Every environment with the `l_2`
    norm, any `m` and `n`, has a mechanism that is strategy-proof, unanimous
    and anonymous; nothing about fairness. Some such environment has
    `m >= 5` and `n >= 2`.

Comparison: the statement section of `claim.md`, the field `claim` of
`result.json`, the title and the bullets of `summary.md` claim no more. The
title leaves out the condition on the norm for four projects, but does not
say "every norm", and the bullets below it name the condition.

## Soundness

*   **Verification.** I ran `python -m loopgt audit budget_aggregation`: all
    63 theorems `proved`. `unanimityRestoresPossibility` uses `propext`,
    `Classical.choice` and `Quot.sound`, no registry axiom. The claim cites
    no certificate, so there was nothing to run `verify` on.
*   **Faithfulness.** The statement uses the sealed Setup unchanged, with
    `Holds` and `Witness`, and each `Holds` has a `Witness` of its condition
    beside it. The one definition of its own that matters,
    `ProjectSymmetric`, says what its name says.
*   **Hypotheses.** Satisfiable: `l_2`, `n = 2` and `m = 3`, `4` or `5`
    satisfies the conditions of parts 1 to 4.
*   **Conflicts with known impossibilities.** None. The source's Theorem 1
    and Corollary 4 need Pareto efficiency and its Corollaries 2 and 3 weak
    group strategy-proofness; I read the paper in full. The two sealed
    results of the domain that could clash need efficiency or
    proportionality.

### Refutation

`review_refutation.md` found no counterexample, and I confirm that. Its
argument that only an environment *without* a mechanism could refute an
existence claim is right. I recomputed its instances exactly for parts 1 and
2 and by hand for part 4; all are as it says. Its hand arguments for part 2
(the permutations with `v -> -v` generate the sign changes) and part 4 (each
facet meets one axis with a negative entry) are right.

It covers the small instances. What I added, in exact arithmetic
(`runs/20261211T143111Z-reviewer-claude-code-b229/scripts/check.py`):

| Tried | Cases | Failures |
|---|---|---|
| Part 1: the claim's own default, all supports, random bases, half of them small integers with ties and axis-parallel sides | 40,000 bases | 0 |
| Part 1: coordinate-wise median of an odd number of points of a triangle stays in it | 20,000 | 0 |
| Part 2: the claim's mechanism at all 15 supports | 15 | 0 |
| Part 2: misreports under `l_1`, `l_2`, `l_3`, `l_infinity`, the sum of the two largest entries, and max minus min | 120,000 | 0 |
| Control: part 2's mechanism under a norm that is not project-symmetric | 20,000 | 1,508, as it should |
| Part 4: the claim's mechanism, `m = 1, 2, 3, 5, 6` | 30,000 | 0 |

### Honest labelling

Two defects, items 1 and 2 below. Everything else holds: the trust level,
the level of the Setup, the statement that the fair mechanisms are not
efficient, that part 4 is not fair, and that five or more projects are open.

## Required changes

1.  [wording] Do not present the feasibility of the outcome for three
    projects as new. `claim.md` ("The whole plane") says that the claim
    "adds what the simplex needs: that the outcome is a division", and
    `summary.md` says that medians "stay in the simplex and can be made fair
    there is the new part". For three projects the first half is known.
    Gershkov, Moldovanu and Shi, in the version that `sources.json` links,
    Section 2, footnote 20, say that the marginal median is Pareto optimal
    for `d = 2`, which they define as lying in the convex hull of the peaks;
    their Theorem 4 quotes Peters, van der Stel and Storcken for the same.
    By `evidence.md` the mechanism of part 1 is the median of the `n` reports
    and `n - 1` copies of the default, which are `2n - 1` points of the
    simplex, so its outcome is in their hull, hence a division. With their
    Theorem 1, the remark on phantoms and Theorem 5, part 1 without sign
    proportionality follows at once. What is new is the default that makes
    the rule sign proportional for three projects, and feasibility and
    fairness in parts 2 and 4.
    Done when: `claim.md` and `summary.md` no longer call it new that the
    outcome is a division for three projects, and `claim.md` says that a
    planar coordinate-wise median lies in the convex hull of its points,
    citing Gershkov, Moldovanu and Shi, so that part 1 without sign
    proportionality follows from known results.
2.  [wording] State the source's theorem with its condition of two or more
    voters in `summary.md`. "Why it matters" says that Bai, Xu and Li prove
    the impossibility "with a strictly convex norm and at least three
    projects". Their Theorem 1 needs `n >= 2` as well, and without it the
    sentence is false: with one voter, the mechanism that returns her report
    is strategy-proof, Pareto efficient and sign proportional. `claim.md`
    has it right.
    Done when: that sentence of `summary.md` names two or more voters.

## Significance

`INCREMENTAL`. **Criterion 4** holds: it is a first answer, in part, to what
the source (Section 5) and Freeman et al. (Section 7) ask for, and I found
no earlier positive result for a strictly convex norm and `m >= 3`. Freeman
et al. even write that coordinate-wise generalised medians do "not work with
normalization constraints", so the conclusion is not one the literature took
for granted. It is not `KNOWN` for that reason. **Criterion 5** fails in
part, and the gain is small:

*   **The closest result** is Gershkov, Moldovanu and Shi (2020), Theorem 1
    with Theorem 5 and their remark on phantoms. All of part 1 but sign
    proportionality follows from it in a few lines (item 1). The rest of
    part 1 is also short: I found by hand that in *every* basis of the plane
    some interior default works. In the bounding box of the triangle either
    one vertex is a corner, `A = (0,0)`, `B = (1,s)`, `C = (t,1)`, and any
    interior `(x,y)` with `x > t`, `y > s` will do; or two opposite corners
    are vertices, `(0,0)` and `(1,1)`, with `C = (t,s)`, `s < t`, and any
    `s < y < x < t` will do. So the choice of the norm plays no role beyond
    the known axes.
*   **Coverage.** Fairness is shown for three and four projects only, and
    for four only with a symmetric norm. The question it answers in part,
    Q23, asks for every `m >= 3`.
*   **The mechanisms** hardly respond to the voters. With four projects and
    two or more supported ones, the outcome is the uniform division whatever
    the numbers of supporters, unless the supported projects are exactly the
    first two or the last two. In part 4, with `m = 5` and the projects
    numbered from 1: if `e_1` and `e_5` are supported, all goes to project
    1; if `e_2` and `e_3` are, half goes to project 1, which nobody
    supports, and nothing to project 3.

**The strongest reason for a higher grade** is that the impossibility of the
source is shown to rest on efficiency, at instances that the literature
discusses (`l_2`, three projects), where an explicit doubt is in print. It
does not carry the grade because the argument is the known one at `m = 3`,
and a modeller gains a status quo rule.

What would raise it: a fair mechanism for every `m`, or an impossibility for
`m >= 5`.

**The strongest reason to reject** that I considered is that unanimity is
too weak to mean anything, since the constant mechanism is already
strategy-proof, anonymous and sign proportional. It fails: unanimity rules
the constant out, and with weak group strategy-proofness in place of
strategy-proofness the source shows that unanimity alone gives dictatorship.

## Source checks

| Source | Text read by me | Record |
|---|---|---|
| Bai, Xu, Li (2027) | yes, in full (the copy in `notes/sources/`) | right; both quotations in `claim.md` are in Section 5 |
| Freeman, Pennock, Peters, Wortman Vaughan (2021) | arXiv:1905.00457v2, Sections 1, 6 and 7 in part | right; range respecting and proportional mechanisms are in Section 6, the question on `l_2` and `l_infinity` in Section 7 |
| Gershkov, Moldovanu, Shi (2020) | the linked version of 27 July 2020, Sections 1 to 3 and 6.1 in part | right; Theorem 1 and Theorem 5 are as named. The result does not use its footnote 20 (item 1) |
| Peters, van der Stel, Storcken (1993) | no, the publisher asks for a login | bibliographic data right by Crossref; content not checked |

Crossref confirms authors, title, venue and year of all four DOIs, and the
arXiv id and the linked PDF open. No `improved_to` is given, and none is
missing. Both `answered: part` are right. Every source that the result's
files cite has a record.

## Suggestions

1.  Say in `claim.md` that Freeman et al. (Section 1) write that
    coordinate-wise generalised medians do not work with normalisation
    constraints. It is the best motivation the claim has, and it is missing.
2.  "The sealed result `proportional_unanimous_l2_refutation` proves, for
    `l_2`, `n = 2` and `m = 3`": its sealed statement only denies the
    conjecture for all `m >= 3` and `n >= 2` at once. The case named is what
    its proof shows. "The proof of ..." would be exact.
3.  The proof of part 2 uses only that the norm does not change when the
    first two projects are swapped, or the last two (`axis4_flip_s`,
    `axis4_flip_t`). A part 2 under that condition covers more norms.
4.  A stronger claim: a fair mechanism, or an impossibility, for `l_2` and
    `m = 5`. The search in `evidence.md` covers coordinate-wise medians of
    two reports and one default in orthonormal bases only.
5.  `claim.md` could cite Bei et al., arXiv:2608.01228, Theorem 5.3, which
    has the impossibility for `l_2` independently and in an open text.

## Unverified sources

*   H. Peters, H. van der Stel and T. Storcken, Generalized median solutions, strategy-proofness and strictly convex norms, ZOR - Methods and Models of Operations Research 38 (1993), 19-53, https://doi.org/10.1007/BF01416005
    *   Known to me as Gershkov, Moldovanu and Shi quote it. If it treats
        locations in a convex subset of the plane, it contains part 1
        without sign proportionality outright. The grade would stay, since I
        already count that as known. Confidence without it: high.
*   H. Peters, H. van der Stel and T. Storcken, Range convexity, continuity, and strategy-proofness of voting schemes, ZOR - Methods and Models of Operations Research 38 (1993), 213-229, https://doi.org/10.1007/BF01414216
    *   By search summaries it characterises anonymous, unanimous
        strategy-proof schemes in the Euclidean plane. If it allows peaks
        restricted to a convex set, it contains the `l_2` case of part 1
        without sign proportionality. It could not contain the fairness of
        part 1 under that name, or parts 2 and 4 as far as I can tell.
        Confidence without it: high.

## Source records

```json
[
  {"authors": ["H. Peters", "H. van der Stel", "T. Storcken"],
   "title": "Range convexity, continuity, and strategy-proofness of voting schemes",
   "venue": "ZOR - Methods and Models of Operations Research 38, pages 213-229",
   "year": 1993, "doi": "10.1007/BF01414216", "arxiv": null,
   "links": ["https://doi.org/10.1007/BF01414216"],
   "read": "none",
   "note": "Not read by the Reviewer: the publisher's page asks for a login. It might characterise anonymous, unanimous and strategy-proof schemes on a convex subset of the Euclidean plane.",
   "uses": []}
]
```

SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
