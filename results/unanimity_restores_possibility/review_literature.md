# Independent literature search: `unanimity_restores_possibility`

Written by the Reviewer after reading `claim.md` and the claim unit only,
before `evidence.md`, `sources.json`, `review_refutation.md`, the proof or
the frontier of the domain.

## What was searched

Web search, arXiv listing, Crossref and OpenAlex, by the mathematical
statement as well as by the budget vocabulary: strategy-proof + unanimous +
anonymous rules for norm or Euclidean preferences; peaks in a simplex,
triangle, polytope or convex compact set; coordinate-wise medians that stay
in a convex set; `l_2` and general norms in budget aggregation and
portioning; follow-ups of the source paper; belief aggregation and
probability pooling; facility location in normed spaces.

How far each text was read is stated with it. Search summaries are marked
as such.

## Follow-ups of the source

The DOI 10.1016/j.geb.2026.104086 is in Crossref (created 2026-11-21) with
no citations counted. I found no preprint, no open copy and no follow-up. I
could not read the paper itself: the publisher's page gave no text.

## Closest results found

1.  **Gershkov, Moldovanu, Shi, "Monotonic norms and orthogonal issues in
    multidimensional voting", JET 189 (2020) 105103.** Read: Theorems 1, 2,
    3 and 5, Corollary 1 and the remark on phantoms, in the working paper
    (tecipa-644). Theorem 1: coordinate-wise medians are strategy-proof
    exactly in a basis in which the norm is orthant-monotonic. Theorem 2:
    in every normed space there are at least two Auerbach bases; in the
    plane an Auerbach basis is enough (Section 6.1). They say that the
    results extend to generalised medians with fixed phantom peaks. Outcome
    and peaks range over all of `R^d`; a constraint set does not occur.
2.  **Peters, van der Stel, Storcken, "Generalized median solutions,
    strategy-proofness and strictly convex norms", ZOR 38 (1993) 19-53.**
    Not read; known as quoted by 1 (its Theorem 5): strictly convex norm on
    `R^2`, odd `n`: anonymous, Pareto optimal and strategy-proof exactly
    for coordinate-wise medians in a basis of two mutually Birkhoff-James
    orthogonal vectors. So planar medians lie in the convex hull of the
    peaks, which in a triangle is feasibility for free.
3.  **Jia, "Strategyproof aggregation in Euclidean spaces: rigidity and
    median optimality", arXiv 2609.19394 (v2, Nov 2026).** Read: Section 1
    and parts of Section 4. Euclidean norm, peaks in all of `R^d`. Its
    proof of Theorem 4.1 uses that a closed convex set closed under
    coordinate-wise medians of three points has only facet normals with at
    most two nonzero coordinates. It has no result for peaks restricted to
    a simplex.
4.  **Bei, Brandt, Greger, Peters, Segal-Halevi, Suksompong, "Individual
    fairness in budget aggregation", arXiv 2608.01228 (Aug 2026).** Read:
    Table 1, Sections 5 and 6, the statements of Appendix C. Theorem 5.3:
    for `l_2`, `n >= 2`, `m >= 3`, no rule is strategy-proof, Pareto
    efficient and satisfies single-minded positive share; for `n = 2` the
    strategy-proof and efficient rules are the dictatorships. This is the
    `l_2` case of the impossibility that the claim takes as its baseline
    (Corollary 4 of the source as `claim.md` reports it), from an earlier,
    open text. It does not consider unanimity in place of efficiency and
    has no positive result for `l_2`.
5.  **Freeman, Pennock, Peters, Wortman Vaughan (JET 2021)** and the
    moving-phantom literature (arXiv 2405.20303, 2309.02613, 2602.23027):
    `l_1` only. **Brandt, Greger, Segal-Halevi, Suksompong**, arXiv
    2402.15904: impossibilities for `l_1`, `l_infinity`, no positive result
    for other norms. Abstracts and search summaries only.
6.  **Range results on Euclidean spaces**: Peters, van der Stel, Storcken,
    "Range convexity, continuity, and strategy-proofness of voting
    schemes", ZOR 38 (1993) 213-229; Peremans, Peters, van der Stel,
    Storcken (1997); Bordes, Laffond, Le Breton, SERIEs 2 (2011) 469-483.
    Not read (search summaries, bibliographic pages). They restrict the
    range while peaks stay anywhere, as far as I can tell, which is a
    different domain.
7.  **Chen, Wang, "Strategy-proof choice on strictly convex frontiers",
    arXiv 2609.26302.** Abstract: dictatorship under unanimity on the
    *boundary* of a strictly convex body. Not about a simplex.

I found no text that states the claim, or any part of parts 1 to 4 for a
strictly convex norm on the simplex.

## Baseline I will grade against

Not the source's impossibility, but result 1 together with the planar hull
property in 2. From them alone, for `m = 3`:

*   take an Auerbach basis of the plane (exists for every norm);
*   take the coordinate-wise median, in that basis, of the `n` peaks and
    `n - 1` copies of a default division `c`.

It is strategy-proof by 1, anonymous and unanimous by construction. The
outcome is a division, because the coordinate-wise median of an odd number
of points of the plane lies in their convex hull: for a linear function
`a x + b y` a strict majority is at least the median in the term `a x`, a
strict majority in the term `b y`, and the two share a point. So everything
of part 1 except sign proportionality is immediate from known results. What
is left is the choice of `c` (and single-minded positive share, which sign
proportionality implies, since `||e_j - q|| <= (1 - q_j) max_k
||e_j - e_k||`). To be checked in the review: whether that choice is also a
short argument.

## Open after this search

*   Whether the source itself contains a positive result or a remark that
    gives a part of the claim. I could not read it.
*   Whether the 1993 papers of Peters, van der Stel and Storcken treat peaks
    in a convex subset of the plane. I could not read them.

## Postscript, added after step 3

What stands above was written first and is unchanged. Four texts were opened
afterwards:

*   The source (a copy is in `notes/sources/`): read in full. It has no
    positive result for `m >= 3`. Section 5 asks for strategy-proof
    mechanisms and advises to weaken Pareto efficiency; the weakenings it
    names are quantitative, not unanimity. Its footnote 1 and Table 1 say
    that result 4 above is independent of it.
*   Freeman, Pennock, Peters, Wortman Vaughan, arXiv 1905.00457v2, Sections
    1, 6 and 7 in part: Section 7 asks whether strategy-proof mechanisms
    exist for the `l_2` or the `l_infinity` distance. Section 1 says that a
    generalised median in each coordinate "does not work with normalization
    constraints".
*   Gershkov, Moldovanu, Shi, the version of 27 July 2020, footnote 20: the
    marginal median is Pareto optimal, that is, in the convex hull of the
    peaks, for `d = 2`. So the hull property used above is in print there.
*   Bei et al., arXiv 2608.01228, Theorem 4.6: for `m = 2` all properties
    hold together. It does not touch `m >= 3`.
