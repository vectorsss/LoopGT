# Literature search of the Reviewer

Run `20261211T145400Z-reviewer-claude-code-c4c2`. Written after reading `claim.md`, the claim unit
and the sealed Setup only, before the Researcher's evidence, the proof, the earlier review and
`domains/budget_aggregation/frontier.md`. It replaces the search of the earlier round.

## What was searched

Web searches for: the source [BXL27] and its follow-ups; budget aggregation and portioning with
`l_2`, `l_p` or norm-induced preferences; strategy-proofness with unanimity on a simplex, a triangle
or a compact convex set; generalised medians under feasibility constraints; medians in rotated or
Birkhoff-James orthogonal axes; constrained facility location; aggregation of probability vectors;
polyhedra closed under medians. Texts opened: those marked "read" below, as far as they bear on
the claim.

## Closest results, strongest first

1.  **S. Barberà, J. Massó and S. Serizawa, "Strategy-proof voting on compact ranges", Games and
    Economic Behavior 25 (1998) 272-291.** Read: the authors' final preprint,
    https://ddd.uab.cat/pub/artpub/1998/142827/gamecobeh_a1998v25n2p272iENG.pdf.
    The closest text for the *method and for feasibility*, which is what the claim has to prove.
    *   Outcomes form a full-dimensional compact set `Z` of `R^d`, and ideal points lie in `Z`, so
        that unanimity is kept: the situation of the claim, with `d = m - 1`. Preferences are
        multidimensional single-peaked in fixed axes. A norm that is strictly monotone in each
        orthant of these axes (strictly convex and orthant-monotonic) induces such preferences.
    *   Theorem 3.1 and Proposition 1: a generalised median scheme is strategy-proof there, and it
        maps into `Z` exactly if it has the *intersection property*.
    *   Section 4, Example 2: on a "triangular" set `{z >= 0, sum x_k z_k <= X}`, that is the budget
        simplex with one project as slack, anonymous unanimous schemes exist in every dimension, for
        example the coordinate-wise minimum. The authors avoid the word "budget set" on purpose.
        (Its axes are the shares of the other projects. The `l_2` norm on differences of divisions
        is not orthant-monotonic in them, so this does not give part 4.)
    *   Section 4, after Example 3: the rule "a generalised median inside a box, and unanimous
        agreement in a coordinate needed to leave the box" is said to be a strategy-proof rule onto
        `Z` for *any convex set* `Z`, in any dimension, "for the reader to check". With a box that
        shrinks to a point this is the coordinate-wise median with `n - 1` copies of a default
        point. So a published text asserts, without proof, unanimous anonymous strategy-proof rules
        on every convex set, the simplex included. In the plane the assertion is right. **From
        dimension 3 on it is false as printed**, by my own check: for two voters at `(1, .1, 1)` and
        `(.1, 1, 1)` and a small box at the origin the rule gives about `(.1, .1, 1)`, outside the
        hull of the box and the two points; and on the simplex with `m = 4, 5, 6`, with the uniform
        division as default, it gives negative shares in random orthonormal axes and in Helmert
        axes. So it gives parts 1 and 4 for `m <= 3` without fairness, and for `m >= 4` only the
        idea: that the axes of parts 2 and 4 stay in the simplex needs a proof.
2.  **A. Gershkov, B. Moldovanu and X. Shi, "Monotonic norms and orthogonal issues in
    multidimensional voting", JET 189 (2020) 105103.** Read: the authors' version,
    https://pluto.mscc.huji.ac.il/~alexg/pdf/monotonic10.pdf. Theorem 1: coordinate-wise medians, also
    with phantoms, are strategy-proof exactly in a basis in which the norm is orthant-monotonic. In
    the plane every norm has such a basis (Birkhoff-James). Outcome space `R^d`. This is the
    incentive half of every part.
3.  **X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W. Suksompong, "Individual
    fairness in budget aggregation", arXiv:2608.01228.** Read: Sections 1, 3 to 6. Theorem 5.3: no
    strategy-proof Pareto efficient rule with single-minded positive share for `l_2`, `m >= 3`,
    `n >= 2`. Corollary 3.12: the constant uniform division is strategy-proof and fair in a strong
    sense. So fairness without unanimity is trivial: the constant uniform rule has every property
    of a "fair" mechanism of the claim but unanimity. No rule for `l_2` that is strategy-proof and
    unanimous is given.
4.  **R. Freeman, D. Pennock, D. Peters and J. Wortman Vaughan, "Truthful aggregation of budget
    proposals", JET 193 (2021) 105234.** Read: https://www.jennwv.com/papers/budgetagg-journal.pdf,
    Sections 1, 6 and the conclusion. Part 3 for `p = 1`. The conclusion also *poses the question*
    "whether there exist incentive-compatible aggregation mechanisms when we define preferences with
    respect to the l_2 or the l_infinity distance". A second source for the motivation.
5.  **The source [BXL27], Section 5**, as the claim quotes it, proposes the question. I found no
    follow-up of it, and no other text that mentions sign proportionality.
6.  **H. Peters, H. van der Stel and T. Storcken (IJGT 1992; "Generalized median solutions,
    strategy-proofness and strictly convex norms", 1993), K. Kim and F. Roush (MSS 1984), H. van der
    Stel (MSS 2000).** Known from texts that quote them. Planar norms, whole plane.
7.  **J. Jia, arXiv:2609.19394 (2026).** Read: introduction and related work. Whole space `R^d`.
    Rigidity of coordinate-wise rules; supports that nothing else was known beyond medians.
8.  **S. Chen and P. Wang, arXiv:2609.26302 (2026).** Read: introduction and Theorem 1. Outcomes on
    a strictly convex *boundary*: dictatorship. Not the simplex.
9.  **S. Barberà, J. Massó and A. Neme, "Voting under constraints", JET 76 (1997) 298-321.** Abstract
    only. The intersection property for finite sets of alternatives.
10. **X. Sui and C. Boutilier, AAMAS 2015.** Searched for constraints: finitely many feasible
    places, approximate strategy-proofness. No bearing.

## The standard argument

*   Strategy-proofness is item 2. Feasibility is a closure property: a polyhedron given by
    inequalities in at most two variables each is closed under coordinate-wise medians, and one whose
    inequalities each bound one variable from above by a nonnegative combination of the others is
    closed under coordinate-wise maxima.
*   Parts 1 and 2: every polygon is of the first kind, and so is the simplex with `m = 4` in the axes
    `x1 - x2`, `x3 - x4`, `x1 + x2 - x3 - x4`. Part 4: the simplex in Helmert axes is of the second.
*   What no text has, as far as I found: sign proportionality of such a rule, that is the choice of
    the default in part 1 for every norm; the axes of parts 2 and 4.

## Baseline that I take

Items 1 and 2 together: strategy-proof, unanimous, anonymous rules on every planar convex set for
every norm, so part 1 without sign proportionality; a construction, asserted too generally, for
higher dimension. New over this: sign proportionality (part 1), feasibility and fairness at `m = 4`
(part 2), feasibility for every `m` with `l_2` (part 4).

## Added after step 3

*   The DOI of item 1 is 10.1006/game.1997.0643 (Crossref). Nothing in the result cites item 1.
*   An exact form of the counterexample in item 1 is in `review.md`.
