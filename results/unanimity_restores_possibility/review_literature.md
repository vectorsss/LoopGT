# Literature search of the Reviewer: unanimity_restores_possibility

Run `20261211T151153Z-reviewer-claude-code-b21c`, 2026-12-11. Written after
reading `claim.md`, the claim unit, the sealed Setup, the Core and the rubric
only: no evidence, proof, earlier review, notes or `frontier.md` yet. The file
replaces the search of an earlier round, which was not read first.

## What was searched

Web searches, by the mathematical statement as well as by the application's
words: strategy-proof and unanimous budget aggregation with `l_2`, `l_p` or
Euclidean disutility; follow-ups of Bai, Xu and Li (GEB 2027); strategy-proof
rules on compact or convex ranges in Euclidean space; generalised medians under
a budget or simplex constraint and the intersection property; constrained
facility location; strategy-proof aggregation of probability distributions;
range convexity and continuity of voting schemes; "leave a default only by
unanimous consent" rules; papers of late 2026.

Texts opened: Bai, Xu and Li (the PDF in `notes/sources`; Sections 2 and 5 and
the statements of the results); Barberà, Massó and Serizawa (preprint at
ddd.uab.cat; Sections 2 to 4); Gershkov, Moldovanu and Shi (working paper
tecipa-644; introduction and Theorem 1); Bei et al. (arXiv:2608.01228;
Corollary 3.12, the `l_2` section, future directions); Jia
(arXiv:2609.19394; introduction and conclusion); Serizawa and Weymark (GEB
2025, abstract and introduction); Chen and Wang (arXiv:2609.26302, abstract
and introduction).

## What was found

1.  **S. Barberà, J. Massó and S. Serizawa, GEB 25 (1998) 272-291** is the
    closest. Theorem 3.1: on multidimensional single-peaked preferences with
    tops in a compact full-dimensional set, the strategy-proof unanimous
    functions are the generalised medians with the intersection property.
    Section 4, Example 2: on `{z >= 0, sum x_k z_k <= X}` the voting by quota
    `n`, the coordinate-wise minimum, keeps the outcome feasible in every
    dimension. Text after Example 3: leave a box inside any convex set only by
    unanimous agreement; "we leave it for the reader to check". These are the
    mechanisms of the claim, up to the choice of axes and default.
    It does not mention sign proportionality, nor a fixed norm, nor axes that
    are not those of the set.
2.  **A. Gershkov, B. Moldovanu and X. Shi, JET 2020**, Theorem 1: a marginal
    median is strategy-proof exactly in a basis in which the norm is
    orthant-monotonic. Every normed plane has such a basis. This is the
    incentive half of every part.
3.  **H. Peters, H. van der Stel and T. Storcken, ZOR 38 (1993) 213-229**, on
    range convexity and continuity of strategy-proof rules in the plane.
    Springer, not read; known through items 2 and 4.
4.  **J. Jia, arXiv:2609.19394 (2026)**: anonymous, unanimous,
    translation-equivariant strategy-proof rules on all of `R^d` with
    Euclidean distance are coordinate-wise order statistics in one orthonormal
    frame. Also: continuity is equivalent to a convex range in every
    dimension. The outcome space is `R^d`, with no feasibility constraint.
5.  **S. Chen and P. Wang, arXiv:2609.26302 (2026)**: on the *boundary* of a
    strictly convex body unanimity and strategy-proofness force a dictator;
    with the interior, weighted averages do not. Linear support preferences,
    not distances: no overlap.
6.  **X. Bei et al., arXiv:2608.01228 (2026)**: the `l_2` impossibility with
    Pareto efficiency; Corollary 3.12, the constant uniform rule. Its future
    directions do not ask for unanimous mechanisms.
7.  **L. Zhou (1991)** and successors: with *all* quadratic preferences on a
    convex set every strategy-proof rule of range dimension two or more is
    dictatorial. No contradiction: one fixed norm is a far smaller domain.
8.  Constrained facility location (Sui and Boutilier, AAMAS 2015; Kyropoulou,
    Ventre and Zhang, SAGT 2019; Tang, Yu and Zhao, EC 2020): from titles,
    abstracts and search summaries only. Nothing on a simplex with unanimity
    and positive shares.

No paper was found that states a strategy-proof, unanimous and sign
proportional budget mechanism for a strictly convex norm, or answers the
question of Section 5 of Bai, Xu and Li. Nothing was found that cites it.

## The strongest baseline, and what is left

*   For `m = 3`, items 1 and 2 give a strategy-proof, unanimous and anonymous
    mechanism at once: the median of the reports and `n - 1` copies of any
    default, in an orthant-monotonic basis. What part 1 adds is a default and a
    basis for which the supported projects get positive shares.
*   For `m >= 4` feasibility is not automatic, and item 1 asserts it without a
    proof. It is nevertheless short once the axes are chosen. I derived both
    cases by hand before reading the proof:
    *   Part 4, axes `y_k = k p_k - (p_0 + ... + p_(k-1))`, default the first
        unit division. That division has the least value of every coordinate
        with `k >= 1`, so the mechanism is the coordinate-wise *minimum*. With
        `S_k = p_0 + ... + p_(k-1)` one has `S_k = (k S_(k+1) - y_k)/(k+1)`, so
        by induction from the top the outcome has `S_k >= S_k^i` for every
        voter `i`, and `p_k = (S_(k+1) + y_k)/(k+1) >= p_k^i >= 0` for a voter
        `i` who attains the minimum of `y_k`. This is Example 2 of item 1 in
        orthogonal coordinates.
    *   Part 2, axes `p_0 - p_1`, `p_2 - p_3` and `p_0 + p_1 - p_2 - p_3`,
        default uniform. Feasibility is two inequalities, each inherited from
        one voter, and the norm is even in each coordinate because the
        permutations and `-1` generate the reflections.
*   So the argument is standard in kind and short, while its conclusion, that
    the impossibility of Bai, Xu and Li needs Pareto efficiency and not only
    unanimity, is stated in no source found, and their Section 5 asks for
    mechanisms of this sort.
