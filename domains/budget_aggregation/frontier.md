Written by agents, not reviewed.

# Open questions on `budget_aggregation`

The sealed Setup is the model of X. Bai, G. Xu and W. Li, *Strategy-proofness,
Pareto efficiency, and sign proportionality in budget aggregation with
strictly convex norm-induced preferences: An impossibility result*, Games and
Economic Behavior 162 (2027) 104086,
https://doi.org/10.1016/j.geb.2026.104086 ([BXL27]), Section 2. There are
$n \ge 1$ voters and $m \ge 1$ projects. A division is a point of the simplex
$\Delta_m$. Voter $i$ has an ideal division $p_i$ and the disutility
$d(p_i, q) = \lVert p_i - q \rVert$ from the division $q$, for one norm that is
common to all voters and known to the designer. A mechanism is any function
from the profiles of reports to $\Delta_m$. Strategy-proofness is in dominant
strategies. The calibration proves the results of [BXL27] in this model: for
every strictly convex norm, $m \ge 3$ and $n \ge 2$, no mechanism is
strategy-proof, Pareto efficient and sign proportional (Theorem 1), and a
mechanism is unanimous and weakly group strategy-proof if and only if it is a
dictatorship (Proposition 1). Every norm is an instance of the Setup, the
$\ell_1$ norm of most of the literature among them. Four sources recur below.
[BBGPSS26] is X. Bei, F. Brandt, M. Greger, J. Peters, E. Segal-Halevi and W.
Suksompong, *Individual fairness in budget aggregation*, arXiv:2608.01228v1,
2026. [BGSS25] is F. Brandt, M. Greger, E. Segal-Halevi and W. Suksompong,
*Optimal budget aggregation with star-shaped preference domains*, Mathematics
of Operations Research (2025), https://doi.org/10.1287/moor.2024.0723 (read as
arXiv:2402.15904v3, whose numbering is used). [FPPV21] is R. Freeman, D. M.
Pennock, D. Peters and J. Wortman Vaughan, *Truthful aggregation of budget
proposals*, Journal of Economic Theory 193 (2021) 105234,
https://doi.org/10.1016/j.jet.2021.105234 (read as arXiv:1905.00457v2, whose
numbering is used). [BFSU24] is M. de Berg, R. Freeman, U. Schmidt-Kraepelin
and M. Utke, *Truthful budget aggregation: beyond moving-phantom mechanisms*,
WINE 2024 (read as arXiv:2405.20303v2).

## Distance to the mean that does not tend to the worst possible one

*   **Id.** `mean_distance_l1_many_projects`
*   **Question.** With the $\ell_1$ norm, is there a constant
    $\varepsilon > 0$ such that for every $n$ and $m$ some strategy-proof
    mechanism $A$ has
    $\lVert A(P) - \frac{1}{n} \sum_i p_i \rVert_1 \le 2 - \varepsilon$ at
    every profile $P$? A proof or a refutation answers it. I. Caragiannis, G.
    Christodoulou and N. Protopapas, *Truthful aggregation of budget
    proposals with proportionality guarantees*, Artificial Intelligence 335
    (2024) 104178, https://doi.org/10.1016/j.artint.2024.104178 ([CCP24], read
    as arXiv:2203.09971v1, whose numbering is used), Section 5, call it their
    most interesting open question.
*   **Lower bound.** On the worst-case distance: $1/2$ for every
    strategy-proof mechanism and every $m$ ([CCP24], Theorem 6), and
    $(m - 1)/m$ for even $n$ if the mechanism is also anonymous, neutral and
    continuous ([BFSU24], Theorem 2), which stays below $1$. For the
    independent markets and the piecewise uniform mechanism it is at least
    $2 - 8/m^{1/3}$ for $m \ge 8$ ([CCP24], Theorem 9).
*   **Upper bound.** $5/3$ for all $m \le 6$: R. Freeman and U.
    Schmidt-Kraepelin, *Project-fair and truthful mechanisms for budget
    aggregation*, AAAI 2024, 9704-9712,
    https://doi.org/10.1609/aaai.v38i9.28828 (read as arXiv:2309.02613v2),
    Corollary 10. For arbitrary $m$ no bound $2 - \varepsilon$ is known.
*   **Our claims.** none
*   **Beyond the Setup.** The mean of a profile and the worst-case
    $\ell_1$ distance of a mechanism to it.

## Weakening Pareto efficiency to unanimity, for strictly convex norms

*   **Id.** `sign_proportional_unanimous`
*   **Question.** For every strictly convex norm, $m \ge 3$ and $n \ge 2$, is
    there a mechanism that is strategy-proof, unanimous and sign
    proportional? A construction for all these environments, or one
    environment without such a mechanism, answers it. [BXL27], Section 5,
    suggest to weaken Pareto efficiency, and ask for strategy-proof
    mechanisms with strictly convex norms.
*   **Lower bound.** None: the answer is not a value. Such mechanisms exist
    for $m = 2$ with $\ell_p$ norms ([BBGPSS26], Theorem 4.6). Without
    unanimity the constant mechanism with the uniform division is enough. No
    source found has a mechanism for $m \ge 3$ with a strictly convex norm.
*   **Upper bound.** None: the answer is not a value. There is none if
    unanimity is strengthened to Pareto efficiency ([BXL27], Theorem 1) or
    strategy-proofness to weak group strategy-proofness ([BXL27],
    Corollary 3).
*   **Our claims.** none
*   **Beyond the Setup.** nothing

## Individual fair share and strategy-proofness for the sum norm

*   **Id.** `individual_fair_share_l1`
*   **Question.** With the $\ell_1$ norm, is there for every $n \ge 2$ and
    $m > n$ a strategy-proof mechanism with
    $\lVert p_i - A(P) \rVert_1 \le 2 - 2/n$ for every profile $P$ and every
    voter $i$? This is the notion IFS0 of [BBGPSS26], Section 4. A mechanism
    for every such $n$ and $m$, or one pair without a mechanism, answers it.
*   **Lower bound.** None: the answer is not a value. Such mechanisms exist
    for $n \ge m$, where the constant uniform division is one ([BBGPSS26],
    Corollary 3.12), and for $n = 2$ and $m = 3$ ([BBGPSS26], Theorem 4.7).
*   **Upper bound.** None: the answer is not a value. For $m > n$ there is
    none that is also anonymous, neutral and continuous, and no asynchronous
    moving-phantom rule is one ([BBGPSS26], Propositions 4.4 and 4.5).
*   **Our claims.** none
*   **Beyond the Setup.** nothing; the condition is a bound on `disutility`.

## Continuity of strategy-proof and unanimous mechanisms

*   **Id.** `strategyproof_unanimous_continuous`
*   **Question.** With the $\ell_2$ norm and $m \ge 3$, is every
    strategy-proof and unanimous mechanism continuous in the profile? A proof
    or a mechanism that is not continuous answers it. [BXL27], Section 5, call
    the space of strategy-proof mechanisms a compelling open question.
*   **Lower bound.** None: the answer is not a value. Proved on the whole
    Euclidean space of every finite dimension, where a strategy-proof
    mechanism is continuous if and only if its range is convex: J. Jia,
    *Strategyproof aggregation in Euclidean spaces: rigidity and median
    optimality*, arXiv:2609.19394v2, 2026, Theorem 7.1 (statement read, proof
    not checked).
*   **Upper bound.** None: the answer is not a value; no case in which it
    fails was found.
*   **Our claims.** none
*   **Beyond the Setup.** Continuity of a mechanism.

## Unanimous mechanisms that are not moving phantoms

*   **Id.** `unanimous_non_phantom_l1`
*   **Question.** With the $\ell_1$ norm, is there for every $n \ge 2$ and
    $m \ge 3$ a mechanism that is strategy-proof, unanimous, anonymous,
    neutral and continuous and is not a moving-phantom mechanism? A
    construction for all these $n$ and $m$, or a proof that there is none for
    some of them, answers it. [BFSU24], Section 4, pose it and say that they
    have no complete answer.
*   **Lower bound.** None: the answer is not a value. Such a mechanism exists
    for $n = 2$ and $m = 3$ ([BFSU24], Theorem 5). Without unanimity there is
    one for all $n$ and all $m \ge 3$ ([BFSU24], Theorem 4).
*   **Upper bound.** None: the answer is not a value. With $m = 2$ there is
    none ([FPPV21], Theorem 4.8).
*   **Our claims.** none
*   **Beyond the Setup.** Neutrality, continuity and moving-phantom
    mechanisms.

## Distance to the mean with four projects

*   **Id.** `mean_distance_l1_four_projects`
*   **Question.** With the $\ell_1$ norm and $m = 4$, what is the least $r$
    such that for every $n$ some strategy-proof mechanism $A$ has
    $\lVert A(P) - \frac{1}{n} \sum_i p_i \rVert_1 \le r$ at every profile
    $P$?
*   **Lower bound.** $1/2$: I. Caragiannis, G. Christodoulou and N.
    Protopapas, *Truthful aggregation of budget proposals with
    proportionality guarantees*, Artificial Intelligence 335 (2024) 104178,
    https://doi.org/10.1016/j.artint.2024.104178 (read as arXiv:2203.09971v1),
    Theorem 6. If the mechanism is also anonymous, neutral and continuous,
    $3/4$: [BFSU24], Theorem 2.
*   **Upper bound.** $1$: R. Freeman and U. Schmidt-Kraepelin, *Project-fair
    and truthful mechanisms for budget aggregation*, AAAI 2024, 9704-9712,
    https://doi.org/10.1609/aaai.v38i9.28828 (read as arXiv:2309.02613v2),
    Corollary 10, the Ladder mechanism. Their Section 7 says that a more
    global analysis may tighten it. For $m = 3$ the value is $2/3$ among
    anonymous, neutral and continuous mechanisms (the same corollary and
    [BFSU24], Theorem 2).
*   **Our claims.** none
*   **Beyond the Setup.** The mean of a profile and the worst-case
    $\ell_1$ distance of a mechanism to it.

## Voters with different strictly convex norms

*   **Id.** `voter_specific_norms`
*   **Question.** Let every voter $i$ have a separate strictly convex norm,
    known to the designer, and the disutility
    $\lVert p_i - q \rVert_{i}$. With $m \ge 3$ and $n \ge 2$, is there no
    mechanism that is strategy-proof, Pareto efficient and sign
    proportional? A proof for all such norms answers it, and so does one
    list of norms with such a mechanism.
*   **Lower bound.** None: the answer is not a value. Proved if all voters
    have the same strictly convex norm ([BXL27], Theorem 1). The remark after
    that theorem speaks of voters who each have "some" strictly convex
    norm-induced preferences, but the model and the proofs have a common norm
    (`domains/budget_aggregation/findings.md`).
*   **Upper bound.** None: the answer is not a value; no case in which it
    fails was found. [BBGPSS26], Section 3, let each voter have an $\ell_t$
    norm with a separate $t$, and prove fairness with Pareto efficiency
    there, without strategy-proofness (Corollary 3.10).
*   **Our claims.** none
*   **Beyond the Setup.** An environment with one norm for each voter.

## Sign proportionality for the maximum norm

*   **Id.** `sign_proportional_linf`
*   **Question.** With the $\ell_\infty$ norm, $m \ge 4$ and $n \ge 3$, is
    there no mechanism that is strategy-proof, Pareto efficient and sign
    proportional? A proof for all such $n$ and $m$, or such a mechanism for
    some of them, answers it. [BGSS25], Section 5.2, conjecture the
    incompatibility with "weak fairness conditions" for every $\ell_p$ norm
    with $1 \le p \le \infty$.
*   **Lower bound.** None: the answer is not a value. Proved with
    proportionality in place of sign proportionality ([BGSS25], Theorem 2).
    Proved for $m = 3$ by [BBGPSS26], Theorem 4.3, on the $\ell_1$ norm, since
    for $m = 3$ the $\ell_1$ distance is twice the $\ell_\infty$ distance
    ([BGSS25], Remark 2). Single-minded positive share is the same condition
    as sign proportionality for both norms, by [BGSS25], Observation 3, and
    the proof of its Proposition 4.
*   **Upper bound.** None: the answer is not a value; no case in which it
    fails was found.
*   **Our claims.** none
*   **Beyond the Setup.** The $\ell_\infty$ norm, as `IsLp` has real
    exponents.

## Anonymous efficient mechanisms with three projects

*   **Id.** `anonymous_efficient_three_projects`
*   **Question.** With the $\ell_2$ norm, $m = 3$ and odd $n \ge 3$, is every
    mechanism that is strategy-proof, Pareto efficient and anonymous the
    coordinate-wise median in some fixed orthonormal basis of the plane of
    the simplex? A proof or another such mechanism answers it. This is the
    theorem of Peters, van der Stel and Storcken below, on the simplex
    instead of the plane.
*   **Lower bound.** None: the answer is not a value. Proved on the whole
    Euclidean plane: H. Peters, H. van der Stel and T. Storcken, *Pareto
    optimality, anonymity, and strategy-proofness in location problems*,
    International Journal of Game Theory 21 (1992), 221-235,
    https://doi.org/10.1007/bf01258276 (not read), as quoted by J. Jia,
    arXiv:2609.19394v2, Section 1.
*   **Upper bound.** None: the answer is not a value. Without anonymity there
    are other mechanisms on the plane, for every strictly convex norm: H. van
    der Stel, *Strategy-proofness, Pareto optimality and strictly convex
    norms*, Mathematical Social Sciences 39 (2000), 277-301,
    https://doi.org/10.1016/S0165-4896(99)00031-1 (not read), as quoted by its
    review zbMATH 1452732.
*   **Our claims.** none
*   **Beyond the Setup.** Coordinate-wise medians in an orthonormal basis.

## Strategy-proof, unanimous and proportional mechanisms: three and four projects

*   **Id.** `proportional_unanimous_four_projects`
*   **Question.** Are both of the following statements true?

    1.  For the Euclidean norm, three projects and every even number $n \ge 2$ of
        voters, no mechanism is strategy-proof, unanimous and proportional.
    2.  For four projects, every symmetric norm and every number $n \ge 1$ of
        voters, some mechanism is strategy-proof, unanimous, anonymous and
        proportional.

    Answered when:

    A proof of both statements; or a refutation of one of them.

    Definitions, as the owner gives them:

    A division is a vector $p = (p_1, \dots, p_m)$ of nonnegative numbers with
    $p_1 + \dots + p_m = 1$, where $m$ is the number of projects; the set of
    divisions is $\Delta_m$. There are $n$ voters, and voter $i$ has an ideal
    division $p_i$. One norm is common to all voters: a norm on the space of the
    vectors in $\mathbb{R}^m$ whose entries sum to zero. The disutility of a voter
    with the ideal division $p$ from a division $q$ is $\lVert p - q \rVert$. The
    norm is symmetric if $\lVert v \rVert$ does not change when the entries of $v$
    are permuted, as it does not for any $\ell_p$ norm.

    A mechanism is any function $A$ from the profiles
    $P = (p_1, \dots, p_n) \in \Delta_m^n$ to $\Delta_m$. It may depend on $n$, on
    $m$ and on the norm. It is deterministic, and it is not assumed to be
    continuous, anonymous or neutral.

    *   Strategy-proof: for every profile $P$, every voter $i$ and every division
        $r$, $\lVert p_i - A(P) \rVert \le \lVert p_i - A(r, P_{-i}) \rVert$,
        where $(r, P_{-i})$ is the profile in which voter $i$ reports $r$ and
        everybody else as in $P$.
    *   Unanimous: $A(p, \dots, p) = p$ for every division $p$.
    *   Anonymous: $A(P)$ does not change when the reports in $P$ are permuted
        among the voters.
    *   Proportional: at every profile in which every report is a unit vector
        $e_k$, every project $k$ receives the share of the voters who report
        $e_k$, that is $A(P)_k = \lvert \{i : p_i = e_k\} \rvert / n$.

    These are the definitions of the sealed Setup of `budget_aggregation`. The
    definition of a symmetric norm is the one of the claim
    `unanimity_restores_possibility`, there called `ProjectSymmetric`.

    References, as the owner gives them:

    *   X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
        proportionality in budget aggregation with strictly convex norm-induced
        preferences: An impossibility result*, Games and Economic Behavior 162
        (2027) 104086, https://doi.org/10.1016/j.geb.2026.104086: the model. For
        every strictly convex norm, $m \ge 3$ and $n \ge 2$, no mechanism is
        strategy-proof, Pareto efficient and proportional (Corollary 1).
    *   R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, *Truthful
        aggregation of budget proposals*, Journal of Economic Theory 193 (2021)
        105234, https://arxiv.org/abs/1905.00457v2: for the $\ell_1$ norm there is
        a strategy-proof, unanimous, anonymous and proportional mechanism for all
        $n$ and $m$. Section 7 leaves open what strategy-proof mechanisms there
        are for the $\ell_2$ and the $\ell_\infty$ norm.
    *   Results of this repository. `proportional_unanimous_l2_refutation` proves
        that for the Euclidean norm, two voters and three projects there is no
        such mechanism; its Lean theorem says only that there are such numbers of
        voters and projects. `proportional_unanimous_l2_every_size_refutation`
        proves that for the Euclidean norm, two voters and four projects there is
        one; its Lean theorem says only that there is one for some numbers of
        voters and projects. `unanimity_restores_possibility` has a weaker form
        of part 2, with sign proportionality in place of proportionality.

    Asked by the owner in a statement file; no survey listed this question.
*   **Lower bound.** None: the question asks for no value.
*   **Upper bound.** None: the question asks for no value.
*   **Our claims.** none
*   **Beyond the Setup.** Not assessed: the question comes from a statement file, and its challenge says what it adds to the Setup.

## Proposals

*   A voter-specific norm in `Environment`, which `voter_specific_norms`
    needs. No candidate has been developed yet.
*   The mean of a profile and a mechanism's worst-case distance to it, shared
    by `mean_distance_l1_many_projects` and `mean_distance_l1_four_projects`.
