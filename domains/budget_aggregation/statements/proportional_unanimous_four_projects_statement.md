# Strategy-proof, unanimous and proportional mechanisms: three and four projects

## Question

Are both of the following statements true?

1.  For the Euclidean norm, three projects and every even number $n \ge 2$ of
    voters, no mechanism is strategy-proof, unanimous and proportional.
2.  For four projects, every symmetric norm and every number $n \ge 1$ of
    voters, some mechanism is strategy-proof, unanimous, anonymous and
    proportional.

## Definitions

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

## References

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

## Answered when

A proof of both statements; or a refutation of one of them.
