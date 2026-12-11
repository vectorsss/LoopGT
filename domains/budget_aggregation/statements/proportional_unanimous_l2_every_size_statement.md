# No strategy-proof, unanimous and proportional mechanism for the Euclidean norm, for any number of voters and projects

## Question

Is it true that, for the Euclidean norm, for every number of voters
$n \ge 2$ and every number of projects $m \ge 3$, no mechanism is
strategy-proof, unanimous and proportional?

## Definitions

A division is a vector $p = (p_1, \dots, p_m)$ of nonnegative numbers with
$p_1 + \dots + p_m = 1$; the set of divisions is $\Delta_m$. There are $n$
voters, and voter $i$ has an ideal division $p_i$. The disutility of a voter
with the ideal division $p$ from a division $q$ is the Euclidean distance
$\lVert p - q \rVert_2$.

A mechanism is any function $A$ from the profiles
$P = (p_1, \dots, p_n) \in \Delta_m^n$ to $\Delta_m$. It is deterministic, and
it is not assumed to be continuous, anonymous or neutral.

*   Strategy-proof: for every profile $P$, every voter $i$ and every division
    $r$, $\lVert p_i - A(P) \rVert_2 \le \lVert p_i - A(r, P_{-i})
    \rVert_2$, where $(r, P_{-i})$ is the profile in which voter $i$ reports
    $r$ and everybody else as in $P$.
*   Unanimous: $A(p, \dots, p) = p$ for every division $p$.
*   Proportional: at every profile in which every report is a unit vector
    $e_k$, every project $k$ receives the share of the voters who report
    $e_k$, that is $A(P)_k = \lvert \{i : p_i = e_k\} \rvert / n$.

These are the definitions of the sealed Setup of `budget_aggregation`, for
the $\ell_2$ norm.

## References

*   X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
    proportionality in budget aggregation with strictly convex norm-induced
    preferences: An impossibility result*, Games and Economic Behavior 162
    (2027) 104086, https://doi.org/10.1016/j.geb.2026.104086: the model. For
    every strictly convex norm, $m \ge 3$ and $n \ge 2$, no mechanism is
    strategy-proof, Pareto efficient and proportional (Corollary 1).
*   R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, *Truthful
    aggregation of budget proposals*, Journal of Economic Theory 193 (2021)
    105234, https://arxiv.org/abs/1905.00457v2: for the $\ell_1$ norm such
    mechanisms exist for all $n$ and $m$.
*   The result `proportional_unanimous_l2_refutation` of this repository:
    for the Euclidean norm, two voters and three projects, there is no such
    mechanism. Its Lean theorem says only that there are such numbers $n$ and
    $m$.

## Answered when

A proof that there is no such mechanism for any $n \ge 2$ and any $m \ge 3$;
or a refutation: numbers $n \ge 2$ and $m \ge 3$ for which such a mechanism
exists.
