Written by agents and reviewed by an agent, not by a person.

# Open questions on `pollution_shapley`

The sealed Setup is the model of Section 5 of Petrosjan and Zaccour,
*Time-consistent Shapley value allocation of pollution cost reduction*,
Journal of Economic Dynamics and Control 27(3) (2003) 381-398,
https://doi.org/10.1016/S0165-1889(01)00053-7 ([PZ03]), for any number
$n \ge 1$ of players. Player $i$ emits $e_{i}(\tau) \in [0, \bar{e}_{i}]$
along a measurable path, the pollution stock obeys
$\dot{S} = \sum_{j} e_{j} - \delta S$, and player $i$ bears the discounted cost
$\int_{t}^{\infty} e^{-\rho (\tau - t)} (\frac{\gamma}{2} (e_{i} - \bar{e}_{i})^{2} + \pi S) d\tau$
in the subgame $\Gamma(S, t)$, with $\rho, \delta, \gamma, \pi > 0$ common to
all players, $\bar{e}_{i} \ge 0$ and $S^{0} \ge 0$. The noncooperative
benchmark is a feedback Nash equilibrium in strategies constant in the stock
(`IsConstantFNE`). A coalition $K$ minimises the total cost of its members
while the players outside it emit their Nash emissions, which gives the
characteristic function $v(K, S, t)$ (`charFun`). The cooperative solution is
the Shapley value $\varphi_{i}$, allocated over time by the imputation
distribution procedure (IDP) $\beta_{i} = \rho \varphi_{i} - \dot{\varphi}_{i}$
along the cooperative stock $S^{I}(t)$ ([PZ03], (4)). The calibration proves
(6) to (8) and (10) to (15) of [PZ03] under the condition
`InteriorEmissions`, $\bar{e}_{i} \ge n \pi / (\gamma (\rho + \delta))$ for
every $i$, under which no emission bound binds; Proposition 1, the time
consistency of the IDP, for every valid game; and Proposition 2, the
convexity of $\Gamma(S, t)$ for costs, under the interior condition for every
$n$. Its lemma `isConstantFNE_iff` shows that for every valid game the
constant feedback Nash equilibrium exists and is unique. Not listed as open:
under the interior condition $v(K, S, t)$ depends on $K$ only through $|K|$,
so for every $n$ the Shapley value is $v(I, S, t)/n$ and the IDP is
$\pi S^{I}(t) + n^{2} \pi^{2} / (2 \gamma (\rho + \delta)^{2})$, which are (22)
and (25) of Iljina and Kozlovskaya (2010, cited below) for the partition of
the players into one coalition. Also not listed: for every valid game, at the
constant equilibrium, our claims give the Shapley value and its side payments
(`shapley_side_payments`), its difference from the Shapley value on the von
Neumann-Morgenstern characteristic function (`minimax_shapley_shift`) and the
price of anarchy $n^{2}/(2n - 1)$ (`price_of_anarchy`).

## Convexity of the cooperative game when an emission bound binds

*   **Id.** `convex_game_binding_emissions`
*   **Question.** For the valid games of the Setup in which
    `InteriorEmissions` fails, so that the bound $e_{i} \ge 0$ binds in the
    optimum of some coalition and $v(K, S, t)$ no longer depends on $K$ only
    through $|K|$: is $\Gamma(S, t)$, built on the unique constant feedback
    Nash equilibrium, convex for costs, that is
    $v(K \cup M) + v(K \cap M) \le v(K) + v(M)$ for all coalitions $K$ and $M$
    (`IsConvexGame`), for every $S, t \ge 0$? If it is, the Shapley value lies
    in the core of every $\Gamma(S, t)$, as [PZ03], Section 5.6, concludes
    from Proposition 2 by citing Shapley (1972).
*   **Lower bound.** Convex under the interior condition: [PZ03],
    Proposition 2, (18), stated after Section 5.5 restricts to three players;
    the proof in the Appendix argues for any $n$ (`findings.md`; calibration
    target `convexGame`, stated for every $n$). For games in which a bound
    binds, none known.
*   **Upper bound.** None known: no game of the model in which convexity
    fails has been found. Searches for the papers that cite [PZ03], by
    convexity, core, corner solutions, binding emission constraints and
    asymmetric players, found no treatment of the binding case. The
    follow-ups read in full, Iljina and Kozlovskaya (2010) and Yeung,
    Petrosyan, Zhuk and Iljina (2010), both cited below, use the first-order
    formulas of [PZ03], which hold only under the interior condition.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: `charFun`, `IsConvexGame` and the
    calibration lemma `isConstantFNE_iff` cover it.

## Proposals

*   Shared definitions for the closed forms of the model. The Nash emissions
    (`nashEmissions`) and the closed form of the characteristic function in
    every valid game (`charFun_eq`) live in `Lemmas/`, which a challenge, its
    calibration and a claim's statement cannot import; only the proofs of
    the claims do. The calibrations of `stock_dependent_feedback_equilibria`
    and `irrational_behavior_proof` restate the Nash emissions by hand as
    explicit constants, and the statements of the draft challenge
    `convex_game_binding_emissions` and of the sealed challenge
    `irrational_behavior_proof` quantify over every `IsConstantFNE` instead
    of naming the equilibrium. A definition of the Nash emissions and of the
    coalitions' optimal emissions, cut off at zero, in a file that
    statements may import would serve all of them.
