Written by agents, not reviewed.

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
$\pi S^{I}(t) + n^{2} \pi^{2} / (2 \gamma (\rho + \delta)^{2})$. Both are (22)
and (25) of Iljina and Kozlovskaya (2010, cited below) for the partition of
the players into one coalition.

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
    fails has been found. Searches for follow-ups of [PZ03] by convexity,
    core, corner solutions, binding emission constraints and asymmetric
    players found no treatment of the binding case; the follow-up read in
    full, Iljina and Kozlovskaya (2010, below), uses the first-order formulas
    of [PZ03], which hold only under the interior condition.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: `charFun`, `IsConvexGame` and the
    calibration lemma `isConstantFNE_iff` cover it.

## Yeung's irrational-behavior-proof condition

*   **Id.** `irrational_behavior_proof`
*   **Question.** Yeung's condition, in the form for costs of Iljina and
    Kozlovskaya (2010, below), (26): for every player $i$ and every
    $t \ge 0$,
    $F_{i}(S^{0}, 0) \ge \int_{0}^{t} e^{-\rho \tau} \beta_{i}(\tau) d\tau + e^{-\rho t} F_{i}(S^{I}(t), t)$,
    where $F_{i}$ is the cost-to-go of player $i$ at the Nash equilibrium
    (`nashCost`) and $\beta_{i}$ the IDP (`idp`) along the cooperative stock
    (`coopStock`): a player who receives the IDP up to time $t$ and then
    faces noncooperative play is no worse off than under noncooperation from
    the start. Does it hold for every valid game of the Setup, the games in
    which an emission bound binds included? The condition is from
    D. W. K. Yeung, *Technical note: An irrational-behavior-proof condition
    in cooperative differential games*, International Game Theory Review
    8(4) (2006) 739-744, https://doi.org/10.1142/S0219198906001223 (not
    read; the form above is that of Iljina and Kozlovskaya).
*   **Lower bound.** It holds under the interior condition for every $n$:
    A. V. Iljina and N. V. Kozlovskaya, *D.W.K. Yeung's condition for the
    coalitional solution of the game of pollution cost reduction*,
    Contributions to Game Theory and Management 3 (2010) 171-181,
    https://cyberleninka.ru/article/n/d-w-k-yeung-s-condition-for-the-coalitional-solution-of-the-game-of-pollution-cost-reduction,
    Section 5, (26) and (27). They prove it for the PMS-vector of any
    partition of the players in the model of [PZ03]; for the partition into
    one coalition the PMS-vector is the Shapley value of [PZ03], the
    trajectory is the cooperative one, and (27) reads
    $n^{2}/2 \ge n - 1/2$. Their formulas come from first-order conditions,
    as those of [PZ03] do, so they hold under the interior condition. For
    games in which a bound binds, none known.
*   **Upper bound.** None known: no valid game in which the condition fails
    has been found, by the searches listed under
    `convex_game_binding_emissions`.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the condition is written with
    `nashCost`, `idp` and `coopStock`. No predicate of the Core expresses it,
    so a claim would state it directly (`AGENTS.md`, rule 2).

## Feedback Nash equilibria that depend on the stock

*   **Id.** `stock_dependent_feedback_equilibria`
*   **Question.** For the games of the Setup, are there feedback Nash
    equilibria in stationary strategies that depend on the stock, besides
    the constant equilibrium of [PZ03], (11)? If there are, what are the
    characteristic function, the Shapley value and its IDP built on one of
    them, and is the cooperative game still convex? [PZ03], Section 4.2,
    notes that Step 2 may give multiple equilibria and that a Shapley value
    can then be computed for each; among the strategies constant in the
    stock the equilibrium is unique (calibration lemma `isConstantFNE_iff`).
*   **Lower bound.** None known for this model. In a stock pollution game
    with iso-elastic utility of emissions, N. Jaakkola and F. Wagener, *All
    symmetric equilibria in differential games with public goods*,
    Tinbergen Institute Discussion Paper TI 2020-020/II (2020),
    https://papers.tinbergen.nl/20020.pdf, Theorems 4.16 and 4.18,
    characterise a large set of symmetric Markov perfect equilibria in
    discontinuous strategies, and Theorem 5.2 shows that each weakly
    Pareto-dominates the unique continuous one. Their Assumption 4.3 asks the
    elasticity of marginal decay to be strictly smaller than that of the
    marginal damage, which fails for the linear decay $\delta S$ and the
    linear damage $\pi S$ of the Setup, and their utility is not the cost of
    the Setup.
*   **Upper bound.** None known for this model beyond the strategies
    constant in the stock. R. Boucekkine, G. Fabbri, S. Federico, F. Gozzi,
    T. Loch-Temzelides and C. Ricci, *An integral transformation approach to
    differential games: a climate model application*, LIDAM Discussion Paper
    IRES 2025/01 (2025), arXiv:2501.01749, Proposition 2.14: a game linear
    in the state, with a part of each payoff strictly concave and coercive
    in the player's own control and no state or control constraints, has at
    most one Markov perfect equilibrium among the time-dependent affine
    feedbacks. The bounds $0 \le e_{i} \le \bar{e}_{i}$ of the Setup are
    control constraints, so it does not apply as stated.
*   **Our claims.** none
*   **Beyond the Setup.** Stationary feedback strategies that depend on the
    stock, the stock path that a profile of them generates (for
    discontinuous strategies a solution concept such as Filippov's), and the
    characteristic function built on such an equilibrium. `IsConstantFNE`
    covers only strategies constant in the stock.

## The von Neumann-Morgenstern characteristic function

*   **Id.** `minimax_characteristic_function`
*   **Question.** For the games of the Setup, replace the characteristic
    function of [PZ03], in which the players outside a coalition $K$ emit
    their Nash emissions, by that of von Neumann and Morgenstern, in which
    they choose admissible emissions that maximise the cost of $K$; [PZ03],
    Section 4.2, discusses this option and sets it aside. Is the resulting
    cooperative game convex for costs, and how do its Shapley value and its
    IDP compare with those of [PZ03]?
*   **Lower bound.** None known for this model. For a finite-horizon game
    with payoffs, E. Gromova, E. Marova and D. Gromov, *A substitute for the
    classical Neumann-Morgenstern characteristic function in cooperative
    differential games*, Journal of Dynamics and Games 7(2) (2020) 105-122,
    https://doi.org/10.3934/jdg.2020007 (read in the arXiv version,
    arXiv:1907.07528, Sections 3 and 4), prove that the von Neumann-Morgenstern
    characteristic function is superadditive (Theorem 3.1) and that the one
    with the outsiders at a Nash equilibrium, as in [PZ03], is at least as
    large for every coalition (Theorem 3.3). Their Section 4 computes both,
    with two others, for an $n$-player pollution game with stock
    $\dot{x} = \sum_{i} u_{i}$, payoff
    $\int (b_{i} u_{i} - u_{i}^{2}/2 - d_{i} x) dt$, a finite horizon and no
    discounting, and E. Marova, E. Gromova, P. Barsuk and A. Shagushina,
    *On the effect of the absorption coefficient in a differential game of
    pollution control*, Mathematics 8(6) (2020) 961,
    https://doi.org/10.3390/math8060961 (read in part), Section 4.2, do so
    with absorption.
    Neither is the model of the Setup.
*   **Upper bound.** None known for this model, by the same searches.
*   **Our claims.** none
*   **Beyond the Setup.** The von Neumann-Morgenstern characteristic
    function: the minimal cost of a coalition against admissible emissions
    of the players outside it that maximise that cost, and the Shapley value
    and IDP built on it.

## Proposals

*   None: no candidate has been developed on this domain yet. The parts
    "Beyond the Setup" above name the definitions that a claim on each
    question would need.
