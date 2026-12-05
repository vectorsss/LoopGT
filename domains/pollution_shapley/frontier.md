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
*   **Lower bound.** None known for this model. N. Jaakkola and F. Wagener,
    *Markov-perfect equilibria in differential games, with an application to
    climate policy*, Review of Economic Studies (2026), advance article,
    https://doi.org/10.1093/restud/rdag045 (read: Sections 2 and 3 and the
    start of Section 4), treat games with one stock, $\dot{x} = \sum_{i} a_{i} + h(x)$
    on a bounded interval of stocks, actions in bounded intervals and a
    utility that is strictly concave in the action and does not increase
    with the stock (Assumptions 3.1 to 3.3). Their strategies may jump at
    finitely many stocks (Definition 2.1), and Theorem 3.3 characterises the
    symmetric equilibria of symmetric games through the differential
    equation (3.5). Their application, Section 4, has linear decay and a
    damage quadratic in the stock, and the parts read do not treat a damage
    linear in the stock, as in the Setup. Its earlier version, N. Jaakkola
    and F. Wagener, *All symmetric equilibria in differential games with
    public goods*, Tinbergen Institute Discussion Paper TI 2020-020/II
    (2020), https://papers.tinbergen.nl/20020.pdf, Theorems 4.16 and 4.18,
    characterises a large set of symmetric equilibria in discontinuous
    strategies in a stock pollution game with iso-elastic utility of
    emissions, under an Assumption 4.3 (the elasticity of marginal decay
    strictly smaller than that of the marginal damage) that fails for the
    linear decay $\delta S$ and the linear damage $\pi S$ of the Setup.
*   **Upper bound.** None known for this model beyond the strategies
    constant in the stock. R. Boucekkine, G. Fabbri, S. Federico, F. Gozzi,
    T. Loch-Temzelides and C. Ricci, *An integral transformation approach to
    differential games: a climate model application*, LIDAM Discussion
    Papers IRES 2025001 (2025), arXiv:2501.01749, Proposition 2.14: a game
    affine in the controls, with a part of each payoff that depends only on
    time and the player's own control and is strictly concave and coercive
    in it, and no state or control constraints, has at most one Markov
    perfect equilibrium among the time-dependent affine feedbacks. The bounds
    $0 \le e_{i} \le \bar{e}_{i}$ of the Setup are control constraints, so it
    does not apply as stated.
*   **Our claims.** none
*   **Beyond the Setup.** Stationary feedback strategies that depend on the
    stock, the stock path that a profile of them generates (for
    discontinuous strategies a solution concept such as Filippov's), and the
    characteristic function built on such an equilibrium. `IsConstantFNE`
    covers only strategies constant in the stock; the sealed challenge
    defines the Lipschitz stationary strategies and their equilibria, but no
    characteristic function on them.

## Yeung's condition for coalitions

*   **Id.** `coalitional_irrational_behavior_proof`
*   **Question.** The condition of Yeung, Petrosyan, Zhuk and Iljina (2010,
    below), (9), for the characteristic function of the Setup: for every
    coalition $K$ and every $t \ge 0$,
    $v(K, S^{0}, 0) \ge \sum_{i \in K} \int_{0}^{t} e^{-\rho \tau} \beta_{i}(\tau) d\tau + e^{-\rho t} v(K, S^{I}(t), t)$,
    with $\beta_{i}$ the IDP of the Shapley value (`idp`) along the
    cooperative stock (`coopStock`): a coalition whose members receive the
    IDP up to time $t$, after which the grand coalition breaks up and $K$
    stays together, is no worse off than if $K$ had acted alone from the
    start. Does it hold for every valid game of the Setup, the games in which
    an emission bound binds included? An argument of this survey, in no
    source and not checked in Lean: in every valid game $v(K, S, t)$ is
    affine in $S$ with a coefficient proportional to $|K|$ and does not
    depend on $t$ (`findings.md`, on Proposition 1), so with the time
    consistency of the IDP (calibration target `timeConsistentIDP`) the
    condition for $K$ is equivalent to
    $\sum_{i \in K} \varphi_{i}(S, t) \le v(K, S, t)$: for every $K$ it says
    that the Shapley value lies in the core. A positive answer to
    `convex_game_binding_emissions` would then give it.
*   **Lower bound.** It holds under the interior condition for every $n$ and
    every coalition: D. W. K. Yeung, L. Petrosyan, V. Zhuk and A. V. Iljina,
    *The detalization of the irrational behavior proof condition*,
    Contributions to Game Theory and Management 3 (2010) 431-440,
    https://www.mathnet.ru/eng/cgtm102 (read in full), Section 2.1, (16) to
    (21): for a coalition of $k$ players the condition reduces to
    $(n - k)(n + k - 2) \ge 0$. Their values of the characteristic function,
    (13), are the first-order formulas of [PZ03], with the emissions
    $\bar{u}_{i} - k \pi / (\gamma (\rho + \delta))$ not cut off at zero, so
    they hold under the interior condition. For games in which a bound
    binds, none known.
*   **Upper bound.** None known: no valid game in which the condition fails
    for some coalition has been found, by the searches listed under
    `convex_game_binding_emissions`.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the condition is written with `charFun`,
    `idp` and `coopStock`. No predicate of the Core expresses it, so a claim
    would state it directly (`AGENTS.md`, rule 2).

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
    read; the form above is that of Iljina and Kozlovskaya). By the argument
    under `coalitional_irrational_behavior_proof` (in no source, not checked
    in Lean), it is equivalent to
    $\varphi_{i}(S, t) \le F_{i}(S, t)$ for every $i$, the individual
    rationality of the Shapley value, so it is the case of the singletons of
    that question.
*   **Lower bound.** It holds under the interior condition for every $n$:
    A. V. Iljina and N. V. Kozlovskaya, *D.W.K. Yeung's condition for the
    coalitional solution of the game of pollution cost reduction*,
    Contributions to Game Theory and Management 3 (2010) 171-181,
    https://cyberleninka.ru/article/n/d-w-k-yeung-s-condition-for-the-coalitional-solution-of-the-game-of-pollution-cost-reduction,
    Section 5, (26) and (27). They prove it for the PMS-vector of any
    partition of the players in the model of [PZ03]; for the partition into
    one coalition the PMS-vector is the Shapley value of [PZ03], the
    trajectory is the cooperative one, and (27) reads
    $n^{2}/2 \ge n - 1/2$. Yeung, Petrosyan, Zhuk and Iljina (2010, above),
    (21) with $k = 1$, give the same. Their formulas come from first-order
    conditions, as those of [PZ03] do, so they hold under the interior
    condition. For games in which a bound binds, none known.
*   **Upper bound.** None known: no valid game in which the condition fails
    has been found, by the searches listed under
    `convex_game_binding_emissions`.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: the condition is written with
    `nashCost`, `idp` and `coopStock`. No predicate of the Core expresses it,
    so a claim would state it directly (`AGENTS.md`, rule 2).

## Convexity of the von Neumann-Morgenstern cooperative game

*   **Id.** `minimax_characteristic_function`
*   **Question.** For the games of the Setup, replace the characteristic
    function of [PZ03], in which the players outside a coalition $K$ emit
    their Nash emissions, by that of von Neumann and Morgenstern, in which
    they choose admissible emissions that maximise the cost of $K$; [PZ03],
    Section 4.2, discusses this option and sets it aside. Is the resulting
    cooperative game convex for costs in every subgame $\Gamma(S, t)$ with
    $S, t \ge 0$, for every valid game? An argument of this survey, in no
    source and not checked in Lean: the outsiders then emit $\bar{e}_{j}$,
    so the new characteristic function is $v(K)$ plus
    $\frac{\pi}{\rho (\rho + \delta)} |K| \sum_{j \notin K} m_{j}$, with
    $m_{j} = \bar{e}_{j} - e_{j}^{N} \ge 0$; this term is a cut function with
    nonnegative weights, so it satisfies the inequality of convexity for
    costs, and the new game is convex wherever $\Gamma(S, t)$ is: under the
    interior condition by [PZ03], Proposition 2, and in the games in which a
    bound binds if `convex_game_binding_emissions` has a positive answer.
*   **Lower bound.** None known for this model in the literature. For a
    finite-horizon game with payoffs, E. Gromova, E. Marova and D. Gromov,
    *A substitute for the classical Neumann-Morgenstern characteristic
    function in cooperative differential games*, Journal of Dynamics and
    Games 7(2) (2020) 105-122, https://doi.org/10.3934/jdg.2020007 (read in
    the arXiv version, arXiv:1907.07528, Sections 3 and 4), prove that the
    von Neumann-Morgenstern characteristic function is superadditive
    (Theorem 3.1) and that the one with the outsiders at a Nash equilibrium,
    as in [PZ03], is at least as large for every coalition (Theorem 3.3).
    Their Section 4 computes both, with two others, for an $n$-player
    pollution game with stock $\dot{x} = \sum_{i} u_{i}$, payoff
    $\int (b_{i} u_{i} - u_{i}^{2}/2 - d_{i} x) dt$, a finite horizon, no
    discounting and controls kept interior. That is not the model of the
    Setup.
*   **Upper bound.** None known for this model, by the same searches.
*   **Our claims.** `minimax_shapley_shift` (status `verified`, grade
    `INCREMENTAL`, review level `agent`) answers the part of the earlier
    question that compared the Shapley values and IDPs: in every valid game
    the Shapley value on the von Neumann-Morgenstern characteristic function
    is that of [PZ03] plus a constant, and the IDPs differ by $\rho$ times
    it. It does not bear on convexity.
*   **Beyond the Setup.** nothing for the question as it now stands: the
    sealed challenge `minimax_characteristic_function` defines the von
    Neumann-Morgenstern characteristic function and its convexity.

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
