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
every $i$; Proposition 1, the time consistency of the IDP, for every valid
game; and Proposition 2, the convexity of $\Gamma(S, t)$ for costs, under the
interior condition for every $n$. Its lemma `isConstantFNE_iff` shows that in
every valid game the constant feedback Nash equilibrium exists and is unique.
Not listed, because our verified solutions answer them: Yeung's
irrational-behavior-proof condition (`irrational_behavior_proof`, by
`irrational_behavior_proof_proof`), the convexity of the von
Neumann-Morgenstern game (`minimax_characteristic_function`, by
`minimax_characteristic_function_proof`), and the existence of a feedback
Nash equilibrium that depends on the stock (`stock_dependent_feedback_equilibria`,
answered yes by `stock_dependent_feedback_equilibria_proof`, in locally
Lipschitz stationary strategies). Also not listed: at the constant
equilibrium, our claims give the Shapley value and its side payments
(`shapley_side_payments`), its difference from the von Neumann-Morgenstern
Shapley value (`minimax_shapley_shift`) and the price of anarchy
$n^{2}/(2n - 1)$ (`price_of_anarchy`). The questions below come from the
equilibria that depend on the stock, which [PZ03], Section 4.2, sets aside,
and from the one registered question still open.

## Is the constant equilibrium the worst feedback equilibrium?

*   **Id.** `constant_equilibrium_worst_feedback`
*   **Question.** In every valid game of the Setup, for every feedback Nash
    equilibrium $\phi$ in locally Lipschitz stationary strategies with values
    in $[0, \bar{e}_{i}]$ (`IsStationaryFNE` of the sealed challenge
    `stock_dependent_feedback_equilibria`), every player $i$ and every
    subgame $\Gamma(S, t)$ with $S, t \ge 0$: is the cost of player $i$
    along $\phi$ at most its cost at the constant feedback Nash equilibrium
    of `isConstantFNE_iff`? A proof answers yes; a refutation is one valid
    game, one such $\phi$, one player and one stock at which the player's
    cost along $\phi$ is larger.
*   **Lower bound.** None: the answer is not a value. No case of this model
    is proved in the literature. In the nearest model, the transboundary
    pollution game of van der Ploeg and de Zeeuw with quadratic damage
    $\gamma x^{2}/2$ and emissions in $[0, 1]$, N. Jaakkola and F. Wagener,
    *Markov-Perfect Equilibria in Differential Games, with an Application
    to Climate Policy*, Review of Economic Studies, accepted manuscript
    MS34934 (2026),
    https://www.restud.com/wp-content/uploads/2026/05/MS34934manuscript.pdf,
    Theorem 4.6, prove that the piecewise linear equilibrium gives the
    lowest payoff of all symmetric continuous-value equilibria, and their
    footnote 36 cites F. Wirl, *Dynamic voluntary provision of public goods:
    extension to nonlinear strategies*, European Journal of Political
    Economy 12 (1996) 555-560 (not read), for the same property among
    continuous equilibria.
*   **Upper bound.** None: the answer is not a value. No case in which it
    fails is known for this model. Searches for nonlinear Markov perfect
    equilibria with linear damage and bounded emissions found no paper; the
    literature found (Jaakkola and Wagener, above; E. Dockner and N. V.
    Long, *International pollution control: cooperative versus
    noncooperative strategies*, Journal of Environmental Economics and
    Management 25(1) (1993) 13-29, not read, known from Jaakkola and
    Wagener, Section 4) treats quadratic damage.
*   **Our claims.** `stock_dependent_feedback_equilibria_proof` (verified,
    L1, solution of a sealed challenge, review level `agent`) gives one
    instance: in the two-player game with $\rho = \delta = \gamma = \pi = 1$
    and $\bar{e} = (1, 1)$, both players play
    $\max(0, \min(S, 1/2))$, and its proof computes each player's cost as
    $1/2 + S - S^{2}/2$ for $S \le 1/2$ and $5/8 + S/2$ above, which is the
    constant equilibrium's cost for $S \ge 1/2$ and lower below. That
    comparison is not stated as a theorem.
*   **Beyond the Setup.** nothing: the Setup's `playerCost` and
    `isConstantFNE_iff`, and the sealed challenge's `IsStationaryFNE`,
    which a statement may import.

## All feedback equilibria in Lipschitz stationary strategies

*   **Id.** `stationary_feedback_equilibria_set`
*   **Question.** No statement yet. Which valid games have a feedback Nash
    equilibrium in locally Lipschitz stationary strategies that depends on
    the stock, and what is the set of such equilibria of a game: the
    analogue, for the linear damage and the emission bounds of [PZ03], of
    Theorem 4.7 of Jaakkola and Wagener (above), which characterises all
    symmetric continuous-value equilibria with finitely many jumps of the
    quadratic-damage game. No source proposes an answer for this model.
*   **Lower bound.** None: the answer is not a value. One game is known to
    have such an equilibrium (Our claims). For the model without control
    constraints, R. Boucekkine, G. Fabbri, S. Federico, F. Gozzi,
    T. Loch-Temzelides and C. Ricci, *An integral transformation approach to
    differential games: a climate model application*, arXiv:2501.01749
    (2025), Proposition 2.14, prove that a game with dynamics affine in the
    controls, no state or control constraints and strictly concave payoffs
    in each player's own control has at most one Markov perfect equilibrium
    among affine feedbacks.
*   **Upper bound.** None: the answer is not a value. Searched: nonlinear
    and multiple Markov perfect equilibria in linear-state pollution games
    with bounded emissions; none found.
*   **Our claims.** `stock_dependent_feedback_equilibria_proof` (verified,
    L1, review level `agent`): the two-player game with
    $\rho = \delta = \gamma = \pi = 1$ and $\bar{e} = (1, 1)$ has the
    equilibrium $\max(0, \min(S, 1/2))$ for both players, besides the
    constant one.
*   **Beyond the Setup.** nothing: the sealed challenge's
    `IsStationaryFNE` and `DependsOnStock`.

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
*   **Lower bound.** None: the answer is not a value. Proved under the
    interior condition: [PZ03], Proposition 2, (18), stated after Section 5.5
    restricts to three players, with a proof in the Appendix that argues for
    any $n$ (`findings.md`; calibration target `convexGame`, for every $n$).
    For damages $\pi_{i} S$ that differ between players, under the interior
    condition, H. Benchekroun and F. Taherkhani, *Adaptation and the
    allocation of pollution reduction costs*, CIREQ Cahier 03-2013 (2013),
    https://cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf,
    Remark 2, infer convexity from [PZ03] and Zaccour (2003); published as
    Dynamic Games and Applications 4(1) (2014) 32-57. For games in which a
    bound binds, none known.
*   **Upper bound.** None: the answer is not a value. No game of the model
    in which convexity fails is known. Searches for the papers that cite
    [PZ03], by convexity, core, corner solutions, binding emission
    constraints and asymmetric players, found no treatment of the binding
    case; the follow-ups read, including Benchekroun and Taherkhani (2013),
    assume interior solutions. The agent review of the previous survey
    (`frontier_review_agent.md`) outlines a second-difference argument for
    the answer yes in every valid game; it is not published and not checked
    in Lean.
*   **Our claims.** none
*   **Beyond the Setup.** nothing: `charFun`, `IsConvexGame` and the
    calibration lemma `isConstantFNE_iff` cover it.

## The Shapley value built on an equilibrium that depends on the stock

*   **Id.** `shapley_stock_dependent_equilibrium`
*   **Question.** Let $\phi$ be a feedback Nash equilibrium of a valid game
    in locally Lipschitz stationary strategies that depends on the stock, as
    in the sealed challenge `stock_dependent_feedback_equilibria`. Let
    $v_{\phi}(K, S, t)$ be the minimal total cost of the members of $K$ in
    $\Gamma(S, t)$ when every player $j$ outside $K$ plays $\phi_{j}(S)$,
    the construction of [PZ03], Section 3, Step 3, with $\phi$ in place of
    the constant equilibrium, which Section 4.2 allows: "In the event that
    our Step 2 gives multiple equilibria, we could still compute a Shapley
    value for each of them". Is the cooperative game $v_{\phi}(\cdot, S, t)$
    convex for costs for every such $\phi$ and every $S, t \ge 0$, so that
    its Shapley value lies in its core? A refutation is one game, one
    $\phi$, such as that of `stock_dependent_feedback_equilibria_proof`, and
    one stock at which convexity fails.
*   **Lower bound.** None: the answer is not a value. Proved only for
    constant $\phi$: [PZ03], Proposition 2, under the interior condition.
    No paper found treats a characteristic function built on a nonlinear
    feedback equilibrium in this model.
*   **Upper bound.** None: the answer is not a value. No case in which it
    fails is known. Searched: cooperative differential games of pollution
    with the Shapley value and multiple or nonlinear Markov equilibria; the
    papers found build the characteristic function on a unique or linear
    equilibrium, or on the von Neumann-Morgenstern threat.
*   **Our claims.** none. `stock_dependent_feedback_equilibria_proof` gives
    an equilibrium $\phi$ on which the question can be asked.
*   **Beyond the Setup.** A characteristic function in which the players
    outside a coalition play feedback strategies: the Setup's `charFun`
    fixes them at constant emissions (`FixesOutside`), as the sealed
    challenge `stock_dependent_feedback_equilibria` notes under "What is
    left out".

## Price of stability over feedback equilibria

*   **Id.** `price_of_stability_feedback`
*   **Question.** For each $n \ge 2$, the supremum over the valid games with
    $n$ players and their subgames $\Gamma(S, t)$, $S, t \ge 0$, of the
    infimum over the feedback Nash equilibria $\phi$ in locally Lipschitz
    stationary strategies (`IsStationaryFNE`) of the ratio of the players'
    total cost along $\phi$ to the minimal total cost $v(I, S, t)$ of the
    grand coalition. An answer is its value as a function of $n$, or a lower
    bound with games that exceed it and an upper bound that no game exceeds.
*   **Lower bound.** $1$, the trivial bound; none better known. Searched:
    price of stability, best Markov perfect equilibrium and value envelope
    in pollution differential games. In the quadratic-damage game of
    Jaakkola and Wagener (above), the value envelope of their Theorem 4.8
    gives the best equilibrium value at each state, and Section 4 reports
    numerically, for $N = 5$ in their calibration, that it reaches between
    80% and 100% of the gain of cooperation; this is another model and not a
    bound.
*   **Upper bound.** None in the literature for this model.
*   **Our claims.** `price_of_anarchy` (verified, L1, grade INCREMENTAL,
    review level `agent`): at the constant equilibrium, which is one such
    $\phi$, the ratio is at most $n^{2}/(2n - 1)$, attained, so this price
    of stability is at most $n^{2}/(2n - 1)$; under `InteriorEmissions` the
    bound is $(2n^{2} - 2n + 1)/n^{2}$.
*   **Beyond the Setup.** nothing: `playerCost`, `charFun` and the sealed
    challenge's `IsStationaryFNE`; the statement uses `RaisesLowerBound` or
    `LowersUpperBound` of the Core.

## Proposals

*   Shared definitions for the closed forms of the model. The Nash emissions
    (`nashEmissions`) and the closed form of the characteristic function in
    every valid game (`charFun_eq`) live in `Lemmas/`, which a challenge, its
    calibration and a claim's statement cannot import; only the proofs of
    the claims do. The calibrations of `stock_dependent_feedback_equilibria`
    and `irrational_behavior_proof` restate the Nash emissions by hand, and
    the statements of `convex_game_binding_emissions` and of
    `constant_equilibrium_worst_feedback` quantify over every
    `IsConstantFNE` instead of naming the equilibrium. A definition of the
    Nash emissions and of the coalitions' optimal emissions, cut off at
    zero, in a file that statements may import would serve all of them.
*   A characteristic function built on a feedback equilibrium in stationary
    strategies, in which the players outside a coalition play their
    equilibrium strategies of the stock. `shapley_stock_dependent_equilibrium`
    needs it; the Setup's `charFun` fixes the outsiders at constant
    emissions.
