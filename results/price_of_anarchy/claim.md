# Claim: price of anarchy n²/(2n-1) of the Petrosjan-Zaccour game at constant equilibria

## Model

The sealed Setup `pollution_shapley`: the model of Section 5 of [PZ03] for any number `n ≥ 1`
of players. Player `i` emits `e_i(τ) ∈ [0, ē_i]` along a measurable open-loop path, the stock
obeys `Ṡ = Σ_j e_j - δ S`, and player `i` bears
`∫_t^∞ e^{-ρ(τ-t)} (γ/2 (e_i - ē_i)² + π S) dτ` in the subgame `Γ(S, t)`, with
`ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0` (`Game.Valid`). No other hypothesis: the main bound does
not assume `InteriorEmissions`, so it covers the games in which an emission bound binds.

The two quantities compared, both defined in the Setup:

*   `Σ_i F_i(S, t)` (`nashTotalCost`): the sum over the players of the cost-to-go `F_i(S, t)` at
    a constant feedback Nash equilibrium `eN` (`Game.nashCost`, `Game.IsConstantFNE`): a
    stationary feedback Nash equilibrium whose strategies are constant in the stock, the class in
    which [PZ03], Section 5.2, finds its equilibrium. In every valid game such an equilibrium
    exists and is unique among the strategies constant in the stock. The Setup restricts [PZ03],
    Section 3, Step 2, to this class. Stationary feedback equilibria that depend on the stock, if
    any exist, are not covered by this claim: whether they exist is the open challenge
    `stock_dependent_feedback_equilibria` of this domain;
*   `F(I, S, t)` (`Game.coalitionValue Finset.univ`): the minimal total cost of the grand
    coalition, the infimum over all admissible emission profiles. No player is outside `I`, so it
    does not depend on `eN`.

Their ratio is the price of anarchy of the game in the subgame `Γ(S, t)`: the ratio of the total
cost at equilibrium to the optimal total cost. [BZ11], Definition 2, takes the worst case of this
ratio over all equilibria; here the equilibria are those constant in the stock, and there is only
one, so the claim is the price of anarchy of [BZ11] restricted to that class. `AnarchyAbove G b` says that it exceeds `b` in the game's initial state,
`b · F(I, S^0, 0) < Σ_i F_i(S^0, 0)`; since `F(I, S^0, 0) ≥ 0` this gets weaker as `b`
decreases. `AttainsAnarchy G r` says that `F(I, S^0, 0) > 0` and the ratio is exactly `r`.

## Statement

Let `a = π / (γ (ρ + δ))`, `r_n = n² / (2n - 1)` (`anarchyBound`) and
`q_n = (2n² - 2n + 1) / n² = 2 - 2/n + 1/n²` (`interiorAnarchyBound`).

1.  In every valid game with `n` players a constant feedback Nash equilibrium exists, and at
    every such `eN`, for all `S, t ≥ 0`: `Σ_i F_i(S, t) ≤ r_n · F(I, S, t)`.
2.  For every `n ≥ 1` some valid `n`-player game attains `r_n` (in the proof: `ρ = δ = γ = 1`,
    `π = 2`, so `a = 1`, `ē_i = 2 - 1/n` for every `i`, `S^0 = 0`).
3.  In every valid game with `InteriorEmissions` (`ē_i ≥ n a` for every `i`, no bound binds in
    any coalition's optimum): `Σ_i F_i(S, t) ≤ q_n · F(I, S, t)` for all `S, t ≥ 0`.
4.  For every `n ≥ 1` some valid `n`-player game with `InteriorEmissions` attains `q_n`
    (`ē_i = n a`, `S^0 = 0`).
5.  For every `n ≥ 2`, `q_n < r_n` (`n⁴ - (2n-1)(2n²-2n+1) = (n-1)⁴`), and some valid
    `n`-player game has a price of anarchy above `q_n`.
6.  The price of anarchy is unbounded over the family: for every real `b` some valid game has a
    price of anarchy above `b` (`r_n ≥ n/2`).

So the worst case over the `n`-player games is exactly `r_n`, attained; it is `1` for `n = 1`,
`4/3, 9/5, 16/7, 25/9` for `n = 2, ..., 5`, and grows like `n/2`. Under the interior condition the
worst case is `q_n < 2`. The worst game is one in which each player's Nash emission bound does
not bind (`ē_i ≥ a`) but the grand coalition's does (`ē_i < n a`, the cooperative emission
`max(0, ē_i - n a)` is cut off at `0`).

Lean: `LoopGT.PollutionShapley.PriceOfAnarchy.Stmt_priceOfAnarchy`, a conjunction of
`Witness family True ∧ Holds family True (...)` (part 1),
`∀ n, 0 < n → Witness family (numPlayers = n ∧ AttainsAnarchy · r_n)` (2),
`Witness family InteriorEmissions ∧ Holds family InteriorEmissions (...)` (3),
`∀ n, 0 < n → Witness family (numPlayers = n ∧ InteriorEmissions ∧ AttainsAnarchy · q_n)` (4),
`∀ n, 2 ≤ n → q_n < r_n ∧ Exceeds family (numPlayers = n) AnarchyAbove q_n` (5) and
`∀ b, Exceeds family True AnarchyAbove b` (6).

Why `Holds` and not `NeverExceeds` for parts 1 and 3: the bound depends on `n`, so the worst
case is one value per `n`, while the audit needs every `NeverExceeds` as a top-level conjunct
beside its `Witness`, which a statement for all `n` cannot have. Part 1 says, for each `n`,
`NeverExceeds family (numPlayers = n) AnarchyAbove r_n` and more (every subgame, not only the
initial state); parts 2, 5 and 6 state the lower side with `Witness` and `Exceeds`.

## Why it holds (sketch)

With constant emissions the costs separate by player. With `x_i = ē_i / a` and costs in units
of `γ a² / ρ`, both totals are sums of per-player terms plus the same stock term
`n π S / (ρ + δ) ≥ 0`: the Nash term `N(x) = n x + m²/2 - n m`, `m = min(1, x)`, and the
cooperative term `D(x) = n x + M²/2 - n M`, `M = min(n, x)`. Then `r_n D - N` is
`(r_n - 1) x² / 2 ≥ 0` for `x ≤ 1` (there `N = D = x²/2`), `(n x - (2n-1))² / (2(2n-1))` for
`1 ≤ x ≤ n`, and at least `(n-1)⁴ / (2(2n-1))` for `x ≥ n`; under the interior condition
`q_n D - N = (n-1)² (x - n) / n ≥ 0`. Since `r_n, q_n ≥ 1`, the stock term only lowers the
ratio. So the bound `r_n` is attained at `S = 0` with every `x_i ∈ {0, 2 - 1/n}` and at least
one `x_i` positive (players with `ē_i = 0` add nothing to either total), for example every
`x_i = 2 - 1/n`; and `q_n` is attained at `S = 0` with every `x_i = n`.

## Baseline

*   [PZ03] gives the closed forms (6), (7), (10) and (11) of the cooperative and Nash costs
    under the interior condition, from which part 3 follows by a short computation, but computes
    no ratio of the two. For the games in which a bound binds it gives nothing, and no source
    treats them (`domains/pollution_shapley/frontier.md`).
*   [BZ11] study the same ratio in a different differential game: a scalar linear-quadratic game
    with cost `∫ (q_i x² + r_i u_i²) dt`, quadratic in the state, and no bounds on the controls.
    I read Sections 1 to 3.1 (through a fetch agent): the model, (5) and (6), and the definition
    of the price of anarchy, Definition 2. The values that its later sections give, by the
    agent's summary, `N / sqrt(2N - 1)` for feedback strategies in a symmetric case, I did not
    read myself. They are for that model, not this one, and are no baseline for this claim.
*   [PSZ17] (Parilina, Sedakov and Zaccour, EJOR 2017), the closest work known, coauthored by an
    author of [PZ03]. By its abstract (IDEAS) and the GERAD page of its working paper
    (Cahier G-2016-15, 2016), which were all I could read when this claim was written: a
    linear-state dynamic game played over an event tree, in discrete time and with uncertainty;
    the price of anarchy, defined there through the ratio of a player's cooperative to
    noncooperative outcome, is derived analytically, with lower and upper bounds. The abstract of
    the working paper on the GERAD page, as `review_literature.md` reports it, adds a study in an
    environmental model with and without economic interaction. The text of the article, read in
    full in a later recheck (`review_recheck.md`, from the accepted manuscript), analyses the
    price of anarchy, with an analytic sensitivity analysis of the PoA and its bounds, on a
    pollution control model with Cournot interaction between the players' revenues (Section 4,
    Remark 5, Theorem 3, Proposition 1). It treats no case without that interaction, and it
    computes nothing numerically: everything is characterized "without specifying the parameter
    numerical values" (Section 5). It is a different model (discrete time, an event tree, and its
    own payoffs). By the same recheck, it treats no emission bounds that bind, since it assumes
    interior solutions throughout (Remarks 1 and 6), and its closed form of the price of anarchy,
    (35), is a function of the number of players for its own Cournot model, not `q_n` or `r_n`.
    It gives neither `n²/(2n-1)` nor the unboundedness for [PZ03]'s model, whose continuous-time
    game is not an instance of its theorems. So part 3 is not a special case of it, and parts 1, 2 and 6 are not in it.
*   No source found computes the price of anarchy of [PZ03]'s model, or any ratio of its
    noncooperative to cooperative cost (searches in `evidence.md`); the text of [PSZ17], read in
    full in the recheck (`review_recheck.md`), contains no such ratio either.

## Sources

*   [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution
    cost reduction*, Journal of Economic Dynamics and Control 27(3) (2003) 381-398,
    https://doi.org/10.1016/S0165-1889(01)00053-7.
*   [BZ11] T. Başar and Q. Zhu, *Prices of anarchy, information, and cooperation in differential
    games*, Dynamic Games and Applications 1(1) (2011) 50-73,
    https://doi.org/10.1007/s13235-010-0002-3, arXiv:1103.2579 (Sections 1 to 3.1 read in the
    arXiv version).
*   [PSZ17] E. Parilina, A. Sedakov and G. Zaccour, *Price of anarchy in a linear-state stochastic
    dynamic game*, European Journal of Operational Research 258(2) (2017) 790-800,
    https://doi.org/10.1016/j.ejor.2016.09.025 (abstract read on IDEAS when this claim was
    written; the accepted manuscript read in full in the recheck, `review_recheck.md`, which
    does not print the volume, issue or pages).
