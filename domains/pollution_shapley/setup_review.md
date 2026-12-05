# Setup review: pollution_shapley

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation
of pollution cost reduction*, Journal of Economic Dynamics & Control 27 (2003)
381-398, https://doi.org/10.1016/S0165-1889(01)00053-7, cited below as
[PZ03]. Read in full from the published version (18 pages).

Scope. [PZ03] states a general model in Section 2 (convex `C_i`, `D_i`), runs
its algorithm on it in Section 3 (Definitions 1 and 2, Steps 1 to 6,
Proposition 1), and computes everything in closed form in Section 5 for
`C_i(e_i) = γ/2 (e_i - ē_i)^2`, `0 ≤ e_i ≤ ē_i`, and `D_i(S) = π S`. The
Setup formalises the model of Section 5, for any number `n ≥ 1` of players,
with the objects of Section 3 built on it. Out of scope: the general convex
costs of Section 2, and the other characteristic functions that Section 4.2
discusses (von Neumann-Morgenstern, exogenous, equilibrium for every
partition).

## Degenerate instances

| Excluded instance | Source passage | Field of `Valid` | Status |
|---|---|---|---|
| no players (`numPlayers = 0`) | Section 2: "Emission of player `i` (`i = 1, ..., n`)", `I` the set of countries; Section 3, Definition 1: `i = 1, ..., n` | `Game.Valid.numPlayers_pos` | [x] |
| a player without strategies (`ē_i < 0`, so `[0, ē_i] = ∅`) | Section 5: "`0 ≤ e_i ≤ ē_i`"; `ē_i` is "the maximum emission" (Section 5.1, after (7)) | `Game.Valid.maxEmission_nonneg` | [x] |
| a nonpositive discount rate `ρ ≤ 0` | Section 2: "`ρ` is the common social discount rate" of an infinite-horizon discounted cost; (6), (10), (12), (14) divide by `ρ` | `Game.Valid.discountRate_pos` | [x] |
| a nonpositive absorption rate `δ ≤ 0` | Section 2, after (1): "`δ` denotes the natural rate of pollution absorption"; (8) divides by `δ` | `Game.Valid.absorptionRate_pos` | [x] |
| a nonpositive cost coefficient `γ ≤ 0` | Section 5: "`γ_i > 0`" (read as `γ > 0`, see "Formulas") | `Game.Valid.costCoeff_pos` | [x] |
| a nonpositive marginal damage `π ≤ 0` | Section 5: "`D_i(S) = πS`, `π > 0`" | `Game.Valid.damageCoeff_pos` | [x] |
| a negative initial stock `S^0 < 0` | Section 2: "`S(t)` the stock of accumulated pollution by time `t`", `S(0) = S^0` | `Game.Valid.initialStock_nonneg` | [x] |

Not excluded, because the source's model has them or does not rule them out
(see "Open choices"): `n = 1`, `ē_i = 0`, players with different `ē_i`.

## Definitions

Notation: `ρ = discountRate`, `δ = absorptionRate`, `γ = costCoeff`,
`π = damageCoeff`, `ē_i = maxEmission i`, `S^0 = initialStock`.

| Item | Source (equation or passage) | Status | Notes |
|---|---|---|---|
| `Game` | Sections 2 and 5 | [x] | players `Fin n` (`0, ..., n-1` for `1, ..., n`); one `γ`, one `π`, a vector `ē`, and `S^0` |
| `Game.Valid` | see the table above | [x] | seven fields, nothing else |
| `Game.Emissions`, `constEmissions` | Section 2: `e_i(t)`, `t ∈ [0, ∞)` | [x] | paths `ℝ → ℝ`; only values at `τ ≥ t` matter in `Γ(S, t)` |
| `Game.Admissible` | Section 5: `0 ≤ e_i ≤ ē_i` | [x] | measurable, and the bound at every time (see "Open choices") |
| `Game.emissionCost` | Section 5: `C_i(e_i) = γ/2 [e_i - ē_i]^2` | [x] | |
| `Game.damageCost` | Section 5: `D_i(S) = π S` | [x] | |
| `Game.stock` | (1): `Ṡ = Σ_{i ∈ I} e_i - δ S`, `S(t)` given | [x] | variation of constants, `e^{-δ(τ-t)} S + ∫_t^τ e^{-δ(τ-s)} Σ_j e_j(s) ds`; agrees with (8) and the `S^N`, `S^K` of Sections 5.2, 5.3 for constant emissions |
| `Game.coalitionCost` | Section 3, Steps 1 and 3: `Σ_{i ∈ K} ∫_t^∞ e^{-ρ(τ-t)} {C_i(e_i) + D_i(S)} dτ` | [x] | valued at `t`, as in Step 1; Lebesgue integral over `(t, ∞)`, integrable for admissible profiles |
| `Game.playerCost` | Section 2: `W_i`; Step 2 | [x] | `coalitionCost {i}` |
| `Game.FixesOutside` | Step 3: "`e_j = e_j^N` for `j ∈ I \ K`" | [x] | also requires admissibility of the whole profile |
| `Game.IsConstantFNE` | Step 2 and Section 5.2 | [x] | feedback Nash, stationary strategies constant in the stock; every subgame `Γ(S, t)`, `S, t ≥ 0`; deviations by admissible paths (see "Open choices") |
| `Game.coalitionValue` | Step 1 (`F(I, S, t)`) and Step 3 (`F(K, S, t)`) | [x] | infimum over the members' admissible paths, outsiders at `eN`; `0` for `K = ∅` |
| `Game.IsCoalitionOptimal` | Steps 1 and 3: `e^K` | [x] | attains the infimum among profiles that fix the outsiders |
| `Game.IsCooperativeOptimal` | Step 1: `e^I` | [x] | the same for `K = I`, where nothing is fixed |
| `Game.nashCost` | Step 2: `F_i(S, t)` | [x] | player `i`'s cost at `eN` |
| `Game.charFun` | Step 4: `v({i}, S, t) = F_i(S, t)`, `v(K, S, t) = F(K, S, t)` | [x] | singletons take `F_i`, every other `K` takes `F(K)`; `v(∅) = 0` (see "Open choices") |
| `Game.shapley` | Step 5: `φ_i = Σ_{K ∋ i} (n-k)!(k-1)!/n! [v(K) - v(K \ {i})]` | [x] | |
| `Game.coopStock` | Section 3: `S^I(t)`; (8) | [x] | stock under `eI` from `(S^0, 0)`; the cooperative trajectory when `eI` is `IsCooperativeOptimal` at `(S^0, 0)` |
| `Game.idp` | (4): `β_i(t) = ρ φ_i(v, S^I, t) - d/dt φ_i(v, S^I, t)` | [x] | `derivWithin` on `[0, ∞)`: the right derivative at `t = 0`, the derivative elsewhere |
| `Game.IsIDP` | Definition 1, (2) | [x] | integrability of `e^{-ρt} β_i` is required (see "Open choices") |
| `Game.IsTimeConsistentIDP` | Definition 2, (3) | [x] | an IDP that also satisfies (3) for every `t ≥ 0` (see "Open choices") |
| `Game.IsConvexGame` | Proposition 2, (18) | [x] | for costs: `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)`, all `K, M ⊆ I`, one subgame `(S, t)` |
| `Game.InteriorEmissions` | not in the source; see "Open choices" | [x] | `ē_i ≥ n π / (γ (ρ + δ))` for every `i` |
| `family` | | [x] | `Inst := Game`, `valid := Game.Valid` |

## Statements

Every `Holds` is paired with a `Witness` for the same condition (`AGENTS.md`,
rule 2). A statement about every Nash equilibrium `eN` or every optimal
cooperative profile `eI` also states that one exists.

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty`: `Witness family True` | non-emptiness target | [x] | e.g. `n = 1`, `ρ = δ = γ = π = 1`, `ē = 0`, `S^0 = 0` |
| `Stmt_grandCoalition` | (6), (7) | [x] | under `InteriorEmissions`; optimality of the constants (7) and the value (6) in every `Γ(S, t)`, `S, t ≥ 0` |
| `Stmt_cooperativeStock` | (8) | [x] | the stock under (7) from `S^0`, `t ≥ 0` |
| `Stmt_nashEquilibrium` | (10), (11) | [x] | (11) is a constant FNE, and (10) is its cost-to-go |
| `Stmt_coalitionValue` | (12), (13) | [x] | for every `K ⊆ I` and every constant FNE `eN`; (12) gives `0` at `k = 0` and (6) at `k = n` |
| `Stmt_shapleyThreePlayers` | (14) | [x] | `n = 3`, every constant FNE, every player, `S, t ≥ 0` |
| `Stmt_idpThreePlayers` | (15) | [x] | `n = 3`, every constant FNE and every optimal cooperative profile from `(S^0, 0)`, `t ≥ 0` |
| `Stmt_timeConsistentIDP` | Proposition 1 with (4); (17) | [x] | every valid game, without `InteriorEmissions` (see below) |
| `Stmt_convexGame` | Proposition 2, (18) | [x] | every `n ≥ 1`, under `InteriorEmissions`, every constant FNE, `S, t ≥ 0` |

Checked before writing them (sympy, in the Modeler's notes): (12) at `k = 1`
equals (10); (14) is the Shapley value of (12) for `n = 3`; (15) is (4)
applied to (14) along (8); (17) holds; and (18) holds for (12) for
`n = 1, ..., 7` at random parameters. By hand: (12) is the minimum of the
coalition problem, since `∫_t^∞ e^{-ρ(τ-t)} π S(τ) dτ = π S / (ρ + δ) +
π / (ρ + δ) ∫_t^∞ e^{-ρ(s-t)} Σ_j e_j(s) ds` (Fubini), so the problem
separates into one pointwise quadratic minimisation per instant. (18) holds
for (12) because `v(K) = a k (Σ ē + ρ S) - a c (k^3/2 - k^2 + n k)` with
`a, c > 0`, `k = |K|`, and `k^3/2 - k^2 + n k` is convex on `0, ..., n`.

Proposition 1 without `InteriorEmissions`: by the same separation, every
`v(K, S, t)` is affine in `S` and does not depend on `t`, even where the
constraint `0 ≤ e_i ≤ ē_i` binds (the optimum is then the projection of the
first-order condition onto `[0, ē_i]`). So the Shapley value along `S^I` is
differentiable and bounded, and (3) follows by integrating
`d/dτ [e^{-ρτ} φ_i(v, S^I(τ), τ)] = -e^{-ρτ} β_i(τ)`. Proposition 1 is stated
for the general model with no such condition, so this statement keeps none.

## Open choices made by the Modeler

*   **Model of Section 5, any `n`.** The general model of Section 2 is out of
    scope. Sections 5.1 to 5.4 compute for any `n`; Section 5.5 then
    restricts to three players, so (14) and (15) are stated for
    `n = 3` only.
*   **The constraint `0 ≤ e_i ≤ ē_i` is kept, and the closed forms are
    stated under `InteriorEmissions`.** Section 5 imposes the constraint;
    (6) to (15) come from first-order conditions that ignore it. They are
    right exactly when the emissions they give lie in `[0, ē_i]`: (7) needs
    `ē_i ≥ n π / (γ (ρ + δ))`, and this implies the conditions of (11) and
    (13). Without it, (6) and (12) are wrong (the optimum sits at `e_i = 0`
    for some `i`), and the game need not be symmetric. Dropping the
    constraint instead would change the model the source writes down.
*   **Nash equilibria constant in the stock.** Step 2 asks for "any feedback
    Nash equilibrium" in stationary strategies, and Section 5.2 finds one
    with constant emissions (11). The Setup's equilibrium concept
    (`IsConstantFNE`) is the feedback Nash equilibrium among stationary
    strategies that do not depend on the stock. With the others' strategies
    state-independent, a deviation to any feedback strategy is an admissible
    open-loop path along its trajectory, so testing deviations by
    admissible paths in every subgame is the feedback Nash condition. The
    characteristic function is defined for every such equilibrium `eN`
    (the source: "In the event that our Step 2 gives multiple equilibria, we
    could still compute a Shapley value for each of them", Section 4.2).
    Equilibria with stock-dependent strategies are not covered.
*   **Open-loop admissible controls for the coalitions.** Steps 1 and 3 are
    "standard dynamic optimization" problems; their value is taken over
    measurable paths with `0 ≤ e_i(τ) ≤ ē_i` at every time. For such a
    problem the optimal value over open-loop controls equals the value over
    feedback controls.
*   **Subgames with `S ≥ 0` and `t ≥ 0`.** The equilibrium condition and the
    statements quantify over these; the state is a pollution stock and the
    time runs on `[0, ∞)` (Section 2).
*   **`v(∅) = 0`.** The source never defines `v(∅)`, but Step 5 uses it
    (`K = {i}`, `K \ {i} = ∅`). The empty coalition's cost is the empty sum,
    and (12) at `k = 0` gives `0` as well.
*   **`v({i})` is the Nash cost `F_i`, as Step 4 says.** At a Nash
    equilibrium it equals `F({i}, S, t)`, so the case split changes nothing
    there.
*   **IDP integrals.** `∫_0^∞` in (2) is a Lebesgue integral, and
    `IsIDP` requires `e^{-ρt} β_i(t)` to be integrable, so that Lean's
    convention for a non-integrable function (integral `0`) cannot make (2)
    hold. The source writes an improper integral; the two agree for the
    `β` of this model.
*   **A time-consistent IDP is an IDP.** Definition 2 states only (3);
    "time-consistent IDP" is read as an IDP (Definition 1) that also
    satisfies (3), as the proof of Proposition 1 first shows (2).
*   **The derivative in (4)** is taken within `[0, ∞)`; at `t = 0` this is
    the right derivative, and the values of `eI` before time `0` play no
    role.
*   **Proposition 2 for every `n`**, as its proof in the Appendix treats
    `|I| = n`, although Section 5.5 restricts to three players before it.
    It implies the case `n = 3`.
*   **Proposition 2 at one subgame `(S, t)`.** (18) compares four values of
    `v(·, S, t)` at the same `(S, t)`, and the Setup states that. The
    Appendix instead evaluates them at four stocks `S^{K∪L}`, `S^{K∩L}`,
    `S^K`, `S^L` (see "Formulas").
*   **`n ≥ 1`, `ē_i ≥ 0`.** The source does not require two players or a
    positive `ē_i`; `Valid` excludes only what the source's model cannot
    contain.

## Formulas that could not be read cleanly from the source

*   Section 5: "`C_i(e_i) = γ/2 [e_i - ē_i]^2`, ..., `γ_i > 0`" writes `γ`
    without and with an index, after saying that "all parameters [are]
    identical for all players but one (`ē_i`)". Read as one `γ > 0`; every
    later formula uses `γ` without an index.
*   Section 2 assumes `C'(e_i) < 0`; for `C_i` of Section 5, `C'_i(ē_i) = 0`.
    The Setup follows Section 5.
*   (9) is indexed "`i = 1, ..., 3`" before Section 5.5 fixes three players,
    and the line after it writes `F'_i(S, )`. Read as `i = 1, ..., n` and
    `F'_i(S, t)`.
*   "where `n` is the total number of players" follows (11), which has no
    `n`; it refers to (10).
*   Section 5.3 says "any coalition `K` of two players" and then gives (12)
    for any `k = |K|`; the Appendix uses (12) for any size. Read as any
    coalition.
*   The Appendix evaluates the four values at four different stocks
    (`S^{K∪L}`, `S^{K∩L}`, `S^K`, `S^L`, from (A.2)), and its reduction (A.1)
    writes `-lS^K` where `-lS^L` is meant. At one `(S, t)`, as (18) states
    it, the stock terms of (A.1) cancel, `(k + l - x) + x - k - l = 0`, and
    the difference is the first term of (A.1) alone,
    `π^2 (l - x)(k - x)(4 - 3k - 3l) / (2 γ ρ (ρ + δ)^2) ≤ 0` (checked with
    sympy). So Proposition 2 as stated holds for (12).
*   The proof of Proposition 1 shows (2), then states (3) as what is to be
    proved and stops. The statement is taken as written.
*   In the integration after (16), "Substitute `S^I(t)` by its value in (6)"
    means (8).

Reviewer: ____  Date: ____
