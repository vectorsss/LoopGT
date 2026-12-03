# Calibration of `pollution_shapley`

The source is L. Petrosjan and G. Zaccour, *Time-consistent Shapley value
allocation of pollution cost reduction*, Journal of Economic Dynamics &
Control 27 (2003) 381-398 ([PZ03]): a linear-state differential game of
pollution reduction with quadratic emission costs and linear damages
(Section 5), its cooperative game, the Shapley value, and an imputation
distribution procedure (IDP) that allocates it over time. The audit
(`python -m loopgt audit pollution_shapley`) is what certifies the proofs;
this file only explains them. Sections follow the order of `domain.json`.

Notation: `ρ = discountRate`, `δ = absorptionRate`, `γ = costCoeff`,
`π = damageCoeff`, `n = numPlayers`, `ē_i = maxEmission i`,
`S^0 = initialStock`.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that some game satisfies the standing assumptions
`Game.Valid`, so results about the family are not vacuously true.

*   **Proof idea.** The witness is `exampleGame`: three players,
    `ρ = δ = γ = π = 1`, `ē_i = 10` for every player and `S^0 = 0`. Every
    field of `Game.Valid` is a numerical inequality.
*   **Helper lemmas.** In `Proofs.lean`: `exampleGame` and
    `exampleGame_valid`. The same game, with `exampleGame_numPlayers` and
    `exampleGame_interior` (`n π / (γ (ρ + δ)) = 3/2 ≤ 10`), is the witness
    of the calibration targets.
*   **Hypotheses found unused.** None (the condition of the `Witness` is
    `True`).

## `grandCoalition` (calibration)

`Stmt_grandCoalition` restates [PZ03], (6) and (7): under
`InteriorEmissions`, in every subgame `Γ(S, t)` with `S, t ≥ 0`, the constant
emissions `e_i^I = ē_i - n π / (γ (ρ + δ))` are optimal for the grand
coalition, and its minimal cost is
`F(I, S, t) = n π / (ρ (ρ + δ)) · (Σ ē - n² π / (2 γ (ρ + δ)) + ρ S)`.

*   **Proof idea.** Exchanging the order of integration (Fubini) turns the
    discounted damage into
    `∫_t^∞ e^{-ρ(τ-t)} π S(τ) dτ = π S / (ρ + δ) + π / (ρ + δ) ∫_t^∞ e^{-ρ(τ-t)} Σ_j e_j(τ) dτ`.
    So the cost of a coalition `K` of `k` players is
    `∫_t^∞ e^{-ρ(τ-t)} [Σ_{i ∈ K} C_i(e_i(τ)) + a_k Σ_j e_j(τ)] dτ + a_k S`,
    where `a_k = k π / (ρ + δ)`, and it is minimised instant by instant. On
    `[0, ē_i]`, `C_i(x) + a x` is least at `x̂ = max 0 (ē_i - a / γ)`, and
    `C_i(x) + a x ≥ C_i(x̂) + a x̂ + γ/2 (x - x̂)²` for `x ≥ 0`. The constant
    profile `x̂` therefore attains the infimum, and the value follows by
    integrating constants. Under `InteriorEmissions`, `x̂ = ē_i - a_n / γ`,
    which is (7).
*   **Helper lemmas.** In `Lemmas/Integral.lean`:
    `integrableOn_exp_decay` and `integral_exp_decay`
    (`∫_t^∞ e^{-c(τ-t)} dτ = 1/c`), `integrableOn_exp_decay_mul` (a bounded
    measurable function times `e^{-c(τ-t)}` is integrable on `(t, ∞)`), and
    `integral_exp_mul_convolution`, the exchange of the order of integration,
    proved with `MeasureTheory.integral_integral_swap` on
    `(t, ∞) × (t, ∞)`. Integrability on the product comes from the bound
    `e^{-ρ(τ-t)} ≤ e^{-ρ(τ-t)/2} e^{-ρ(s-t)/2}` for `s ≤ τ`. In
    `Lemmas/Cost.lean`: `margDamage` (`a_k`), `flowCost`, `optEmission`
    (`x̂`) and `bestEmissions` (`x̂` inside `K`, `eN` outside);
    `coalitionCost_eq` (the cost formula for a profile of bounded measurable
    paths), `coalitionCost_const` (for constant emissions,
    `flowCost K c / ρ + a_k S`), `emissionCost_add_ge` (the pointwise
    inequality), and `flowCost_ge` (the same summed over `K`). In
    `Lemmas/Value.lean`: `coalitionCost_best_le`, `isCoalitionOptimal_best`
    and `coalitionValue_eq` (`F(K, S, t) = flowCost K x̂ / ρ + a_k S`, through
    `IsLeast.csInf_eq`). In `Lemmas/Interior.lean`: `margDamage_div` and
    `optEmission_interior` (`x̂ = ē_i - a_k / γ` for `k ≤ n`).
*   **Hypotheses found unused.** `0 ≤ S` and `0 ≤ t`: (6) and (7) hold in
    every subgame. The fields `numPlayers_pos` and `initialStock_nonneg` of
    `Game.Valid`. The value does not depend on `eN`, as the statement says.

## `cooperativeStock` (calibration)

`Stmt_cooperativeStock` restates [PZ03], (8): under the grand coalition's
emissions (7), from `S(0) = S^0`, the stock is
`S^I(t) = e^{-δt} S^0 + (1/δ) [Σ_i e_i^I] (1 - e^{-δt})` for `t ≥ 0`.

*   **Proof idea.** Under constant emissions the variation-of-constants
    integral is `(Σ_j c_j) ∫_0^t e^{-δ(t-s)} ds`, and
    `∫_0^t e^{-δ(t-s)} ds = (1 - e^{-δt}) / δ` by the fundamental theorem of
    calculus with the primitive `e^{-δ(t-s)} / δ`.
*   **Helper lemmas.** In `Lemmas/Stock.lean`: `integral_exp_stock`
    (`∫_t^τ e^{-δ(τ-s)} ds = (1 - e^{-δ(τ-t)}) / δ`, through
    `intervalIntegral.integral_eq_sub_of_hasDerivAt`) and
    `Game.stock_const` (the stock under any constant emissions, from any
    `(S, t)`).
*   **Hypotheses found unused.** `InteriorEmissions` and `0 ≤ t`: (8) holds
    for any constant emissions and every `t`. Of `Game.Valid` only
    `absorptionRate_pos` is used, and only `δ ≠ 0`.

## `nashEquilibrium` (calibration)

`Stmt_nashEquilibrium` restates [PZ03], (10) and (11): under
`InteriorEmissions`, the constant emissions
`e_i^N = ē_i - π / (γ (ρ + δ))` form a feedback Nash equilibrium constant in
the stock, and the cost-to-go of player `i` in `Γ(S, t)` is
`F_i(S, t) = π / (ρ (ρ + δ)) · (π / (2 γ (ρ + δ)) + Σ ē - n π / (γ (ρ + δ)) + ρ S)`.

*   **Proof idea.** When the others emit constants, a deviation of player
    `i` is the coalition problem of `K = {i}`. The cost formula of
    `grandCoalition` with `k = 1` shows that the constant
    `max 0 (ē_i - π / (γ (ρ + δ)))` is optimal in every subgame, whatever
    the others' constants are. So these emissions form a constant feedback
    Nash equilibrium. It is also the only one: at any other constant profile
    some player `i` gains `γ / (2ρ) (e_i^N - x̂_i)² > 0` by switching to the
    constant `x̂_i` in `Γ(0, 0)`. Under the interior condition the
    projection is (11). The cost (10) is the cost of `{i}` under constant
    emissions.
*   **Helper lemmas.** In `Lemmas/Value.lean`: `nashEmissions` (the
    projected emissions), `bestEmissions_singleton_nash`, and
    `isConstantFNE_iff` (a constant profile is a feedback Nash equilibrium
    if and only if it is `nashEmissions`, for every valid game). In
    `Proofs.lean`: `nashEmissions_interior` (under `InteriorEmissions`,
    `nashEmissions` is (11)). They rest on the lemmas listed under
    `grandCoalition`.
*   **Hypotheses found unused.** `0 ≤ S` and `0 ≤ t` in the cost formula.
    `InteriorEmissions` is used only through its consequence
    `ē_i ≥ π / (γ (ρ + δ))`. The field `initialStock_nonneg` of
    `Game.Valid` is unused.

## `coalitionValue` (calibration)

`Stmt_coalitionValue` restates [PZ03], (12) and (13): under
`InteriorEmissions`, a constant feedback Nash equilibrium `eN` exists. When
the players outside a coalition `K` of `k` players play any such `eN`, the
constants `e_i^K = ē_i - k π / (γ (ρ + δ))`, `i ∈ K`, are optimal for `K` in
every `Γ(S, t)` with `S, t ≥ 0`, and the minimal cost is
`F(K, S, t) = k π / (ρ (ρ + δ)) · (Σ ē - k² π / (2 γ (ρ + δ)) - (n - k) π / (γ (ρ + δ)) + ρ S)`.

*   **Proof idea.** By `isConstantFNE_iff` the only constant equilibrium is
    `nashEmissions`, which under the interior condition is (11). With the
    outsiders fixed at it, the pointwise minimisation of `grandCoalition`
    gives `ē_i - a_k / γ` for the members, and the value is
    `flowCost K x̂ / ρ + a_k S`. The flow cost evaluates to
    `k a_k² / (2γ) + a_k (Σ ē - k a_k / γ - (n - k) a_1 / γ)`, which is (13).
    It holds for `K = ∅` (both sides are `0`) and `K = I` (it is (6)) as
    well.
*   **Helper lemmas.** In `Lemmas/Value.lean`: `valueConst` (the part of the
    value that does not depend on `S`) and `charFun_eq`
    (`v(K, S, t) = valueConst K + a_k S` at the equilibrium, for every `K`,
    `S` and `t`). In `Lemmas/Interior.lean`: `card_le_numPlayers`,
    `sum_ite_mem` (`Σ_j [j ∈ K ? x : y] = k x + (n - k) y`),
    `valueConst_interior` and `charFun_interior` (`v(K, S, t)` equals (13)).
    They rest on the lemmas listed under `grandCoalition` and
    `nashEquilibrium`.
*   **Hypotheses found unused.** `0 ≤ S` and `0 ≤ t`. The field
    `initialStock_nonneg` of `Game.Valid`.

## `shapleyThreePlayers` (calibration)

`Stmt_shapleyThreePlayers` restates [PZ03], (14): with three players, under
`InteriorEmissions`, a constant feedback Nash equilibrium exists, and at
every such equilibrium the Shapley value of every player in `Γ(S, t)`,
`S, t ≥ 0`, is
`φ_i(v, S, t) = 1 / (2 ρ (ρ + δ)) · (2 π (Σ ē + ρ S) - 9 π² / (γ (ρ + δ)))`.

*   **Proof idea.** The equilibrium is unique (`isConstantFNE_iff`). At it,
    `v(K, S, t)` is (13) for every coalition, singletons and `∅` included
    (`charFun_interior`), so it depends on `K` only through `k = |K|`; call
    it `f(k)`. With three players, the coalitions that contain a player are
    one of size `1`, two of size `2` and one of size `3`. So
    `φ_i = (1/3)(f(1) - f(0)) + 2 · (1/6)(f(2) - f(1)) + (1/3)(f(3) - f(2)) = f(3)/3`,
    which is (14).
*   **Helper lemmas.** In `Lemmas/Shapley.lean`:
    `sum_filter_mem_card_three` (for three players,
    `Σ_{K ∋ i} g(|K|) = g(1) + 2 g(2) + g(3)`, by summing over the fibres
    of `|K|` with `Finset.sum_fiberwise_of_maps_to` and counting each fibre
    by `decide`), `Game.sizeValue` ((13) as a function of `k`) and
    `Game.shapley_eq_sum_card` (the Shapley value as a sum over sizes). They
    rest on `charFun_interior` and the lemmas listed under `coalitionValue`.
*   **Hypotheses found unused.** `0 ≤ S` and `0 ≤ t`. The field
    `initialStock_nonneg` of `Game.Valid`.

## `idpThreePlayers` (calibration)

`Stmt_idpThreePlayers` restates [PZ03], (15): with three players, under
`InteriorEmissions`, a constant feedback Nash equilibrium and an optimal
profile `eI` of the grand coalition in `Γ(S^0, 0)` exist. For every such
pair, the IDP (4) along the cooperative stock is
`β_i(t) = π S^I(t) + 9 π² / (2 γ (ρ + δ)²)` for every `t ≥ 0`.

*   **Proof idea.** An optimal profile of the grand coalition need not be
    constant, but it equals the constant optimum `x̂^I` almost everywhere
    on `(0, ∞)`. Its cost exceeds the optimum by at least
    `γ/2 ∫ e^{-ρτ} Σ_i (e_i(τ) - x̂_i)² dτ`, and a nonnegative integrable
    function with integral `0` vanishes almost everywhere. So the
    cooperative stock is (8) under `x̂^I` for every optimal `eI`. Along it,
    (14) gives `φ_i(t) = A + B S^I(t)` with `B = π / (ρ + δ)`, and
    `dS^I/dt = Σ x̂^I - δ S^I`. Hence
    `β_i = ρ φ_i - φ_i' = ρ A + π S^I - B Σ x̂^I`, which is (15) once
    `Σ x̂^I = Σ ē - 9 π / (γ (ρ + δ))`. The derivative within `[0, ∞)` is
    that of the affine expression, since the two functions agree on
    `[0, ∞)`.
*   **Helper lemmas.** In `Lemmas/Cooperative.lean`: `coopEmissions`
    (`x̂^I`), `isCooperativeOptimal_coop` (it is optimal in every subgame),
    `ae_eq_coop_of_isCooperativeOptimal` (every optimal profile equals it
    almost everywhere after the start), `coopStock_eq` (the cooperative
    stock is `stockPath` under `x̂^I`, through
    `intervalIntegral.integral_congr_ae`), `stockPath_nonneg` and
    `coopStock_zero`. In `Lemmas/IDP.lean`: `hasDerivAt_exp_neg_mul`,
    `stockPath` (`e^{-δτ} S^0 + (C/δ)(1 - e^{-δτ})`),
    `hasDerivAt_stockPath`, and `idp_affine` (the IDP of a function equal to
    `A + B · stockPath` on `[0, ∞)`, with its integrals; used here for its
    first part). In `Proofs.lean`: `sum_coopEmissions_interior`. The value
    of `φ_i` comes from `shapleyThreePlayers`.
*   **Hypotheses found unused.** None of the statement. The field
    `initialStock_nonneg` of `Game.Valid` is used only to keep `S^I(t) ≥ 0`,
    where (14) is stated; the value it gives holds for every `S`.

## `timeConsistentIDP` (calibration)

`Stmt_timeConsistentIDP` restates [PZ03], Proposition 1, with the IDP
property (17), for the model of Section 5 and every valid game, without the
interior condition. A constant feedback Nash equilibrium `eN` and an optimal
profile `eI` of the grand coalition in `Γ(S^0, 0)` exist. For every such
pair, the IDP `β` of (4) along the cooperative stock is integrable against
`e^{-ρt}` on `(0, ∞)`, with `φ_i(v, S^0, 0) = ∫_0^∞ e^{-ρt} β_i(t) dt`
(Definition 1). For every `t ≥ 0`,
`φ_i(v, S^0, 0) = ∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} φ_i(v, S^I(t), t)`
(Definition 2).

*   **Proof idea.** The equilibrium is unique, `nashEmissions`. At it,
    every `v(K, S, t)` is `valueConst K + a_k S`, even where the constraint
    `0 ≤ e_i ≤ ē_i` binds, so the Shapley value is `A_i + B_i S` and does
    not depend on `t`. As in `idpThreePlayers`, the cooperative stock is the
    stock `S^I(t) = e^{-δt} S^0 + (C/δ)(1 - e^{-δt})` under the constant
    optimum, `C = Σ x̂^I`. So `φ_i(t) = A_i + B_i S^I(t)` on `[0, ∞)`, a smooth
    function, and `β_i = ρ φ_i - φ_i'` there. The fundamental theorem of
    calculus applied to `-e^{-ρτ} φ_i(τ)`, whose derivative is
    `e^{-ρτ} β_i(τ)`, gives (3). `e^{-ρt} β_i(t)` is a combination of
    `e^{-ρt}` and `e^{-(ρ+δ)t}`, so it is integrable on `(0, ∞)`, and its
    integral is `A_i + B_i S^0 = φ_i(v, S^0, 0)`, which is (2).
*   **Helper lemmas.** In `Lemmas/Cooperative.lean`: `shapley_affine` (at
    the equilibrium the Shapley value is `A_i + B_i S` for every `S` and
    `t`), with `coopStock_eq`, `coopStock_zero` and
    `isCooperativeOptimal_coop` as under `idpThreePlayers`. In
    `Lemmas/IDP.lean`: `idp_affine` (all its parts: the value of the IDP,
    integrability on `(0, ∞)` and on `[0, t]`, (2) and (3)). In
    `Lemmas/Value.lean`: `charFun_eq`, `isConstantFNE_iff` and
    `exists_isConstantFNE`.
*   **Hypotheses found unused.** The fields `numPlayers_pos` and
    `initialStock_nonneg` of `Game.Valid`.

## `convexGame` (calibration)

`Stmt_convexGame` restates [PZ03], Proposition 2, (18), for every number
of players: under `InteriorEmissions`, a constant feedback Nash equilibrium
exists, and at every such equilibrium the cooperative game `Γ(S, t)`,
`S, t ≥ 0`, is convex for costs. That is,
`v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all coalitions `K` and `M`.

*   **Proof idea.** At the (unique) equilibrium, `v(K, S, t) = f(|K|)` with
    `f` the right-hand side of (13) (`charFun_interior`). Write
    `a = |K ∩ M|`, `|K| = a + p`, `|M| = a + q`; then `|K ∪ M| = a + p + q`.
    The terms of `f` linear in the size cancel, and
    `f(a + p + q) + f(a) - f(a + p) - f(a + q) = π² / (ρ γ (ρ + δ)²) · p q (2 - 3a - 3(p + q)/2)`.
    This is `0` if `p = 0` or `q = 0`, and negative otherwise, since then
    `p + q ≥ 2`. It is the first term of (A.1) of [PZ03] with `k = a + p`,
    `l = a + q`, `x = a`, the stock terms cancelling at one `(S, t)`.
*   **Helper lemmas.** In `Proofs.lean`: `sizeValue_convex` (the
    inequality for the sizes, through the identity above). In
    `Lemmas/Shapley.lean`: `Game.sizeValue`. The lemmas listed under
    `coalitionValue` give `v(K, S, t) = f(|K|)`.
    `Finset.card_union_add_card_inter` gives `|K ∪ M| + |K ∩ M| = |K| + |M|`.
*   **Hypotheses found unused.** `0 ≤ S` and `0 ≤ t`. The field
    `initialStock_nonneg` of `Game.Valid`.
