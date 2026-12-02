# Calibration of `affine_congestion`

The source is G. Christodoulou and E. Koutsoupias, *The price of anarchy of
finite congestion games*, STOC 2005 ([CK05]): atomic congestion games with
affine latencies `f_e(k) = a_e k + b_e`, `a_e, b_e ≥ 0`, their pure Nash
equilibria, and the pure price of anarchy of the sum and of the maximum social
cost (Section 3, Theorems 1 to 8). The audit
(`python -m loopgt audit affine_congestion`) is what certifies the proofs;
this file only explains them. Sections follow the order of `domain.json`.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that some game satisfies the standing assumptions
`Game.Valid`, so results about the family are not vacuously true.

*   **Proof idea.** The witness is `trivialGame 1`: one player, no
    facilities, and the single strategy `∅`. It has a player, every player has
    a strategy, and the conditions on the coefficients hold vacuously because
    there are no facilities.
*   **Helper lemmas.** `trivialGame` and `trivialGame_valid` in `Proofs.lean`:
    the game with `n` players, no facilities and the strategy `∅`, valid for
    `n ≥ 1`.
*   **Hypotheses found unused.** None (the condition of the `Witness` is
    `True`).

## `sumUpperBound` (calibration)

`Stmt_sumUpperBound` restates [CK05], Theorem 1: for congestion games with
affine latencies, the pure price of anarchy of the sum social cost is at most
`5/2`. Every pure Nash equilibrium `A` and every pure strategy profile `P` of
a valid game satisfy `Sum(A) ≤ 5/2 Sum(P)`; the `Witness` conjunct is
`trivialGame 1`.

*   **Proof idea.** The proof of [CK05] with `a_e` and `b_e` kept. Each player
    `i` deviates to `P_i`; the deviation puts at most `n_e(A) + 1` players on
    each facility of `P_i`, so `Sum(A) ≤ ∑_e n_e(P) f_e(n_e(A) + 1)` after
    double counting. Lemma 1 of [CK05], `3 β (α + 1) ≤ α² + 5 β²` for natural
    numbers, applied to the `a_e` part facility by facility, and
    `3 b_e n_e(P) ≤ b_e n_e(A) + 5 b_e n_e(P)`, give
    `3 Sum(A) ≤ Sum(A) + 5 Sum(P)`, since `Sum(X) = ∑_e n_e(X) f_e(n_e(X))`.
*   **Helper lemmas.** In `Lemmas/Basic.lean`: `Game.sum_sum_mem_eq` (double
    counting: `∑_i ∑_{e ∈ X_i} g(e) = ∑_e n_e(X) g(e)`),
    `Game.load_deviate_of_mem` and `Game.cost_deviate` (the load and the cost
    after a unilateral deviation), `Game.cost_deviate_le` (the deviation
    costs at most `∑_{e ∈ S} f_e(n_e(A) + 1)`), `Game.sumCost_eq`
    (`Sum(X) = ∑_e n_e(X) f_e(n_e(X))`), and `lemma1` (Lemma 1 of [CK05],
    proved by cases on `β ≤ 1` and with `(2α - 3β)² ≥ 0` otherwise). In
    `Lemmas/UpperBounds.lean`: `Game.three_mul_sum_le` (Lemma 1 summed over
    the facilities, `3 ∑_e n_e(P) f_e(n_e(A) + 1) ≤ Sum(A) + 5 Sum(P)` for all
    profiles) and `Game.two_mul_sumCost_le` (`2 Sum(A) ≤ 5 Sum(P)`).
*   **Hypotheses found unused.** `Valid.numPlayers_pos` and
    `Valid.strategies_nonempty`; the part `IsProfile A` of `IsPureNash A`
    (only the no-deviation inequalities are used). `P` need not be optimal:
    the bound holds against every pure strategy profile.

## `sumLowerBound` (calibration)

`Stmt_sumLowerBound` restates [CK05], Theorem 2: for every number of players
`N ≥ 3`, every value below `5/2` is exceeded by a valid game with `N` players,
so the pure price of anarchy of the sum social cost is `5/2`.

*   **Proof idea.** The game of [CK05] for three players: facilities
    `h_0, h_1, h_2, g_0, g_1, g_2` with `f(k) = k`, and player `i` chooses
    between `P_i = {h_i, g_i}` and `A_i = {g_{i+1}, h_{i-1}, h_{i+1}}`. At `A`
    each `h` carries two players and each `g` one, so every player pays `5`;
    at `P` every player pays `2`; a switch from `A_i` to `P_i` also costs
    `3 + 2 = 5`, so `A` is a pure Nash equilibrium with `Sum(A) = 15` and
    `Sum(P) = 6`. For `N > 3` the proof does not use the paper's cyclic game
    on `N` players: it adds `N - 3` players whose only strategy is `∅`. They
    load no facility and pay `0` at every profile, so the equilibrium and both
    sums are unchanged. The loads and costs of the three-player game are
    computed by `fin_cases` and `simp`.
*   **Helper lemmas.** In `Lemmas/Model.lean`: `Model`, a congestion game over
    arbitrary finite types of players and facilities, its `Game`
    `Model.toGame` through an equivalence of the players with `Fin N`, and
    the transfer lemmas `Model.isPureNash_lift`, `Model.isProfile_lift`,
    `Model.sumCost_lift`, `Model.valid_toGame`; `Model.load_eq_sum` and
    `Model.cost_update` (the cost after a unilateral deviation). In
    `Lemmas/SumLowerBound.lean`: the game `SumLowerBound.model N` on the
    players `Fin 3 ⊕ Fin (N - 3)`, its loads and costs, `SumLowerBound.isNash`
    and `SumLowerBound.sumExceeds_of_lt`.
*   **Hypotheses found unused.** None. `N ≥ 3` is used to count the players,
    `3 + (N - 3) = N`.

## `symmetricSumUpperBound` (calibration)

`Stmt_symmetricSumUpperBound` restates [CK05], Theorem 3: for symmetric
congestion games with affine latencies and `N ≥ 1` players, the pure price of
anarchy of the sum social cost is at most `(5N - 2)/(2N + 1)`. The `Witness`
conjunct is `trivialGame N`, which is symmetric.

*   **Proof idea.** In a symmetric game every player `i` may switch to every
    `P_j`. After such a switch a facility `e ∈ P_j` carries `n_e(A)` players
    if `e ∈ A_i` and `n_e(A) + 1` otherwise, so summing over the players,
    `∑_i c_i(A_{-i}, P_j) = ∑_{e ∈ P_j} (N f_e(n_e(A)) + a_e (N - n_e(A)))`.
    Summing over `j` and double counting give
    `N Sum(A) ≤ ∑_e n_e(P) (N f_e(n_e(A)) + a_e (N - n_e(A)))`. Facility by
    facility, with `x = n_e(A)` and `y = n_e(P)`,
    `3 ((N-1) x y + N y) ≤ (N-1) x² + (5N-2) y²`, which is `N - 1` times
    Lemma 1 plus `3 (y² - y) ≥ 0`; and `3 N b_e y ≤ (N-1) b_e x + (5N-2) b_e y`
    because `N ≥ 1`. Hence `3N Sum(A) ≤ (N-1) Sum(A) + (5N-2) Sum(P)`.
*   **Helper lemmas.** In `Lemmas/Basic.lean`: `Game.cost_deviate`,
    `Game.sum_sum_mem_eq`, `Game.sumCost_eq`, `lemma1` (see
    `sumUpperBound`). In `Lemmas/UpperBounds.lean`: `Game.sum_cost_deviate`
    (the sum over the players of their deviations to one strategy) and
    `Game.sumCost_le_of_isSymmetric`
    (`(2N + 1) Sum(A) ≤ (5N - 2) Sum(P)`).
*   **Hypotheses found unused.** `Valid.strategies_nonempty`; the part
    `IsProfile A` of `IsPureNash A`. As for Theorem 1, `P` need not be
    optimal.

## `symmetricSumLowerBound` (calibration)

`Stmt_symmetricSumLowerBound` restates [CK05], Theorem 4: for every `N ≥ 1`,
every value below `(5N - 2)/(2N + 1)` is exceeded by a valid symmetric game
with `N` players.

*   **Proof idea.** The construction of [CK05] with `α_1 = N + 2` and
    `α_2 = 2`, written with weights instead of copies of facilities. The
    facilities are the triples `(j, a, b)` of players: `(j, i, i)` has slope
    `N + 2` (the paper's `α_1` facilities of `j` and `i`), and `(j, a, b)`
    with `a ≠ b` has slope `1`, so that the two triples of a pair `{a, b}`
    carry the paper's `α_2 = 2`. Every player may choose any
    `P_j = {(j, a, b)}` or any `A_i = {(j, a, b) : a = i or b = i}`. At `A`
    the diagonal facilities carry one player and the others two, so every
    player pays `N (5N - 2)`; at `P` every facility carries one player, so
    every player pays `N (2N + 1)`. A switch from `A_i` to `P_j` costs exactly
    `N (5N - 2)`; a switch to `A_k` costs at least `c_k(A) = N (5N - 2)`. The
    sums over `Fin N × Fin N` are evaluated by inclusion and exclusion over
    the row and the column of `i`.
*   **Helper lemmas.** In `Lemmas/Model.lean`: the transfer lemmas (see
    `sumLowerBound`), `Model.isSymmetric_toGame`, and the sums
    `sum_ite_eq_row`, `sum_ite_eq_col` (a sum over `Fin N` that takes one
    value at `i` and another elsewhere) and `sum_cross` (a sum over the row
    and the column of `i`). In `Lemmas/SymSumLowerBound.lean`: the game
    `SymSumLowerBound.model N`, the loads `load_eqStrat` and `load_optStrat`,
    the costs `cost_eqStrat`, `cost_optStrat` and `cost_deviate_optStrat`,
    `SymSumLowerBound.isNash` and `SymSumLowerBound.sumExceeds_of_lt`.
*   **Hypotheses found unused.** None. `N ≥ 1` gives a player, which `Valid`
    requires.

## `maxUpperBound` (calibration)

`Stmt_maxUpperBound` restates [CK05], Theorem 5: the pure price of anarchy of
the maximum social cost is `O(√N)`. One constant `C` works for every number of
players `N ≥ 1`; the proof takes `C = 1 + √(5/2)`. The `Witness` conjunct is
`trivialGame N`.

*   **Proof idea.** The proof of [CK05] with `a_e` and `b_e` kept. Player `i`
    deviates to `P_i`, and every facility of `P_i` carries at least one player
    at `P`, so `c_i(A) ≤ c_i(P) + ∑_{e ∈ P_i} a_e n_e(A)`. With
    `s = √(5N/2)`, the inequality `2 s t ≤ s² + t²` applied to
    `t = n_e(A)` and weighted by `a_e` replaces the paper's Cauchy-Schwarz
    step: `2 s ∑_{e ∈ P_i} a_e n_e(A) ≤ s² ∑_{e ∈ P_i} a_e + ∑_e a_e n_e(A)²
    ≤ s² Max(P) + Sum(A)`, and `Sum(A) ≤ 5/2 Sum(P) ≤ 5N/2 Max(P) = s² Max(P)`
    by Theorem 1. Hence `c_i(A) ≤ (1 + √(5N/2)) Max(P)` for every `i`, and
    `1 + √(5N/2) ≤ (1 + √(5/2)) √N` because `√N ≥ 1`.
*   **Helper lemmas.** In `Lemmas/UpperBounds.lean`:
    `Game.two_mul_sumCost_le` (Theorem 1, see `sumUpperBound`),
    `Game.cost_le_maxCost` and `Game.maxCost_le` (the maximum of finitely
    many costs, through `le_ciSup` and `ciSup_le`), `Game.maxCost_nonneg`,
    `Game.sumCost_le_mul_maxCost` (`Sum(X) ≤ N Max(X)`),
    `Game.one_le_load_of_mem`, `Game.sum_slope_mul_load_sq_le`
    (`∑_{e ∈ S} a_e n_e(A)² ≤ Sum(A)`), `Game.sum_slope_le_cost`
    (`∑_{e ∈ P_i} a_e ≤ c_i(P)`), `Game.cost_le_cost_add` and
    `Game.maxCost_le_of_isPureNash` (`Max(A) ≤ (1 + √(5N/2)) Max(P)`).
*   **Hypotheses found unused.** `Valid.strategies_nonempty`; the part
    `IsProfile A` of `IsPureNash A`. `P` need not minimise `Max`.

## `maxLowerBound` (calibration)

`Stmt_maxLowerBound` restates [CK05], Theorem 6, along the family of its
proof: for every `k ≥ 2`, every value below `k` is exceeded by a valid game
with `k^2 - k + 1` players, so the pure price of anarchy of the maximum social
cost is `Ω(√N)`.

*   **Proof idea.** The construction of [CK05]. Player `1` has a single
    strategy, `k` facilities with `f(n) = n`. Each of them is shared at the
    equilibrium by `k - 1` further players, `k (k - 1)` in all, and each of
    these may instead use a private strategy that costs `k`. In [CK05] the
    private strategy is `k` facilities with `f(n) = n`; the proof uses one
    facility with `f(n) = k n` instead, which costs the same to its only
    user. At the equilibrium `A` player `1` pays `k · k` and every other
    player `k`, which is also what its private strategy would cost, so `A` is
    a pure Nash equilibrium; at `P` every player pays `k`. So
    `Max(A) ≥ k² = k Max(P)`. The players are indexed by
    `Option (Fin k × Fin (k - 1))`, which has `k^2 - k + 1` elements.
*   **Helper lemmas.** In `Lemmas/Model.lean`: the transfer lemmas (see
    `sumLowerBound`) and `Model.maxCost_lift`. In
    `Lemmas/MaxLowerBound.lean`: the game `MaxLowerBound.model k`, its loads
    `load_eqProfile` and `load_optProfile`, the costs
    `cost_eqProfile_none`, `cost_eqProfile_some` and `cost_optProfile`,
    `MaxLowerBound.isNash`, `MaxLowerBound.card_players` and
    `MaxLowerBound.maxExceeds_of_lt`. Mathlib's `le_ciSup` and `ciSup_const`
    evaluate the maxima.
*   **Hypotheses found unused.** `2 ≤ k` is used only as `1 ≤ k`: the
    construction also works for `k = 1`, a one-player game with ratio `1`,
    which the statement leaves out.

## `symmetricMaxUpperBound` (calibration)

`Stmt_symmetricMaxUpperBound` restates [CK05], Theorem 7: for symmetric
congestion games with affine latencies, the pure price of anarchy of the
maximum social cost is at most `5/2`. The `Witness` conjunct is
`trivialGame 1`.

*   **Proof idea.** The proof of [CK05] with `a_e` and `b_e` kept. In a
    symmetric game player `i` may switch to every `P_j`, and each switch
    costs at most `∑_{e ∈ P_j} f_e(n_e(A) + 1)`; summing over `j` and double
    counting give `N c_i(A) ≤ ∑_e n_e(P) f_e(n_e(A) + 1)`. Lemma 1 bounds
    this by `1/3 Sum(A) + 5/3 Sum(P)`, Theorem 1 by `5/2 Sum(P)`, and
    `Sum(P) ≤ N Max(P)`. Dividing by `N` gives `c_i(A) ≤ 5/2 Max(P)` for
    every `i`.
*   **Helper lemmas.** In `Lemmas/Basic.lean`: `Game.cost_deviate_le`,
    `Game.sum_sum_mem_eq` (see `sumUpperBound`). In
    `Lemmas/UpperBounds.lean`: `Game.three_mul_sum_le`,
    `Game.two_mul_sumCost_le`, `Game.sumCost_le_mul_maxCost`,
    `Game.maxCost_le` (see `maxUpperBound`) and
    `Game.maxCost_le_of_isSymmetric` (`Max(A) ≤ 5/2 Max(P)`).
*   **Hypotheses found unused.** `Valid.strategies_nonempty`; the part
    `IsProfile A` of `IsPureNash A`. `P` need not minimise `Max`.

## `symmetricMaxLowerBound` (calibration)

`Stmt_symmetricMaxLowerBound` restates [CK05], Theorem 8, for every number of
players `N ≥ 3`: every value below `(5N + 1)/(2N + 2)` is exceeded by a valid
symmetric game with `N` players.

*   **Proof idea.** The construction of [CK05], written with weights instead
    of copies of facilities. Write `N = n + 1`; player `1` is apart, and the
    other `n` players play the construction of Theorem 4 on the facilities
    `(j, a, b)`, where `j` ranges over all `N` players and `a`, `b` over the
    other `n`: slope `α = (n - 1)(n + 6)` on the diagonal `a = b` (the paper's
    `α_1 = (N - 2)(N + 5)`), slope `γ = n - 2` elsewhere (the two triples of a
    pair carry the paper's `α_2 = 2(N - 3)`; for `N = 3` they are free). A
    private facility with slope `β = n (n - 1)(5n + 6)` forms the strategy
    `B`. The common strategies are every `P_j = {(j, a, b)}`, every
    `A_i = {(j, a, b) : a = i or b = i}` and `B`. At the equilibrium player
    `1` uses `B` and pays `β`, and every other player `i` uses `A_i` and pays
    `(n + 1)(α + 4(n - 1)γ)`; at the optimum every player pays
    `n (α + (n - 1)γ) = n (n - 1)(2n + 4)`, so the ratio is
    `(5n + 6)/(2n + 4) = (5N + 1)/(2N + 2)`. The switches to some `P_j` cost
    exactly the current cost, for player `1` (this fixes `β`) and for the
    others (this is the paper's condition
    `(N - 3) α_1 = (N - 2)(N + 5)/2 · α_2`). The other switches cost more:
    player `1` to `A_i` pays `8 n (n + 1)(n - 1) ≥ β`; player `i` to `B` pays
    `2β`; player `i` to `A_k` pays at least `c_k(A) = c_i(A)`.
*   **Helper lemmas.** In `Lemmas/Model.lean`: the transfer lemmas (see
    `sumLowerBound` and `maxLowerBound`), `Model.isSymmetric_toGame`, and the
    sums `sum_ite_eq_row`, `sum_ite_eq_col`, `sum_cross` and `sum_ite_or_eq`
    (the number of `x` equal to `a` or `b`). In
    `Lemmas/SymMaxLowerBound.lean`: the game `SymMaxLowerBound.model n`, its
    loads, the costs `cost_eqProfile_some`, `cost_eqProfile_none`,
    `cost_optStrat`, the four deviation costs `cost_deviate_*`,
    `SymMaxLowerBound.isNash` and `SymMaxLowerBound.maxExceeds_of_lt`.
*   **Hypotheses found unused.** None. `N ≥ 3` makes the slope `γ = N - 3`
    nonnegative and the optimal cost `n (n - 1)(2n + 4)` positive.
