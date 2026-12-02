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
    `Lemmas/UpperBounds.lean`: `Game.two_mul_sumCost_le`
    (`2 Sum(A) ≤ 5 Sum(P)`).
*   **Hypotheses found unused.** `Valid.numPlayers_pos` and
    `Valid.strategies_nonempty`; the part `IsProfile A` of `IsPureNash A`
    (only the no-deviation inequalities are used). `P` need not be optimal:
    the bound holds against every pure strategy profile.
