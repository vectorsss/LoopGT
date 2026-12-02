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
