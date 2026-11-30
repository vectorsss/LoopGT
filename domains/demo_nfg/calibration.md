# Calibration of `demo_nfg`

The source is textbook definitions, with no paper: two-player games with integer
payoffs, pure Nash equilibria, the prisoner's dilemma and matching pennies.
Every nonempty and calibration target in `domain.json` is proved; the audit
(`python -m loopgt audit demo_nfg`) is what certifies that, and this
file only explains the proofs.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that `family`, the family of all two-by-two games, has an
instance that satisfies its standing assumption, so results about it are not
vacuously true.

*   **Proof idea.** The witness is `prisonersDilemma`. The standing assumption
    `family.valid` is `True` and so is the condition of the `Witness`, so both
    are closed by `trivial`.
*   **Helper lemmas.** None.
*   **Hypotheses found unused.** None (the statement has no hypotheses, and
    `family.valid` is `True`).

## `prisonersDilemmaHasPureNash` (calibration)

`Stmt_prisonersDilemmaHasPureNash` says that the prisoner's dilemma (the
standard textbook game; no theorem number) has a pure Nash equilibrium.

*   **Proof idea.** The witness is mutual defection `(1, 1)`. Against a
    defector, switching to cooperation lowers a player's payoff from `-2` to
    `-3`, so neither player gains by a unilateral deviation. After `IsPureNash`
    is unfolded, `decide` checks the finitely many deviations over `Fin 2` by
    kernel evaluation.
*   **Helper lemmas.** `prisonersDilemma_isPureNash_defect` (`Proofs.lean`):
    `(1, 1)` is a pure Nash equilibrium of `prisonersDilemma`.
*   **Hypotheses found unused.** None (the statement has no hypotheses).

## `matchingPenniesNoPureNash` (calibration)

`Stmt_matchingPenniesNoPureNash` says that matching pennies (the standard
textbook game; no theorem number) has no pure Nash equilibrium.

*   **Proof idea.** At every action pair one player gains by switching: at a
    match the column player gets `-1` and can get `1` by switching, and at a
    mismatch the row player gets `-1` and can get `1` by matching. The helper
    lemma checks all four pairs with `decide` after unfolding `IsPureNash`;
    the target then follows by `rintro` on the existential.
*   **Helper lemmas.** `matchingPennies_not_isPureNash` (`Proofs.lean`): no
    action pair `(i, j)` is a pure Nash equilibrium of `matchingPennies`.
*   **Hypotheses found unused.** None (the statement has no hypotheses).
