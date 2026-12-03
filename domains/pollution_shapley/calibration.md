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
