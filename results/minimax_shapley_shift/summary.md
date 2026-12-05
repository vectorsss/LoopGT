# Von Neumann-Morgenstern versus Nash-based Shapley values in the Petrosjan-Zaccour game

**Statement.** In every valid game of the model of Petrosjan and Zaccour (JEDC 2003, Section 5),
for any number `n` of players and whether or not an emission bound binds, the Shapley value built
on the von Neumann-Morgenstern characteristic function, in which the players outside a coalition
emit to maximise its cost, equals the Shapley value of Petrosjan and Zaccour, built on the
constant feedback Nash equilibrium, plus the constant

  `s_i = π / (2 ρ (ρ + δ)) · (Σ_j m_j - n m_i)`,  `m_j = min(ē_j, π / (γ (ρ + δ)))`,

in every subgame `Γ(S, t)`. The IDPs along any stock path differ by `ρ s_i`. The two Shapley values
coincide for every player if and only if every `ē_i ≥ π / (γ (ρ + δ))` or all `ē_i` are equal,
and a two-player game with `ē = (0, 1)` and unit parameters has `s = (1/8, -1/8)`.

**Trust level.** L1: `minimaxShapleyShift` is proved in Lean
against the sealed Setup and the sealed challenge `minimax_characteristic_function`, whose
definition of the von Neumann-Morgenstern characteristic function it uses.

**Audit.** `python -m loopgt audit pollution_shapley --only
LoopGT.PollutionShapley.MinimaxShapleyShift.minimaxShapleyShift`: `proved`; axioms `propext`,
`Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is neither sealed nor frozen. The Setup and the
imported challenge are at level `agent`.

**Why it matters.** Petrosjan and Zaccour (Section 4.2) reject the von Neumann-Morgenstern
characteristic function on modelling grounds but never compute what it would change; the
challenge on it leaves that comparison out. The claim gives the comparison exactly, for every
valid game: the change is a constant transfer, so time consistency and the IDP's structure
survive, and it is zero precisely when no player's Nash emission bound cuts off its emission
or all players are alike. It is not zero otherwise: the threat that outsiders emit their maximum
shifts cost onto the players who abate least at the Nash equilibrium. This contrasts with
Gromova, Marova and Gromov (Journal of Dynamics and Games 2020, Proposition 4.4), who find the
two Shapley values equal in a pollution game with interior controls, and shows that their
coincidence does not extend to the corner solutions that the bounds of [PZ03] allow. Gromova
and Plekhanova (Contributions to Game Theory and Management 2015) are reported, by the first
review, to find such values different, numerically, in a two-player model with absorption and a
binding bound. The claim gives the difference in closed form, in [PZ03]'s model, for any `n`.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 2: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261203T224945Z-reviewer-claude-code-d9c7` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261203T224625Z-explorer-claude-code-c423` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   G. Zaccour, *Computation of characteristic function values for linear-state differential games*, Journal of Optimization Theory and Applications 117(1) (2003) 183-194, https://doi.org/10.1023/A:1023612725533.
    *   E. Marova, E. Gromova, P. Barsuk and A. Shagushina, *On the effect of the absorption coefficient in a differential game of pollution control*, Mathematics 8(6) (2020) 961, https://doi.org/10.3390/math8060961.
