# Setup review: demo_nfg

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: textbook definitions (no paper).

| Item | Source | Status | Notes |
|---|---|---|---|
| `Bimatrix m n`: integer payoffs, row player picks `Fin m`, column player picks `Fin n` | definition | [ ] | |
| `IsPureNash`: no profitable unilateral pure deviation, weak inequalities | definition | [ ] | |
| `prisonersDilemma`: action 0 = cooperate, 1 = defect; payoffs (-1,-1), (-3,0), (0,-3), (-2,-2) | standard | [ ] | must match `fixtures/valid/prisoners_dilemma_pure.json` |
| `matchingPennies`: row wins on a match | standard | [ ] | must match `fixtures/valid/matching_pennies_mixed.json` |
| `family`: all 2 x 2 games, `valid` is `True` | definition | [ ] | no standing assumptions |
| `Stmt_nonempty`: a valid instance exists | non-emptiness target | [ ] | |
| `Stmt_prisonersDilemmaHasPureNash` | calibration target | [ ] | |
| `Stmt_matchingPenniesNoPureNash` | calibration target | [ ] | |
| `checkers.py`: `mixed_nash` checks all pure deviations with exact rationals | Nash's definition | [ ] | pure deviations suffice by linearity |

Open choices made by the Modeler: none.

Reviewer: ____  Date: ____
