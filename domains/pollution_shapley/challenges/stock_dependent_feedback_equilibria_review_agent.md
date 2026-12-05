# Challenge review: `pollution_shapley@stock_dependent_feedback_equilibria`

Run: `runs/20261205T122331Z-setup_reviewer-claude-code-d229` (Setup
Reviewer, unattended). Before I opened the challenge's files, I wrote
`notes_question.md` in the run directory. It says what a faithful statement
must say. The JSON file is of kind `conjecture` and names no baseline, so
step 2 (baselines) did not apply.

Files reviewed:

*   `domains/pollution_shapley/challenges/stock_dependent_feedback_equilibria.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/StockDependentFeedbackEquilibria.lean`
    (unchanged since the earlier seal; its review is repeated here because
    the unit is reviewed as a whole)
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/StockDependentFeedbackEquilibria/Calibration.lean`
    (new), and I read `Calibration/Proof.lean` to see how the targets are
    proved.

Sources read:

*   [PZ03], in full, from the owner's copy `notes/sources/pz2003.pdf`.
    These passages matter here. Section 3, Step 2, asks for "stationary
    strategies" and a feedback Nash equilibrium through the HJB equations.
    Section 3 defines the subgames `Γ(S, t)`. Section 4.2 says: "In the event
    that our Step 2 gives multiple equilibria, we could still compute a
    Shapley value for each of them". Section 5 gives `0 ≤ e_i ≤ ē_i`, and
    Section 5.2 gives (11), with "Nash emission strategy is constant".
*   [JW20] N. Jaakkola and F. Wagener, TI 2020-020/II. I read the title page
    and Section 1 from https://papers.tinbergen.nl/20020.pdf, and the title,
    authors, number and year match. The phrase the docstring quotes is
    verbatim: "The alternative is either to just ignore discontinuous
    strategies, or to ensure existence and uniqueness by imposing Lipschitz
    continuity on allowed strategies." The sentence before it describes the
    "typical solution", where a player's strategy set depends on the others'
    strategies.
*   [BFFGLR25] arXiv:2501.01749v1. A fetch read Section 2.2.2, Definition
    2.10, Remark 2.11 and Proposition 2.14, and the authors and title match.
    In Section 2.2.2, a measurable feedback map is admissible if the
    closed-loop equation "admits a unique solution" that meets the
    constraints. Definition 2.10 is a Markov-Nash equilibrium against
    admissible deviations. Remark 2.11 says: "there is no difference between
    optimizing over open-loop controls or over closed-loop (Markovian)
    controls". The docstring's account is right.

Checks run:

*   `lake build LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria`:
    Build completed successfully.
*   `lake build LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration`:
    Build completed successfully.
*   `lake build ...Calibration.Proof`: Build completed successfully, and
    `Proof.lean` holds no `sorry`. The audit in the task reports all eight
    targets proved from `propext`, `Classical.choice` and `Quot.sound`.
*   `python -m loopgt selftest pollution_shapley`: the checkers pass their
    fixtures. `python -m loopgt freeze check`: frozen files OK.
    `python -m loopgt status`: ledger OK.

## The statement

`stmt := Witness family (fun G => ∃ φ, IsStationaryFNE G φ ∧ DependsOnStock G φ)`,
the answer yes to the first part of Q10. I compared it with my notes.

*   **Strategies** (`IsStrategyProfile`). Each `φ_i : ℝ → ℝ` has no time
    argument, so it is stationary (Step 2). It is locally Lipschitz and
    bounded in `[0, ē_i]` at every stock (Section 5). Being continuous, it
    is measurable. The class is an open choice (below).
*   **Stock path** (`IsStockPath`, `realised`). `X` is a fixed point,
    `X(τ) = Game.stock (φ ∘ X) S t τ` for `τ ≥ t`. That is the integral form
    of (1), and the profile it realises must be `Admissible`, so the integral
    is never Lean's default value. Locally Lipschitz bounded strategies give
    exactly one absolutely continuous solution from every `(S, t)`. They do
    so for the profile and for every admissible open-loop deviation of one
    player. So the `∀ X` and `∀ Y` clauses each range over a single path on
    `[t, ∞)`. Values before `t` enter only measurability and not the costs.
*   **Equilibrium** (`IsStationaryFNE`). The condition is imposed in every
    `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`, so it is feedback, or subgame
    perfect, as Step 2 requires. Existence of the path is a conjunct. The
    deviation is an admissible open-loop path `d`, and
    `IsStockPath G (deviation G φ i d Y) Y S t` passes the deviation's own
    path `Y` to the others' strategies, so they react to it. The
    comparison is the weak inequality on the cost `W_i`, in the direction
    for costs. On constant profiles the definition reduces to the sealed
    `Game.IsConstantFNE`, as the docstring says. The target `witness`
    confirms this on three games.
*   **Depends on the stock** (`DependsOnStock`). Some player's strategy
    takes two values at stocks `S, S' ≥ 0`. A strategy in the class is
    continuous, so if it is not constant on `[0, ∞)` it differs from every
    constant at some `S₁ ≥ 0`. The emissions along the path from `(S₁, t)`
    then differ from it on an interval of time, a set of positive measure,
    for one player. This is the faithful reading of my notes, and it
    excludes changes made only at negative stocks.
*   **Games.** `Witness family`: some valid game of the sealed Setup, with
    no further restriction. A "yes" needs one game. `¬ stmt` says that no
    valid game has such an equilibrium in this class.
*   **Not trivial.** If at most one player has `ē_i > 0`, that player faces
    a linear problem with a strictly convex cost (`γ > 0`). Its optimal
    emission is then constant almost everywhere, so its strategy is constant
    on `[0, ∞)`. So `stmt` needs two players whose feedbacks interact.
    Neither answer follows from a short argument. A "no" would need a
    uniqueness theorem beyond [BFFGLR25], Proposition 2.14, which covers
    affine feedbacks without control constraints.
*   **Imports.** The challenge imports only the Setup, which imports the
    Core and Mathlib. `Calibration.lean` imports only the challenge.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`, `stmt : Prop`) | none | none. [PZ03] gives only the constant equilibrium (11). [JW20] and [BFFGLR25] treat other models or classes and are cited as context. | right |

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Strategies` | [PZ03], Section 3, Step 2 ("stationary") | right | maps the stock to an emission, with no time argument |
| `IsStrategyProfile` | [PZ03], Section 5 (`0 ≤ e_i ≤ ē_i`); [JW20], Section 1 | right | locally Lipschitz, an open choice that the docstring documents |
| `realised` | [PZ03], Section 3, Step 2 | right | `e_j(τ) = φ_j(X(τ))` |
| `deviation` | [PZ03], Section 3, Step 2; [BFFGLR25], Remark 2.11 | right | the others play `φ_j(Y(τ))` on the deviation's own path |
| `IsStockPath` | [PZ03], (1); sealed `Game.stock`, `Game.Admissible` | right | fixed point, absolutely continuous solution, never a junk integral |
| `IsStationaryFNE` | [PZ03], Section 3, Step 2, (9) | right | every `S, t ≥ 0`; the path must exist; `Y` in both places; weak inequality on costs |
| `DependsOnStock` | Q10; [PZ03], Sections 2 and 4.2 | right | some player; only stocks `≥ 0` |
| `stmt` | Q10, first part | right | `Witness family`, the answer yes |
| JSON `kind`, `calibration` | `docs/domain_packs.md`, "Challenges" | right | `conjecture`, no sides; one `witness` and seven `distinguish` targets; each `theorem` and `statement` name matches the files |
| `Stmt_witness` (`witness`) | [PZ03], (11) | right | Three valid games have an equilibrium of the class: the constant `max 0 (ē_i - 1/2)` in `game1`, `game2` and `game4` (`game4` is outside `InteriorEmissions`). So `IsStationaryFNE` is satisfiable and admits (11), and `¬ stmt` does not hold through an empty class. |
| `Stmt_feedbackDeviation` (misreading 1) | [PZ03], Section 3, Step 2 | right | I checked the arithmetic. The path is `X = e^{-τ/2}`; `Y ≡ 1` under the deviation `1/2`; the open-loop stock is `1/2 + e^{-τ/2} - e^{-τ}/2`, about `0.923` at `τ = 1`. The target tests `deviation`. How `IsStationaryFNE` uses it is checked by reading (Suggestion 1). |
| `Stmt_dependsOnStock` (misreading 2) | [PZ03], Sections 2, 4.2 | right | `max 0 (min (1/2) (1/2+S))` is in the class, is `1/2` on `S ≥ 0` and `0` at `-1`. The one-point change at `0` is outside the class. |
| `Stmt_somePlayer` (misreading 2, every player) | Q10 | right | In `game4`, player 0 can emit only `0`. Player 1's `clip(S)` depends on the stock. |
| `Stmt_allSubgames` (misreading 3) | [PZ03], Section 3 | right | `max (1/2) (min S 1)` emits `1/2` along the path from `(0, 0)`. From `S = 1` it costs `1`, against `7/8` for the constant `1/2`. The version that checks only `Γ(S^0, 0)` accepts it, and the definition rejects it. |
| `Stmt_pathExists` (misreading 4) | [PZ03], (1) | right | The step strategy has no stock path from `(1/2, 0)`. The proof of `¬ IsStationaryFNE` uses the existence conjunct. Without that conjunct and without the class, it is an equilibrium vacuously. Read as a Filippov solution, it stays at `1/2`. |
| `Stmt_admissibleStrategies` (misreading 5) | [PZ03], Section 5 | right | With `ē = 0` the only strategy is `0`. The class excludes a strategy that emits `2 > ē`. |
| `Stmt_notEveryGame` (misreading 7, `Holds`) | [PZ03], Sections 2, 5 | right | `game3` is valid and has no stock-dependent equilibrium. |
| Calibration docstring, "Misreadings without a target" | task's misreadings 6, 7 (restrictions), 8 | right | 6 and 8 concern the second part, which the challenge does not define. For 7, a restricted `stmt` differs from `stmt` only through the unknown answer, so no provable fact separates them, and by reading, `stmt` has no restriction. |
| module docstrings | [PZ03], [JW20], [BFFGLR25] | right | I checked the citations and the quotation (above) |

### Misreadings of the task

| Misreading | Ruled out by |
|---|---|
| 1 (open-loop deviation) | `feedbackDeviation` for `deviation`, and reading for its use in `IsStationaryFNE` (see Suggestion 1 on why no stronger target exists) |
| 2 (not constant on `ℝ`; one stock; every player) | `dependsOnStock`, `somePlayer` |
| 3 (initial subgame only) | `allSubgames` |
| 4 (any solution, vacuity, Filippov) | `pathExists` |
| 5 (no bounds, no measurability) | `admissibleStrategies`; the class is continuous, so it is measurable |
| 6 (characteristic function) | cannot be stated: the challenge defines no characteristic function on a stock-dependent equilibrium |
| 7 (`Holds`; restricted family) | `notEveryGame`; a restriction cannot be told apart without the answer, and `stmt` has none |
| 8 (convexity direction, place, quantifier) | cannot be stated: the second part is left out |

## Required changes

none

## Suggestions

1.  Two readings of misreading 1 are possible. One passes the profile's
    path `X` in place of `Y` inside `IsStationaryFNE`. `Stmt_feedbackDeviation`
    tests the definition `deviation` and would still hold under that reading.
    No provable target on `IsStationaryFNE` can tell the two apart.
    Within the class, an equilibrium under open-loop deviations has
    `φ_i ≡ e^N_i` on `[0, ∞)`, by strict convexity and continuity, and so it
    is also an equilibrium of the challenge. The two definitions therefore
    differ exactly when `stmt` holds. The calibration's docstring could
    record this argument, so that a later reader knows why the target
    stops at `deviation` and that the wiring is checked by reading.
2.  [JW20], in the passage the docstring quotes, goes on to say that
    restricting to Lipschitz strategies is "also problematic", because in
    their model the resulting equilibrium is Pareto-dominated by every
    discontinuous one. The module docstring could mention this caveat next
    to the remark that `¬ stmt` leaves discontinuous strategies open.
3.  As the earlier round suggested, a lemma `isStationaryFNE_const_iff` in
    the domain's `Lemmas/` would prove in Lean that the definition reduces
    to `Game.IsConstantFNE` on constant profiles. `witness` checks this
    only on three games.

## Open choices

1.  Strategy class. [PZ03] says only "stationary" and assumes a
    differentiable value function. The challenge takes locally Lipschitz
    strategies with values in `[0, ē_i]`, so `stmt` is stronger, and
    `¬ stmt` weaker, than the same statement over all measurable feedbacks.
    The docstring says so.
2.  Solution concept for the stock: the absolutely continuous
    (Carathéodory) solution of (1), required to exist. Within the class it
    is also unique.
3.  Deviations are admissible open-loop paths, as in the sealed
    `IsConstantFNE`. Against fixed feedbacks of the others, this is
    equivalent to feedback deviations ([BFFGLR25], Remark 2.11).
4.  "For the games of the Setup" is read existentially: `stmt` asks for
    some valid game, and `¬ stmt` covers every valid game.
5.  "Depends on the stock" means some player's strategy is not constant on
    `[0, ∞)`. Values at negative stocks are ignored.
6.  The second part of Q10 is not stated: the characteristic function, the
    Shapley value, the IDP and convexity on a stock-dependent equilibrium.
    It is conditional on a yes to the first part, and it would need new
    definitions, because the sealed `charFun` fixes the outsiders at
    constant emissions.

## Doubts for a human

none

VERDICT: APPROVE
