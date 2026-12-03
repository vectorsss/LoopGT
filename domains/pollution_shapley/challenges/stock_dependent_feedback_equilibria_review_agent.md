# Challenge review: `pollution_shapley@stock_dependent_feedback_equilibria`

Run: `runs/20261203T020242Z-setup_reviewer-claude-code-dc39` (Setup
Reviewer, unattended). Before I opened the Lean file, I wrote
`notes_step1.md` in the run directory. It says what a faithful statement
must say. The JSON file is of kind `conjecture` and names no baseline, so
there were no baseline notes to write.

Files reviewed:

*   `domains/pollution_shapley/challenges/stock_dependent_feedback_equilibria.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/StockDependentFeedbackEquilibria.lean`

Sources read:

*   [PZ03] I read Sections 2, 3.1 (Step 2), 4.2 and 5.2 in full, from the
    owner's copy `notes/sources/pz2003.pdf`. Step 2 seeks "stationary
    strategies" and assumes the value function is differentiable. Section
    4.2 says: "In the event that our Step 2 gives multiple equilibria, we
    could still compute a Shapley value for each of them". Section 5.2
    gives (11), and notes that "Nash emission strategy is constant".
*   [JW20] I read Section 1 of N. Jaakkola and F. Wagener, *All symmetric
    equilibria in differential games with public goods*, TI 2020-020/II,
    from https://papers.tinbergen.nl/20020.pdf. The title page matches the
    citation. The quoted phrase is verbatim: "to ensure existence and
    uniqueness by imposing Lipschitz continuity on allowed strategies". It
    follows "The typical solution is to rule out strategy profiles which
    generate ill-defined solutions", whose drawback is, as the docstring
    says, that the strategy set comes to depend on the other players'
    strategies. The paper uses Filippov solutions with adapted payoffs.
*   [BFFGLR25] I read arXiv:2501.01749v1, Section 2.2.2, Definition 2.10,
    Remark 2.11 and Proposition 2.14. A measurable feedback map is
    admissible if the closed-loop equation (24) "admits a unique solution"
    that meets the state and control constraints. Definition 2.10 compares
    the equilibrium with each player's admissible deviations. Remark 2.11
    says: "for (Markovian) optimal control problems, there is no difference
    between optimizing over open-loop controls or over closed-loop
    (Markovian) controls". The docstring's account is right.

Checks run:

*   `lake build LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria`:
    Build completed successfully.
*   `loopgt.core.challenges.load(...)` returned kind `conjecture` and no
    sides.
*   `ci.gate.lean_lint.findings` on the Lean file reported no findings.
*   `python -m loopgt selftest pollution_shapley`: the checkers pass their
    fixtures.
*   `python -m loopgt status` reported the ledger OK, and
    `python -m loopgt freeze check` reported the frozen files OK.
*   The SHA-256 of `Setup.lean` matches its entry in `sealed.lock`.
*   `Lemmas/` holds no `sorry`. `isConstantFNE_iff`
    (`Lemmas/Value.lean`), cited in the docstring, states
    `G.IsConstantFNE eN ↔ eN = G.nashEmissions` for every valid game, as
    the docstring says.

## The question and the statement

Q10 asks whether the games of the Setup have stationary feedback Nash
equilibria that depend on the stock, besides the constant equilibrium (11).
If they do, it then asks about the cooperative game built on one of them.
`stmt` states the first part as a yes:

`stmt := Witness family (fun G => ∃ φ, IsStationaryFNE G φ ∧ DependsOnStock G φ)`.

I checked it against my notes, item by item.

*   **Strategies** (`IsStrategyProfile`). Each `φ_i : ℝ → ℝ` is
    stationary, because it has no time argument (Step 2, "stationary
    strategies"). It is locally Lipschitz and takes its values in
    `[0, ē_i]` (Section 5). The source leaves the regularity class open
    (open choice 1). On `[0, ∞)`, locally Lipschitz in the relative sense
    is the same restriction as on `ℝ`: extend by `φ_i(0)` to negative
    stocks. So the domain `ℝ` loses nothing. Right.
*   **Stock path** (`IsStockPath`, `realised`). `X` is a fixed point,
    `X(τ) = Game.stock (φ ∘ X) S t τ` for `τ ≥ t`. Its realised profile
    must be `Admissible`, which means measurable and within the bounds.
    That makes it the absolutely continuous solution of (1), never Lean's
    default value for a non-integrable integrand. With locally Lipschitz,
    bounded strategies, the solution exists and is unique from every
    `(S, t)`. This holds for the profile and for every admissible open-loop
    deviation of one player (Carathéodory and Gronwall, with the state
    bounded on bounded intervals). So the existence conjunct holds, and the
    `∀ X` and `∀ Y` clauses each range over one path on `[t, ∞)`. Values
    of `X` before `t` enter only the measurability of the realised profile.
    One can always choose them, and they do not enter the costs. Right.
*   **Cost.** `Game.playerCost i e S t` is the sealed `W_i` from `t` on,
    `∫_t^∞ e^{-ρ(τ-t)} (γ/2 (e_i - ē_i)^2 + π S(τ)) dτ`, evaluated on the
    path just described. For an admissible profile the integrand is
    measurable and bounded by an exponential, so it is integrable, and no
    tie arises from a junk integral. Right.
*   **Solution concept** (`IsStationaryFNE`). The condition is imposed in
    every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`, which makes the
    profile feedback, or Markov perfect, as in Step 2's HJB system over all
    states. Each player `i` is compared with every admissible open-loop
    path `d`, while the others play `φ_j(Y(τ))` along the deviation's own
    path `Y`. The inequality is weak, which is Nash, and the direction is
    right for costs. Any feedback deviation realises an admissible
    open-loop path. Conversely, against fixed feedbacks of the others,
    open-loop and feedback optimisation coincide ([BFFGLR25], Remark 2.11).
    So the deviation set is neither too small, which would make existence
    easy, nor too large. The pure, complete-information concept is that of
    the source. Right.
*   **Consistency with the Setup.** For a constant profile
    `φ_j ≡ eN_j`, `IsStationaryFNE φ` unfolds to `Game.IsConstantFNE eN`.
    The bounds are the same, the path is `Game.stock (constEmissions eN)`,
    and a deviation `deviation φ i d Y` is exactly a profile with
    `FixesOutside {i} eN`. Every such profile `e` arises from `d := e i`
    and `Y := stock e S t`. I checked this by hand, and the docstring
    states it. So the class extends the sealed concept, and by
    `isConstantFNE_iff` the definition is satisfiable in every valid game.
    Right.
*   **"Depends on the stock"** (`DependsOnStock`). Some player's strategy
    takes two different values on `[0, ∞)`. Restricting to `S ≥ 0`
    excludes the trivial witness I listed in my notes: the constant
    equilibrium changed only at negative stocks, which no path from
    `S ≥ 0` reaches. Paths stay nonnegative because `e ≥ 0` and `δ > 0`.
    Every `S ≥ 0` is the start of a subgame in which the Nash condition is
    imposed, so no nonnegative stock is "unreached". With continuity, a
    change at one stock changes `φ` on an interval that the paths from
    there traverse. Right.
*   **Instances.** `Witness family` is a valid game of the sealed Setup,
    with no interior condition. A "yes" needs one game. `¬ stmt` says that
    in every valid game every such equilibrium is constant on `[0, ∞)`
    (open choice 2). Right.

Non-triviality. I checked whether `stmt` could hold through a degenerate
valid game, and found no way. For `n = 1`, or when all players but one
have `ē_j = 0`, the remaining player faces linear dynamics with a strictly
convex cost (`γ > 0`). Its optimal control is unique almost everywhere and
constant, and by continuity `φ` is then constant on `[0, ∞)`. So `stmt`
needs at least two active players with genuinely interacting feedbacks.
Nor is `stmt` false by an easy argument. The following is a heuristic,
which I did not check and which plays no part in the verdict. In the
symmetric interior case the HJB system gives
`p'(S) (nē - δS - (2n-1)p/γ) = (ρ+δ)p - π` for `p = V'`. In the
`(S, p)` plane this has a saddle at `p = π/(ρ+δ)`, and its unstable
manifold is a smooth graph `p(S)` that is not constant, so candidate
stock-dependent strategies exist locally. A solution must still provide a
global verification on `[0, ∞)` with the bounds `0 ≤ e_i ≤ ē_i`, which is
real work. A "no" would need a uniqueness theorem that [BFFGLR25],
Proposition 2.14, does not give: it covers affine feedbacks only, without
control constraints. Either answer has content.

Imports: only `LoopGT.Domains.PollutionShapley.Setup`, which imports
`LoopGT.Core` and Mathlib. `Witness` comes from the Core. The lemma is
cited in the docstring, not imported. Right.

Docstring and citations:

*   [PZ03] The reference matches `domains/pollution_shapley/sources.json`
    and the paper (JEDC 27, 381-398, DOI 10.1016/S0165-1889(01)00053-7).
    Section 3, Step 2 ("stationary"), Section 4.2 (multiple equilibria)
    and Section 5.2, (11), are cited correctly.
*   [JW20] The authors, title, series number, year and link match the
    paper's title page. The quoted phrase is verbatim, and the paraphrase
    of the alternatives is fair.
*   [BFFGLR25] The authors and title match arXiv:2501.01749v1, dated 3 Jan
    2025. The account of Section 2.2.2, Definition 2.10 and Remark 2.11 is
    right. The Lean file does not claim the LIDAM series, which I could not
    confirm in the arXiv text. That series is named only in `frontier.md`,
    outside this unit.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`, `stmt : Prop`) | none | none. [PZ03] gives only the constant equilibrium (11); [JW20] and [BFFGLR25] treat other models or other classes, and are context in `frontier.md`, not baselines. | right |

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Strategies` | [PZ03], Section 3, Step 2 ("stationary") | right | maps stock to emission, no time argument |
| `IsStrategyProfile` | [PZ03], Section 5 (`0 ≤ e_i ≤ ē_i`); [JW20], Section 1 | right | locally Lipschitz: open choice 1, documented |
| `realised` | [PZ03], Section 3, Step 2 (`e_i^N(S)`) | right | `e_j(τ) = φ_j(X(τ))` |
| `deviation` | [PZ03], Section 3, Step 2; [BFFGLR25], Remark 2.11 | right | open-loop deviator, others' feedback on the deviation's own path |
| `IsStockPath` | [PZ03], (1); sealed `Game.stock`, `Game.Admissible` | right | fixed point; admissibility keeps the integral meaningful |
| `IsStationaryFNE` | [PZ03], Section 3, Step 2, (9) | right | every `S ≥ 0`, `t ≥ 0`; path exists; weak Nash inequality on costs; reduces to `IsConstantFNE` on constants |
| `DependsOnStock` | question Q10 | right | only `S, S' ≥ 0`; excludes changes at unreached negative stocks |
| `stmt` | question Q10, first part | right | `Witness family`; yes-answer; `¬ stmt` is the no-answer within the class |
| JSON file | `docs/domain_packs.md`, "Challenges" | right | `kind: conjecture`, no sides |
| module and definition docstrings | [PZ03], [JW20], [BFFGLR25] | right | citations and quotations checked |

## Required changes

none

## Suggestions

1.  The module docstring says that for a constant profile
    `IsStationaryFNE φ` is `Game.IsConstantFNE eN`. A lemma in the
    domain's `Lemmas/`, `isStationaryFNE_const_iff`, would make this a
    machine-checked fact. With `isConstantFNE_iff` it would show in Lean
    that the equilibrium class is nonempty in every valid game. It is not
    needed for `stmt`, which is existential.
2.  `¬ stmt` would leave the question open for discontinuous strategies,
    and the docstring says so. If the answer turns out to be no, the
    register could list the discontinuous case (Filippov solutions, as in
    [JW20]) as a question of its own. This is outside the unit.

## Open choices

1.  Strategy class. [PZ03] does not fix it beyond "stationary" and a
    differentiable value function. The challenge takes locally Lipschitz
    strategies with values in `[0, ē_i]`. These cover constant, affine
    (clipped) and smooth strategies, and leave out discontinuous ones. So
    `stmt` is stronger and `¬ stmt` weaker than the same statement over
    all measurable feedbacks.
2.  "For the games of the Setup". The challenge reads it existentially:
    some valid game, with no interior condition, for `stmt`, and every
    valid game for `¬ stmt`.
3.  Deviations are admissible open-loop paths, as in the sealed
    `IsConstantFNE`. Against fixed feedbacks of the others this is
    equivalent to feedback deviations.
4.  The equilibrium condition is imposed in every subgame `Γ(S, t)` with
    `S ≥ 0` and `t ≥ 0`, not only along the path from `S^0`. This is the
    feedback, or subgame perfect, reading of Step 2.
5.  Strategies are functions on `ℝ`. Their values at negative stocks are
    unconstrained except for the bounds and the Lipschitz condition, and
    are ignored by `DependsOnStock`.
6.  The second part of Q10 is not stated: the characteristic function,
    the Shapley value and the IDP on a stock-dependent equilibrium, and
    convexity. The sealed `charFun` fixes the outsiders at constant
    emissions, so stating it needs new definitions. The part is
    conditional on a yes to the first.

## Doubts for a human

none

VERDICT: APPROVE
