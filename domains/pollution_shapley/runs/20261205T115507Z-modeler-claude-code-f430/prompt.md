Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

# Role: Modeler

You are the Modeler. Your output is a *specification*, not a result. A wrong
specification makes every later proof meaningless, so be literal and
conservative.

Read `AGENTS.md` first.

Inputs: a source (paper PDF, text, or a textbook definition) and a domain name
`<d>`. Create the draft with `python -m loopgt new-domain <d>` if it
does not exist yet (`--checkers` only if item 4 below applies).

Produce:

1.  `lean/LoopGT/Domains/<D>/Setup.lean`: the instance type, the
    standing assumptions and the quantities of interest. Definitions only.
    Package the domain as an `LoopGT.Family` where that fits
    (`lean/LoopGT/Core.lean`). The standing assumptions (`Valid`
    or its equivalent) must exclude every degenerate instance that the
    source's model does not have (below).
2.  `lean/LoopGT/Domains/<D>/Statements.lean`:
    *   `Stmt_nonempty`: some instance satisfies the standing assumptions
        (target kind `nonempty`). Without it, contradictory assumptions
        would make every theorem vacuously true;
    *   the source's own theorems as `Stmt_*` definitions (target kind
        `calibration`), each with a docstring that cites the theorem
        number.
3.  `domains/<d>/domain.json`: title, result classes and these targets. Do
    not put research statements here; they are claims, added later.
4.  `domains/<d>/checkers.py` with fixtures, only when your task asks for
    certificate checkers or a claim needs a certificate. Otherwise write
    neither `checkers.py` nor `fixtures/`, and do not add them to a pack
    that has none. Follow the rules in the docstring of
    `loopgt/records/templates/checkers/checkers.py`: list the checker's checks, and give
    each check one forged fixture that fails it alone and says so. A Setup
    that is already sealed or frozen cannot gain a checker this way
    (`docs/domain_packs.md`, "Adding a checker later").
5.  `domains/<d>/setup_review.md`: the degenerate instances that `Valid`
    excludes, each with the passage of the source that rules it out; for
    every definition, the equation it implements; every choice the source
    leaves open; every formula you could not read cleanly.
6.  `domains/<d>/sources.json`: one record per source of the model, in the
    format of `docs/source_records.md` (a model's records have no `uses`).
    Open every DOI, arXiv id and link before you write it down, and never
    write one from memory. `read` says how far you read the text yourself.
    `python -m loopgt status` checks the file. It is not part of
    the Setup unit.

Degenerate instances. Before anything else in the Setup, list what the
source's model never contains and make `Valid` exclude it. At least:

*   no players (an empty player set, `n = 0`);
*   a player without strategies (an empty strategy or action set);
*   every sign the model fixes: a nonnegative stock, a positive discount
    factor, nonnegative latency coefficients.

Without these conditions, instances outside the source's model satisfy
`Valid`, every later theorem is also about them, and they can serve as the
witness of an existential claim that says nothing about the source's
games. Both example domains missed this in their first version.

Challenges. A task may instead name a challenge, `<d>@<question>`: one open
question of `domains/<d>/questions.json` to state in Lean, on a Setup that
is sealed or frozen (`docs/domain_packs.md`, "Challenges"). Then produce
only its files, scaffolded with
`python -m loopgt new-challenge <d> <question>`:

*   `domains/<d>/challenges/<question>.json`: the kind, `bound` or
    `conjecture`, and for a bound each side that the question has, with the
    predicate of `lean/LoopGT/Core.lean` that it states, the type of a
    solution's value, and the baseline's citation: authors, title, venue,
    year, the theorem, and a link that you opened.
*   `lean/LoopGT/Domains/<D>/Challenges/<Question>.lean`: `lower c`,
    `upper c` or `stmt`, from the Setup alone, through the predicate that the
    JSON file names, with each baseline defined at its exact published value
    and cited in its docstring. Compare a real-valued quantity with
    `(c : ℝ)` inside the definition.
*   Its calibration (`docs/domain_packs.md`, "Calibration of a
    challenge"): the targets under `calibration` in the JSON file, and
    their statements, `Stmt_<name> : Prop`, in
    `lean/LoopGT/Domains/<D>/Challenges/<Question>/Calibration.lean`. Give
    every kind the challenge needs: `monotone` on each side, `floor` on an
    `upper` side, from a cited instance that attains a value, `witness`
    for a conjecture, and one `distinguish` target per misreading that
    your task lists, whose `note` names it. Add `known` targets where a
    source gives the value of a small instance. Choose the smallest
    instances you can: a Prover must prove every target, and you write
    no proof.

If the domain's `checkers.py` checks a certificate that an instance has a
value above `c`, a `lower` side stated with `RaisesLowerBound` may take it:
add `"certificate": {"type": "<type>", "threshold": "<value>"}`, with a
threshold of the side's type at or above the baseline. Name only a checker
that decides exactly what `exceeds` and the standing assumptions say.

Take every baseline from the literature, never from the question's bounds in
`frontier.md` or from the question your task quotes: the reviewer checks
each baseline against the source you cite. A worst-case predicate is
meaningful only if `exceeds i b` gets weaker as `b` decreases
(`lean/LoopGT/Core.lean`); say in the docstring why yours does. If the
question cannot be stated from the Setup, say so in your report instead of
stating something else. Run
`lake build LoopGT.Domains.<D>.Challenges.<Question>` and
`lake build LoopGT.Domains.<D>.Challenges.<Question>.Calibration` before
reporting.

When a calibration target turns out false, the definitions or the target
are wrong: find which, and fix it. When it is true but too hard to prove,
replace it with one of the same kind on a smaller instance. The
hypothesis of a reduction keeps its statement as it was submitted: give it
a calibration and change nothing else.

Rules:

*   No PDF enters the repository: link to the text in `sources.json`.
*   Never write proofs. Never edit `lean/LoopGT/Core.lean` or any
    frozen or sealed file. Never run `freeze lock`, `seal` or `unseal`.
*   Your Setup will be compared with the source by someone who has not seen
    your reasoning: a human (gated mode) or the Setup Reviewer (autonomous
    mode). Write for that reader. In a revision round, resolve every
    objection you were given and say how.
*   Match the source exactly: timing, indexing, tie-breaking, strict versus
    weak inequalities. When the source is ambiguous, implement the most
    literal reading and flag it. Do not silently "fix" the model.
*   State solution concepts explicitly: pure or mixed, Nash or correlated,
    complete or incomplete information.
*   Run `python -m loopgt selftest <d>` and, if `lake` is available,
    `lake build LoopGT.Domains.<D>` before reporting.
*   Report back: files written, open choices, and what a human must decide.
*   Follow `docs/style.md`.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

# Task

Challenge: pollution_shapley@stock_dependent_feedback_equilibria

Question Q10 (`stock_dependent_feedback_equilibria`): Feedback Nash equilibria that depend on the stock

For the games of the Setup, are there feedback Nash
equilibria in stationary strategies that depend on the stock, besides
the constant equilibrium of [PZ03], (11)? If there are, what are the
characteristic function, the Shapley value and its IDP built on one of
them, and is the cooperative game still convex? [PZ03], Section 4.2,
notes that Step 2 may give multiple equilibria and that a Shapley value
can then be computed for each; among the strategies constant in the
stock the equilibrium is unique (calibration lemma `isConstantFNE_iff`).

Draft the challenge of this open question: domains/pollution_shapley/challenges/stock_dependent_feedback_equilibria.json, lean/LoopGT/Domains/PollutionShapley/Challenges/StockDependentFeedbackEquilibria.lean and its calibration, lean/LoopGT/Domains/PollutionShapley/Challenges/StockDependentFeedbackEquilibria/Calibration.lean, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/roles/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge pollution_shapley stock_dependent_feedback_equilibria --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/pollution_shapley/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `pollution_shapley@stock_dependent_feedback_equilibria`

Unless stated otherwise, the instances below take `ρ = δ = γ = π = 1`. With
`n = 1` and `ē = 1` the constant equilibrium is `e^N = ē - π/(γ(ρ+δ)) = 1/2`,
and the cost of the constant emission `x` in `Γ(S, 0)` is
`(x - 1)²/2 + S/2 + x/2`, so its minimum is `3/8 + S/2`, reached at `x = 1/2`.

1.  The deviation of player `i` is evaluated with the other players' emission
    paths held at the values they take along the equilibrium trajectory
    (reusing `FixesOutside`/`playerCost`, as `IsConstantFNE` does), not with
    their feedback strategies `σ_j(S(τ))` reacting to the stock that the
    deviation changes. That turns the feedback equilibrium into an open-loop one.
    Tells it apart: take `n = 2`, `ē = (1, 1)`, `σ_0 ≡ 0`, `σ_1(S) = min(S, 1)`,
    and let player 0 deviate to the constant emission `1` in `Γ(0, 0)`. Under
    feedback the stock solves `Ṡ = 1 + min(S, 1) - S`, so `S(τ) = τ` on
    `[0, 1]` and `S(1) = 1`. With player 1 held at its equilibrium path, which
    is `≡ 0` because the equilibrium stock from `0` stays at `0`, the stock solves
    `Ṡ = 1 - S` and `S(1) = 1 - e^{-1}`. Under the misreading every
    equilibrium emits `e^N` along its trajectory from every `(S, t)`, because
    each player's problem against fixed paths has the unique optimum `e^N_i`.
    The question then has the answer "no" by that one-line argument.
    Source: [PZ03], Section 3, Step 2 (feedback Nash equilibrium: strategies
    are functions of the state, and a deviation moves the state the others
    react to). `IsConstantFNE`'s docstring notes that its open-loop deviations
    suffice only because the others' strategies are constant.

2.  "Depends on the stock" is stated as "the strategy, as a function on `ℝ`,
    is not constant" (or as `σ ≠ fun _ => e^N`). That counts a profile which
    differs from `e^N` only at stocks that are never reached, such as
    negative stocks, or only on a set of stocks the trajectory crosses in
    zero time. (A related misreading demands that every player's strategy,
    not some player's, depend on the stock.)
    Tells it apart: with `n = 1` and `ē = 1`, the strategy `σ(S) = 1/2` for
    `S ≥ 0` and `σ(S) = 0` for `S < 0` is not constant. From every `S ≥ 0` it
    generates the constant emission `1/2`, because a stock that starts
    nonnegative stays nonnegative under emissions in `[0, ē]`. Its costs equal
    those of the constant equilibrium in every `Γ(S, t)` with `S ≥ 0`, so the
    misreading makes it a "stock-dependent equilibrium". The same holds for
    `σ(0) = 0`, `σ(S) = 1/2` for `S ≠ 0`: from `S = 0` the stock leaves `0` at
    once. On "every player": with `n = 2` and `ē = (0, 1)`, player 0's only
    admissible strategy is the constant `0`, so under that reading this valid
    game has no stock-dependent equilibrium, whatever player 1 does.
    Source: [PZ03], Section 4.2 (multiple equilibria in Step 2 are distinct
    equilibria, that is, distinct outcomes), and the state space `S ≥ 0` of
    Section 2. A faithful statement asks that the emissions along the
    trajectory from some `(S, t)` with `S ≥ 0` differ from `e^N` on a set of
    positive measure, for at least one player.

3.  The equilibrium condition is checked only in the initial subgame
    `Γ(S^0, 0)` of the game (`G.initialStock`), not in every subgame
    `Γ(S, t)` with `S, t ≥ 0`. That makes the equilibrium open-loop along one
    path rather than a feedback (subgame-perfect) one.
    Tells it apart: with `n = 1`, `ē = 1` and `S^0 = 0`, take `σ(S) = 1/2` for
    `S < 1` and `σ(S) = 0` for `S ≥ 1`. From `S^0 = 0` the stock
    `(1 - e^{-τ})/2` stays below `1`, so `σ` emits the optimal `1/2` and passes
    the check in `Γ(0, 0)`. In `Γ(2, 0)` it emits `0` until `τ = ln 2` and
    then `1/2`, at cost `1 + (1/2)(7/8) = 23/16`. The constant `1/2` costs
    `3/8 + 1 = 22/16` there, so `σ` is not an equilibrium.
    Source: [PZ03], Section 3, Step 2, and the subgames `Γ(S, t)` of
    Section 3 on which Definition 2 (time consistency) rests.

4.  The trajectory of a feedback profile is "any solution" of
    `Ṡ = Σ_j σ_j(S) - δS`, and the equilibrium is stated as "for every
    solution, the cost inequality holds", or the cost is a junk value
    (Lean's `0` for a non-integrable or non-existent object). A discontinuous
    profile with no solution on `[t, ∞)` is then an equilibrium vacuously.
    Tells it apart: with `n = 1` and `ē = 1`, the strategy `σ(S) = 1` for
    `S < 1/2` and `σ(S) = 0` for `S ≥ 1/2` has no absolutely continuous
    solution of `Ṡ = σ(S) - S` on `[0, ∞)` from any `S ≥ 0`. Every trajectory
    reaches `1/2` in finite time (from `0` at `τ = ln 2`), and from `1/2` no
    solution exists on any `[0, ε]`: `Ṡ ≥ 1/2 - S > 0` below `1/2`, and
    `Ṡ = -S < 0` at and above it. The misreading counts `σ` as a
    stock-dependent equilibrium. A faithful statement requires a trajectory to
    exist, and fixes the solution concept (Carathéodory, Filippov, or a
    regularity class of strategies), for the equilibrium profile and for each
    deviation.
    Source: [PZ03], (1). The stock is the solution of the state equation, and
    the question's frontier entry names the solution concept as a choice
    beyond the Setup.

5.  Feedback strategies are arbitrary functions `ℝ → ℝ`, without
    `0 ≤ σ_i(S) ≤ ē_i` for all `S ≥ 0`, or without measurability, so the
    emission path they generate may be inadmissible.
    Tells it apart: with `n = 1` and `ē = 0`, the only admissible stationary
    strategy is `σ ≡ 0` on `[0, ∞)`, so no stock-dependent strategy exists,
    while the misreading admits `σ(S) = -S` or `σ(S) = S`. With `ē = 1`, the
    misreading admits `σ(S) = 2` for `S > 5`, which emits above `ē` from
    `Γ(6, 0)`.
    Source: [PZ03], Section 5, `0 ≤ e_i ≤ ē_i` (`Game.Admissible`).

6.  The characteristic function "built on" a stock-dependent equilibrium is
    the Setup's `charFun` applied to a constant vector, such as
    `fun j => σ_j(S)` at the subgame's initial stock, or has the players
    outside `K` hold their equilibrium paths. In [PZ03] the outsiders play
    their equilibrium strategies `σ_j(S(τ))` along the trajectory that `K`'s
    emissions generate, and `v({i}, S, t)` is player `i`'s cost at the
    stock-dependent equilibrium, not `nashCost` of a constant.
    Tells it apart: the instance of item 1 with `K = {0}`. Coalition `{0}`
    emitting `1` from `Γ(0, 0)` gives `S(1) = 1` and player 1 emitting
    `min(S(1), 1) = 1` at `τ = 1`. With the constant vector `σ(0) = (0, 0)`,
    player 1 emits `0` at `τ = 1` and `S(1) = 1 - e^{-1}`.
    Source: [PZ03], Section 3, Steps 3 and 4: `F(K, S, t)` is the minimal
    cost of `K` when the players of `I \ K` use their Nash strategies, and
    `v({i}, S, t) = F_i(S, t)` from Step 2. Section 4.2 computes a Shapley
    value for each equilibrium.

7.  The family or the quantifier over games is wrong. One version is "for
    every valid game a stock-dependent equilibrium exists", which is refuted
    by `n = 1`. Another restricts the games to `InteriorEmissions`, to three
    players (Section 5.5) or to equal `ē_i`, while the question is about all
    the games of the Setup.
    Tells it apart: for `n = 1` the game is an optimal control problem. Its
    cost is `πS/(ρ+δ) + ∫ e^{-ρτ} (γ/2 (e - ē)² + π e/(ρ+δ)) dτ`, strictly
    convex pointwise in `e`, so every optimal path emits
    `max(0, ē - π/(γ(ρ+δ)))` for a.e. `τ`. With `ē = 1` that is `1/2`, and no
    stock-dependent equilibrium exists in the sense of item 2. For the
    restriction: `n = 2`, `ē = (0, 1)` is valid and fails `InteriorEmissions`,
    which needs `ē_i ≥ 2·1/(1·2) = 1`.
    Source: [PZ03], Sections 2 and 5 (`n ≥ 1`, `ē_i ≥ 0`, `Game.Valid`). The
    question's "for the games of the Setup" covers the whole `family`.

8.  "Is the cooperative game still convex" is stated in the wrong direction:
    for payoffs, `v(K ∪ M) + v(K ∩ M) ≥ v(K) + v(M)`, instead of for costs as
    in `IsConvexGame`. Or it is stated only at `(S^0, 0)` instead of in every
    `Γ(S, t)` with `S, t ≥ 0`. Or it is stated for every stock-dependent
    equilibrium where the question asks about "one of them".
    Tells it apart: with `n = 2`, `ē = (1, 1)` (interior) and `S = 0`, the
    constant equilibrium gives `v(∅) = 0`, `v({0}) = v({1}) = 5/8` and
    `v(I) = 1`. So `v(I) + v(∅) = 1 ≤ 5/4 = v({0}) + v({1})`: the cost
    inequality holds and the reversed one fails. The new definition must
    agree with `IsConvexGame` when the equilibrium is the constant one.
    Source: [PZ03], Proposition 2, (18) (convexity for costs, in every
    `Γ(S, t)`), and Section 4.2 ("a Shapley value can be computed for each"
    equilibrium).

Write no proof: a Prover proves the calibration after you.

This is a revision round. Resolve the following, and say in your report how. Change only what the objection requires:
The challenge's calibration lacks what `seal` requires (docs/domain_packs.md, "Calibration of a challenge"):
*   pollution_shapley@stock_dependent_feedback_equilibria has no calibration: its JSON file has no "calibration"

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
