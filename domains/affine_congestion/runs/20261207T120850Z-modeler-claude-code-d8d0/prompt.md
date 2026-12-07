Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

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
    challenge"), which is not part of the challenge but evidence about it:
    the targets in `domains/<d>/challenges/<question>/calibration.json`,
    never in the challenge's JSON file, and their statements,
    `Stmt_<name> : Prop`, in
    `lean/LoopGT/Domains/<D>/Challenges/<Question>/Calibration.lean`. Give
    every kind the challenge needs: `monotone` on each side, `floor` on an
    `upper` side, from a cited instance that attains a value, `witness`
    for a conjecture, and one `distinguish` target per misreading that
    your task lists, whose `note` names it. Add `known` targets where a
    source gives the value of a small instance. Choose the smallest
    instances you can: a Prover must prove every target, and you write
    no proof. Every hypothesis of a target must be able to hold, and no
    target may assume the answer to the question on other instances than
    its own: state the fact about its instance, if need be through a
    definition that the challenge's Lean file names and `stmt` uses.
*   The records of its sources,
    `domains/<d>/challenges/<question>/sources.json`: one record per source
    that a baseline, a citation or a calibration target cites, in the
    format of `docs/source_records.md` for a model, without `uses`. `read`
    says how far you read the text yourself; one you could not read in
    full is checked again once a person has it (`recheck`).

Certificate module. If the answer of a direction is an instance, a lower
bound that an instance attains or a counterexample to the conjecture, also
write the challenge's certificate module
(`docs/domain_packs.md`, "Certificates checked in Lean"):
`lean/LoopGT/Domains/<D>/Challenges/<Question>/Certificate.lean` and its
declaration, `domains/<d>/challenges/<question>/certificate.json`;
`new-challenge --certificate <direction>` scaffolds both. Define the data
type of an instance from `Int`, `Rat`, `Nat`, `Bool`, lists, products and
structures, and `check`, by structural recursion so that the kernel can
evaluate it, which decides that the data is a valid instance that solves
the direction: for a bound, at the value `c` that it takes. State
`check_sound` and leave its proof as `sorry`: a Prover proves it. List in
the declaration the keys of each kind of JSON object, in the order of its
fields. The module needs no review: if `check` accepts too much,
`check_sound` cannot be proved, and no solution counts. Prefer it to a
Python checker.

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

A challenge that is sealed already gets its calibration without a change to
its seal: its task says so, and other units rest on its two files. Write the
calibration alone, `calibration.json` and `Calibration.lean`, and change no
other file; a run that changes a sealed file is voided. Its definitions are
fixed, so a misreading that they cannot tell apart from the question is not
stated as anything else: say so in your report, and why. A person then
decides whether the challenge is unsealed and stated again.

Rules:

*   No PDF enters the repository: link to the text in `sources.json`.
*   Never write proofs. Never edit `lean/LoopGT/Core.lean` or any
    frozen or sealed file. Never run `freeze lock`, `seal`, `unseal`,
    `attest` or `revoke`: they are the owner's (`AGENTS.md`, rule 1).
*   Every Lean file you write passes the Lean lint under its strict
    rules, which the gate applies to every stage that a pipeline
    commits (`docs/ci.md`, "Lean lint"): only the imports, options and
    attributes that it lists, nothing that runs code or defines syntax,
    and no `#` command. It reads comments too: write `import`, even in
    a comment, only before a plain module name, and leave no tab and no
    unclosed comment in a file's header.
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

Challenge: affine_congestion@graphic_matroid_symmetric_n_players

Question Q5 (`graphic_matroid_symmetric_n_players`): Symmetric graphic matroid games with $N \ge 5$ players

For symmetric games in which the facilities are the edges
of a graph and the strategies of every player are its spanning trees,
with exactly $N$ players and affine latencies, is the pure price of
anarchy of the sum social cost equal to $(5N - 2)/(2N + 1)$, the value
for all symmetric games, for every $N \ge 5$? The same question is open
for symmetric matroid congestion games in general (Hao and Michini, TEAC
2026, Section 6).

Draft the challenge of this open question: domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players.json, lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers.lean, its calibration, domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/calibration.json and lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers/Calibration.lean, and the records of its sources, domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/sources.json, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/roles/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge affine_congestion graphic_matroid_symmetric_n_players --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/affine_congestion/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

If a solution of one direction would be an explicit instance, a lower bound that an instance attains or a counterexample to the conjecture, also write the challenge's certificate module, lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers/Certificate.lean, and its declaration, domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/certificate.json: the data type of an instance, `check` by structural recursion and the statement of `check_sound`, whose proof you leave as `sorry` (`docs/domain_packs.md`, "Certificates checked in Lean"; `new-challenge --certificate <direction>` scaffolds them). It needs no review: a solution whose data `check` accepts is proved by the kernel, and a wrong module proves none.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `affine_congestion@graphic_matroid_symmetric_n_players`

Read: the question as quoted in the task and in `domains/affine_congestion/frontier.md`
(section "Symmetric graphic matroid games with N ≥ 5 players"), the Setup
`lean/LoopGT/Domains/AffineCongestion/Setup.lean`, `lean/LoopGT/Core.lean`, and the calibration
statements of [CK05] in `Statements.lean` (`Stmt_symmetricSumUpperBound`,
`Stmt_symmetricSumLowerBound`). The paper of Fokkema, Hoeksma and Uetz (SAGT 2024,
https://doi.org/10.1007/978-3-031-71033-9_21) could not be opened: the publisher page asks for a
login and no arXiv version was found. What is said of it below comes from the summary in
`frontier.md`, which records it as read in full.

Notation. `bound N = (5N - 2)/(2N + 1)` in ℝ. `Graphic N G` is the intended condition: `G` has
exactly `N` players, and there is a (multi)graph whose edges are the facilities of `G` such that
every player's strategy set is exactly the set of its spanning trees. The triangle game `T` used
below has 2 players, facilities `e0 = uv`, `e1 = uw`, `e2 = wv` of the triangle on `{u, v, w}`,
strategies (for both players) `{e0,e1}`, `{e0,e2}`, `{e1,e2}`, and latencies
`f_{e0}(k) = k`, `f_{e1}(k) = 2`, `f_{e2}(k) = 0` (slopes `1, 0, 0`, intercepts `0, 2, 0`). In `T`:
`A = ({e0,e2}, {e0,e2})` is a pure Nash equilibrium with costs `2, 2` (deviations cost `2` and
`4`), `Sum(A) = 4`, `Max(A) = 2`; `P = ({e0,e2}, {e1,e2})` is a pure Nash equilibrium with costs
`1, 2`, `Sum(P) = 3 = opt`, `Max(P) = 2`; no other profile is an equilibrium, and every profile has
`Max ≥ 2`. So the sum price of anarchy of `T` is `4/3` and its max price of anarchy is `1`.

1.  The question's "equal to (5N - 2)/(2N + 1)" is stated as attained, `Exceeds (Graphic N)
    sumExceeds (bound N)` or "some graphic game has ratio exactly `bound N`", instead of reached in
    the limit, `ExceedsInLimit (Graphic N) sumExceeds (bound N)`.
    Tells it apart: for every `N ≥ 1`, `¬ Exceeds family (Graphic N) sumExceeds (bound N)`, which
    follows from `Stmt_symmetricSumUpperBound` because `Graphic N G → G.IsSymmetric ∧
    G.numPlayers = N`; so the attained reading is false for every `N`, while the question is open
    (and true for `N = 2, 3, 4`). In particular the statement must not be refutable from the
    [CK05] upper bound alone.
    Source: [CK05], Section 2 (price of anarchy as a supremum) and the frontier's summary of
    Fokkema, Hoeksma and Uetz, Theorem 4 (no finite graph attains `(5N - 2)/(2N + 1)`) and
    Theorems 3 and 5 (the value is reached in the limit for `N = 2, 3, 4`).

2.  The class is widened from graphic matroids to all symmetric matroid games (bases of an
    arbitrary matroid, the broader question of Hao and Michini) or to all symmetric games, where
    the answer is already known or is a different question.
    Tells it apart: the symmetric game on 4 facilities whose strategies are all six 2-element
    subsets (the uniform matroid `U(2,4)`) satisfies the matroid reading but not `Graphic N`: a
    graph whose spanning trees have 2 edges has 3 vertices, its 4 edges lie in trees so none is a
    loop, so two of them are parallel, and that pair is not a spanning tree. The symmetric game
    with strategies `{{0,1},{2,3}}` satisfies the "all symmetric games" reading and not
    `Graphic N`. Also: `Graphic N` admits `T` (for `N = 2`), so the class is not empty.
    Source: the question, "the facilities are the edges of a graph and the strategies of every
    player are its spanning trees"; the matroid case is named only as a separate open question.

3.  The strategy set is not exactly the set of spanning trees: a nonempty subset of the spanning
    trees, the connected spanning subgraphs, or edge sets that merely contain a spanning tree.
    Tells it apart: on the triangle, the strategy set in `Graphic` is exactly
    `{{e0,e1}, {e0,e2}, {e1,e2}}`: the game on the triangle's edges with strategies
    `{{e0,e1}, {e0,e2}, {e1,e2}, {e0,e1,e2}}` (connected spanning subgraphs) is not in the class
    for that graph, and the symmetric game with strategies `{{0,1},{2,3}}` (a subset of the four
    spanning trees of the multigraph with edges `0, 2` from `u` to `v` and `1, 3` from `v` to `w`)
    is in no graph's class: adding edge `2` to the tree
    `{0,1}` closes a cycle through `0` or `1`, so `{1,2}` or `{0,2}` would be a spanning tree too.
    Source: the question, "the strategies of every player are its spanning trees".

4.  The player count is not exactly `N`: at least `N` players, at most `N`, or a count that is a
    free parameter unrelated to the `N` in `bound N`.
    Tells it apart: `Graphic 5 G → G.numPlayers = 5`, and the triangle graph with 6 players fails
    `Graphic 5`. Under the "at least `N`" reading the class at `N = 5` contains the 8-player games
    of the frontier's lower bound, with ratio `40/19 > 23/11 = bound 5`, so the reading changes
    the value of the class.
    Source: the question, "with exactly N players"; the per-`N` value of [CK05], Theorems 3 and 4
    (`Stmt_symmetricSumLowerBound` conditions on `G.numPlayers = N`).

5.  Players get spanning trees of different graphs (asymmetric graphic matroid games), or the
    condition omits symmetry when it reads the graph per player.
    Tells it apart: `Graphic N G → G.IsSymmetric`; the 2-player game on facilities `{0, 1}` with
    player 0's strategies `{{0}}` and player 1's strategies `{{1}}` (each the spanning trees of a
    one-edge graph) fails `Graphic 2`.
    Source: the question, "symmetric games ... the strategies of every player are its spanning
    trees" (one graph for all players).

6.  The quantity is not the worst-equilibrium ratio of the sum: the maximum social cost
    (`maxExceeds`), or the best equilibrium (price of stability, "every equilibrium costs more
    than `r` times the optimum"), or a strict Nash equilibrium.
    Tells it apart: the triangle game `T` (in `Graphic 2`) satisfies `sumExceeds T 1` (`1 * 3 <
    4`) and not `sumExceeds T (4/3)`; it does not satisfy `maxExceeds T 1` (every equilibrium has
    `Max = 2` and every profile `Max ≥ 2`); its equilibrium `P` has `Sum(P) = opt = 3`, so the
    "every equilibrium" reading fails at `r = 1`; and it has no strict equilibrium (both `A` and
    `P` have a deviation of equal cost), so the strict reading fails at `r = 1` too.
    Source: [CK05], Section 2 (pure price of anarchy of the sum, worst pure Nash equilibrium, weak
    inequality), as the Setup's `sumExceeds` and `IsPureNash` state it.

7.  The latencies are restricted to linear ones (`intercept = 0`), because the lower-bound
    constructions use `b_e = 0`.
    Tells it apart: `T` has `intercept e1 = 2` and must satisfy `Graphic 2`; under the linear
    reading it does not. (The restriction makes the challenge's lower side harder than the
    question and its upper side a different class.)
    Source: the question, "affine latencies"; [CK05], Section 2, `f_e(k) = a_e k + b_e` with
    `a_e, b_e ≥ 0`.

8.  The value or the quantifier over `N` is wrong: `bound` computed in ℕ (`(5N - 2)/(2N + 1)`
    with natural division is `2` for every `N ≥ 5`), a misplaced cast or parenthesis, "for some
    `N ≥ 5`" for "for every", or a range other than `N ≥ 5`.
    Tells it apart: `bound 5 = 23/11` and `bound 8 = 38/17` in ℝ, so `bound 5 ≠ 2`; and the
    statement implies its instance at `N = 5` and at `N = 6` separately (`stmt → P 5` and
    `stmt → P 6`, where `P N` is `ExceedsInLimit family (Graphic N) sumExceeds (bound N)`).
    Source: the question, "equal to (5N - 2)/(2N + 1) ... for every N ≥ 5".

Not listed as misreadings, since they do not change the class of values: allowing or forbidding
parallel edges and loops (a loop lies in no spanning tree; a parallel edge can be replaced by a
path of two edges, one of them with latency `0`, without changing equilibria or the optimum),
facilities that are not edges of the graph (no strategy uses them), and a disconnected graph (it
has no spanning tree, so `Valid` already excludes it; read as maximal spanning forests it gives a
graphic matroid of a connected graph).

Write no proof: a Prover proves the calibration after you.

This is a revision round. Resolve the following, and say in your report how. Change only what the objection requires, and write domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/sources.json, which the challenge has not got yet:
A Prover could not prove these targets: `LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration.notRefutedByUpperBound` (vacuous). A false target means that the definitions or the target are wrong: find which, and fix it. A target that is true but too hard to prove wants one of the same kind on a smaller instance. The Prover's report:

# Calibration report: affine_congestion@graphic_matroid_symmetric_n_players

## `notRefutedByUpperBound` (distinguish): `vacuous` by the shape of its frozen statement

The statement is true and has a proof: `Calibration/Proof.lean` already holds

```lean
theorem notRefutedByUpperBound : Stmt_notRefutedByUpperBound := by
  intro hs
  by_contra hc
  exact hs fun N hN => ⟨(limitNotAttained.2 N (by omega)).2, not_not.1 fun h => hc ⟨N, hN, h⟩⟩
```

It builds, and it depends on `propext`, `Classical.choice` and `Quot.sound` only. The audit
reports it anyway:

```
"status": "vacuous",
"log": "LoopGT.NeverExceeds holds vacuously where no valid instance satisfies its condition, and
no conjunct LoopGT.Witness of the same family and condition beside it shows one that does, where
its holding could make the statement true"
```

**Why.** `Stmt_notRefutedByUpperBound := ¬ stmt → ∃ N, 5 ≤ N ∧ ¬ ExceedsInLimit …`. In
`loopgt/core/AuditCheck.lean`, both `¬` and the left of an implication flip polarity. `stmt` sits
under a `¬` that is itself on the left of `→`, so it is at a **positive** place.
`stmt` unfolds to `∀ N, 5 ≤ N → NeverExceeds family (graphicWithPlayers N) … ∧ ExceedsInLimit …`,
whose `NeverExceeds` has no `Witness family (graphicWithPlayers N)` beside it. The guard must be
written with `stmt`'s own bound `N`, inside `stmt`'s body (AuditCheck: "a `Witness` whose family
or condition mentions the variable of one binder never guards a predicate whose family or
condition mentions the variable of another"). So nothing a calibration statement can add outside
`stmt` guards it, and no proof can pass this target. The docstring's claim that "`stmt` stands
only under `¬`, to the left of an implication, which the vacuity check of the audit allows" is
wrong: each flip alone gives a negative place, and the two together give a positive one. The
equivalent forms `(∀ N, 5 ≤ N → ExceedsInLimit …) → stmt` and `stmt ↔ …` also put `stmt` at a
positive place. That last form is the one that made `limitNotAttained` vacuous before
(`notes/graphic_matroid_symmetric_n_players_calibration.md`).

**What I tried.** Building the proof and running the audit (status above), and checking the axioms
of the existing proof. No change to the proof can help, since the check reads the statement only.
I proved nothing in its place and changed no file.

**Fixes, for the Modeler (the challenge is still a draft):**

1. Add the guard to `stmt` itself:
   `∀ N, 5 ≤ N → Witness family (graphicWithPlayers N) ∧ NeverExceeds … ∧ ExceedsInLimit …`.
   This changes nothing mathematically, since `ExceedsInLimit` at a positive value already gives
   an instance. It also makes the challenge's own `NeverExceeds` guarded. The proof above
   then needs a `witness N (by omega)` component, `⟨witness N _, (limitNotAttained.2 N _).2, …⟩`.
2. Or drop `notRefutedByUpperBound`: `limitNotAttained` already rules out misreading 1 on the
   definitions, though not on `stmt` itself.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
