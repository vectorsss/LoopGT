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

Challenge: affine_congestion@max_cost_series_parallel_symmetric

Question Q13 (`max_cost_series_parallel_symmetric`): Maximum-cost price of anarchy on series-parallel networks

For the symmetric network games of
`affine_series_parallel_symmetric` (paths of a two-terminal
series-parallel graph, affine latencies), what is the pure price of
anarchy of the maximum social cost, as a function of $N$ and in the
limit $N \to \infty$?

Draft the challenge of this open question: domains/affine_congestion/challenges/max_cost_series_parallel_symmetric.json, lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric.lean and its calibration, domains/affine_congestion/challenges/max_cost_series_parallel_symmetric/calibration.json and lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric/Calibration.lean, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/roles/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge affine_congestion max_cost_series_parallel_symmetric --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/affine_congestion/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

If a solution of one direction would be an explicit instance, a lower bound that an instance attains or a counterexample to the conjecture, also write the challenge's certificate module, lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric/Certificate.lean, and its declaration, domains/affine_congestion/challenges/max_cost_series_parallel_symmetric/certificate.json: the data type of an instance, `check` by structural recursion and the statement of `check_sound`, whose proof you leave as `sorry` (`docs/domain_packs.md`, "Certificates checked in Lean"; `new-challenge --certificate <direction>` scaffolds them). It needs no review: a solution whose data `check` accepts is proved by the kernel, and a wrong module proves none.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `affine_congestion@max_cost_series_parallel_symmetric`

Notation for the instances below, all games of the Setup (`Game`), valid,
symmetric. Facility numbers are `Fin numFacilities`; `a` is `slope`, `b` is
`intercept`.

*   **I1** (series composition of two pairs of parallel edges, N = 2):
    `numPlayers = 2`, `numFacilities = 4`, every player's strategies
    `{{0,2},{0,3},{1,2},{1,3}}` (the s-t paths of the network: edges 0, 1
    from s to v, edges 2, 3 from v to t), `a = (0,1,0,1)`, `b = (2,0,2,0)`
    (latencies 2, k, 2, k). Minimum of Max over profiles: 3, at
    `({0,3},{1,2})`. Pure Nash equilibria include `A = ({1,3},{1,3})` with
    costs (4,4), so Max(A) = 4, and `B = ({0,3},{1,2})` with Max(B) = 3.
    Max-cost ratio of the worst equilibrium: 4/3; of the best: 1.
*   **I2** (same network, N = 2): `a = (1,2,1,2)`, `b = (2,0,2,0)`
    (latencies k+2, 2k, k+2, 2k). `A = ({0,2},{1,3})` is a pure Nash
    equilibrium with costs (6,4): Max(A) = 6, Sum(A) = 10. Minimum of Max:
    5, at `({0,3},{1,2})`, costs (5,5). Minimum of Sum: 10, and every
    equilibrium has Sum = 10.
*   **I3** (two parallel edges, N = 2): `numFacilities = 2`, strategies
    `{{0},{1}}`, `a = (1,0)`, `b = (0,2)` (latencies k and 2). `({0},{0})`
    is an equilibrium with costs (2,2), Sum 4, Max 2. Minimum of Sum: 3, at
    `({0},{1})`; every profile has Max = 2.

All three were checked by exhaustive enumeration of the profiles
(`scripts/` in this run directory).

1.  The quantity is the sum (or average) social cost, `sumExceeds`, or the
    question's predicate is copied from `affine_series_parallel_symmetric`,
    instead of the maximum social cost `maxExceeds`.
    Tells it apart: on I2, `maxExceeds I2 1` holds (1 * 5 < 6 with A and
    `P = ({0,3},{1,2})`) while `sumExceeds I2 1` fails (every equilibrium
    has Sum = 10 = the minimum of Sum). On I3, `sumExceeds I3 1` holds
    (1 * 3 < 4) while `maxExceeds I3 1` fails (every profile has Max = 2).
    Source: Hao and Michini, preprint 2021, Section 2, "maximum cost ...
    max(P) = max_{i in [N]} cost_{f(P)}(p^i)", and the second definition of
    the PoA, the ratio max(P_f)/max(P_o); [CK05], Section 2, Max(A).

2.  The family is too narrow: parallel links, or extension-parallel networks
    (series composition only with a single edge), or networks built without
    the series composition of two networks that both have parallel edges;
    on every such class each pure Nash equilibrium minimises the maximum
    cost, so the question's value would be 1 for every N.
    Tells it apart: I1 belongs to the family, and `maxExceeds I1 (5/4)`
    holds (5/4 * 3 = 15/4 < 4 with A and B); likewise `maxExceeds I2 1`.
    Source: Hao and Michini, preprint 2021, Section 2, "An (s,t)-network is
    series-parallel if it consists of either a single edge (s,t) or of two
    series-parallel networks composed either in series or in parallel",
    against their definition of extension-parallel networks; Section 1,
    Theorem 4 and the remark after it, citing Epstein et al. for PoA 1 of
    the maximum cost on extension-parallel networks.

3.  The strategy set is any nonempty set of s-t paths of a series-parallel
    network (or any symmetric strategy set whose members are paths) instead
    of the set of all s-t paths.
    Tells it apart: the symmetric game with `numFacilities = 4` and
    strategy set `{{0,2},{0,3},{1,2}}` (three of the four paths of I1's
    network) is not in the family: every edge of a two-terminal
    series-parallel network lies on an s-t path, so the network would have
    exactly the 4 edges 0..3, and no series-parallel network on 4 edges has
    exactly these 3 paths.
    Source: Hao and Michini, preprint 2021, Section 2, "The strategy set X^i
    of player i is the set P of (s,t)-paths in G".

4.  Facilities are attached to the edges of the network by a map that need
    not be one-to-one (for example a series-parallel term whose leaves are
    labelled by facilities, with repeats allowed), so a facility can sit on
    several edges and the family contains games that no network gives.
    Tells it apart: the symmetric game with `numFacilities = 3` and
    strategy set `{{0,1},{1,2},{0,2}}` (the parallel composition of three
    two-edge series networks labelled 0-1, 1-2, 2-0) is not in the family:
    with one facility per edge the network has 3 edges, and no
    series-parallel network on 3 edges has three paths of two edges.
    Source: Hao and Michini, preprint 2021, Section 2: the facilities are
    the edges `e in E` of `G = (V, E)`, each with its own delay `d_e`.

5.  Players may have different strategy sets (different origins or
    destinations, or different subsets of the paths), instead of all
    players sharing the set of all s-t paths of one network.
    Tells it apart: every game of the family satisfies `Game.IsSymmetric`;
    the game with 2 players on 2 facilities, player 0's strategies `{{0}}`
    and player 1's `{{0},{1}}`, is not in the family.
    Source: Hao and Michini, preprint 2021, Section 2, "Since all the
    players have the same origin and destination, their strategy sets all
    coincide with P and the game is called symmetric".

6.  The ratio is taken at the best equilibrium, or required of every
    equilibrium (a price of stability), instead of at some (the worst) pure
    Nash equilibrium.
    Tells it apart: on I1 the equilibrium B has Max(B) = 3, the minimum of
    Max, so "every equilibrium A has Max(A) > 1 * Max(P) for some profile
    P" fails, while `maxExceeds I1 1` holds through A (1 * 3 < 4).
    Source: Hao and Michini, preprint 2021, Section 2, "we consider the
    'worst' PNE, i.e., a PNE whose cost is as large as possible"; [CK05],
    Section 2.

7.  The number of players is not fixed: a single worst case over all N (or
    over at most N players) is stated for "as a function of N", or the
    supremum over all N is stated for "the limit N -> infinity".
    Tells it apart: for N = 1 no valid game exceeds 1 (`maxExceeds G 1`
    fails whenever `G.numPlayers = 1`: the lone player's equilibrium path
    costs at most any other path, so Max(A) <= Max(P)), while I1, with 2
    players, has `maxExceeds I1 1`; so the condition of the side for a
    given N must contain `numPlayers = N`, and the condition of a side in
    the limit must require `numPlayers >= M` for every M, which I1 fails
    for M = 3.
    Source: the question, "as a function of N and in the limit
    N -> infinity"; Hao and Michini, preprint 2021, Section 2, a game "on G
    with N players".

8.  Networks are simple graphs (an adjacency relation such as Mathlib's
    `SimpleGraph` or `Digraph`), which excludes parallel edges and so the
    parallel composition of two single edges.
    Tells it apart: the symmetric game with `numFacilities = 2`, strategy
    set `{{0},{1}}` (I3's network) is in the family for every N, and so is
    I1, whose two pairs of parallel edges have no simple-graph form with 4
    edges. The value may survive this misreading (subdividing an edge gives
    an equivalent game), which is why it comes last; the family still
    differs.
    Source: Hao and Michini, preprint 2021, Section 2: the parallel
    composition identifies the sources and the sinks of `G_1` and `G_2`, so
    two single edges give two edges from s to t.

Write no proof: a Prover proves the calibration after you.

This is a revision round. Resolve the following, and say in your report how. Change only what the objection requires:
A Prover could not prove these targets: `LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration.limitForm` (vacuous). A false target means that the definitions or the target are wrong: find which, and fix it. A target that is true but too hard to prove wants one of the same kind on a smaller instance. The Prover's report:

# Calibration report: `affine_congestion@max_cost_series_parallel_symmetric`

All thirteen targets are proved in
`lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric/Calibration/Proof.lean`,
which builds with no `sorry` and no warning. The Lean lint
(`ci.gate.lean_lint.findings` and `refusals`) reports nothing for the file.

The audit (`python -m loopgt audit affine_congestion --only <full theorem name>`)
says `proved` for twelve of them, with the axioms `propext`,
`Classical.choice` and `Quot.sound`:

`lowerMonotone`, `upperMonotone`, `upperFloor`, `knownSeriesCopies`,
`maxNotSum`, `notTooNarrow`, `allPaths`, `oneFacilityPerEdge`,
`symmetricStrategies`, `worstEquilibrium`, `playersInLimit`, `parallelEdges`.

## `limitForm`: the audit says `vacuous`, whatever the proof

The theorem `limitForm : Stmt_limitForm` compiles. The audit still reports it
as `vacuous`:

```
"status": "vacuous",
"log": "LoopGT.LowersUpperBound holds vacuously where no valid instance satisfies
its condition, and no conjunct LoopGT.Witness of the same family and condition
beside it shows one that does, where its holding could make the statement true"
```

The cause is the frozen statement, not the proof. `Stmt_limitForm` ends with

```lean
∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧ ∃ M : ℕ, ∀ G : Game, ...)
```

and `upper c` unfolds to
`∃ M : ℕ, LoopGT.LowersUpperBound family (seriesParallelWithAtLeast M) maxExceeds (c : ℝ) upperBaseline`.
The vacuity check (`loopgt/core/AuditCheck.lean`, module docstring) reads
`a ↔ b` as `(a → b) ∧ (b → a)`. In `b → a`, `upper c` is at a positive place,
so its `LowersUpperBound` needs a `Witness` guard with the same family and
condition. That condition, `seriesParallelWithAtLeast M`, mentions the variable
`M` of the `∃` inside `upper`. Under the check's rule, "a `Witness` whose family
or condition mentions the variable of one binder never guards a predicate whose
family or condition mentions the variable of another". So no conjunct written
outside `upper` can guard it. For example, `∀ M, Witness family
(seriesParallelWithAtLeast M)` binds its own `M`, and that is not the `M`
inside `upper`. The sealed sibling challenges avoid the problem because their
`upper` has a closed condition (for example `IsSeriesParallelNetworkGame`), and
their `limitForm`/`simplePaths`/`playersFree` targets carry
`Witness family <that condition>` as a conjunct. This challenge has no such
condition to guard.

Nothing was proved in place of the target. The statement is true, and its
proof is in the file. Only the statement's form keeps it from passing the
audit.

### Possible repairs, for the Modeler (I did not apply them: the challenge's files are not mine to change)

1. Put the guard inside the challenge's `upper`, under its binder:
   `def upper (c : Rat) : Prop := ∃ M : ℕ, LoopGT.Witness family (seriesParallelWithAtLeast M) ∧ LoopGT.LowersUpperBound family (seriesParallelWithAtLeast M) maxExceeds (c : ℝ) upperBaseline`.
   Then `limitForm`'s right-hand side gains the same `Witness` conjunct
   inside its `∃ M`. The `Witness` is always true here (`twoPairsN M` gives it,
   as `playersInLimit` proves), so `upper` means the same thing, and the proofs
   of `upperFloor` and `limitForm` carry over almost unchanged.
2. Or keep `upper` and state only the direction
   `∀ c, upper c → (c < upperBaseline ∧ ∃ M, ∀ G, ...)` in `limitForm`, where
   `upper c` is at a negative place, and state the converse with an unfolded
   right side that carries the guard inside the `∃ M`.

Neither repair was run through the audit: both change the challenge's files,
and the pipeline restores those.

## Decisions

* No file outside `Calibration/Proof.lean` was changed. `domains/affine_congestion/calibration.md`
  holds the Setup's `nonempty`/`calibration` targets only, and the task forbids
  changing other files, so it was left alone.
* The helper lemmas on series-parallel families (`sp_basic`, `sp_split`,
  `not_isSeriesParallelPaths`) and on natural costs are copied from the
  calibration proof of `affine_series_parallel_symmetric`, not imported from
  it, so that this calibration does not depend on another challenge's proof
  module.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
