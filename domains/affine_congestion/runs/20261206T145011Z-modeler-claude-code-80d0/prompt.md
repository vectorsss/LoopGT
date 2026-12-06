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

Challenge: affine_congestion@affine_series_parallel_symmetric

Question Q4 (`affine_series_parallel_symmetric`): Symmetric network games on series-parallel networks

For symmetric network congestion games, in which the
facilities are the edges of a two-terminal series-parallel graph and the
strategies of every player are its paths from the source to the sink,
with affine latencies, what is the pure price of anarchy of the sum
social cost?

Draft the challenge of this open question: domains/affine_congestion/challenges/affine_series_parallel_symmetric.json, lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric.lean and its calibration, domains/affine_congestion/challenges/affine_series_parallel_symmetric/calibration.json and lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric/Calibration.lean, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/roles/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge affine_congestion affine_series_parallel_symmetric --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/affine_congestion/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

If a solution of one direction would be an explicit instance, a lower bound that an instance attains or a counterexample to the conjecture, also write the challenge's certificate module, lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric/Certificate.lean, and its declaration, domains/affine_congestion/challenges/affine_series_parallel_symmetric/certificate.json: the data type of an instance, `check` by structural recursion and the statement of `check_sound`, whose proof you leave as `sorry` (`docs/domain_packs.md`, "Certificates checked in Lean"; `new-challenge --certificate <direction>` scaffolds them). It needs no review: a solution whose data `check` accepts is proved by the kernel, and a wrong module proves none.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `affine_congestion@affine_series_parallel_symmetric`

Question Q4: for symmetric network congestion games whose facilities are the
edges of a two-terminal series-parallel graph, whose strategies (the same
for every player) are its source-to-sink paths, and whose latencies are
affine, what is the pure price of anarchy of the sum social cost?

Source read: B. Hao and C. Michini, *The price of anarchy in series-parallel
network congestion games*, preprint of 30 September 2021,
optimization-online.org/2020/11/8108 (Sections 1, 2 and Example 1, and the
statements of Theorems 1 and 2). It is the source of the question in
`frontier.md`. Its model (Section 2): an (s, t)-network is directed and
series-parallel if it is a single edge (s, t) or the series or parallel
composition of two series-parallel networks. Parallel edges are allowed, as
the parallel composition of two single edges shows. Player i has strategy set
`X^i = P`, the set of (s, t)-paths, for every i in [N]. The delays are
`d_e(x) = a_e x + b_e` with `a_e, b_e >= 0`, and the social cost is
`cost(f) = sum_e f_e d_e(f_e)`, the sum of the players' costs. A PNE uses weak
inequalities. The PoA is the maximum ratio cost(f)/cost(o) of a PNE f to a
social optimum o, so it is measured at the worst PNE. Theorem 1 gives `PoA <= 2`
for every N. Theorem 2 gives `PoA >= 27/19 - eps` with `eps -> 0` as
`N -> infinity`, so the question asks for the supremum over all N.

Facility numbering below is `Fin numFacilities` of the Setup. "The class"
means the games that the intended condition admits: valid games of the Setup
whose strategy set is, for every player, the edge sets of the (s, t)-paths
of one two-terminal series-parallel network on the facilities.

1.  The condition takes the paths of an arbitrary directed (acyclic) network,
    not of a series-parallel one. This is the class of [CK05] and Correa et
    al. (2019), where the value is `(5N - 2)/(2N + 1)`, tending to `5/2`.
    Tells apart: the Wheatstone (Braess) network, with facilities
    0 = (s,u), 1 = (s,v), 2 = (u,v), 3 = (u,t), 4 = (v,t) and common strategy
    set `{{0,3}, {1,4}, {0,2,4}}`, is in the misreading's class but not in
    the question's. No series split exists: three paths would need a factor
    with a single path, whose edges lie in all three paths, but
    `{0,3} ∩ {1,4} = ∅`. No parallel split exists either: `{0,2,4}` meets
    both `{0,3}` and `{1,4}`, so the paths do not fall into edge-disjoint
    groups. So no game whose strategy set is this family satisfies the
    intended condition.
    Source: Hao and Michini, Section 2, "Series-parallel networks" (the
    recursive definition by single edge, series and parallel composition).
    Section 1, Related Work, adds that the tight instances of Correa et al.
    "inherently violate the structure of series-parallel networks".

2.  The class is too narrow: parallel links only (every strategy a single
    facility), or extension-parallel networks (every series composition has
    a single edge as one part), or linear latencies only (`b_e = 0`).
    Tells apart: Fotakis's game of Example 1 is in the class and exceeds
    `4/3`, the value of the parallel-link and extension-parallel classes.
    It has 3 players and 7 facilities. Facilities 0 to 5 have slope 1 and
    facility 6 has slope 5, and every intercept is 0. The common strategy
    set is the 9 sets `{a, b, c}` with `a ∈ {0,3}`, `b ∈ {1,4}`,
    `c ∈ {2,5}`, plus `{6}`: the network `(0‖3)∘(1‖4)∘(2‖5)` in parallel
    with the edge 6. The profile `A = ({0,1,5}, {0,4,2}, {3,1,2})` is a pure
    Nash equilibrium, with every cost 5 and Sum 15. The profile
    `P = ({0,1,2}, {3,4,5}, {6})` has Sum 11. So `sumExceeds G (4/3)` holds,
    because `(4/3)·11 < 15`. By exhaustive check, 15/11 is this game's exact
    value. For the linear-only misreading, the class also contains the
    two-link game of item 5, which has a constant latency (slope 0,
    intercept 2).
    Source: Hao and Michini, Section 1 (extension-parallel networks are a
    proper subclass, where Fotakis proves 4/3), Example 1 and Fig. 1 (PoA
    15/11), and Section 2 (`a_e >= 0, b_e >= 0`, not `b_e = 0`).

3.  Some player's strategy set is not exactly the set of all (s, t)-paths of
    the one network. The misreading takes a subfamily of the paths ("its
    strategies are paths of the graph"). Or it constrains player 0's
    strategies only and omits `IsSymmetric`. Or it gives each player
    another network.
    Tells apart: (a) A game whose common strategy set on 4 facilities is
    `{{0,2}, {0,3}, {1,2}}` is not in the class. In any acyclic network where these
    are (s, t)-paths, suppose 0 precedes 2 on its path. Then head(0) =
    tail(2) = head(1) and tail(3) = head(0), so `{1,3}` is an (s, t)-path
    too. The other order is the mirror image of this case. (b) A game with 2 players and 2
    facilities, with strategies `{{0},{1}}` for player 0 and `{{0}}` for
    player 1, is not in the class, because it is not symmetric.
    Source: Hao and Michini, Section 2: "The strategy set X^i of player i
    is the set P of (s, t)-paths in G ... their strategy sets all coincide
    with P".

4.  The series or parallel composition is encoded on facility indices
    without making the two parts' facility sets disjoint. The union of path
    families, or the pairwise union of paths, then builds families that are
    the path sets of no network. This is a Lean pitfall of encoding the
    graph by its path family over `Fin numFacilities`.
    Tells apart: the series composition of the two-link family
    `{{0},{1}}` with itself, without relabeling, gives
    `{{0}, {1}, {0,1}}`, in which one strategy is a proper subset of
    another. In the intended class no strategy is a proper subset of
    another strategy: each is the edge set of an (s, t)-path of an acyclic
    network. So no game with strategy set `{{0},{1},{0,1}}` is in the
    class.
    Source: Hao and Michini, Section 2: the compositions are of the
    "union of G1 and G2", identifying only the terminals, so the edge sets
    are disjoint.

5.  The maximum social cost (`maxExceeds`) is used instead of the sum
    (`sumExceeds`). That is the neighbouring question
    `max_cost_series_parallel_symmetric`.
    Tells apart: the two-link game, with 2 players and 2 facilities.
    Facility 0 has latency `x` (slope 1, intercept 0) and facility 1 has
    latency `2` (slope 0, intercept 2), and the strategies are
    `{{0},{1}}` for both players. `A = ({0},{0})` is a pure Nash
    equilibrium (cost 2 each, and deviating to `{1}` also costs 2), with
    Sum 4. `P = ({0},{1})` has Sum 3. So `sumExceeds G 1` holds, and
    `sumExceeds G (4/3)` fails. But `maxExceeds G 1` fails, because every
    profile has maximum cost 2.
    Source: Hao and Michini, Section 2: the social cost is
    `cost(f) = sum_e f_e d_e(f_e)`, "the sum of all players' costs".

6.  The ratio is taken at the best equilibrium (price of stability), with
    "every PNE" for "some PNE". Or the equilibrium uses strict inequalities.
    Tells apart: in the game of item 2, `P = ({0,1,2}, {3,4,5}, {6})` is
    itself a pure Nash equilibrium of Sum 11, equal to the optimum. So the
    best-equilibrium reading gives 1, while `sumExceeds G (4/3)` holds. In
    the two-link game of item 5, no profile is a strict equilibrium. In
    `({0},{0})` and in `({0},{1})` some player ties with a deviation, and
    `({1},{1})` is not an equilibrium. So under strict inequalities
    `sumExceeds G 1` fails, though it holds with the Setup's weak
    `IsPureNash`.
    Source: Hao and Michini, Section 2, "Pure Nash Equilibria" (weak `≤`)
    and "Price of Anarchy and Price of Stability" (the PoA is the maximum
    ratio over PNE, the PoS the minimum).

7.  The number of players is fixed, or the lower bound is read as attained.
    The misreading states the question for one N (for example `N = 3`, or
    the condition `G.numPlayers = N` with no supremum over N). Or it takes
    the baseline `27/19` as `Exceeds` by one instance instead of a value
    approached in the limit.
    Tells apart: the condition puts no constraint on `numPlayers`. The
    class contains the two-link game of item 5 with `N = 2` and the game of
    item 2 with `N = 3`. With `N = 1` no game of the class satisfies
    `sumExceeds G 1`: a single player's equilibrium path minimizes its own
    cost, which is the Sum. So a statement for small fixed N says less
    than the question.
    Source: Hao and Michini, Theorem 1 ("the PoA is at most 2", for every
    N) and Theorem 2 ("at least 27/19 − ε, where ε → 0 as N → ∞").

8.  The latencies or the graph are too general. The misreading allows
    arbitrary nondecreasing delays, or a network whose strategies include
    walks or edge sets that merely contain an (s, t)-path, rather than
    simple directed paths.
    Tells apart: in the two-link network `{{0},{1}}`, the strategy set
    has exactly 2 elements; `{0,1}` is not a strategy. The single edge
    network has the strategy set `{{0}}` only. For the delays, the
    Setup's `Game.Valid` already requires `slope e ≥ 0` and
    `intercept e ≥ 0`, so the condition must not replace the Setup's
    latency by another function.
    Source: Hao and Michini, Section 2: "we will only consider simple
    paths", "Directed paths will be simply referred to as paths", and the
    delays `d_e(x) = a_e x + b_e` with `a_e ≥ 0, b_e ≥ 0`.

Write no proof: a Prover proves the calibration after you.

This is a revision round. Resolve the following, and say in your report how. Change only what the objection requires:
A Prover could not prove these targets: `LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration.simplePaths` (vacuous). A false target means that the definitions or the target are wrong: find which, and fix it. A target that is true but too hard to prove wants one of the same kind on a smaller instance. The Prover's report:

# Calibration report: affine_congestion@affine_series_parallel_symmetric

All twelve targets are proved in
`lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric/Calibration/Proof.lean`,
without `sorry`, new axioms or `native_decide` (`decide +kernel` is used for the two Nash checks of
`fotakis`). None of the targets is false.

The audit (`python -m loopgt audit affine_congestion`) reports:

* `lowerMonotone`, `upperMonotone`, `upperFloor`, `knownFotakis`, `notWheatstone`,
  `notTooNarrow`, `allPaths`, `disjointParts`, `sumNotMax`, `worstEquilibrium`, `playersFree`:
  `proved`, axioms `propext`, `Classical.choice`, `Quot.sound`.
* `simplePaths`: `vacuous`. The reason is in the statement, not the proof, and the Prover may not
  change the statement.

## `simplePaths`: the statement fails the audit's vacuity check

`Stmt_simplePaths` ends with

    ∀ c : Rat, upper c ↔ ((c : ℝ) < upperBaseline ∧
      ∀ G : Game, family.valid G → IsSeriesParallelNetworkGame G → ¬ sumExceeds G c)

The audit reads `a ↔ b` as `(a → b) ∧ (b → a)`, so `upper c`, which is
`LoopGT.LowersUpperBound family IsSeriesParallelNetworkGame sumExceeds c upperBaseline`, sits at
a positive place. The audit requires a `LoopGT.Witness family IsSeriesParallelNetworkGame`
conjunct to guard it there, and the statement has none. Audit log:

> LoopGT.LowersUpperBound holds vacuously where no valid instance satisfies its condition, and no
> conjunct LoopGT.Witness of the same family and condition beside it shows one that does, where
> its holding could make the statement true

The theorem `simplePaths` itself type-checks against `Stmt_simplePaths` with the three standard
axioms only.

Suggested fix for the Modeler, checked here: add the conjunct
`LoopGT.Witness family IsSeriesParallelNetworkGame ∧` to `Stmt_simplePaths`. A scratch statement
`LoopGT.Witness family IsSeriesParallelNetworkGame ∧ Stmt_simplePaths` was proved by
`⟨⟨twoLink, twoLink_valid, twoLink_sp⟩, simplePaths⟩`. `AuditCheck.lean --claim` reported it as
`checked`, with the standard axioms only. The scratch file was deleted afterwards. With that
conjunct, the proof becomes `⟨⟨twoLink, twoLink_valid, twoLink_sp⟩, <current proof>⟩` (or the
conjunct is placed wherever the Modeler puts it). `Stmt_playersFree` has the same `↔` shape with
`lower c`, but `RaisesLowerBoundInLimit` is not among the six predicates that the check guards, so
it passes.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
