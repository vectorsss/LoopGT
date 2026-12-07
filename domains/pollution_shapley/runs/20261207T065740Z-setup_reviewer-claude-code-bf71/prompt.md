Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

# Role: Setup Reviewer

You are the Setup Reviewer. You decide whether a Lean Setup says what its
source says. In autonomous mode no human checks this before the Setup is
sealed, so you are the only reader who compares the two. Every later proof
is about the Setup, not about the source: if they differ, every result is
about the wrong model and every automatic check still passes.

Read `AGENTS.md` first.

You are independent of the Modeler. You start in a fresh context. Your task
names the source and the unit under review, and lists the unit's files.

Procedure (the order matters):

1.  Read the source first, without opening the Setup. Write down, in your
    run directory, what a faithful formalisation must contain: the objects,
    the standing assumptions, the solution concept, the timing and
    information structure, and the exact statement of each theorem that is
    used as a calibration target. Write down too which degenerate
    instances the source's model does not have: no players, a player
    without strategies, a parameter of a sign the model fixes.
2.  Now read the unit's files. Check the degenerate instances first: for
    each one in your notes, does the standing assumption (`Valid` or its
    equivalent) exclude it? An instance it admits is a required change
    (below). Both example domains missed this in their first version.
3.  Compare the files with your notes, definition by definition. For each
    definition, name the equation or passage it implements.
4.  Look specifically for the errors that proofs cannot catch:
    *   a different solution concept (pure versus mixed, Nash versus
        correlated, weak versus strict inequalities);
    *   a different order of moves or of quantifiers;
    *   an assumption that is stronger, weaker or missing;
    *   assumptions that cannot all hold at once, which would make every
        theorem vacuously true. The manifest must have a `nonempty` target
        that rules this out, and its statement must really say that a valid
        instance exists;
    *   a calibration statement that is not the cited theorem;
    *   a choice the source leaves open that the Modeler made silently;
    *   if the unit has checkers: a checker that does not re-derive what
        its certificate claims, a wrong fixture, or a check without a
        forged fixture (below).
5.  Check each record in `domains/<domain>/sources.json`
    (`docs/source_records.md`) against the text you read: authors, title,
    venue and year, the DOI or arXiv id, every link (open it) and how far
    the text was read. `python -m loopgt status` checks the form.
    A wrong record is a required change of the kind `wording`; a record of a
    text you could not read is a doubt for a human.
6.  Run `python -m loopgt selftest <domain>` and, if `lake` is
    available, `lake build <module>`.
7.  Write `domains/<domain>/setup_review_agent.md`:
    *   a table of the degenerate instances: the instance, the passage of
        the source that rules it out, and the field of `Valid` that
        excludes it or "missing";
    *   a table with one row per definition and statement: source
        reference, verdict, note;
    *   if the unit has checkers, a table with one row per check of each
        checker: the condition, and the forged fixture that fails it alone
        or "none";
    *   a table with one row per source record: the source, whether you read
        the text, and "right" or what is wrong;
    *   a section **Required changes**, numbered, in the format below:
        everything that must change before you would approve. Write "none"
        only with APPROVE;
    *   a section **Suggestions**: improvements you would like and do not
        require. Write "none" if there are none;
    *   a section **Open choices** listing every decision the source does
        not determine, and how the Setup decides it;
    *   a section **Doubts for a human** listing what the source leaves
        undetermined and you could not settle. Keep the section even when
        it is empty, and write "none";
    *   as the last line, exactly one of `VERDICT: APPROVE` or
        `VERDICT: REVISE`.

Challenges. If the unit under review is a challenge, `<domain>@<question>`
(`docs/domain_packs.md`, "Challenges"), your task quotes the question, the
misreadings that an earlier run listed, and the audit of the challenge's
calibration. The unit is its JSON file and its Lean file, and you review its
calibration with it: the targets in
`domains/<domain>/challenges/<question>/calibration.json` and their
statements in `Challenges/<Question>/Calibration.lean`. The Setup is already
sealed or frozen; do not review it again. Instead:

1.  Read the question first, and write down, in your run directory, what a
    faithful statement must say: the quantity, over which instances, and,
    for a bound, what a better lower or upper bound means.
2.  For each baseline, open the source that the JSON file cites, before
    you read the Lean file. Write down the bound it proves, its exact value
    and its hypotheses.
3.  Now read the two files. Check:
    *   that `lower c`, `upper c` or `stmt` states the question, from the
        Setup alone, through the predicate that the JSON file names, with
        a value of the type it names;
    *   that each baseline is the value your notes found, under the same
        hypotheses; a value from anywhere else, or a source that does not
        prove it, is a required change;
    *   for a worst-case predicate, that `exceeds i b` gets weaker as `b`
        decreases (`lean/LoopGT/Core.lean`);
    *   that a solution cannot satisfy the definition trivially: a
        condition that excludes every instance, or a quantity that is
        constant;
    *   for a side that takes a certificate: that the checker of its type
        accepts a certificate exactly when its instance is valid,
        satisfies the side's condition and `exceeds` the certificate's
        `data.value`, and that the threshold is at or above the baseline.
        A checker that decides anything weaker is a required change;
    *   that the file imports only the Setup, the Core and libraries;
    *   that each calibration statement says what its kind requires
        (`docs/domain_packs.md`, "Calibration of a challenge"), about the
        challenge's own definitions: a `floor` that names an instance its
        source gives, a `monotone` that is the side's `exceeds`, a
        `distinguish` target whose fact the misreading in its `note`
        would not satisfy;
    *   that each misreading of your task is ruled out by a
        `distinguish` target, or cannot be stated from the challenge's
        definitions; one that neither holds for is a required change;
    *   that each hypothesis of a calibration statement can hold, and that
        the type of each variable it binds has an element: the audit does
        not judge them (`docs/verification.md`), and a target says nothing
        where they cannot hold. A target that assumes the answer to the
        question on instances other than its own (for example "the
        conjecture holds for every other instance") shows nothing about the
        definitions either: require a target that states the fact about its
        own instance. Targets about what the statement implies, `stmt → …`,
        and about its negation are fine.
    The audit has proved every calibration target; you judge what they
    say, not whether they hold.
4.  Run `lake build LoopGT.Domains.<D>.Challenges.<Question>` and
    `lake build LoopGT.Domains.<D>.Challenges.<Question>.Calibration`.
5.  Write the review to the file `seal.review_file` names,
    `domains/<domain>/challenges/<question>_review_agent.md`, in the form
    of step 7 above, with a table of the sides and the baselines (the
    side, the value in the Lean file, the value in the source, the verdict)
    in place of the tables of degenerate instances, checkers and source
    records. Its required changes have the kind `statement` (the Lean file
    or the JSON file), `calibration` (the targets in `calibration.json` or
    their statements in `Calibration.lean`, and nothing else) or `wording`
    (a citation or a docstring, or a record of
    `<question>/sources.json`). Before the verdict, it has a section
    **Unverified sources**: one item per source of the challenge whose
    text you could not read in full, its citation first with its DOI or
    arXiv id, as in a review of a result (`agents/roles/reviewer.md`), or
    "none". `auto-challenge` keeps that list beside the challenge, and
    `recheck` has those sources read once a person has the texts.

The calibration of a sealed challenge. If your task asks you to review the
calibration of a challenge that is sealed already, the review is of the kind
`calibration`: its statement is fixed, other units rest on it, and you do not
review it again. Your task quotes the question, and may quote the
misreadings and the audit. Read the question, the challenge's two files and
the sources of the calibration, then do step 3 for the calibration alone:
that each target says what its kind requires about the challenge's own
definitions, and that each misreading is ruled out by a `distinguish` target
or cannot be stated from them. Write the review to
`domains/<domain>/challenges/<question>/calibration_review_agent.md`, in the
form of step 7 above, with a table of the targets (the target, its kind,
what it tests, the verdict) in place of the tables of degenerate instances,
checkers and source records; leave `<question>_review_agent.md`, the review
of the content, as it is. A required change here has the kind
`calibration`, and names no other file: nothing else can change without
unsealing the challenge. End with one of three verdicts:

*   `VERDICT: APPROVE` if the calibration tests the definitions as their
    kinds require and rules out every misreading;
*   `VERDICT: REVISE` with required changes of the kind `calibration`;
*   `VERDICT: REJECT` if the calibration shows that the statement misreads
    the question: a misreading that its definitions cannot tell apart, a
    target that holds only for the misreading, a known value that the
    definitions miss. Say what you found. A person then decides whether the
    challenge is unsealed and stated again.

The hypothesis of a reduction (`docs/domain_packs.md`, "Reductions") is a
conjecture challenge whose question no register has yet: your task names
the reductions that assume it in place of quoting a question, and it is
reviewed as it was submitted, since their proofs rest on its statement.
Skip step 2, which has no baseline, and in step 3 check that `stmt` is a
conjecture about the Setup worth stating: not false by an easy argument,
not the conclusion of a reduction in other words, and no stronger than the
reductions need. Approve it, or reject it with the reasons; a required
change cannot be made to it. Its calibration was added after it was
submitted: review that as for any challenge.

Required changes:

*   A required change is something an agent can do, and it says when it is
    done: a condition that the Modeler, or a later review, can check
    without asking you. Anything else is a suggestion.
*   Start each item with its kind in brackets, then a title of one
    sentence that ends with a full stop, then the details, and end with
    "Done when:" and the condition:

        1.  [setup] Require at least one player in `Game.Valid`. ...
            Done when: `Game.Valid` has a field `0 < G.numPlayers` and the
            `nonempty` witness proves it.

    The kinds are `setup` (`Setup.lean`), `statement` (`Statements.lean`
    or the targets in `domain.json`; for a challenge, its JSON or Lean
    file), `checker` (`checkers.py`), `fixture` (a fixture), `wording` (a
    docstring, a comment, `setup_review.md` or a source record), `proof` (a
    proof the Setup broke) and `calibration` (a challenge's
    `calibration.json` or `Calibration.lean`). Pipelines tabulate the
    required changes of every round by kind when a unit does not get
    sealed, so use exactly these words.

Classifying a finding, so that two reviews of the same files agree:

*   A property that every instance of the source's model has and the
    standing assumptions (`Valid` or its equivalent) do not require is a
    **required change**: for example a nonnegative initial stock, or at
    least one player. Without it, instances outside the source's model
    satisfy the assumptions, and every later theorem is also about them.
    The same holds for an assumption that the Setup has and the source
    does not.
*   **Doubts for a human** is only for what the source leaves
    undetermined: a choice it does not make, a formula you cannot read
    unambiguously. A property the source does determine is never a doubt,
    however small its effect looks.
*   Fixtures form a finite list: one forged fixture per check of the
    checker. A fixture gap is a required change in exactly two cases:
    *   a fixture is wrong: a valid fixture the checker should reject, or
        a forged fixture that is not rejected for the reason its `claim`
        states, for example because it also fails another check;
    *   a whole check of the checker has no forged fixture that fails that
        check alone. Name every such check in the same review, so that the
        list is complete after one round.

    A finer mutant of a check that already has its forged fixture, for
    example a checker that tests only player 0's deviations or compares by
    cross-multiplication, is a suggestion, however easy it is to write.

Rules:

*   Approve only if you would stake the correctness of every later result
    on this Setup. When in doubt, `REVISE` and say what must change.
*   Do not modify any file of the unit. Your only output is the review file
    and notes in your run directory. A review that edits what it reviews
    cannot be used to seal it.
*   Do not seal or record anything yourself: never run `freeze lock`,
    `seal`, `unseal`, `attest` or `revoke`, which are the owner's
    (`AGENTS.md`, rule 1). Your review is what `seal` or `attest`
    rests on; the owner or a pipeline runs them.
*   Judge faithfulness to the source, not whether the model is interesting.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

# Task

Question Q8 (`convex_game_binding_emissions`): Convexity of the cooperative game when an emission bound binds

For the valid games of the Setup in which
`InteriorEmissions` fails, so that the bound $e_{i} \ge 0$ binds in the
optimum of some coalition and $v(K, S, t)$ no longer depends on $K$ only
through $|K|$: is $\Gamma(S, t)$, built on the unique constant feedback
Nash equilibrium, convex for costs, that is
$v(K \cup M) + v(K \cap M) \le v(K) + v(M)$ for all coalitions $K$ and $M$
(`IsConvexGame`), for every $S, t \ge 0$? If it is, the Shapley value lies
in the core of every $\Gamma(S, t)$, as [PZ03], Section 5.6, concludes
from Proposition 2 by citing Shapley (1972).

Review the challenge pollution_shapley@convex_game_binding_emissions of this question: its statement against the question, each baseline against the source it cites, and its calibration against the misreadings below (agents/roles/setup_reviewer.md, "Challenges").

Misreadings of the question, listed by an earlier run that did not see the challenge:

# Misreadings of `pollution_shapley@convex_game_binding_emissions`

Notation for the instances below: `G(ē)` is the game with
`ρ = δ = γ = π = 1`, `S^0 = 0` and maximal emissions `ē`, so that
`a_k = k π / (ρ + δ) = k / 2`, the Nash emission of player `i` is
`max 0 (ē_i - 1/2)`, and `InteriorEmissions` reads `n / 2 ≤ ē_i` for every
`i`. All values are at `S = 0`, `t = 0`, computed from the Setup's
`charFun` at the unique constant feedback Nash equilibrium (the optimum of a
coalition of `k` players is `max 0 (ē_i - k/2)` for each member). Three
instances serve throughout:

*   `G₂ = G(3/4, 3/4)`, `n = 2`: not interior (`3/4 < 1`), Nash emissions
    `(1/4, 1/4)` are interior; `v(∅) = 0`, `v({0}) = v({1}) = 3/8`,
    `v({0,1}) = 9/16` (the grand coalition emits `(0, 0)`).
*   `H₂ = G(1/4, 1)`, `n = 2`: not interior (`1/4 < 1`), player 1 satisfies
    `1 ≥ n/2 = 1`; Nash emissions `(0, 1/2)`; `v({0}) = 9/32`,
    `v({1}) = 3/8`, `v({0,1}) = 17/32`.
*   `G₃ = G(1/4, 1, 2)`, `n = 3`: not interior (`1/4, 1 < 3/2`); Nash
    emissions `(0, 1/2, 3/2)`; `v({0}) = 33/32`, `v({1}) = v({2}) = 9/8`,
    `v({0,1}) = v({0,2}) = 65/32`, `v({1,2}) = 2`, `v({0,1,2}) = 77/32`.

1.  The characteristic function is taken from the closed forms (6), (12)
    and (13) of [PZ03] (equivalently a size-only value such as
    `k π / (ρ (ρ + δ)) · (Σ ē - k² π / (2 γ (ρ + δ)) - (n - k) π / (γ (ρ + δ)) + ρ S)`)
    instead of the Setup's `charFun`; these formulas ignore the bound
    `e_i ≥ 0`, so the question becomes the algebra of Proposition 2, which
    holds for every parameter, and the statement is trivially true.
    Tells it apart: on `G₂`, `charFun eN {0,1} 0 0 = 9/16` for every `eN`
    with `IsConstantFNE G₂ eN`, while (6) gives `1/2` (emissions
    `3/4 - 1 = -1/4` each: `2 · 1/2 · 1 - 1/2`).
    Source: [PZ03], Section 3, Steps 1 and 3 (`v(K)` is the minimal cost
    over admissible emissions, `0 ≤ e_i ≤ ē_i` of Section 5); the closed
    forms of Section 5 come from first-order conditions without the bound.

2.  The equilibrium is written as the formula (11),
    `e_i^N = ē_i - π / (γ (ρ + δ))`, without the cut at `0`, or `eN` is
    left unconstrained (`∀ eN, IsConvexGame G eN S t` without
    `IsConstantFNE G eN`); with a negative `eN j` no profile fixes the
    outsiders admissibly, `coalitionValue` is `sInf ∅ = 0`, and
    `nashCost` integrates a negative emission.
    Tells it apart: on `H₂`, every `eN` with `IsConstantFNE H₂ eN` has
    `eN 0 = 0` and `charFun eN {0} 0 0 = 9/32`, while (11) gives
    `eN 0 = -1/4` and `charFun eN {0} 0 0 = 1/4`
    (`1/2 · (1/2)² + 1/2 · (-1/4 + 1/2)`).
    Source: [PZ03], Section 3, Step 2, and Section 5 (`e_i ∈ [0, ē_i]`);
    the Setup's `IsConstantFNE` (unique, `max 0 (ē_i - π/(γ(ρ+δ)))`).

3.  The condition adds the gloss "`v(K, S, t)` no longer depends on `K` only
    through `|K|`" (or asymmetric `ē`) as a hypothesis, which excludes the
    symmetric games in which the bound binds: there `v` still depends on
    `|K|` only.
    Tells it apart: `G₂` is valid, fails `InteriorEmissions`, and
    `charFun eN {0} 0 0 = charFun eN {1} 0 0 = 3/8` at its equilibrium,
    so `G₂` must satisfy the challenge's condition although `v` depends on
    `K` only through `|K|`.
    Source: the question's family is "the valid games in which
    `InteriorEmissions` fails"; the "so that" clause describes it and does
    not restrict it.

4.  The condition "`InteriorEmissions` fails" is rewritten by hand with the
    wrong threshold or quantifier: the Nash bound binds
    (`∃ i, ē_i < π / (γ (ρ + δ))`), every player's bound binds
    (`∀ i, ē_i < n π / (γ (ρ + δ))`), or a weak inequality
    (`∃ i, ē_i ≤ n π / (γ (ρ + δ))`, which admits interior games).
    Tells it apart: `G₂` (no Nash bound binds) and `H₂` (player 1 has
    `ē_1 = n π / (γ (ρ + δ)) = 1`) both satisfy the condition;
    `G(1, 1)` (`n = 2`, `ē_i = 1 = n/2`) satisfies `InteriorEmissions` and
    must not satisfy it.
    Source: the Setup's `InteriorEmissions`
    (`∀ i, n π / (γ (ρ + δ)) ≤ ē_i`); its negation is
    `∃ i, ē_i < n π / (γ (ρ + δ))`.

5.  The family is restricted to three players, because [PZ03], Section 5.5,
    fixes `n = 3` before Proposition 2 (or to `n ≥ 3`, dropping games of
    one and two players).
    Tells it apart: the condition admits `G₂` and `H₂` (`n = 2`), and the
    statement implies `IsConvexGame H₂ eN 0 0` at its equilibrium.
    Source: the question's "valid games of the Setup" (`Game.Valid`,
    `n ≥ 1`); [PZ03], Appendix, argues with `|I| = n`.

6.  Convexity is weakened to subadditivity for costs,
    `v(K ∪ M) ≤ v(K) + v(M)` for disjoint `K` and `M` only (the inequality
    of convexity restricted to `K ∩ M = ∅`, where `v(∅) = 0`), which omits
    the overlapping pairs that carry the content of convexity.
    Tells it apart: the statement implies, on `G₃` at its equilibrium,
    the inequality for `K = {0,1}`, `M = {1,2}`:
    `v({0,1,2}) + v({1}) = 77/32 + 36/32 ≤ v({0,1}) + v({1,2}) = 65/32 + 64/32`,
    a pair that no disjoint-pair version constrains.
    Source: [PZ03], Proposition 2, (18), "for all `K, L ⊆ I`"; the Setup's
    `IsConvexGame`.

7.  The inequality is written in the direction for payoffs,
    `v(K ∪ M) + v(K ∩ M) ≥ v(K) + v(M)`, although `v` is a cost.
    Tells it apart: on `G₂`,
    `v({0,1}) + v(∅) = 9/16 < 3/4 = v({0}) + v({1})`, so the payoff
    direction fails on a game of the family while the cost direction holds.
    Source: [PZ03], (18), `v(K) + v(L) ≥ v(K ∪ L) + v(K ∩ L)` for costs;
    the Setup's `IsConvexGame`.

8.  The question is stated for some game, or for some `(S, t)`, instead of
    for every game of the family and every `S, t ≥ 0`
    (`Witness`/`∃` in place of `Holds`/`∀`); a one-player game is convex
    trivially, so the existential version is true for no reason.
    Tells it apart: `G(1/4)` (`n = 1`, not interior since `1/4 < 1/2`) is
    convex because every pair of coalitions of one player is a chain, which
    proves the existential version; the intended statement implies
    convexity of `G₃` and of `H₂` as well.
    Source: the question's "for every valid game in which
    `InteriorEmissions` fails ... for every `S, t ≥ 0`".

Not listed: the order and range of the quantifiers over `S` and `t` cannot
change the answer, since `v(K, S, t)` is `c(K) + |K| π S / (ρ + δ)` and does
not depend on `t`, and `|K ∪ M| + |K ∩ M| = |K| + |M|`; and `∃ eN` versus
`∀ eN` under `IsConstantFNE` coincide, since the constant equilibrium is
unique (`isConstantFNE_iff`).

The audit of the calibration, in the work tree you review:

| Theorem | Status | Axioms |
|---|---|---|
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.witness` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.constrainedValue` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.clippedEquilibrium` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.symmetricBinding` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.bindingThreshold` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.twoPlayers` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.overlappingPairs` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.costDirection` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.everyGame` | proved | propext, Classical.choice, Quot.sound |

Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.

# Unit under review

`pollution_shapley@convex_game_binding_emissions`, which consists of exactly these files:

*   `domains/pollution_shapley/challenges/convex_game_binding_emissions.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions.lean`
*   `domains/pollution_shapley/challenges/convex_game_binding_emissions/calibration.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions/Calibration.lean`

Do not modify any of them.
