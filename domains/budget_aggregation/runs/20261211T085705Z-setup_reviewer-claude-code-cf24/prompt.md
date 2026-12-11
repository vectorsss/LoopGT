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

Question Q19 (`efficient_strategyproof_dictatorship`): Efficient strategy-proof mechanisms with four or more projects

With the $\ell_2$ norm, $m \ge 4$ and $n \ge 3$, is every
strategy-proof and Pareto efficient mechanism a dictatorship? A proof for
all such $n$ and $m$ answers it, and so does a mechanism that is
strategy-proof and Pareto efficient and not a dictatorship.

Review the challenge budget_aggregation@efficient_strategyproof_dictatorship of this question: its statement against the question, each baseline against the source it cites, and its calibration against the misreadings below (agents/roles/setup_reviewer.md, "Challenges").

Misreadings of the question, listed by an earlier run that did not see the challenge:

1.  The range of the instances is wrong: `3 ≤ E.numProjects`, copied from the
    theorems of the Setup's paper; `n` and `m` exchanged (`4 ≤ numVoters`,
    `3 ≤ numProjects`); or a strict `<` that loses the smallest case.
    Tells it apart: the condition holds for the `ℓ_2` environment with
    `(n, m) = (3, 4)` and fails for `(3, 3)`, `(4, 3)` and `(2, 4)`. With
    `m = 3` the answer is already no. For `(n, m) = (3, 3)`, projects `0, 1, 2`,
    let `M(P)` be the `q` with `q_2 = median_i p_i2` and
    `q_0 - q_1 = median_i (p_i0 - p_i1)`, the coordinate-wise median in an
    orthonormal basis of the plane; `q` lies in the simplex. `M` is
    strategy-proof, and Pareto efficient: against `q' ≠ q`, in each of the two
    coordinates two of the three voters lie on the far side of `q` from `q'`,
    so one voter does in both and is strictly worse off at `q'`. It is no
    dictatorship: `M(e_0, e_1, e_2) = (1/2, 1/2, 0)`. With four voters, the `M`
    of the voters `0, 1, 2` refutes the exchanged range in the same way. (`M`
    does not answer the question: it needs `m = 3`.)
    Source: the question, "`m ≥ 4` and `n ≥ 3`"; `m ≥ 3` is the range of
    [BXL27], Theorem 1 and Proposition 1, and of [BBGPSS26]
    (arXiv:2608.01228v1), Lemma 5.2 and Theorem 5.3.

2.  The norm is too general: `Environment.StrictlyConvex`, `IsLp p` for every
    `1 < p`, or any norm, in place of `IsLp 2`.
    Tells it apart: every valid instance of the question has
    `d(e_0, e_1) = √2`. The `ℓ_3` environment with `(n, m) = (3, 4)` is valid
    and strictly convex and has `d(e_0, e_1) = 2^(1/3)`, so it must not
    satisfy the condition; nor must the `ℓ_1` environment, where the distance
    is `2`.
    Source: the question, "with the `ℓ_2` norm"; strict convexity is the
    hypothesis of the theorems of [BXL27], not of the question.

3.  The Euclidean norm is written by hand, as `E.norm v = ‖v.1‖` or `‖v‖`,
    which on `Fin m → ℝ` is the maximum norm in Mathlib, or with an exponent
    `1 / 2` of natural numbers, which is `0`.
    Tells it apart: in every instance of the question with `m ≥ 4`,
    `d(e_0, e_1) ^ 2 = 2`. Under the maximum norm it is `1`, and with the
    exponent `0` the "norm" of every vector is `1`, which is no seminorm, so
    the condition excludes every instance.
    Source: the Setup's `Environment.IsLp`, `‖v‖ = (∑_j |v_j|^p)^(1/p)`, with
    the real `p = 2`.

4.  The quantifier over the instances is wrong: one pair only, such as
    `n = 3` and `m = 4`; "for some `n` and `m` every such mechanism is a
    dictatorship" (`Witness` for `Holds`); or a refutation that must give a
    mechanism for every `n` and `m` at once.
    Tells it apart: the statement implies that in the `ℓ_2` environment with
    `(n, m) = (4, 5)` every strategy-proof and Pareto efficient mechanism is a
    dictatorship, and one such mechanism there that is no dictatorship implies
    the negation. Neither follows from "for some `n` and `m`" or from the
    statement for `(3, 4)` alone.
    Source: the question, "a proof for all such `n` and `m` answers it, and so
    does a mechanism that ...".

5.  Strategy-proofness is replaced by weak group strategy-proofness
    (`WeaklyGroupStrategyProof`), which makes the statement a theorem already
    proved.
    Tells it apart: the first is strictly weaker, for one voter's deviations
    only. At `(n, m) = (3, 3)` with the `ℓ_2` norm, the `M` of item 1 is
    strategy-proof and Pareto efficient, but at the profile
    `(e_0, e_1, e_2)`, with outcome `(1/2, 1/2, 0)`, the voters `0` and `2` can
    both report `(3/4, 0, 1/4)` and obtain it: voter `0`'s squared distance
    falls from `1/2` to `1/8` and voter `2`'s from `3/2` to `9/8`. An example
    with `(n, m) = (3, 4)`, for strategy-proofness alone: add `p_i3 / 3` to
    each of the first three shares, set the fourth to `0`, and apply `M`; the
    same reports, with a fourth share `0`, give the same numbers.
    Source: [BXL27], Definition 2 against Definition 3; Proposition 1 settles
    the misreading.

6.  Pareto efficiency is replaced by unanimity (`Unanimous`), the hypothesis
    of Proposition 1, so that the statement is about more mechanisms.
    Tells it apart: with `(n, m) = (3, 4)`, let `A(P) = p` if all three voters
    report `p`, and `A(P) = e_0` otherwise. `A` is unanimous. At
    `(e_1, e_1, e_2)` the outcome is `e_0`, at squared distances `(2, 2, 2)`,
    and `e_1` gives `(0, 0, 2)`, so `A` is not Pareto efficient.
    Source: [BXL27], Definition 1 against Definition 4; the question says
    "Pareto efficient".

7.  The conclusion is weaker than a dictatorship: "at every profile the outcome
    is the report of some voter" (`∀ P, ∃ D` for `∃ D, ∀ P`), or "some coalition
    determines the outcome whenever its members agree", which is known.
    Tells it apart: with `(n, m) = (3, 4)`, let `B(P) = p_0` if `p_0 = p_1`, and
    `B(P) = p_2` otherwise. The outcome is always a report, and the voters `0`
    and `1` determine it whenever they agree. `B` is no dictatorship:
    `B(e_0, e_1, e_2) = e_2` rules out the voters `0` and `1`, and
    `B(e_0, e_0, e_1) = e_0` rules out the voter `2`. (`B` is not
    strategy-proof; it tests the conclusion alone.)
    Source: [BXL27], Definition 5, one voter "the same for every profile"; the
    known weaker conclusion is [BBGPSS26], Lemma 5.2.

8.  The statement is an impossibility in the pattern of [BXL27], Theorem 1:
    no mechanism is strategy-proof and Pareto efficient, or none is so and
    also anonymous or sign proportional, in place of "none is so and not a
    dictatorship".
    Tells it apart: with `(n, m) = (3, 4)` and the `ℓ_2` norm the dictatorship
    `A(P) = p_0` is strategy-proof and Pareto efficient, so the first form is
    false and the question is not. And a mechanism that is not a dictatorship
    need be neither anonymous nor sign proportional: the `B` of item 7 is none
    of the three, as `B(e_0, e_1, e_2) = e_2` gives the projects `0` and `1`
    nothing, and `B(e_0, e_2, e_1) = e_1` exchanges two voters and changes the
    outcome.
    Source: the question, "and not a dictatorship"; [BXL27], Theorem 1,
    footnote 2 (anonymity) and Definition 8 (sign proportionality).

The audit of the calibration, in the work tree you review:

| Theorem | Status | Axioms |
|---|---|---|
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.witness` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.range` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.euclideanOnly` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.distanceFormula` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.everyPair` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.twoVoters` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.singleVoterDeviations` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.efficiencyNotUnanimity` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.oneDictator` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.BudgetAggregation.Challenges.EfficientStrategyproofDictatorship.Calibration.onlyDictatorship` | proved | propext, Classical.choice, Quot.sound |

Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.

# Unit under review

`budget_aggregation@efficient_strategyproof_dictatorship`, which consists of exactly these files:

*   `domains/budget_aggregation/challenges/efficient_strategyproof_dictatorship.json`
*   `lean/LoopGT/Domains/BudgetAggregation/Challenges/EfficientStrategyproofDictatorship.lean`
*   `domains/budget_aggregation/challenges/efficient_strategyproof_dictatorship/calibration.json`
*   `lean/LoopGT/Domains/BudgetAggregation/Challenges/EfficientStrategyproofDictatorship/Calibration.lean`

Do not modify any of them.
