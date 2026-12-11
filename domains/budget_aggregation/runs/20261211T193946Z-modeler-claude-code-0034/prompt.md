Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

# Role: Modeler

You are the Modeler. Your output is a *specification*, not a result. A wrong
specification makes every later proof meaningless, so be literal and
conservative.

Read `AGENTS.md` first. This file says who you are and what you never do.
How you work is in `agents/prompts/modeler.md`: `python -m loopgt run`
puts it below this file, and started any other way you read it now. A task
may name another prompt to follow in its place. No prompt and no task
lifts a boundary of this file.

Boundaries:

*   Never write proofs. Never edit `lean/LoopGT/Core.lean` or any
    frozen or sealed file. Never run `freeze lock`, `seal`, `unseal`,
    `attest` or `revoke`: they are the owner's (`AGENTS.md`, rule 1).
*   Match the source exactly: timing, indexing, tie-breaking, strict versus
    weak inequalities. When the source is ambiguous, implement the most
    literal reading and flag it. Do not silently "fix" the model.
*   Put no research statement among a domain's targets: it is a claim,
    added later.
*   Take every baseline of a challenge from the literature, never from the
    question's bounds in `frontier.md` or from the question your task
    quotes. If the question cannot be stated from the Setup, say so in
    your report instead of stating something else.
*   A challenge that is sealed already, and the hypothesis of a reduction,
    keep their statements as they are: you give them a calibration and
    change nothing else. If the definitions of a sealed challenge cannot
    tell a misreading apart from the question, state nothing else in its
    place: say so in your report, and why.
*   Open every DOI, arXiv id and link before you write it down, and never
    write one from memory. Say how far you read each text yourself, no
    further.
*   No PDF enters the repository: link to the text in `sources.json`.

# How the Modeler works

The Modeler's role file, `agents/roles/modeler.md`, says who the
Modeler is and what it never does. This file is the procedure, and
lifts none of that file's boundaries.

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

Challenge: budget_aggregation@proportional_unanimous_four_projects

Question Q32 (`proportional_unanimous_four_projects`): Strategy-proof, unanimous and proportional mechanisms: three and four projects

Are both of the following statements true?

1.  For the Euclidean norm, three projects and every even number $n \ge 2$ of
    voters, no mechanism is strategy-proof, unanimous and proportional.
2.  For four projects, every symmetric norm and every number $n \ge 1$ of
    voters, some mechanism is strategy-proof, unanimous, anonymous and
    proportional.

Answered when:

A proof of both statements; or a refutation of one of them.

Definitions, as the owner gives them:

A division is a vector $p = (p_1, \dots, p_m)$ of nonnegative numbers with
$p_1 + \dots + p_m = 1$, where $m$ is the number of projects; the set of
divisions is $\Delta_m$. There are $n$ voters, and voter $i$ has an ideal
division $p_i$. One norm is common to all voters: a norm on the space of the
vectors in $\mathbb{R}^m$ whose entries sum to zero. The disutility of a voter
with the ideal division $p$ from a division $q$ is $\lVert p - q \rVert$. The
norm is symmetric if $\lVert v \rVert$ does not change when the entries of $v$
are permuted, as it does not for any $\ell_p$ norm.

A mechanism is any function $A$ from the profiles
$P = (p_1, \dots, p_n) \in \Delta_m^n$ to $\Delta_m$. It may depend on $n$, on
$m$ and on the norm. It is deterministic, and it is not assumed to be
continuous, anonymous or neutral.

*   Strategy-proof: for every profile $P$, every voter $i$ and every division
    $r$, $\lVert p_i - A(P) \rVert \le \lVert p_i - A(r, P_{-i}) \rVert$,
    where $(r, P_{-i})$ is the profile in which voter $i$ reports $r$ and
    everybody else as in $P$.
*   Unanimous: $A(p, \dots, p) = p$ for every division $p$.
*   Anonymous: $A(P)$ does not change when the reports in $P$ are permuted
    among the voters.
*   Proportional: at every profile in which every report is a unit vector
    $e_k$, every project $k$ receives the share of the voters who report
    $e_k$, that is $A(P)_k = \lvert \{i : p_i = e_k\} \rvert / n$.

These are the definitions of the sealed Setup of `budget_aggregation`. The
definition of a symmetric norm is the one of the claim
`unanimity_restores_possibility`, there called `ProjectSymmetric`.

References, as the owner gives them:

*   X. Bai, G. Xu and W. Li, *Strategy-proofness, Pareto efficiency, and sign
    proportionality in budget aggregation with strictly convex norm-induced
    preferences: An impossibility result*, Games and Economic Behavior 162
    (2027) 104086, https://doi.org/10.1016/j.geb.2026.104086: the model. For
    every strictly convex norm, $m \ge 3$ and $n \ge 2$, no mechanism is
    strategy-proof, Pareto efficient and proportional (Corollary 1).
*   R. Freeman, D. M. Pennock, D. Peters and J. Wortman Vaughan, *Truthful
    aggregation of budget proposals*, Journal of Economic Theory 193 (2021)
    105234, https://arxiv.org/abs/1905.00457v2: for the $\ell_1$ norm there is
    a strategy-proof, unanimous, anonymous and proportional mechanism for all
    $n$ and $m$. Section 7 leaves open what strategy-proof mechanisms there
    are for the $\ell_2$ and the $\ell_\infty$ norm.
*   Results of this repository. `proportional_unanimous_l2_refutation` proves
    that for the Euclidean norm, two voters and three projects there is no
    such mechanism; its Lean theorem says only that there are such numbers of
    voters and projects. `proportional_unanimous_l2_every_size_refutation`
    proves that for the Euclidean norm, two voters and four projects there is
    one; its Lean theorem says only that there is one for some numbers of
    voters and projects. `unanimity_restores_possibility` has a weaker form
    of part 2, with sign proportionality in place of proportionality.

Asked by the owner in a statement file; no survey listed this question.

Draft the challenge of this open question: domains/budget_aggregation/challenges/proportional_unanimous_four_projects.json, lean/LoopGT/Domains/BudgetAggregation/Challenges/ProportionalUnanimousFourProjects.lean, its calibration, domains/budget_aggregation/challenges/proportional_unanimous_four_projects/calibration.json and lean/LoopGT/Domains/BudgetAggregation/Challenges/ProportionalUnanimousFourProjects/Calibration.lean, and the records of its sources, domains/budget_aggregation/challenges/proportional_unanimous_four_projects/sources.json, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/prompts/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge budget_aggregation proportional_unanimous_four_projects --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/budget_aggregation/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

If a solution of one direction would be an explicit instance, a lower bound that an instance attains or a counterexample to the conjecture, also write the challenge's certificate module, lean/LoopGT/Domains/BudgetAggregation/Challenges/ProportionalUnanimousFourProjects/Certificate.lean, and its declaration, domains/budget_aggregation/challenges/proportional_unanimous_four_projects/certificate.json: the data type of an instance, `check` by structural recursion and the statement of `check_sound`, whose proof you leave as `sorry` (`docs/domain_packs.md`, "Certificates checked in Lean"; `new-challenge --certificate <direction>` scaffolds them). It needs no review: a solution whose data `check` accepts is proved by the kernel, and a wrong module proves none.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `budget_aggregation@proportional_unanimous_four_projects`

Below, `cond1 E` means part 1's condition on an environment (the Euclidean norm, three
projects, an even number of voters that is at least 2). `cond2 E` means part 2's condition
(four projects, a symmetric norm). `ℓ2(n, m)` is the environment with `n` voters, `m`
projects and the norm `(normSeminorm ℝ (EuclideanSpace ℝ (Fin m))).comp` restricted to
`diffSpace m`, which satisfies `IsLp 2`. `ℓ∞(n, m)` is the environment with the sup norm of
`Fin m → ℝ`, `(normSeminorm ℝ (Fin m → ℝ)).comp (diffSpace m).subtype`. All of these are
valid environments (`Environment.Valid`).

1.  Part 1 is stated for some even number of voters, not for every one: `∃ E, valid ∧ cond1 E ∧
    ¬ ∃ A, …`. This is the form of the Lean theorem of `proportional_unanimous_l2_refutation`,
    which the owner says shows only that such numbers exist, and it is already proved by the
    case `n = 2`.
    Tells it apart: `stmt` implies that `ℓ2(4, 3)` has no mechanism that is strategy-proof,
    unanimous and proportional. The existential reading does not imply this, because it holds
    with `n = 2` alone.
    Source: the question, part 1: "for … every even number n ≥ 2 of voters, no mechanism …".

2.  Part 2 is stated for some number of voters or some symmetric norm, not for every one:
    `Witness family (fun E => cond2 E ∧ ∃ A, …)`. This is the form of the Lean theorem of
    `proportional_unanimous_l2_every_size_refutation`, and it already holds with `ℓ2(2, 4)`.
    Tells it apart: `stmt` implies that `ℓ∞(3, 4)` has a mechanism that is strategy-proof,
    unanimous, anonymous and proportional. The existential reading does not imply this.
    Source: the question, part 2: "for four projects, every symmetric norm and every number
    n ≥ 1 of voters, some mechanism …".

3.  Part 1's condition admits the wrong environments. Possible slips: every `n ≥ 2` (odd
    numbers included), `n` even without `2 ≤ n`, or `numProjects ≥ 3` in place of
    `numProjects = 3`. The last slip makes part 1 false, since the repository's
    `proportional_unanimous_l2_every_size_refutation` gives a mechanism for `ℓ2(2, 4)`.
    Tells it apart: `cond1 ℓ2(2, 3)` and `cond1 ℓ2(4, 3)` hold. `cond1 ℓ2(3, 3)`, `cond1 ℓ2(1, 3)`
    and `cond1 ℓ2(2, 4)` do not hold.
    Source: the question, part 1: "the Euclidean norm, three projects and every even number
    n ≥ 2 of voters".

4.  "Symmetric norm" is read too broadly or too narrowly. Too broadly: `‖-v‖ = ‖v‖`, which
    every norm satisfies, so part 2 would cover every norm. Too narrowly: `∃ p ≥ 1, IsLp p`
    (which leaves out `ℓ∞`, the norm that Freeman et al. leave open in Section 7), or strict
    convexity, or invariance under one fixed transposition only. The intended definition is
    `ProjectSymmetric` of `unanimity_restores_possibility`: invariance under every permutation
    of the projects.
    Tells it apart: `cond2 ℓ∞(1, 4)` holds. `cond2` fails for the environment with 1 voter, 4
    projects and the norm `‖v‖ = max(2|v_0|, |v_1|, |v_2|, |v_3|)` on `diffSpace 4`: the sup
    seminorm composed with `diag(2, 1, 1, 1)`. On `v = e_1 − e_2`, permuted by the swap of
    projects 0 and 1 into `w = e_0 − e_2`, it gives `‖v‖ = 1` and `‖w‖ = 2`.
    Source: the question's definitions: "the norm is symmetric if ‖v‖ does not change when the
    entries of v are permuted", which is `ProjectSymmetric`.

5.  Proportionality is weakened or miscomputed. Possible slips: `SignProportional` in place of
    `Proportional` (part 2 with sign proportionality is already the claim
    `unanimity_restores_possibility`), the count `|{i : p_i = e_k}| / n` in `ℕ` (which is `0`
    unless every voter reports `e_k`), or the mean rule demanded at every profile, not only at
    the single-minded ones.
    Tells it apart: in `ℓ∞(2, 4)`, every mechanism with part 2's property gives
    `share 0 = 1/2` and `share 2 = 0` at the profile `(e_0, e_1)`. With sign proportionality,
    `share 0 = 1/3` would satisfy it. With `ℕ` division, it would force `share 0 = 0`.
    Source: the question's definitions, "Proportional: … A(P)_k = |{i : p_i = e_k}| / n", which
    is `Environment.Proportional` ([BXL27], Definition 7).

6.  Anonymity is in the wrong part. It may be left out of part 2, which then asks less. It
    may be added to part 1, which then forbids only anonymous mechanisms and asks less.
    Tells it apart: for every environment `E` and mechanism `A`, part 2's property of `A`
    implies `E.Anonymous A`. And for `ℓ2(2, 3)`, `stmt` implies that no `A` is
    strategy-proof, unanimous and proportional, with no hypothesis of anonymity on `A`.
    Source: the question: part 1 says "strategy-proof, unanimous and proportional". Part 2 says
    "strategy-proof, unanimous, anonymous and proportional". The definitions say a mechanism is
    "not assumed to be … anonymous".

7.  The two parts are joined wrongly, or the quantifiers of part 2 are in the wrong order.
    Possible slips: a disjunction, or one part dropped. Or one mechanism of profiles of `n`
    voters and four projects is required to work for every symmetric norm (`∀ n, ∃ A, ∀ norm`),
    although "it may depend on n, on m and on the norm".
    Tells it apart: `stmt ↔ (Holds family cond1 (fun E => ¬ ∃ A, SP ∧ U ∧ Prop) ∧ Holds family
    cond2 (fun E => ∃ A, SP ∧ U ∧ Anon ∧ Prop))`, in both directions. The direction `←` fails for
    the uniform reading and for a reading that drops a part. The direction `→` fails for the
    disjunction.
    Source: the question: "Are both of the following statements true?". "Answered when: a proof
    of both statements; or a refutation of one of them". "It may depend on n, on m and on the
    norm".

8.  A condition no valid environment satisfies, which makes a part vacuous. The likely
    causes: the Euclidean norm written by hand with an exponent `1 / 2` in `ℕ`, which is `0`,
    so the "norm" is constantly `1` and no seminorm matches it; or a symmetry condition no norm
    on `diffSpace 4` meets.
    Tells it apart: `Witness family cond1`, with `ℓ2(2, 3)`. `Witness family cond2`, with
    `ℓ∞(1, 4)`. And `cond1 E` implies `E.disutility e_0 e_1 = √2`, for `E = ℓ2(2, 3)`.
    Source: `AGENTS.md`, rule 2 (a `Holds` states its `Witness`). The question's "the Euclidean
    norm", which is `Environment.IsLp E 2` of the Setup.

Write no proof: a Prover proves the calibration after you.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
