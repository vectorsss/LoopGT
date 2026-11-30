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
