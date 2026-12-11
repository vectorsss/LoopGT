# Architecture

## Principle

An agent that can change the question, the checker or the definition of
"better" will eventually do so. The architecture therefore separates three
kinds of things:

| Kind | Owner | Examples |
|---|---|---|
| Specification and judgement | human, frozen | Setup, statements, checkers, rubric, examples |
| Verification | machine, no LLM | freeze check, seals and their records of evidence, Lean audit, certificate check, ledger rules |
| Search | agents | model drafts, conjectures, proofs, certificates, reviews |

Agents work only in the third row. Their output counts only after it passes
the second row against the first.

## Layers

| Layer | Content | Location |
|---|---|---|
| Specification | Lean result classes; per-domain Setup and statements | `lean/LoopGT/Core.lean`, `lean/LoopGT/Domains/*` |
| Verification | frozen files, Lean audit, certificates, axiom registry | `loopgt/`, `registry/` |
| Exploration | per-domain numerical and symbolic tools | `domains/<d>/explore/`, `runs/` |
| Agents | rules, role definitions, prompts, rubric, examples | `AGENTS.md`, `agents/roles/`, `agents/prompts/`, `agents/review_examples/` |
| Launcher | starts a role with any agent CLI, guards frozen files, records the run | `loopgt/launcher/runner.py`, `agents/backends.json` |
| Orchestration | the loop that connects the roles: pipelines, started by the operator, that run the roles of a unit in rounds or in parallel and commit what passes the checks; `auto-paper` runs them as the stages of a paper. What a task does next is an action out of a menu that code writes, carried out by an executor under a cap; the task's default policy chooses it, or, where the operator asks for it, an Orchestrator, an agent whose decision the executor checks against the menu and which starts nothing itself (`docs/agents.md`, "Actions, the executor and the Orchestrator"). The loop ends in a write-up: `auto-writeup` has a Writer write a paper about results that the ledger holds, with every fact of a result generated from its record (`docs/agents.md`, "A paper about results") | `loopgt/pipelines/`, `docs/agents.md` |
| Ledger | one record per result, with trust level and status | `results/`, `loopgt/records/ledger.py` |

## Result classes

Every claim has a shape, and the shape fixes what "better" means.

| Class | Shape | Better means | Verified by |
|---|---|---|---|
| property | for all instances under a condition, `P` holds (existence, uniqueness, stability) | a strictly weaker condition | Lean |
| bound | for all instances, a quantity is at most a bound (price of anarchy, convergence time, error) | a strictly tighter bound | Lean |
| complexity | an algorithm reaches a target within a budget of oracle calls | a smaller budget | Lean |
| construction | there is an instance with a property (counterexample, lower-bound instance) | exists at all, or is smaller | certificate or Lean |

The Core covers property, bound and construction. Complexity needs an
oracle model and is added when a domain needs it.

## The life of a result

1.  **Model.** The Modeler drafts a domain pack. The Setup is then reviewed
    against its source and made immutable: by a human who freezes it, or by
    the Setup Reviewer agent followed by an automatic seal
    (`docs/review_modes.md`). The second way needs no person and gives
    results a lower review level.
2.  **Calibrate.** Agents re-prove known results. Failures here are
    pipeline or Setup problems, found cheaply.
3.  **Explore.** The Explorer produces conjectures (L5) and certificates
    (L4).
4.  **Propose.** The Researcher surveys the literature, picks candidates
    and writes the claim.
5.  **Prove.** Provers close the Lean goals.
6.  **Verify.** The audit and the certificate check run. No LLM is
    involved.
7.  **Review.** The Reviewer searches the literature independently, then
    tries to reject the claim. It gives a verdict on soundness and a grade
    for significance; only the grade `SUBSTANTIVE` reaches `approved`.
8.  **Protect and sign off.** The approved statement (a claim) is frozen by
    a human or sealed automatically, and the audit is re-run against it.
    Only a human sets the ledger status to `accepted`, and only for a
    human-reviewed specification.

A seal locks a unit's content and pins the files of other units that it
imports, so a statement cannot come to mean something else under its
review: if a Setup or a challenge that it rests on changes, the seal is
stale and its specification counts as a draft until it is reviewed and
sealed again on what it rests on now; the ledger then refuses a checked
status, so a person lowers its results first. Evidence about a content,
such as the calibration of a challenge, is recorded beside its seal and
never changes it, so adding evidence leaves every level as it was
(`docs/review_modes.md`, "Stale seals"; `docs/domain_packs.md`,
"Calibration of a challenge").

## Why domain packs

Game theory results do not share one shape the way oracle-complexity bounds
in optimization do. Existence theorems, price-of-anarchy bounds, convergence
times and counterexamples need different specifications and different
verifiers. The core therefore fixes only the protocol (freeze, audit,
certify, record) and leaves the mathematics to the packs.
