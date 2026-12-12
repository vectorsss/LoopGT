# LoopGT: agent instructions

This file is the single source of truth for every coding agent that works in
this repository (Claude Code, Codex, or any other). Tool-specific files such
as `CLAUDE.md` only point here.

LoopGT, a discovery loop for game theory research, is tooling for
automated research in game theory. Agents propose results, machines
verify them, humans judge whether the specification is right and whether
a result matters. This repository is the domain-independent core plus
domain packs under `domains/`.

## Roles

Each role is defined in one file under `agents/roles/`: who it is and
what it never does, whichever agent plays it. How it works is in that
file or in a prompt under `agents/prompts/`, by default
`agents/prompts/<role>.md`, which `python -m loopgt run` gives the agent
with the role file. A prompt or a task may replace a role file's
procedure where it says so; it never lifts what the role file says the
role never does.

| Role | File | Does | Never does |
|---|---|---|---|
| Researcher | `agents/roles/researcher.md` | picks candidates, writes claims, drives the loop | edit frozen files, self-approve |
| Modeler | `agents/roles/modeler.md` | turns a source into a domain pack draft and a review checklist | write proofs, freeze anything |
| Explorer | `agents/roles/explorer.md` | experiments, conjectures with evidence, certificates; before each unattended review, tries to refute the claim from its English statement (`agents/prompts/refutation.md`) | call a numerical result a theorem |
| Prover | `agents/roles/prover.md` | closes one named `sorry` | change statements |
| Reviewer | `agents/roles/reviewer.md` | independent literature search, then falsification; after each survey, checks and ranks its open questions (`agents/prompts/survey_review.md`) | read the Researcher's notes before its own search |
| Setup Reviewer | `agents/roles/setup_reviewer.md` | compares a Setup with its source, definition by definition | edit the Setup it reviews |
| Solver | `agents/roles/solver.md` | proves a better bound on a sealed challenge, or settles its conjecture, as a solution | change a file of the solution but its proof |
| Informal Prover | `agents/roles/informal_prover.md` | proves in natural language what a sealed challenge asks, as a blueprint of lemmas that agents check | call its proof verified, change a file of the result but its proof |
| Orchestrator | `agents/roles/orchestrator.md` | decides what a task does next: one action out of the menu that code gives it, in one short run for each step (`docs/agents.md`, "Actions, the executor and the Orchestrator") | start a run, change a file, judge whether a result holds |
| Writer | `agents/roles/writer.md` | writes the text of a paper about results that the ledger holds, or picks the results that make one paper (`docs/agents.md`, "A paper about results") | state a result beyond its record, write a level or a Lean name by hand, cite outside the source records |
| Verifier | not an LLM | `python -m loopgt audit`, `verify`, `selftest`, `freeze check` | |

Play one role per session. To start a role in a separate process, with any
supported agent:

```bash
python -m loopgt run --role prover --backend codex \
  --task "Close the sorry in ..."
```

See `docs/agents.md` for backends, models and endpoints.

## Hard rules

1.  Frozen files (listed in `FROZEN`) and the files that `sealed.lock`
    protects are read-only: the sealed files, the review file that each
    seal names, and the material and the review file of every record of
    evidence in force, such as the attested calibration of a challenge
    (`docs/verification.md`).
    Do not edit them, do not change their permissions, and never run
    `freeze lock`, `seal`, `unseal`, `attest` or `revoke`: they are the
    owner's, and the pipelines seal by themselves.
    If one of these files looks wrong, write the issue to
    `notes/frozen_issues.md` and stop. Every run and every audit checks
    them, and a change voids the run.
    One exception, the maintainer session: in a session that the owner
    started with `LOOPGT_MAINTAINER=1`, never in an agent run, the agent
    may change every file, those that `FROZEN` lists and that `sealed.lock`
    protects and the three lists themselves among them, and run
    `freeze lock` and the commands on seals, on a branch for a pull
    request. The session merges that pull request itself once the
    required checks have passed and reports the merge to the owner, who
    may ask to see one first. Two things need the owner's word each time,
    for the unit that it names: a Setup or claim goes into `FROZEN` only
    when the owner says its review is done, and a unit is sealed,
    unsealed, attested or revoked by hand only when the owner asks for it.
    The session says in the pull request which protected files it changed
    and why.
2.  State every claim through a predicate in `lean/LoopGT/Core.lean`
    (`Holds`, `Bounded`, `Witness`, `Weaker`, `StrictlyWeaker`, `Tighter`)
    where one fits. A claimed generalisation needs `StrictlyWeaker` proved
    in Lean. A claimed better bound needs `Tighter`. A claim about a worst
    case over a family is stated with `Exceeds`, `ExceedsInLimit` or
    `NeverExceeds`, and a better bound on it with `RaisesLowerBound`,
    `RaisesLowerBoundInLimit` or `LowersUpperBound`. A claim that uses
    `Holds`, `Bounded`, `Weaker`, `StrictlyWeaker`, `NeverExceeds` or
    `LowersUpperBound`, which hold vacuously where no valid instance
    satisfies the condition (`StrictlyWeaker` then says no more than that
    one satisfies `new`), states `Witness F cond` beside it as a
    conjunct, for the same family and condition: `Witness F cond ∧ Bounded
    F cond quantity bound`. For `Weaker F new old` and `StrictlyWeaker F
    new old` the condition is the baseline `old`. The audit reports it as
    `vacuous` otherwise. A refutation is the negation of a
    statement. A statement the Core cannot express may be
    stated directly if every definition it uses is frozen and a human signs
    it off. Report such cases: they show what the Core lacks.
3.  Every result carries a trust level (`docs/trust_levels.md`) and a
    review level (`docs/review_modes.md`). Never report an L5 observation
    as anything stronger, and never present a result as final while its
    specification is below review level `human`. Never report an informal
    result, trust level `I`, as verified or proved: agents read its proof,
    and no machine did.
4.  A research statement, an open question and a proof of one each take
    one of four forms, and the form says what makes it count
    (`docs/domain_packs.md`, `docs/review_modes.md`):
    *   A **claim** (`python -m loopgt new-claim <d> <id>`): a research
        statement goes into its own claim unit,
        `domains/<d>/claims/<id>.json` and its statement file
        `Claims/<Id>.lean`, and its proof into the claim's own folder
        `Claims/<Id>/`, all in the namespace `LoopGT.<D>.<Id>`. It counts
        only after the Reviewer approved it and it was frozen by a human
        or sealed. Until then it is a draft.
    *   A **challenge** (`python -m loopgt new-challenge`): an open
        question stated in Lean, `domains/<d>/challenges/<question>.json`
        and `Challenges/<Question>.lean`, drafted by the Modeler and
        sealed only by the owner's pipeline. It carries a calibration:
        theorems that Lean proves about its definitions, so that a
        misstated challenge is caught before anyone solves it
        (`docs/domain_packs.md`, "Calibration of a challenge"). The
        calibration is evidence, not content: a challenge is calibrated
        when it is sealed or frozen, not stale, and exactly one record in
        force attests it, for its sealed content, and passes the checks
        of that record with its published review run. So a sealed
        challenge gets one without being unsealed, from the owner.
    *   A **solution** (`python -m loopgt new-solution`) of a sealed or
        frozen, calibrated challenge: a claim generated from it, so it
        needs no review. Machines decide: after its merge it is sealed,
        and `verified`, once the audit proves it or the domain's checker
        accepts its certificate. A reduction (`new-solution --assuming`)
        is a solution under the hypothesis of a conjecture challenge,
        which its pull request may add as a draft; it is sealed only once
        that hypothesis is.
    *   An **informal result** (`python -m loopgt new-informal`,
        `docs/review_modes.md`, "Informal results"): a proof in natural
        language of what a sealed, calibrated challenge asks, in
        `results/<id>/` alone, as `proof.md`, with no claim unit. It is
        never sealed and never `verified`, and it counts as proved only
        once a solution proves its statement in Lean.
5.  No new `axiom`, no `native_decide`, no `sorry` in a submitted result.
    Published theorems you want to rely on go through `registry/` (human
    approval).
6.  Certificates use exact numbers only. A checker decides, not the tool
    that produced the certificate. A result keeps its certificates in its
    own directory, `results/<id>/`.
7.  Read `agents/review_examples/negative_examples.md` before proposing
    anything.
8.  Code follows the Google style guides, with all comments in English
    (`docs/style.md`). Lean follows Mathlib conventions.
9.  Never print, log or commit an API key or any other credential.

## Commands

Run everything from the repository root. An agent may run these, as its
role allows:

```bash
python -m unittest discover -s tests -t . -p '*_test.py'   # unit tests
python -m loopgt domains                                   # list domain packs
python -m loopgt freeze check                              # frozen files unchanged?
python -m loopgt selftest <domain>                         # checkers vs valid/forged fixtures
python -m loopgt verify <certificate>...                   # re-check certificates (L4)
python -m loopgt audit <domain>                            # Lean audit (L1/L3)
python -m loopgt status                                    # validate and list the ledger
python -m loopgt new-domain <name>                         # scaffold a domain pack
python -m loopgt new-claim <d> <id>                        # scaffold a claim and its proof
python -m loopgt new-challenge <d> <question>              # scaffold the challenge of a question
python -m loopgt new-solution <question> ...               # scaffold a solution of a challenge
python -m loopgt new-informal <question> ...               # scaffold an informal result of a challenge
python -m loopgt certificate-proof <claim>                 # a solution's proof from its data
python -m loopgt backends                                  # list agent backends
python -m loopgt run --role <role> ...                     # start a role in a new process
python -m loopgt levels                                    # review level of each unit
```

These start agents, seal, force-push or record runs, so the operator runs
them, never an agent from inside its run (`docs/agents.md`):

```bash
python -m loopgt auto-paper <d> --source <paper>           # one paper, one pull request
python -m loopgt auto-setup <d> ...                        # unattended Setup review and seal
python -m loopgt auto-challenge <d> <question>             # unattended challenge review and seal
python -m loopgt auto-solve <question>                     # Solvers on a challenge; solutions as PRs
python -m loopgt auto-batch <question>...                  # a batch of questions under one cap
python -m loopgt auto-writeup <d> <name>                   # a paper about results, on a branch
python -m loopgt build-writeup <name>                      # build a paper again; no agent
python -m loopgt calibrate [<d>...]                        # unattended calibration
python -m loopgt auto-research <d>                         # unattended research rounds
python -m loopgt blind-review <id>                         # second review, not recorded
python -m loopgt informal-selftest <d>                     # the checks of an informal proof on known drafts
python -m loopgt scout <d> --questions <file>              # sources for a paper, not committed
python -m loopgt recheck <d> [--papers <dir>]              # recheck units against texts not read
python -m loopgt correct <id>                              # correct a sealed result's prose
python -m loopgt challenge-sources <d>                     # records of a sealed challenge's sources
python -m loopgt seal-claim <id>                           # seal an approved claim after its merge
python -m loopgt seal-solutions                            # seal merged solutions the audit proves
python -m loopgt redeliver <branch>                        # rebase onto main, audit, force-push
python -m loopgt record-runs <unit> <run>...               # record runs made by hand
```

`auto-solve` seals nothing, so a contributor runs it too, on a fork, and
so does `auto-batch` without `--seal`.
The commands that change `sealed.lock` by hand are the owner's alone:
`seal`, `unseal`, `attest <d>@<q> --review <run>`, which records the
calibration of a sealed challenge, and `revoke <key> --reason <text>`,
which withdraws a record (`docs/review_modes.md`).

Lean: run every `lake` command at the repository root, for example
`lake build`. `lakefile.toml` and `lean-toolchain` live there and the
sources are in `lean/`. elan picks the toolchain from the working
directory, so do not run `lake` or `lean` from outside the repository.

Every Lean source file uses Lean's module system: it starts with `module`,
its imports are `public import`, and `@[expose] public section` follows
the module docstring (`docs/style.md`). Copy the header of an existing
file when you create one, for example for `Lemmas/` or `Claims/`.

## Git

`main` on GitHub is the trusted reference and holds reviewed baselines.
Nobody pushes to it: work arrives as a pull request, and CI decides whether
it is acceptable (`docs/ci.md`).

*   Agents work on a branch named `agent/<task>`. A pull request from an
    agent fails if it changes a protected path: anything under `.github/`
    or `ci/`, `AGENTS.md`, `agents/roles/`, `FROZEN`, the lock files, the
    Lean configuration, `loopgt/__init__.py`, any frozen file, any file
    that `sealed.lock` protects, or a file that agents read as their
    instructions, such as `CLAUDE.md`, in any folder. If such a change seems
    necessary, write it to `notes/frozen_issues.md` and stop. It also fails
    if it sets `human_signoff` in a result's record.
*   An agent pull request also fails if a Lean file it adds or changes
    holds a command that defines syntax or notation or runs code, an
    `axiom`, `native_decide`, a `#` command, or an import, option or
    attribute outside short lists, and so does every stage of a paper
    that a pipeline commits. The check reads comments too: write
    `import`, even in a comment, only before a plain module name, and
    leave no tab and no unclosed comment in a file's header
    (`docs/ci.md`, "Lean lint").
*   An agent pull request also fails if it changes `results/README.md`,
    the index of the results. It is generated, so that two open claims
    never conflict on it, and `seal-claim` regenerates it after the merge.
*   No agent writes a record of runs, `runs.json`, the published files of
    its runs, `runs/<run id>/`, or the record of a paper,
    `domains/<d>/paper_runs/`: the pipelines do, from the run records, and
    the operator with `record-runs` for runs started by hand
    (`docs/agents.md`). An agent commit that changes one fails the gate.
*   A pull request that adds or changes a result contains its review in a
    later commit: `results/<id>/review.md`, ending with a `SIGNIFICANCE:`
    line and then a `VERDICT:` line. Keep the history linear; rebase, do
    not merge. A solution is the exception: its pull request adds one
    solution and nothing else, in any number of commits, with no review,
    and the files that `new-solution` wrote unchanged but the proof, and
    the statement of a reduction's new hypothesis (`docs/ci.md`,
    "Solutions"). It may also carry the record of the runs that made it
    and what they searched, which `auto-solve` writes: never a pull request
    of failed attempts alone.
*   From an agent, a claim keeps one branch and one pull request through
    all of its review rounds, at most five. Each round is two commits: the
    research, with no review file, then its review, with nothing but
    review files, `summary.md`, the record of runs `runs.json` with the
    published files of its runs, the bookkeeping fields of `result.json`
    and unread sources appended to `sources.json`.
    A later round is pushed to the same branch. The pull request is
    complete only at a final verdict: `APPROVE`, whatever the grade, or
    the status `rejected`.
*   What follows an approval is the operator's, not an agent's
    (`docs/review_modes.md`). An approved claim graded `SUBSTANTIVE` or
    `INCREMENTAL` is merged with the status `candidate`, then sealed and
    audited in a pull request of its own, which sets `approved`
    (`SUBSTANTIVE`) or `verified` (`INCREMENTAL`). A claim graded
    `SUBSTANTIVE` is sealed only after a second review by another model
    approves it: `approved` if it agrees, `verified` if it grades it
    `INCREMENTAL` ("Second review"). An approved claim graded `KNOWN` is by
    default closed without merging, after the owner has recorded its
    lesson in `agents/review_examples/negative_examples.md`.
*   A commit message is a subject of at most 72 characters, then, after a
    blank line, at most two sentences. On an agent pull request the gate
    fails a longer subject and reports the rest (`docs/ci.md`).
*   Never write a `LoopGT-Stage:` line in a commit message, never make a
    merge commit on a branch you work on, and never commit a symbolic link.
    Such a line names a stage of a paper's pull request and is the owner's
    to write, in the merge commit that brings a stage in. Under the strict
    rules the gate fails a commit that has one, a stage's branch that holds
    one or a merge commit, and a pull request that adds a symbolic link
    (`docs/ci.md`, "Stages of a paper" and "Protected files").
*   Run `python -m loopgt freeze check` before every commit, and
    `python -m loopgt freeze check --ref origin/main` before
    opening a pull request.
*   An agent pull request that touches a result changes Lean files only
    inside its own claim: `Claims/<Id>.lean` and the folder `Claims/<Id>/`,
    and for a reduction the challenge of its new hypothesis.
    `Proofs.lean`, `Lemmas/` and other claims are out of bounds, so that
    two open claims never edit the same file (`docs/ci.md`).
*   `runs/` at the root and build output are not committed. The pipelines
    commit a cleaned copy of three files of each recorded run with its
    unit (below).

## Where things go

*   `runs/<id>/`: run records and Explorer output (not committed).
*   `results/<id>/`: one directory per candidate result: `result.json`,
    `claim.md`, `evidence.md`, `sources.json`, `review.md`, `summary.md`,
    `runs.json`, `runs/`, and for an informal result its proof,
    `proof.md`.
*   `results/<id>/runs.json` and `domains/<d>/runs.json`: the agent runs
    that made the result or the model: backend, version, model, effort,
    times and tokens (`docs/agents.md`, "Records of runs").
*   `results/<id>/runs/<run id>/` and `domains/<d>/runs/<run id>/`: the
    published files of each recorded run, `run.json`, `prompt.md` and
    `output.txt`, without paths of the machine or credentials
    (`docs/agents.md`, "Records of runs").
*   `domains/<d>/paper_runs/`: one record per paper that `auto-paper`
    built on the model: what it merged, what it left aside and why, and
    the runs of every stage (`docs/agents.md`, "A whole paper").
*   `domains/<d>/statements/<question>_statement.md`: the statement of a
    question that its owner wrote down, without its hints. `auto-paper
    --statement` commits it in the stage that lists the question, and it
    stays as it was. Agents leave the folder alone (`docs/ci.md`, "Result
    review").
*   `results/<id>/sources.json` and `domains/<d>/sources.json`: what the
    result or the model cites, as records (`docs/source_records.md`). A new
    result or model needs its file, and no PDF of a source enters the
    repository.
*   `loopgt_research_papers/<paper>/`: a paper that the project wrote
    about results of the ledger: `README.md`, `paper.pdf` and its source
    in `latex/`. The operator's pipeline builds and commits it
    (`docs/agents.md`, "A paper about results"); an agent commits no
    PDF, and outside its own write-up run leaves the folder alone.
*   `results/README.md`: the index of the results, generated from the
    records by `python -m loopgt status --write`. Agents leave
    it alone (Git).
*   `notes/`: scratch notes, checkpoints, open questions, frozen-file
    issues, items waiting for a human (`notes/pending_human.md`), and
    `notes/sources/`, where a human leaves PDFs that agents could not
    fetch. Create it when needed; it is not committed.

## Current status

See the Status table in `README.md`.
