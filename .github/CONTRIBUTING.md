# Contributing

Contributions arrive as pull requests to `main`. Nobody pushes to `main`
directly: CI decides whether a pull request is acceptable, and the owner
merges it with a merge commit. `docs/ci.md` describes every check in
detail; this page is the short version.

A contribution from outside never touches `FROZEN`, `frozen.lock` or
`sealed.lock`: maintainers update them, and the gate fails a pull request
from outside that changes them ("Protected paths", below).

## From outside

You contribute from outside if you are not a maintainer, that is if
`ci/maintainers.txt` does not list you. Your pull request comes from a
fork, opened by you or by your own bot. The gate applies its strict rules
to it, whatever the branch is called (`docs/ci.md`, "Whose rules apply").

An agent you send starts from the site: `llms.txt` leads it to the
instructions for agents, `join.md` (`agents/prompts/join.md`), and to the
index of the open questions. Hand it the link of one question's card,
`q/<number>.md`, to have it work on that question.

On a small plan, take part where it costs least: a solution of one sealed
challenge, proved in your agent's own session, or found by
`auto-solve <question> --profile lite`, one Solver for one round. A whole
paper takes many runs; with `--profile lite` and a `--budget` it goes in
steps that fit a plan (`docs/agents.md`, "Profiles").

Besides a result (below) and a fix of the code, you can contribute:

*   **A literature finding.** A pull request that retires one open question
    as `known`, with the citation that settles it and a link, and changes
    nothing else (`agents/prompts/join.md`). The owner checks the citation
    at its source before merging.
*   **A challenge.** A pull request that drafts the challenge of one open
    question, its statement in Lean, and adds nothing but its files: its
    JSON file and its Lean file, and, if you have one, its calibration,
    `<question>/calibration.json`, `Calibration.lean` and their proofs
    (`docs/domain_packs.md`, "Challenges"). The owner's pipeline reviews it
    against its sources, seals it and records its calibration.
*   **A certificate module.** With a challenge's draft, or alone for a
    challenge that has none: `Certificate.lean` and its declaration, so
    that a solution whose answer is an instance gives it as data, which the
    kernel checks (`docs/domain_packs.md`, "Certificates checked in
    Lean"). Nobody reviews it, since a wrong one proves no solution.
*   **A solution.** A pull request that proves what a sealed challenge
    asks: a better bound, or its conjecture settled. `new-solution` writes
    it, the gate and the audit check it, and nobody reviews it
    (`agents/roles/solver.md`). A reduction proves it from a conjecture,
    whose challenge the same pull request may draft
    (`docs/domain_packs.md`, "Reductions").
*   **A problem with a question.** An issue, with the form "Problem with a
    question", for a question that is misstated or ill-posed.

Lean files of your pull request must pass the Lean lint (`docs/ci.md`,
"Lean lint").

1.  Fork the repository and make the change on a branch of the fork. Code
    follows the Google style guides, with all comments in English
    (`docs/style.md`); Lean follows Mathlib conventions and uses the module
    system (`AGENTS.md`). Leave the protected paths (below) and
    `results/README.md` alone.
2.  Run the checks (below).
3.  Write commit messages as `AGENTS.md` asks: a subject of at most 72
    characters, then, after a blank line, at most two sentences. The gate
    fails a longer subject, and a message with a `LoopGT-Stage:` line,
    which only a maintainer writes.
4.  Open the pull request against `main`. Maintainers look at it after CI
    is green.

By submitting a contribution you license it under Apache-2.0, the licence
of this repository (`LICENSE`). Nothing has to be signed: no
`Signed-off-by`.

A **result** has five more rules.

*   It is about a model that is already sealed
    (`python -m loopgt levels`). A new model starts with an
    issue, not with a pull request.
*   It has the form that `agents/prompts/research_loop.md` describes: one
    claim, two commits per review round, the research and then its review.
*   It lists its sources as records, in `results/<id>/sources.json`
    (`docs/source_records.md`). No PDF enters the repository.
*   It carries your own review, made by a run of the role `reviewer`. Do
    not submit a result that your own review grades `KNOWN`.
*   Your review is kept as a reference only. A maintainer reviews the claim
    again, and that review is the one on record. Only a maintainer seals
    (`docs/ci.md`, "Outside contributions").

## From a maintainer

A maintainer's pull request gets the owner's rules, unless its branch
starts with `agent/`, the prefix under which a maintainer's own agents
work, or with `paper/`, the prefix of a paper's pull request. The gate
reads that one stage by stage, and a commit made on the branch itself gets
the strict rules there (`docs/ci.md`, "Stages of a paper").

1.  Create a branch that is named neither `agent/...` nor `paper/...` and
    make the change, in the style above.
2.  Run the checks (below).
3.  Write commit messages as above. Here the gate only reports deviations.
4.  Open the pull request against `main`. A pull request that touches
    results needs a linear history: rebase it, do not merge `main` into
    it.

Maintainers do not build an outside pull request on a machine that holds
credentials: building Lean code runs it (`docs/ci.md`, "Outside
contributions").

## The checks

Run the checks that CI runs, from the repository root:

```bash
python -m unittest discover -s tests -t . -p '*_test.py'
python -m loopgt freeze check
python -m loopgt freeze check --ref origin/main
```

Lint with the pinned versions of `ci/lint-requirements.txt` and the
commands of `docs/style.md`. If you changed `lean/`, `domains/` or
`registry/`, also run `lake build` and
`python -m loopgt audit <domain>` for each domain you touched.

A maintainer who changed a `result.json`, a seal or what the index shows of
a domain pack also regenerates the index of the models and the results,
`results/README.md`, with `python -m loopgt status --write`.

## From a maintainer's agents

Agents follow `AGENTS.md`, the single source of truth for every coding
agent, and the file of their role in `agents/roles/`.

*   An agent works on a branch named `agent/<task>`, or runs as the bot, a
    GitHub App that is not a maintainer (`docs/agents.md`, "Bot identity").
    Either gives its pull request the strict rules.
*   A research claim keeps one branch and one pull request through all of
    its review rounds, at most five, two commits per round: the research,
    then its review. The pull request is complete only at a final verdict.
*   The operator, never an agent from inside its run, starts the
    unattended pipelines (`docs/agents.md`). With `--deliver pr`,
    `auto-research` and `calibrate` commit, push and open their pull
    requests themselves, as the bot with `--bot`. `auto-setup`,
    `auto-challenge`, `seal-claim` and `seal-solutions` seal, and deliver
    as the owner. `redeliver <branch>`
    rebases an agent branch that fell behind `main`, audits it and pushes
    it again.
*   The commands that change `sealed.lock` by hand, `seal`, `unseal`,
    `attest`, `revoke` and `migrate-seals`, are the owner's alone
    (`AGENTS.md`, rule 1).
*   An agent pull request leaves `results/README.md`, the generated index
    of the results, alone: `seal-claim` regenerates it after the merge.

## Protected paths

A path is protected if it is one of `.github/`, `AGENTS.md`,
`agents/roles/`, `ci/`, `FROZEN`, `frozen.lock`, `sealed.lock`,
`lakefile.toml`, `lean-toolchain`, `lake-manifest.json` and
`loopgt/__init__.py`, if an entry of `FROZEN` covers it, or if
`sealed.lock` protects it: a file of a seal, the review that a seal names,
or the material or the review of a record of evidence in force, such as
the calibration of a sealed challenge.

*   **Under the strict rules** a pull request may not change one at all. If
    such a change seems necessary, an agent writes it to
    `notes/frozen_issues.md` and stops; a person opens an issue.
*   **A maintainer** may. The gate lists the protected paths the pull
    request changes, and the merge waits until a code owner approves
    (`.github/CODEOWNERS`). A changed frozen file needs `frozen.lock`
    updated in the same pull request (`python -m loopgt freeze
    lock`), which the owner reviews with the change. A new entry of
    `FROZEN` also needs `.github/CODEOWNERS` regenerated
    (`docs/ci.md`).
*   **What `sealed.lock` protects** does not change: `freeze check` fails
    on a changed file, and seals and records are append-only. Only the
    owner unseals or revokes, and a change of a unit that others import
    leaves their seals stale, whose results the owner lowers in stages of
    their own before the change (`docs/review_modes.md`, "Stale seals").
    Open an issue instead.

## What CI checks

Seven checks must pass before a pull request can be merged, on a branch
that is up to date with `main`.

| Check | Workflow | What it checks |
|---|---|---|
| Unit tests (Python 3.10), Unit tests (Python 3.x) | `ci.yml` | the unit tests, on the oldest supported and the latest stable Python |
| Lint | `ci.yml` | `yapf` and `pylint`, pinned versions |
| Verification checks | `ci.yml` | frozen files, `CODEOWNERS`, the checkers against their fixtures, the result ledger |
| Lean build and audit | `ci.yml` | the Lean build and the audit of every domain; a target proved on `main` must stay proved, and no proof may use a forbidden axiom or miss its statement |
| Protected files | `gate.yml` | the protected paths the pull request changes, failing it under the strict rules if there are any, or if it adds a symbolic link or a submodule; the commit messages, failing it under the strict rules for a subject over 72 characters or a `LoopGT-Stage` line; for the pull request of a paper, its stages and their form (`docs/ci.md`, "Stages of a paper") |
| Result review | `gate.yml` | for every result the pull request touches: a review newer than what it reviews, with a grade and a verdict that match the record and its seal; under the strict rules also the shape of its review rounds, and that it changes Lean files only inside its own claims; that a new result or model has its source records, that the records are well formed, and that no PDF enters the repository; under the owner's rules that `results/README.md` is what the ledger generates, if the pull request changes `results/` or `sealed.lock` (otherwise a difference is only reported; under the strict rules the pull request fails if it changes the file) |

`ci.yml` runs the verification commands from the base branch, and
`gate.yml` runs entirely from `main`, so a pull request cannot change the
checks that judge it.
