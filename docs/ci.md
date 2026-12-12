# Continuous integration

The default branch `main` on GitHub is the trusted reference. Agents deliver
work as pull requests, and CI decides whether a pull request is acceptable.
This page says what each workflow checks, why, and what it cannot check.

## Workflows

| Workflow | Runs on | Runs code from | Checks |
|---|---|---|---|
| `ci.yml` | every pull request, every push to `main` | the pull request, judged by the base branch's checking code | unit tests, lint, frozen files, checkers, ledger, Lean build and audit |
| `gate.yml` | every pull request (`pull_request_target`) | `main` only | protected files, result reviews, source records, results index |
| `nightly.yml` | daily at 03:17 UTC, and by hand | `main` | a fresh clone built exactly as `docs/quickstart.md` says |
| `pages.yml` | every push to `main`, and by hand | `main` | builds the public site and deploys it to GitHub Pages |
| `merge.yml` | when CI or the gate has ended for a pull request, and by hand | `main` only | nothing: it merges a pull request that needs no person, once its required checks have passed |

### `ci.yml`

| Job | What it checks |
|---|---|
| Unit tests (Python 3.10, 3.x) | `python -m ci.unit_tests`, which runs the test modules of `python -m unittest discover -s tests -t . -p '*_test.py'`, each in a process of its own and as many at the same time as the runner has processors, on the oldest supported and the latest stable Python; then `python -m loopgt site`, so a pull request that breaks the public site is red |
| Lint | `yapf --diff` and `pylint` with the commands of `docs/style.md`, tool versions pinned with hashes in `ci/lint-requirements.txt` |
| Verification checks | `freeze check`; that `.github/CODEOWNERS` is up to date; `selftest` and `verify` of the valid fixtures of every domain; `status` |
| Lean build and audit | `lake exe cache get`, `lake build`, then `audit` of every domain on the revision under test and on its base. `ci/lean/audit_gate.py` fails on `forbidden_axioms`, `statement_mismatch`, `vacuous` (a claim's statement that could hold vacuously: `docs/verification.md`) and `build_failed`, on any target that is `proved` on the base and is not `proved`, or no longer audited, now, unless it is a theorem of a calibration whose only record now is out of force or revoked, on a solution that the diff from the base touches and that is not `proved` (below, "Solutions"), on a theorem of the calibration of such a solution's challenge, or of the conjecture it assumes, that is not `proved`, on a theorem of a record of evidence that the diff appends to `sealed.lock` that is not `proved`, on a result that the diff touches whose record says a check passed (status `verified`, `approved` or `accepted`) and whose theorem, the one its claim names or the one its record names, is not `proved`, whatever trust level the record gives, on a theorem that two targets name, and on a touched result whose record or claim is not a regular file that holds a JSON object. The ledger (`status`) asks that the two names are one. `sorry` passes otherwise: open targets are expected. A pull request that changes nothing the job reads reuses the run of its base on `main` (below) |

The base is the target branch for a pull request and the previous commit
for a push.

**What the Lean job does not repeat.** `ci/lean/lean_inputs.py` lists what the
job reads: `lean/`, the Lean configuration, `domains/`, `registry/`,
the records of the results (`results/<id>/result.json`, whose status the
audit gate reads), `FROZEN` and the lock files, every frozen or sealed file
wherever it is, and the job's own definition (`.github/workflows/ci.yml`
and `.github/actions/`). The checking code is not on the list: in a pull
request it comes from the base anyway (below, "The judge comes from the
base branch"). The list itself is taken from the trusted tree. If nothing
on it differs from the base:

*   the base is not audited, because the two audits cannot differ;
*   in a pull request, the job does not build or audit either. It reuses
    the run of `ci.yml` on `main` for the base revision, if that run
    passed, and names it in the job's summary. A pull request that changes
    only Python code or documentation then does not wait about ten minutes
    for a build and an audit whose result is already known.

A push to `main` always builds and audits, so that every revision of `main`
has the run that later pull requests reuse. If the comparison or the lookup
fails, or no passed run of the base is found, the job runs in full. The
required checks pass only on a branch that is up to date with `main`
(below, "Branch rulesets"), so the base whose run is reused is the `main` that
the pull request merges into.

The Lake cache holds only what
Mathlib's cache does not provide, the builds of this library and of
GameTheory: `lake exe cache get` downloads Mathlib anyway, and all of
`.lake` (about 7 GB) does not fit on the runner's disk next to its
compressed copy. It is keyed on `lean-toolchain`, `lake-manifest.json` and
the Lean sources (`lean/`), and saved after the audit of the revision under
test, so it holds the proof modules that the audit builds and `lake build`
does not. A run whose sources have no cache yet starts from the newest
cache of the same toolchain and dependencies, and Lake builds what differs.
The cache is saved after a failed step too, so a failed audit does not
throw the build away.

**The judge comes from the base branch.** `loopgt/cli/` and
`loopgt/records/ledger.py` are not frozen, so a pull request could rewrite `freeze check` or `status` to always
pass. Every verification command therefore runs from a work tree of the base
revision (`.github/actions/trusted-tools`) against the pull request's files
(`LOOPGT_ROOT`). Only the unit tests, the build of the site and lint run the pull
request's own code, because that code is what they test. The one exception is the pull request
that introduces `ci/`: its base has no checking code, so it uses its own.

### `gate.yml`

`pull_request_target` takes the workflow file and the checked-out code from
the default branch, `main`, whatever the pull request's base: GitHub has
done so since 2025-12-08. A pull request cannot change these checks, not
even by editing a workflow, because the edited workflow is not the one that
runs. The rule that makes this safe: nothing from the pull request is
executed. `.github/actions/pull-request-tree` fetches its head commit and
writes its files to a separate work tree, where the code from `main` reads
them as data. No secrets are used, and the token can only read.

Two consequences. A change to `gate.yml` or to `ci/` takes effect only once
it is merged; the pull request that changes them is still judged by the old
version. And from 2026-12-02 GitHub blocks `pull_request_target` in *public*
repositories unless an Actions event policy allows it. This repository is
public, and its policy "Gate: allow pull_request_target" allows the event
for `.github/workflows/gate.yml` alone
(`gh api repos/<owner>/<repo>/actions/policies`). A second workflow that
used the event would need a line there.

| Job | What it checks |
|---|---|
| Protected files | `freeze check` on the pull request's files; `freeze check --ref origin/main`, reported as a warning; then `ci/gate/protected.py` lists the protected paths the pull request changes and fails under the strict rules (below) if there are any; then `ci/gate/commit_messages.py` checks the commit messages (below); then `ci/gate/lean_lint.py` reads the Lean files (below, "Lean lint"), even if a step before it failed; then `ci/gate/classes.py` says what the pull request is made of and whether its merge is the owner's (below, "The class of a pull request") |
| Result review | `status`; then `ci/gate/review_gate.py` (below); then `ci/gate/source_records.py`, `ci/gate/run_records.py` and `ci/gate/results_index.py` (below), even if a step before them failed |

Every `ci/gate/` step checks the pull request of a paper stage by stage
(below, "Stages of a paper").

### `nightly.yml`

A fresh checkout with an empty cache on Python 3.10, then quickstart steps 1
to 3 command by command (`lake exe cache get`, `lake build` and no
`lake update`), a check that the build log ends as the guide says, and the
audit of every domain through the same gate as CI, without a base. It
catches what a cached CI run cannot: a dependency that no longer downloads,
a missing Mathlib cache, a guide that no longer works.

### `pages.yml`

Builds the public site (`python -m loopgt site`) from `main` and
deploys it to GitHub Pages. The site is generated from the records and their
git history alone, so the checkout fetches all of it.

The site is deployed only if Pages is on with "GitHub Actions" as its source,
which the owner decides in the repository's settings. Before that the workflow
builds the site, says that it is not deployed, and passes. It is no required
check: *Unit tests* builds the site of every pull request. The deploying job
alone has the permissions `pages: write` and `id-token: write`, and it runs no
code of the repository.

### `merge.yml`

Merges a pull request that needs no person by `ci/policy.json`. Below,
"Merging without a person", says when, as whom, and what keeps a pull
request out of it.

## Whose rules apply

The gate has two sets of rules. `ci/gate/maintainers.py` decides which one a pull
request gets, and every step that depends on it prints the answer with the
reason.

| Rules | Pull requests |
|---|---|
| the owner's rules | opened by a maintainer, on a branch that does not start with `agent/` |
| the strict rules | every other one, whatever its branch is called: from an outside user, from an outside bot, from our own bot, or with no author the gate can name |

A maintainer's own agents work on `agent/` branches (`AGENTS.md`), which is
why those get the strict rules even from a maintainer.

The strict rules are the ones that this page states for a pull request
"under the strict rules": no protected path, the form of the commit
messages, review rounds of two commits, Lean files only inside its own
claims, and no change to `results/README.md`.

`ci/maintainers.txt` lists the maintainers, one GitHub login per line. The
gate reads it from `main`, next to the code that reads it, never from the
pull request. It is a file and not a repository variable, so that no
setting that is missing, empty or misspelt can open the gate to everybody
or shut the maintainers out. `ci/` is a protected path, so only a
maintainer's pull request can change the list, and a code owner approves
it.

If `main`'s list cannot be read, the steps that depend on it fail for
everybody, and they would fail the pull request that repairs it too: the
required checks have no bypass. *Protected files* therefore refuses a pull
request whose list is missing or malformed, names a bot or nobody, or keeps
none of the present maintainers. To replace them all, add the new ones
first and remove the old ones in a later pull request.

What the author does not say: who pushed. Someone else with write access
to the branch, the owner of a fork included, can push to a maintainer's
pull request, and it keeps the owner's rules. The second ruleset (below)
therefore asks for an approval of the last push.

One pull request gets both sets of rules, part by part: a maintainer's
pull request from a branch that starts with `paper/`, which holds the
stages of a whole paper (below, "Stages of a paper").

## Stages of a paper

A paper can go from its Setup to its results on one branch,
`paper/<domain>-<stamp>`, and reach `main` as one pull request. The branch
is a small `main`. Every stage is made on a branch of its own, as it would
be for a pull request of its own, and merged into the paper's branch by a
merge commit, never by a fast-forward. The message of the merge names the
stage on a line of its own, from the first column:

```
LoopGT-Stage: <kind> <unit>
```

`python -m loopgt auto-paper` builds such a branch from a source, stage by
stage (`docs/agents.md`, "A whole paper"). By hand a stage is merged with
`git merge --no-ff <branch> -m "<subject>" -m "LoopGT-Stage: <kind> <unit>"`.
Without `--no-ff` git fast-forwards, because the stage's branch starts at
the paper's tip: no merge commit is made, the message is dropped, and the
stage's commits count as the branch's own (below).

`ci/gate/stages.py` reads such a pull request as the pull requests that its
stages would have been, one after the other. Every check of the gate then
runs once per stage, from the commit the stage was merged into to the
stage's last commit, with the rules that the stage would have got as a pull
request. A check that reads files reads those of the stage's last commit,
from a work tree of its own, so a later stage cannot change what an earlier
one is judged by. No rule that the gate applies to a stage is weaker for a
paper than for the stage delivered alone; three checks read the pull
request as a whole (below).

A pull request is read this way only if it gets the owner's rules and its
branch starts with `paper/`. In every other pull request a stage line names
nothing, and under the strict rules a commit that has one fails (below,
"Commit messages").

| Kind | Unit | Holds | Rules |
|---|---|---|---|
| `setup` | `<d>` | the Setup, as `auto-setup` commits and seals it | the owner's, and its shape |
| `calibrate` | `<d>` | proofs of the Setup's targets, by a Prover | strict |
| `survey` | `<d>` | the open questions, by a Researcher, or a question from its owner's statement, with the statement | strict |
| `challenge` | `<d>@<question>` | a challenge, as `auto-challenge` commits and seals it | the owner's, and its shape |
| `research` | `<d>:<claim>` | a claim and its reviews, in rounds | strict |
| `solve` | `<d>:<claim>` | one solution of a challenge | strict |
| `seal` | one or more `<d>:<claim>` | the seals of claims, as `seal-claim` commits them, or of solutions, as `seal-solutions` does, not of both | the owner's, and its shape |
| `index` | none | the record of the paper, `domains/<d>/paper_runs/`, and the regenerated `results/README.md` | the owner's, and its shape |
| `manual` | none; words may follow | the owner's own work | the owner's |

The *shape* of a pipeline's stage is what its pipeline writes, and nothing
else:

*   Paths. The stage of a Setup changes its domain pack, the Lean
    directory of the layout, `LoopGT/Domains/<D>`, with the module file
    beside it and `lean/LoopGT.lean`, `sealed.lock` and the index, but no
    open question, no challenge and no claim. The stage of a challenge
    changes the challenge's files, its calibration's material and
    proofs, its certificate module and its declaration, its review, the
    domain's record of runs and the published files of its runs,
    `sealed.lock` and the index. The
    stage of the index changes the index and records of papers. A stage of
    seals changes `sealed.lock`,
    the index and the `result.json` of the claims it names, and the second
    review of a claim graded `SUBSTANTIVE`, `review_second.md`, with its
    run in the claim's record of runs and its published files
    (`docs/review_modes.md`, "Second review"). It changes the open
    questions of their domain only to retire those that the solutions it
    seals settle, which the result review checks
    (`ci/gate/retirements.py`): each changed question was open and is now
    `answered` by one of them, a solution of its challenge, with nothing
    else of its record changed, and only the sections of those questions
    leave `frontier.md`. The claims it names are
    claims that `seal-claim` sealed or solutions that `seal-solutions`
    sealed, not both: the result review reads the two by different rules
    (below, "Solutions").
*   Lean files. A stage has the Lean directory of its domain only if the
    pack's manifest names the module of the layout; the report says so if
    it does not. And the unit that a stage names shares its Lean files with
    no other: the layout names a pack's directory and a challenge's file by
    the unit's name in CamelCase, which `toy_1` and `toy1` share, and a
    manifest may name the directory of another pack. Such a stage is a
    problem whatever it changes. So a stage does not choose which Lean
    files are its own. Agents wrote them, so the Lean lint holds them to
    the strict rules (below, "Lean lint").
*   Open questions. The stage of a challenge changes them only where
    `auto-challenge` registers the hypothesis of a reduction: no register
    has its question and a reduction of the domain assumes it, both before
    the stage. It then puts one section into `frontier.md`, between the
    sections that are there, and the record of its question into
    `questions.json`, and changes nothing else in them, but for the titles
    of other records, which `questions.json` takes from the list.
*   Links. No file that the stage adds or changes is a symbolic link or a
    submodule (below, "Protected files").
*   Seals. A stage adds no seal but that of a unit it names, a stage of
    seals exactly those of the units it names, and no stage changes or
    removes a seal that is there.
*   Records of evidence (`docs/verification.md`, "Sealed files"). The
    stage of a challenge appends at most one record, of origin `seal`,
    whose review run is that of the new seal. No other stage of a pipeline
    appends a record, no stage changes or removes one that is there, and
    the schema never goes down. A `revoke` record appears only in a
    `manual` stage or in the owner's own pull request without stages, and
    so does a record that attests the same content, material and imports
    as a revoked one, which only the owner's `attest --again` writes: a
    revoke lasts. Only there does a record that is in force at a stage's
    base go out of force by its end (below, "Protected files").
*   Protection. A pipeline's stage changes no file that is protected at
    its base, but `sealed.lock` and the index by the appends above, and
    every file that is protected at its end and was not at its base is a
    file of the unit it names or of the review of its seal, or the
    material or the review file of the record it appends, or of a record
    about that unit that is in force again: a seal of the content that a
    valid record is about appends no second record.

A `manual` stage has no shape and no stage's rules check it: it is how the
owner brings in a change of their own, on a branch merged like any stage.
The report lists it.

The pull request is read along the first parents of its head, the commits
made on the paper's branch itself:

*   A merge commit is a stage. Its message has one stage line. The stage's
    branch starts at the commit it is merged into, holds no merge commit
    and no commit with a stage line, and the merge adds nothing of its own.
*   Any other commit gets the strict rules and names nothing: a stage line
    in its message is a problem. This is also what becomes of a stage
    whose branch reached the paper's branch without a merge commit, by a
    fast-forward, a cherry-pick, a squash or a rebase that drops the
    merges: its commits are then the branch's own, and strict.
*   A merge commit without a stage line is refused, for example one that
    merges `main`. A paper's branch takes `main` by a rebase that keeps its
    merge commits (`git rebase --rebase-merges`), which `redeliver` and
    `auto-paper` run (`docs/agents.md`, "Redelivering a branch").

*Protected files* lists the stages with their rules, each with its merge
commit and who that commit says made it, and reports every breach of this
form. Three checks read more than one stage at a time:

*   `freeze check` and `status` read the last commit of the pull request,
    as for any pull request. `freeze check` and the ledger's rules for
    results are also applied to the last commit of every stage, and of the
    commits that no stage names, by the result review, so that no stage
    writes a status that only a later stage earns, such as `approved` on a
    claim that is sealed one stage later, and no stage leaves a checked
    result stale, as one that unseals a challenge that verified claims
    import does, even if a later stage seals it again
    (`docs/review_modes.md`, "Stale seals").
*   The index has to match the ledger at the last commit, not after every
    stage (below, "Results index").
*   `ci.yml` builds and audits the merge commit as for any pull request,
    against `main`. A paper's targets are not on `main`, so the audit's
    rule that a proved target stays proved does not hold from one stage to
    the next. What holds is the rule for checked results (above, `ci.yml`):
    a result that the paper marks `verified`, `approved` or `accepted` is
    `proved` at the paper's last commit if its claim or its record names a
    theorem, and so is every solution that gives a proof. A target with no
    checked result, such as one of the Setup's own or the theorem of a
    claim that is still a `candidate`, that one stage proved and a later
    stage leaves at `sorry` is not caught (below, "What CI does not
    check").

What the stage line is worth. Only a merge commit on the paper's branch
itself names a stage, so an agent that works on a stage's branch cannot
give its own commits the owner's rules, as long as its branch arrives by a
merge commit: a stage line or a merge commit inside it is then a problem.
The gate cannot see who made a commit, though, and two ways lead around
the form:

*   A fast-forward. If a stage's branch is fast-forwarded onto the paper's
    branch, its plain commits are strict, but a merge commit that an agent
    made on it reads as a stage of the kind its line names. That can be
    `manual`, which has the owner's rules and no shape.
*   The message of a tag. `git merge` copies the message of an annotated
    tag into the message of the merge commit, so a tag whose message has a
    stage line names the stage of the merge that brings it in.

So the paper's branch advances only by `git merge --no-ff` of a branch,
with a message that whoever owns the paper's branch wrote (`-m`), and
never by a fast-forward or by the merge of a tag. `auto-paper` merges only
that way, refuses a stage's branch that does not start at the paper's tip
or holds a merge commit or a stage line, and pushes only over the commit it
pushed last. The report names who each
merge commit says made it: its author, whom `git rebase --rebase-merges`
keeps, and its committer if that is another name, which the rebase
replaces by whoever rebased. Nothing checks either name. Who commits on the
branch itself is who pushes to the pull request, which is as far as the
gate can see for any pull request of a maintainer (above). The hard signal
that the bot's pull requests have, their author, does not reach inside a
paper's pull request: its stages are strict because their line says so.
The owner reviews one pull request in place of several, and merges it at
the commit they looked at (`gh pr merge --match-head-commit`).

## Outside contributions

A contribution from outside comes from a fork, as a person or as the
contributor's own bot. It gets the strict rules. `.github/CONTRIBUTING.md` says
what a contributor does. This section says what the project does with it,
and which part a machine checks.

| Rule | Checked by |
|---|---|
| no protected path, the form of the commit messages, two commits per review round, Lean files only inside its own claims | the gate |
| results only on models that are already sealed; a new model starts with an issue | a maintainer |
| a result that the contributor's own review grades `KNOWN` is not submitted | a maintainer |
| the review on record is a maintainer's | a maintainer, and `seal`, which needs that review run's record in `runs/` |
| only a maintainer seals | the gate: `sealed.lock` is a protected path |
| a challenge is drafted alone, as new files, for an open question on a sealed or frozen Setup | the gate (above, "Result review") |
| a challenge's calibration is recorded, at its seal or after it, only from an approving review and an audit that proves it | `seal`, run by a maintainer with `auto-challenge`, and `attest`, run by the owner |
| a drafted challenge is reviewed and sealed by the owner's pipeline | a maintainer, with `auto-challenge` |
| a certificate module comes with its challenge's draft, or alone, as new files, for a challenge without one | the gate (above, "Result review"); no review, since the audit of each solution decides |
| a solution is written by `new-solution`, beats the base and is proved | the gate (above, "Solutions") and the Lean job |
| a proof written from the data of a certificate checked in Lean is what `certificate-proof` writes from it | the gate (above, "Solutions") |
| the records of runs that a solution carries, and what its Solvers searched, are the contributor's report | nobody: the gate checks their form, and the site marks them as reported |
| a merged solution is sealed without a review, after a fresh audit | a maintainer, with `seal-solutions` |

*   **The review.** The contribution carries the contributor's review,
    because *Result review* asks every result for one. It is kept as a
    reference only, in the review commits of the pull request: nothing
    shows how it came about, and the run it names is on a machine nobody
    here has seen. A maintainer reviews the claim again with a run of the
    role `reviewer` and commits that review over the contributor's, in a
    pull request of the maintainer's, because the strict rules allow a
    round no third commit. That review, its run and its grade are then the
    ones on record in `results/<id>/`, and the seal names them.
*   **The order.** Maintainers look at an outside pull request after its CI
    is green, not before. GitHub may hold the runs of `ci.yml` on a fork's
    pull request until a maintainer approves them; `gate.yml` always runs.
*   **Building.** Building Lean code runs it: a file can run arbitrary
    commands while it is elaborated. `audit` builds, `verify` and the unit
    tests run Python code of the work tree, and a Reviewer runs the first
    two. Maintainers do not build an outside pull request on a machine that
    holds credentials. CI builds it on a runner whose token can only read.
    A maintainer's own build or review of it happens in an account or on a
    machine that holds none (tier 3, below).
*   **Licence.** A contribution is licensed under Apache-2.0 by being
    submitted. It needs no `Signed-off-by`.

## Protected files

A path is protected if it is

*   one of `.github/` (including `CODEOWNERS` and the rulesets), `AGENTS.md`,
    `agents/roles/`, `ci/`, `FROZEN`, `frozen.lock`, `sealed.lock`,
    `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and
    `loopgt/__init__.py`, the one module outside `ci/` and the frozen core
    that runs when this check is imported;
*   one that a coding agent reads as its instructions or its settings
    wherever it finds it, such as `CLAUDE.md` or `.claude/`, in whatever
    folder (`protected.INSTRUCTIONS`): in the folder of a result it would
    speak to every agent that opens that result;
*   covered by an entry of `FROZEN`; or
*   protected by `sealed.lock`: a file of a seal, the review file that a
    seal names, or the material or the review file of a record of evidence
    in force (`docs/verification.md`, "Sealed files"). A `sealed.lock` that
    does not parse fails the gate, rather than protecting nothing.

Two layers protect them.

1.  **The gate (the real one).** A pull request under the strict rules
    fails *Protected files* if it changes any protected path, whatever
    approvals it has. The branch name is a convention that a misbehaving
    agent can ignore; the author login is not, once agents have their own
    identity (tiers, below).
2.  **CODEOWNERS (the second layer).** `.github/CODEOWNERS` names the owner
    of every fixed path and every `FROZEN` entry, so the ruleset requires
    the owner's approval for any other pull request that changes one.
    GitHub reads `CODEOWNERS` from the base branch, so a pull request
    cannot remove itself from it. The file is generated by
    `python -m ci.gate.protected codeowners --owners @<owner>`, and CI fails when
    it differs from the generator's output: a pull request that freezes a
    new path must update `CODEOWNERS` in the same pull request. The check
    runs from the base branch, so a change of the header or of the fixed
    paths takes two pull requests: the first changes the generator, whose
    check accepts the file both ways, and the second regenerates the file.
    Until then the gate protects a new fixed path, and `CODEOWNERS` does
    not name it yet (`protected.NOT_YET_OWNED`). What `sealed.lock`
    protects has no line of its own. Such a file cannot change unless
    `sealed.lock` changes too, which has a line, otherwise `freeze check`
    fails: it compares the files of every seal and of its review, and the
    material and the review file of every record that a seal rests on,
    the one that a seal adopted included (`docs/verification.md`, "Sealed
    files"). The gate lists a change to any of them all the same, the
    review file of a record included, since it reads what the base
    protects.

Under the owner's rules a pull request may change protected paths. The gate
then lists the paths, and the second ruleset holds the merge until a code
owner approves.

The gate also fails a pull request or a stage under the strict rules that
sets `human_signoff` in a result's record: the site names that person as
the one who signed the result off, and no agent signs for a person
(`ci/gate/signoffs.py`).

A record of evidence stays in force while every file it rests on is as it
recorded it: its material and its review, which are protected, but also
its unit's content and seal and the files that its material imports. Those
can change without a protected path changing, for example a Setup that was
unsealed after the record was made. So *Protected files* also fails every
pull request, and every stage of a paper, that ends with a record out of
force that was in force at its start and that it does not revoke, but the
owner's own work: a `manual` stage and the owner's pull request without
stages, where a `revoke` withdraws evidence (`ci/gate/lock_rules.py`). And
the material of a record may import only units that are sealed or frozen
(`docs/verification.md`, "Sealed files").

The checks read a file as git stores it, and the tools as the file system
gives it. For a symbolic link these are two things: git stores the link's
target, and the tools read the file it leads to, which may be one that no
rule protects. *Protected files* therefore also fails:

*   a pull request under the strict rules, and in the pull request of a
    paper a stage under the strict rules or one that a pipeline committed,
    that adds or changes a symbolic link or a submodule;
*   any pull request, and any stage, that ends with `FROZEN`,
    `frozen.lock` or `sealed.lock` as anything but a regular file.

The checks list a submodule among the changed paths whatever a
`.gitmodules` file says: such a file can tell git to leave a submodule out
of a comparison, and a pull request can add one.

Nor does every file system tell two names apart that git does: on a Mac,
`results/Core/` is `results/core/`, so a new file there would overwrite an
old one in the owner's checkout. *Protected files* therefore fails a pull
request or a stage under the strict rules that adds a path which is not
named in printable ASCII, or which differs from another in the case of its
letters alone (`ci/gate/names.py`).

## Commit messages

`AGENTS.md` asks for commit messages of one form: a subject of at most 72
characters, then, after a blank line, at most two sentences.
`ci/gate/commit_messages.py` checks every commit of a pull request, as a
step of *Protected files*. In the pull request of a paper it checks the
commits of each stage, under the stage's rules, and under the strict rules
every commit made on the branch itself and a merge commit that names no
stage. It does not check the merge commits that name the stages, which are
the owner's as far as the gate can tell (above, "Stages of a paper"). Of
this form it fails a
pull request under the strict rules only for a subject of more than 72
characters. A second
line that is not blank and a body of more than two sentences are reported,
never a failure, because the sentence count is a heuristic. Under the
owner's rules everything is only reported.

*   The subject is the first line; a body starts after a blank line.
*   A sentence ends at `.`, `!` or `?`, possibly followed by closing
    quotes, brackets or backticks, where whitespace and then anything but
    a lower-case letter follows, or at the end. A dot after an initial
    (`B.`) or after `e.g.`, `i.e.`, `cf.`, `et al.`, `vs.`, `resp.`,
    `Fig.`, `Eq.`, `Thm.`, `Prop.`, `Lem.`, `Cor.`, `Def.`, `Sec.`, `Ch.`,
    `No.`, `Vol.` or `pp.` ends none, nor does a dot inside a word or a
    number (`Proofs.lean`, `1.43`). Any other abbreviation counts as an
    end, so the count can be too high; citations belong in the files, not
    in the message.
*   Trailers do not count as sentences. A trailer is a line `Key: value`
    in the last paragraph whose key has a hyphen (`Signed-off-by`,
    `Reviewed-by`, co-author lines) or is `Fixes`, `Closes`, `Resolves`,
    `Refs`, `Bug` or `Cc`.

A message is read as UTF-8, and bytes that are not are replaced before any
of this, in every pull request: such a message is checked like any other.

Under the strict rules a commit also fails if its message has a
`LoopGT-Stage` line, from the first column. Such a line names a stage of a
paper's pull request (above, "Stages of a paper"), and only the owner
writes one, in the merge commit of a stage.

A failing pull request is fixed by rewording its commits and pushing the
branch again; an agent's branch is delivered with `redeliver`
(`docs/agents.md`). On the branch of a paper the commits are reworded with
`git rebase -i --rebase-merges`, which keeps its stages.

## Lean lint

Building Lean code runs it: a Lean file can run code while it is
elaborated, change how the files after it are read, or switch off the
kernel's check. `ci.yml` builds a pull request on a runner whose token can
only read, but the audit's verdict comes from that runner too.
`ci/gate/lean_lint.py` therefore reads every `.lean` file that a pull
request adds or changes, as text, in the gate, which builds nothing. Under
the strict rules it fails a file that is no module, whose first token is
not `module`: in a module, Lean runs a definition of the file while it
elaborates only if it is marked `meta` or a tactic evaluates it, and both
are banned below, while in another file a definition can run, such as a
tactic that the file gives `aesop` as a rule. And it fails a file that
holds:

*   a command that defines syntax or notation or runs code while a file is
    elaborated (`macro`, `elab`, `syntax`, `notation`, `infix`, `run_cmd`,
    `initialize`, `simproc` and their relatives, `meta`, the commands that
    make a `meta` definition such as `simproc_decl`, the tactics that
    evaluate the file's definitions, `plausible` and `slim_check`, and
    every command named `register_...` or `declare_...`), unsafe or
    external code (`unsafe`, `extern`, `implemented_by`), `native_decide`
    and what it rests on (`native`, as in `decide +native`, and
    `ofReduceBool`), `sorryAx`, or `axiom` (`AGENTS.md`, rule 5).
    `decide +kernel` passes: the kernel evaluates it, as it checks any
    proof, and the audit sees the standard axioms alone;
*   a command that starts with `#`, such as `#eval` or `#print`;
*   an import outside Mathlib, LoopGT, GameTheory, Batteries and Aesop,
    read as the seals read imports (below), so that no comment glued to
    `import` hides one;
*   an option of `set_option` other than `maxHeartbeats`, `maxRecDepth`,
    `synthInstance.maxHeartbeats`, `synthInstance.maxSize`, `autoImplicit`,
    `relaxedAutoImplicit`, `linter.*` and `pp.*`;
*   an attribute outside a short list (`simp`, `ext`, `instance`,
    `reducible`, `norm_cast`, `gcongr`, `grind` and a few more, as
    `ATTRIBUTES` lists), in `@[...]` or `attribute [...]`. `aesop` is not
    among them: its rule builder `tactic` makes a definition of the file a
    tactic that runs whenever `aesop` is called, and no Lean file of the
    repository uses the attribute. Nor may a list of attributes hold a
    comment, a string, a quote or a name in `«»`, which could hide a `]` or
    a `,` from the lint where Lean ends the list or an item.

It reads the text as it is, comments and strings included, because Lean's
comments nest and its strings have escapes: removing them could hide code
from the check. A comment that names a banned word has to be reworded.

A word counts wherever Lean may start a token, which is everywhere but
inside a name (a name starts with an ASCII letter, `_` or a letter-like
character, and goes on with those, digits, `'`, `!`, `?` and subscripts,
as in Lean v4.36). Lean ends a number at its last digit, a character
literal at its closing quote and a raw string at its last `#`, and reads
the next token at once: `0run_cmd`, `0xAmacro`, `'x'#eval` and
`r#"a"##eval` each run a command. So the lint finds a word right after a
number, a literal or any character that no name holds, and a command that
starts with `#` wherever it stands. It takes a word for the end of a name
only after a letter, `_` or a letter-like character in a run of characters
of names that starts with one of them, so it also finds a word in a few
names that Lean reads whole, such as `x1run_cmd` or `f'axiom`: rename
them. After `set_option` and `attribute` it skips whitespace and comments
as Lean does, and it reads an option's name with its parts in `«»`.

A seal pins the bytes that a unit's Lean files rest on, the files of the
modules that their headers import (`docs/review_modes.md`, "Stale seals").
So the lint also refuses, under any rules, in every stage and in a pull
request without stages, what would make a file rest on other bytes:

*   a term or a tactic that reads a file while it elaborates:
    `include_str`, which puts a file's text into a term, and `bv_check`,
    `bv_decide` and `bv_decide?`, which read a proof from a file, or run a
    solver that writes one. Lean has no `include_bytes`; the commands that
    start with `#` and those that run code are banned already;
*   an option of a linter of Mathlib that reads files, at any value:
    `linter.minImports`, `linter.directoryDependency`,
    `linter.style.header` and `linter.docPrime`, with their sub-options,
    and the options that switch such a linter on with others, `linter.all`
    and Mathlib's set `linter.mathlibStandardSet`;
*   an import that the seals do not read (`loopgt/core/lean_imports.py`):
    in the header, a module named otherwise than in the plain form, ASCII
    components between dots followed by a space, a comment or the end, such
    as one in `«»` or with a letter beyond ASCII, or a comment that does
    not end or a tab, where Lean stops; anywhere in the text, comments
    included, an `import` followed by anything but a plain name, or by a
    module of LoopGT outside the header. The reader skips whitespace and
    comments exactly as Lean v4.36 does: the character after the `/-` that
    opens a block comment is part of no `-/`, so `/-/-/` is one whole
    comment. The seals read imports with the same reader, and count the
    unit of such a file as a draft.

Under the owner's rules the other findings fail where agents wrote the
Lean files, since a seal pins what a file imports and not what its code
reads while it is elaborated:

*   in every stage of a paper that a pipeline committed, `setup`,
    `challenge`, `seal` and `index`: a Modeler wrote the Setup,
    its lemmas and a challenge, and a Prover their proofs;
*   in the owner's pull request without stages on a branch that starts
    with `seal/`, where `auto-setup` and `auto-challenge` deliver the same
    files without `auto-paper`. `seal-claim` and `seal-solutions` deliver
    there too, and change no Lean file;
*   in a challenge's calibration, `Challenges/<Question>/Calibration.lean`
    and the files in `Challenges/<Question>/Calibration/`, on which a
    record of evidence rests, and in its certificate module,
    `Challenges/<Question>/Certificate.lean`, which solutions import: in
    every stage, and in a pull request without stages.

In the owner's own work, a `manual` stage and the owner's pull request
without stages on another branch, the other findings are only reported.

## Result review

`ci/gate/review_gate.py`, for every result a pull request touches (anything
under `results/<id>/`, the claim file `domains/<d>/claims/<id>.json`, the
claim's statement file `Claims/<Id>.lean` or a file in its folder
`Claims/<Id>/`):

1.  `results/<id>/review.md` exists and ends with two lines: the grade,
    `SIGNIFICANCE: SUBSTANTIVE`, `INCREMENTAL` or `KNOWN`, and then the
    verdict, `VERDICT: APPROVE`, `REVISE` or `REJECT`
    (`agents/prompts/review_rubric.md`). A review without the grade was
    written under an earlier rubric and needs a new review
    (`docs/review_modes.md`).
2.  The review is newer than what it reviews. The reviewed files are the
    claim unit (not the proof in `Claims/<Id>/`, which the audit checks)
    and everything in `results/<id>/` except the review files,
    `summary.md`, the record of runs `runs.json` (below), and the fields
    `status`, `review_verdict`,
    `review_significance`, `human_signoff`, `review_run` and
    `unverified_sources` of `result.json`, which are updated after the
    review: by `auto-research` in an unattended round, otherwise as
    `agents/prompts/research_loop.md` says. The last commit that changes
    `review.md` must come after the last commit that changes a reviewed
    file. `sources.json` is a reviewed file, with the two exceptions below
    ("Source records").
3.  A record with status `verified`, `approved` or `accepted` needs
    `VERDICT: APPROVE`, and `approved` and `accepted` also need
    `SIGNIFICANCE: SUBSTANTIVE`. Once the record has `review_verdict` or
    `review_significance`, both must equal what `review.md` says. A record
    that the pull request raises to `approved` also needs a second review
    by another model (`docs/review_modes.md`, "Second review"):
    `results/<id>/review_second.md`, ending with `SIGNIFICANCE: SUBSTANTIVE`
    and `VERDICT: APPROVE`, left by a run whose `run.json` the pull request
    publishes with the result. That run is checked as a seal's review run
    is (rule 4): a review of the content that the seal holds, of its own,
    with the review's digest. And it ran on another model than the review
    run of the seal: if both records name their model, the names differ;
    if one does not, the backends differ. A record raised to `accepted`, a
    human's decision, needs none, nor one `approved` before.
4.  A seal records this review: same file, same sha256, an approving
    verdict, and a review run that played the reviewing role. This also
    holds for every seal that the pull request adds or changes, of any
    unit: its review file, with that digest and an approving verdict; its
    `imports`, equal to what the unit rests on in the pull request's tree;
    the published `run.json` of its review run, which must exist, with the
    review kind, the reviewed files, the reviewed imports and the review's
    digest that the seal needs, and with no `parent_run`: a review that a
    seal or a record rests on is a run of its own, never one that an
    agent's run started inside it; and for a solution, `relies_on`, exactly
    the keys of the effective calibrations of its challenge and of the
    conjecture it assumes. The seal of a solution that
    the pull request touches and does not change, while the solution's
    status is `verified`, `approved` or `accepted`, still counts while each
    record of its `relies_on` is effective, or the effective record of the
    same unit and kind attests the same bytes, as after its challenge is
    sealed again on the same files (`attestations.effective_for`). A
    solution lowered to `candidate` is left alone: the owner lowers the
    solutions that rest on a challenge before revoking its calibration or
    changing it (`docs/review_modes.md`, "Stale seals"). Every record of
    evidence that the pull request appends passes `attestations.problems`,
    and is the one record of its unit and kind in force and valid. One of
    origin `seal` or `attest` is about the content that its unit is sealed
    with, recorded at the seal's time for `seal` and not before it for
    `attest`, and pins what its material imports now, so that
    `freeze check` compares it. The gate reads every record of a run as the
    tree publishes it, never a machine's `runs/`.
5.  No record of origin `migrate` is appended. The one migration of the
    seals to schema 2 wrote those that exist, which stay valid, and nothing
    writes one again.
6.  A correction takes the place of rule 2 for a result whose claim is
    sealed or frozen, whose prose alone, `claim.md` and `evidence.md`, the
    pull request changes (`summary.md` is bookkeeping, and source records
    only grow), and whose `review.md` it leaves as it is
    (`docs/review_modes.md`, "Corrections"); rule 2 holds for any other
    change. A later commit changes `results/<id>/review_correction.md`,
    which ends with `VERDICT: APPROVE`. The pull request adds to `results/<id>/runs.json` a
    completed Reviewer run, published with the result, whose prompt asked
    for that file. Under the strict rules the review commit of a round may
    change `review_correction.md` in place of `review.md`.

A pull request that touches results needs a linear history, so that the
order of its commits is defined. It must not change a
`domains/<d>/frontier.md` or a `domains/<d>/questions.json`: a claim does not
edit the list of open questions it was chosen from. A survey changes those
files alone, in a pull request of its own (`docs/agents.md`), which touches
no result. Nor does it change a challenge: a file in a
`domains/<d>/challenges/` or a Lean file in a `Challenges/` directory
(`ci/gate/challenge_drafts.py`), but for the new hypothesis of a reduction
(below, "Solutions", rule 6).

Any pull request that changes a `questions.json`, or a `frontier.md`, keeps
the ids and numbers of the open questions, which links and citations use. It
may add questions above the largest number, change titles and retire open
questions; it never removes a question, changes its id, number or day, or
opens it again. Ids and numbers stay unique across all domains, every
question of a `frontier.md` is open in its register, and every open one is
listed (`loopgt/records/questions.py`). A question retired as `known` names
its source with a link: a DOI, an arXiv id or a web address. A question
that it answers by a solution is one that the sealed solutions of its
challenge settle, and that solution closes its gap
(`loopgt/core/settled.py`, `ci/gate/retirements.py`); a question answered
by another result is its review's to judge.

Under the strict rules, a pull request that changes open questions changes
those of one domain and nothing but its `frontier.md`, its `questions.json`,
its record of runs, the agent's review of its questions,
`frontier_review_agent.md`, and the statement of a question that it lists:
a survey, a question from its owner's statement
(`auto-paper --statement`), or a literature finding that retires
one question as `known` (`agents/prompts/join.md`). A pull request that
touches a result changes none of them, but for the one that
`seal-solutions` delivers under the owner's rules: it retires the questions
that the solutions it seals settle, as a stage of seals does (above). The
owner checks the citation of a literature finding at its source before
merging it.

A domain keeps the statement of a question that its owner wrote down in
`domains/<d>/statements/<id>_statement.md` (`loopgt/records/statement.py`,
`ci/gate/statement_rules.py`). Under the strict rules a statement enters
with its question and stays as it was: a pull request adds such a file only
with the question `<id>` that it adds to the domain's register, as a
statement without hints, which no agent before the Solvers is given; it
changes or removes no statement that the base holds, and puts nothing else
into the folder. Under the owner's rules the folder is the owner's.

Under the strict rules, a pull request that changes a challenge drafts one
new challenge and does nothing else (`docs/domain_packs.md`, "Challenges"):
it adds its `domains/<d>/challenges/<question>.json` and its Lean file,
and may add its calibration's material, `<question>/calibration.json` and
`Challenges/<Question>/Calibration.lean`, and the proofs in
`Challenges/<Question>/Calibration/`, none of which the base has; it adds
no review. A file in `challenges/<question>/` belongs to that question, and
a draft adds nothing there but `calibration.json` and the declaration of a
certificate module, `certificate.json`. The JSON file has the form of
`loopgt/core/challenges.py` and names a question that is open in the
domain's register, the domain's Setup is sealed or frozen, and each Lean
file opens its namespace. The draft stays a draft until the owner's
pipeline, `auto-challenge`, reviews and seals it in a pull request of its
own.

A certificate module (`docs/domain_packs.md`, "Certificates checked in
Lean") comes with its challenge's draft, both of its files, or alone: a
pull request under the strict rules may add
`challenges/<question>/certificate.json` and
`Challenges/<Question>/Certificate.lean` to a challenge that the base has
and that has none, and nothing else. It needs no review, since a wrong one
proves no solution. Its declaration has its form and names a direction of
the challenge, and its Lean file opens the namespace
`LoopGT.<D>.Challenges.<Question>.Certificate`. No pull request under the
strict rules changes a certificate module that the base has.

A pull request under the strict rules that touches results carries one
claim through all of its review rounds, at most five. Each round is two
commits: the research, which may not contain review files, and then its
review, which changes `review.md` and may change only review files,
`summary.md`, `runs.json` and the bookkeeping fields of `result.json`, and
append unread sources to `sources.json`. So the pull request has 2, 4, ... or 10 commits
that alternate. A later round is pushed
to the same branch. The pull request passes only at a final verdict: the
last review says `APPROVE`, whatever the grade, or the status is `rejected`
(after `REJECT`, or a candidate dropped after `REVISE`). A claim under
revision therefore fails *Result review* until its next round arrives,
which keeps it off `main`. Pull
requests that touch no result, for example a Prover closing a calibration
`sorry`, have no fixed number of commits: calibration targets need a
reviewed Setup but no result review.

Two more rules keep the open claims of a domain apart
(`docs/domain_packs.md`). Under the strict rules, a pull request that
touches results changes Lean files only inside its own claims, those whose
`results/<id>/` it changes: their `Claims/<Id>.lean` and the files in
`Claims/<Id>/`, and a reduction's new hypothesis (below, "Solutions"). And
a claim it adds declares its theorem and statement in the claim's
namespace, `LoopGT.<D>.<Id>`, which is no other claim's: a new claim
whose name gives the namespace and the Lean files of another one, as
`x_` beside `x`, is refused.

An approved claim arrives with the status `candidate`, because a pull
request under the strict rules cannot seal it. `seal-claim` seals it after
the merge, in a pull request of its own that changes `sealed.lock`, the
index `results/README.md` and the status: `approved` for the grade
`SUBSTANTIVE`, after a second review that it adds and that agrees, and
`verified` for another grade or a second review that approves the claim
graded `INCREMENTAL` (`docs/review_modes.md`).

### Solutions

A solution of a challenge is checked by machines alone
(`docs/review_modes.md`, "Solutions"). A pull request that touches solutions
and no other result skips the review rules above and follows these
(`ci/gate/solution_rules.py`), whoever its author is:

1.  It adds one solution, new at the base with every file of its
    `results/<id>/`: its claim, its records and its evidence, and nothing
    else. The evidence is the files of its proof's folder, `Claims/<Id>/`,
    which holds `Proof.lean`, or, on a side that takes a certificate,
    `results/<id>/certificate.json`, which names the side's certificate
    type and the solution's value. A proof may come with the data of a
    certificate checked in Lean, `results/<id>/lean_certificate.json`;
    its `Proof.lean` is then exactly what `certificate-proof` writes from
    it, and the audit proves it as any proof (`docs/domain_packs.md`,
    "Certificates checked in Lean"). No review, no `sources.json`, no
    symbolic link and no submodule. It has any number of commits. It may
    also carry what its contributor reports of how it was made, as
    `auto-solve` writes it (`docs/agents.md`, "Solving one challenge"):
    the record of its runs, `results/<id>/runs.json`, the published files
    of those runs, `results/<id>/runs/<run id>/`, and what its Solvers
    searched without success, `results/<id>/searched.json`
    (`loopgt/records/searched.py`). The records of runs have the form that
    "Records of runs" (below) asks of every record; `searched.json` has
    its form, is about the solution's challenge, and names only directions
    of it and runs that its record of runs has. Nothing checks that the
    runs happened or what they say, so the site and the index of the
    questions show them as reported, not verified. A `searched.json` comes
    with its solution or not at all: a pull request of failed attempts
    alone, or one that adds what was searched to a result that it does not
    add as a solution, fails, whoever its author is.
2.  Its claim and its records are what `new-solution` writes for it: the
    claim's JSON file, its statement file, `claim.md` and `summary.md` byte
    for byte, and `result.json` key for key, but for `declared`, the agent
    and the model that its contributor names. Its status is `candidate`.
3.  Its challenge, in the same domain, is sealed or frozen, not stale,
    and calibrated (`docs/domain_packs.md`, "Calibration of a challenge"):
    a record of its calibration is in force and valid, read with the runs
    that the tree publishes (`seal.uncalibrated`). The audit gate also
    requires the theorems of that calibration to be `proved`.
4.  It beats every solution of the same challenge and side on the base that
    is not rejected: a larger lower bound, a smaller upper bound. A
    conjecture is settled once.
5.  It does not contradict the other side: a lower bound above the best
    upper bound, or equal to it when the lower side's predicate is strict,
    fails, and the message says that the challenge needs a look.
6.  A reduction (`docs/domain_packs.md`, "Reductions") names a conjecture
    challenge of the same domain as its hypothesis, and gives a proof. If
    the base has no challenge for the hypothesis, the pull request also
    adds exactly its two files, which rule 1 then allows and the rule on
    challenges above does not refuse: a conjecture of a question that no
    register has, whose Lean file opens the namespace of its definitions.
    The strict rules let its Lean file through too, and the Lean lint reads
    it. For rules 4 and 5, a reduction competes with the solutions of its
    side without a hypothesis and the reductions of its side under the
    same hypothesis, and with nothing on the other side; a solution
    without a hypothesis competes with no reduction.

The first solution that passes counts: the rulesets keep a pull request up
to date with `main`, so two never pass against the same base. The Lean lint
reads its Lean files, and the Lean job fails it unless the audit proves its
theorem (above, `ci.yml`): CI's audit gate reads from git which solutions
the diff touches. The gate runs no checker: *Verification checks* in
`ci.yml` runs `verify`, with the checking code of the base, on every
`results/<id>/certificate.json`, so a certificate that its checker rejects
fails there. A seal without a review, `seal.seal_derived`, is accepted
only for a solution whose files are as written and whose challenge is
sealed or frozen and calibrated, as is a reduction's hypothesis, and which
records the same challenge, side, value and hypothesis, and under
`relies_on` the records of their calibrations that count; `seal-solutions`
delivers it,
under the owner's rules, with the status `verified` and nothing else of
the solution changed.

Of a solution that the base has, a pull request under the strict rules
changes nothing. Under the owner's rules it changes two things and no
other: the status, which `seal-solutions` sets, and the record of its runs,
`results/<id>/runs.json` with the published files `results/<id>/runs/<run
id>/`, to which the operator's `record-runs` adds the runs that no pipeline
recorded with the solution (`docs/agents.md`, "Runs started by hand").
"Records of runs" (below) checks what is added as for every record:
entries and published files are only added, in their form. They stay what
somebody reports, and nothing checks them. `searched.json` still comes
with its solution or not at all.

**Runs.** `result.json` names the research run and the review run. The
ledger (`status`, which this job runs first) requires both once a review
exists, requires the review run to be a `reviewer` run and the research run
to be of another role, requires the review to have started no earlier than
the research, and requires a seal to name the same review run. It reads
only committed files, so it checks consistency, not that the runs
happened; for a sealed claim, `seal` read the review run's record.

## Source records

Every result and every model lists what it cites in a `sources.json` of its
own (`docs/source_records.md`). `status` checks the form of the records and
that every entry of `unverified_sources` matches one, however far that one
says it was read. `ci/gate/source_records.py`, a step of *Result review*, checks
for every author that

1.  a result or a model that the pull request adds has its file, and a file
    stays as long as its unit does;
2.  the records that the pull request adds or changes are well formed, and
    complete unless their unit was already sealed or frozen;
3.  the records of a unit that was already sealed or frozen only grow, and
    only in a pull request under the owner's rules;
4.  the `title` in `result.json` of a result that was already sealed or
    frozen is at most filled in, likewise, and not changed or removed;
5.  no added or changed file is a PDF, by its name or its first bytes,
    with one exception: `loopgt_research_papers/<paper>/paper.pdf`, the
    PDF of a paper that the project wrote (`docs/agents.md`, "A paper
    about results"), in a pull request under the owner's rules. The gate
    builds nothing: `python -m loopgt status` holds that file to the hash
    in the README beside it. Under the strict rules it fails as any
    other: an agent commits no PDF.

Two exceptions to rule 2 of *Result review* go with it. A commit that only
appends sources that were not read in full is bookkeeping: that is how
`auto-research` records what the Reviewer could not read. And a pull request
that adds the records of a result that is already sealed or frozen, fills in
its title, or both, needs no new review, if it changes nothing else about that
result.

## Records of runs

Every result and every model keeps a record of the agent runs that made it,
`results/<id>/runs.json` and `domains/<d>/runs.json`: backend and version,
model, effort, whether the operator's own configuration was kept out,
times, tokens and outcome (`docs/agents.md`, "Records of runs"). The
pipelines write it from the run records, and `record-runs` those of runs
started by hand; no agent does. `status` checks the
form of every record, and that a result's record names the runs of its
`result.json`. `ci/gate/run_records.py`, a step of *Result review*, checks for
every author that

1.  the records that the pull request adds or changes are well formed, and
    a record stays as long as its unit does;
2.  entries are only added: an entry of the base stays, in its place, as it
    was; under the owner's rules an entry without a model may get one, with
    `model_source` set to `stated`;
3.  a new entry names the backend, its version, the model and the effort,
    unless its unit was already sealed or frozen and the pull request is
    under the owner's rules: there what was never recorded stays null, and
    the check lists it;
4.  only a pull request under the owner's rules adds a `stated` model;
5.  every run that the `result.json` of a result the pull request touches
    names has an entry in that result's record;
6.  the published files of runs, `domains/<d>/runs/<run id>/` and
    `results/<id>/runs/<run id>/`, are only `run.json`, `prompt.md` and
    `output.txt`, of at most 256 KiB, name no home directory and hold
    nothing that looks like a credential, and a `run.json` keeps only the
    published keys and names the run of its directory; they are only
    added, never changed or removed while their unit stays, and each
    belongs to a run in its unit's record;
7.  an entry that the pull request adds has its published `run.json`, with
    the exception of rule 3, which the check lists;
8.  a record of a paper, `domains/<d>/paper_runs/`, has its form;

and under the strict rules that these records are the pipeline's:

9.  a result's record and the published files of its runs change only in a
    commit that also changes the result's `review.md`, the review commit,
    and a model's only in the last commit of the pull request, which
    changes nothing but these. A solution that the pull request adds has
    no review: its record and the published files of its runs, what its
    contributor reports, may come in any of its commits, and the rules of
    solutions admit nothing else ("Result review", "Solutions");
10. no record of a paper changes: `auto-paper` writes it in the `index`
    stage of a paper, which gets the owner's rules and whose shape admits
    it (below, "Stages of a paper").

`status` checks the form of every published file and every record of a
paper in the tree.

## Results index

`results/README.md` lists every domain pack (the Models table) and every
result, one row each, and is generated from the packs and the records
(`python -m loopgt status --write`). Every claim pull request
would change it, so two open ones would conflict on it. Only the
owner's tools therefore write it: `seal-claim` in its seal commit, and
`auto-setup` and `auto-challenge` when their seal changes a row.
`ci/gate/results_index.py`, the last step of *Result review*:

1.  fails a pull request under the strict rules that changes
    `results/README.md`;
2.  compares `results/README.md` with what the base branch's ledger
    generates from the pull request's records, and prints the diff. Under
    the owner's rules a pull request fails if they differ and it changes
    something under `results/` or `sealed.lock`. Any other difference is
    only reported: under the strict rules, and under the owner's rules if
    the pull request changes neither, for example one that changes only
    what a row of the Models table shows of `domains/`. There the report
    says whether the row can be the pull request's own or comes from its
    base.

A claim therefore reaches `main` without its row, and `main`'s index stays
behind until `seal-claim` regenerates it, or `seal-solutions`, which
regenerates an index that is out of date even when it seals nothing. A
maintainer's pull request
opened in between is not blocked by that unless it changes `results/` or
`sealed.lock` itself; then it regenerates the index too. The
check runs from `main`, so a pull request that changes the format of the
index and regenerates it fails. Such a pull request leaves
`results/README.md` as it is, and a second one regenerates it after the
merge.

The pull request of a paper ("Stages of a paper") is the exception to the
first of these: it changes `results/`, so by rule 2 its claims reach `main`
with their rows. There rule 1 holds for every stage under the strict rules,
and rule 2 for the pull request as a whole, at its last commit. If no seal
regenerated the index there, a stage of kind `index` does: the regenerated
file on a branch of its own, merged with `git merge --no-ff` and the line
`LoopGT-Stage: index`. A commit on the paper's branch itself cannot: it is
strict.

## The class of a pull request

The checks above say whether a pull request is acceptable.
`ci/gate/classes.py` says what it is made of, and whether its merge is the
owner's to decide or needs no person once the required checks pass. The
last step of *Protected files* prints both. It judges nothing: it reads the
paths that changed, the rules that each part of the pull request was
checked by, and the author.

Every path that a pull request changes belongs to one part, the first of
this table that takes it:

| Part | Paths |
|---|---|
| `seals` | `sealed.lock` |
| `protected` | a path that was protected before the pull request (above, "Protected files"): the CI, the agent rules, the Lean configuration, what `FROZEN` lists, what a seal protects at the base. A file that the pull request itself adds and seals is new content, not this |
| `public_text` | what the project says of itself to a reader: `README.md`, `CITATION.cff`, `LICENSE`, `NOTICE`, `loopgt/website/`, `loopgt_research_papers/` |
| `index` | `results/README.md` |
| `records` | a record of runs, the published files of a run, the record of a paper (below, "Records of runs") |
| `solution` | a file of a result that is a solution of a challenge (above, "Solutions") |
| `result` | a file of any other result: a claim or an informal result |
| `model` | any other file under `domains/`, `lean/` or `registry/` |
| `code` | the rest: code, tests, documents, prompts |

`ci/policy.json` names `auto` or `owner` for each part, under `merge`. It
may say two things more. `paper` is `auto` or `owner` for the pull request
of a whole paper (above, "Stages of a paper"), whatever its parts say;
without it, `owner`. `bots` gives the `logins` of the owner's own bots, and
under `auto` the parts that need no person in a pull request of one of
them; without it, none. The gate reads the policy from `main`, next to
the code that reads it, as it reads the list of maintainers, and `ci/` is
a protected path, so only a pull request that a code owner approves
changes it. A policy that names another part, misses one, or gives
`protected` to `auto` does not read: the paths that decide what the checks
mean, the policy among them, are always the owner's. Nor does one that
gives a bot anything but `records`, `solution` or `result`: agents act as
the bot, so the rest is a person's to merge. If `main`'s policy does not
read, the step fails for everybody, so it refuses a pull request that
would leave such a policy.

The owner merges a pull request if one of these holds:

1.  The policy gives one of its parts to the owner.
2.  It changes `seals`, `result` or `model` where no check holds the change
    to a review. The strict rules do (above, "Result review"), and so do
    the shapes of the stages that a pipeline commits in the pull request of
    a paper: `setup`, `challenge`, `seal` and `index` (above, "Stages of a
    paper"). Under the owner's rules, and in a `manual` stage, nothing
    does: there the owner's merge is the review. A solution needs none,
    since its rules are the same for everybody.
3.  Its author is neither a maintainer nor a bot that the policy names.
    The pull request of such a bot gets the strict rules, since a bot is
    never a maintainer, and it is the owner's too if it changes a part
    that the policy does not give to the bots, if it changes or deletes a
    file that `main` has, if it adds a file of another kind than a result
    has, or if it holds an informal result or a claim whose status is not
    `candidate`.
4.  It is the pull request of a whole paper, and the policy gives papers
    to the owner.
5.  It changes a claim or an informal result whose status is `rejected`,
    whose review or record says `KNOWN`, or whose record is gone or does
    not read. The check of reviews passes the first two, since their
    review has ended; whether they enter `main` is the owner's to say, and
    by default they do not (`docs/review_modes.md`, "Claims graded
    `KNOWN`").
6.  Something that the step reads does not read, such as `sealed.lock`, or
    the pull request changes no file.

Otherwise the step says that the pull request needs no person. The report
lists the parts with the number of their paths, and each reason with the
paths behind it.

The step fails for nothing that a pull request holds but a policy that
would not read. Its answer is what the workflow that merges acts on (next),
and what a session of the owner reads before it merges for the owner.

## Merging without a person

`merge.yml` merges a pull request only if all of these hold. It runs
`ci/gate/merge.py` to read them, from `main`:

1.  It is open, it is no draft, its base is `main`, and its head branch
    is in this repository.
2.  It does not carry the label `hold`, in any case of the letters.
3.  Each of the seven required checks (below, "Branch rulesets") has
    completed with success on its head commit, as a check run of GitHub
    Actions. The last run of a check counts.
4.  Its head contains `main`.
5.  Only maintainers pushed to its head branch, from the last creation
    of the branch to its head. The class goes by who opened the pull
    request, and whoever may write to the repository, the bot among them,
    may push to a branch that a maintainer opened one from. In the pull
    request of a bot that the policy names, the pushes may be that bot's
    too. GitHub lists who created a branch and who pushed to it; a list
    without a creation of the branch, or one that does not end at the
    head, shows nothing, and the pull request is left. A name that an
    earlier branch had starts anew with its next creation.
6.  The class above gives it to no person.
7.  The checks of `gate.yml` that go by who opened a pull request and by
    the name of its branch pass on this one. GitHub counts a check run by
    the commit (below, "Branch rulesets"), so a run for somebody else's
    pull request from the same commit, under other rules, satisfies 3. A
    bot could push its commit to the branch of a maintainer's pull request
    and have the owner's rules pass it. So `merge.py` runs these checks
    again, last.

So it takes what the policy gives to `auto` from a maintainer: code,
tests, documents and prompts outside the protected paths, records, the
index, a solution, and content that a check holds to a review. From a bot
that the policy names it takes the parts that the policy gives to bots. It
leaves every pull request that changes a protected path or public text,
every one of a whole paper, every one with a result that its review left
out, and every one that anybody else opened or pushed to: those wait for
the owner, or for a session of the owner. A pull request behind
`main` waits too: whoever delivered it rebases it (`redeliver`), and the
checks run again.

**What a bot's pull request may be.** Agents act as the bot, so an agent
could have made one by itself, the file of its review included: the check
of reviews reads the files of a pull request and cannot see who wrote
them. So a bot's pull request only adds, and what it can add counts for
little. A solution is held by the Lean audit. A claim enters `main` as a
candidate, unsealed, with a review that may be anybody's, and it counts
only once the owner has sealed it. An informal result would count as soon
as it is merged, so it waits for a person, as does everything else: code,
the model of a domain, seals, and any change to what `main` has.

**Keeping one for a person.** Open it as a draft, or give it the label
`hold`. Neither can make the workflow merge anything: they only hold back
what the policy lets through. The workflow looks at a pull request when CI
or the gate ends for it. Taking the label off, or marking a draft ready,
starts neither, so whoever does it asks for the look:
`gh workflow run merge.yml -f pull_request=<number>`. Whoever may label a
pull request may also take a label off, the bot among them: the label
keeps a pull request from an accident, not from an agent that means to
merge (below, "Identity tiers", tier 2).

**What runs.** Both triggers take the workflow file and the code from
`main`, as `gate.yml` does, so a pull request cannot change what decides
its merge. The file needs no event policy: `pull_request_target` is none
of its triggers. The job *Decide* reads the pull request as data: GitHub's
description of it, the check runs of its head, the activity of its
branch, and its files in a separate work tree. It executes nothing of it
and holds no secret, and its token can only read. Its summary gives the
class and either the reasons why the pull request is left or the words
"The workflow merges it". Only then the job *Merge* starts. It checks out
nothing and runs no code of the repository: it asks GitHub for a token of
the merger, reads once more that nobody closed, merged, held, retargeted
or pushed to the pull request since, approves the head commit that
*Decide* named, and merges that commit with a merge commit. If the head
moved in between, GitHub merges nothing.

**The merger.** A second GitHub App, with `Contents` and `Pull requests`
read and write on this repository and nothing else: no admin rights and no
`workflows` permission. Its key is a secret of the environment `merge`, to
which only `main` deploys, and belongs on no machine where agents run. It
is not the bot of "Identity tiers": agents act as the bot, so a bot that
merged would be every agent merging its own pull request.

Checked on 2026-12-11, on a pull request that brought a workflow of its
own naming the environment (128, closed): GitHub refused the job before
any of its steps ran, with `Branch "refs/pull/128/merge" is not allowed to
deploy to merge due to environment protection rules`. The same day
*Decide* ran from `main`, started by hand for a draft, and left it with
its reasons.

**What GitHub still enforces.** `main: required checks` has no bypass.
When the merger asks for the merge, GitHub reads again that the last run
of each required check succeeded on that commit and that the commit
contains `main`, whatever `ci/gate/merge.py` read.

## Branch rulesets

Four rulesets. The first two are apart so that the owner can bypass the
code-owner review but not the required checks; the last two say who moves
`main` and who moves a tag. Their definitions are in `.github/rulesets/`.

| Ruleset | File | Rules | Bypass |
|---|---|---|---|
| `main: required checks` | `main-checks.json` | changes only through pull requests; the seven checks below must pass on a branch that is up to date; no force push, no deletion; merge or rebase, no squash, so that the research and review commits survive | nobody |
| `main: code-owner review` | `main-code-owners.json` | a code owner approves pull requests that change an owned path; new pushes dismiss the approval, and the last push must be approved by someone other than its author | repository admins, for pull requests only |
| `main: who merges` | `main-merge.json` | nobody updates `main` | repository admins and the merger (above, "Merging without a person"), for pull requests only |
| `tags: admins only` | `tags.json` | nobody creates, moves or deletes a tag | repository admins |

**Who merges.** Without the third ruleset, whoever may write to the
repository could merge a pull request whose checks passed and that
changes no owned path: the bot among them, which agents act as. With it a
merge is the owner's or the merger's, and the merger takes only what
`ci/gate/merge.py` lets through. The merger is in no other bypass list.
Its own approval is what satisfies the rule on the last push for a pull
request that changes no owned path; one that changes an owned path, such
as `sealed.lock`, still needs a code owner or the admin bypass.

**Tags.** The pipelines name the trusted reference by its short name,
`origin/main`, in a few places, and git resolves a tag of that name before
the branch. So nobody but an admin creates a tag.

Required checks: `Unit tests (Python 3.10)`, `Unit tests (Python 3.x)`,
`Lint`, `Verification checks`, `Lean build and audit`, `Protected files`,
`Result review`. They are pinned to the GitHub Actions app, so a status
posted through the API cannot stand in for one.

GitHub counts a required check by the commit and by the name of the check
run, whatever pull request its run was for. So the jobs of `ci.yml` and
`gate.yml` carry these names only on a push and on a pull request to
`main`: for a pull request to any other branch the name ends with
` [base <branch>]`, and such a run satisfies nothing. Without that,
whoever may write to the repository could point a pull request at a
branch whose `ci/` they wrote, get passing runs on its head commit and
point it back, or open a second pull request from the same commit against
such a branch. GitHub compares the two names without regard to case, so
each job first compares them letter by letter: a run for a branch `Main`
would have the names of one for `main`, and fails. For the same reason
`.github/actions/trusted-tools` fails where the base revision has no
`ci/`, instead of judging a pull request by its own code. The names are
safe from a bot because a bot cannot push a workflow file: its App has no
`workflows` permission (below, "Identity tiers").

To create them (admin rights):

```bash
gh api -X POST repos/<owner>/<repo>/rulesets --input .github/rulesets/main-checks.json
gh api -X POST repos/<owner>/<repo>/rulesets --input .github/rulesets/main-code-owners.json
gh api -X POST repos/<owner>/<repo>/rulesets --input .github/rulesets/main-merge.json
gh api -X POST repos/<owner>/<repo>/rulesets --input .github/rulesets/tags.json
```

`main-merge.json` names the merger by the id of its App; another
repository puts its own there.

**Availability.** Rulesets, required checks and code-owner review are
enforced on private repositories only with GitHub Pro, Team or Enterprise.
On GitHub Free they are available for public repositories only; there,
`GET repos/<owner>/<repo>/branches/main/protection` answers
`403 Upgrade to GitHub Pro or make this repository public`, and on a plan
that has them it answers `404 Branch not protected`. That endpoint covers
classic branch protection only, so `404` says nothing about rulesets.

**State.** The first two rulesets have been active on this repository
since 2026-11-19, the other two since 2026-12-11; the repository is
public. To see the rules in force on `main`, which is what decides a
merge:

```bash
gh api repos/<owner>/<repo>/rulesets --jq '.[] | {name, enforcement}'
gh api repos/<owner>/<repo>/rules/branches/main
```

Checked on 2026-11-23: both answer `enforcement: active`, and the rules
match `.github/rulesets/` with one addition. GitHub fills in
`require_extra_approval_for_unattributed_changes: true` in the pull
request rule of both rulesets, which the committed files do not list. Two
consequences of `require_last_push_approval`: it holds for every pull
request to `main`, not only for those that change an owned path, so a
pull request the owner opened and pushed last shows as blocked until
someone else approves it; and the owner merges such a pull request
through the admin bypass (`gh pr merge <n> --merge --admin`). The GraphQL
fields `reviewDecision` and `viewerCanMergeAsAdmin` do not reflect
rulesets; the second command above does.

Checked on 2026-12-11, with a token of the bot: creating a tag and moving
one were refused (HTTP 422), and so was the merge of a pull request whose
checks had passed (HTTP 405). The same day the merger approved and merged
a pull request of the class `code` that a maintainer had opened (130):
the merge is recorded as the App's, with its approval, and it started CI
and the site's build on `main`. A pull request that changes an owned path
has not gone through the merger yet.

## Identity tiers

GitHub cannot tell two users of one credential apart. Who is behind a pull
request therefore depends on how an agent is run.

| Tier | When | GitHub identity | Isolation |
|---|---|---|---|
| 1. Attended | an interactive session the owner watches | the owner's own credentials | none needed: the owner sees every action |
| 2. Unattended, owner's machine | an agent runs alone under the owner's OS account | a bot: a GitHub App the launcher injects into the agent's environment | none: this changes authentication, not isolation |
| 3. Batch or long runs | many or long unattended runs | the bot only | a separate OS account, container or VM that holds the bot's key and nothing of the owner's |

What each tier means for the mechanism above:

*   **Tier 1.** The gate fails agent branches that touch protected paths.
    The owner is the author of every pull request, cannot approve their
    own, and merges changes to owned paths through the admin bypass of
    `main: code-owner review`, which GitHub records on the pull request.
    The required checks have no bypass. Anything holding the owner's token
    can do what the owner can, including the bypass and editing the
    rulesets: in tier 1 the layers catch mistakes, not a misbehaving agent.
*   **Tier 2.** The bot is a GitHub App with write access, no admin rights,
    in no bypass list and without the `workflows` permission, so GitHub
    refuses its pushes to `.github/workflows/` outright. It is not a
    maintainer, so its pull requests get the strict rules whatever the
    branch, and the owner can approve them because the owner is not their
    author. The agent still runs as the owner's OS
    user and could read the owner's credentials and the App's key; tier 2
    makes the agent's actions attributable and keeps its credentials
    separate by default, which stops accidents, not intent. The launcher
    implements it with `--bot` (`docs/agents.md`, "Bot identity"): on
    `run`, on every run an agent starts from a bot run, and on the
    pipelines. `auto-research` and `calibrate` also push and open their
    pull requests as the bot, round after round, so the bot is both the
    author and the last pusher and the owner's approval satisfies
    `main: code-owner review` without the admin bypass. Seals stay the
    owner's: `auto-setup` and `seal-claim` deliver as the owner even when
    the agents ran as the bot, and are merged as before.
*   **Tier 3.** The agent's account cannot read the owner's credentials,
    so the bot's limits hold even against an agent that tries.

## What CI does not check

*   **That the runs in `result.json` happened.** The ledger checks that
    they are consistent (above); `runs/` is not committed.
*   **Environment manipulation in Lean.** The audit trusts the `lake build`
    environment: its check reads the built modules without replaying them
    in the kernel (`docs/verification.md`). The Lean lint (above) keeps the
    commands that could forge them out of the Lean files that agents write,
    under the strict rules, in every stage that a pipeline committed and in
    every calibration, but it reads words, not Lean.
    leanprover/comparator would replace the per-target check in
    `ci/lean/audit_domains.sh`: build as now, then replay each target's
    proof in comparator's sandbox, and report the same statuses to
    `ci/lean/audit_gate.py`.
*   **Workflow edits in a maintainer's pull request.** `ci.yml` runs the
    workflow file of the pull request. The owner reviews every change to
    `.github/`; `gate.yml` is immune because it always runs from `main`.
*   **A proof that a later stage of the same paper breaks.** The audit
    compares a pull request with `main`. In the pull request of a paper
    (above, "Stages of a paper") a target that one stage proved and a
    later stage leaves at `sorry` therefore passes, unless it is the
    theorem of a result with the status `verified`, `approved` or
    `accepted`, or of a solution that gives a proof. This leaves the
    Setup's own targets, which a calibration proved, and the theorem of a
    claim that is still a `candidate`: `auto-paper` audits them again at
    the end, and whoever builds a paper by hand does the same.
*   **Who made a commit of a paper's branch.** A stage is strict or the
    owner's by the line of its merge commit, and the gate cannot see who
    wrote that commit. A merge commit that an agent made reads as a stage
    if its branch is fast-forwarded onto the paper's branch, and so does
    the merge of a tag whose message has a stage line (above, "Stages of a
    paper").
*   **The certificates of a claim, but for one name.** A claim that a
    certificate alone decides names a `certificate` and no theorem in its
    claim file, and the audit gate asks nothing of it. The workflow
    verifies the files named `results/<id>/certificate.json`; a certificate
    that a record lists under another name is verified by `seal-claim`
    alone, when it seals.
*   **The form of a stage's merge commit.** Its subject may be longer than
    72 characters and its body longer than two sentences: the commit is
    the owner's (above, "Commit messages").
*   **A file that is a symbolic link in a maintainer's own work.** The
    checks read the link's target as git stores it, not the file it leads
    to. Links are refused under the strict rules and in a pipeline's stage,
    and for everybody at the lock files (above, "Protected files"), in a
    solution (above, "Solutions") and at the record and the claim of a
    result that the pull request touches (the audit gate). Any other link
    in a maintainer's own pull request or in a `manual` stage is not.
*   **Duplicate check names.** A pull request that edits a workflow could
    add a job named like a required check. Under the strict rules it fails
    the gate, and the owner reviews every other one.
