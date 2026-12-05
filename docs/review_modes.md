# Review modes

A proof is only as good as the specification it is about. Lean guarantees
that a proof matches the Setup. Nothing automatic guarantees that the Setup
matches the paper. This page is about who provides that second guarantee,
and how the project keeps track of it.

## Two modes

| | Gated | Autonomous |
|---|---|---|
| Who compares the Setup with the source | a human | the Setup Reviewer agent |
| How the Setup becomes immutable | a human adds it to `FROZEN` and runs `freeze lock` | `seal`, after its non-LLM conditions hold |
| Review level of the result | `human` | `agent` |
| Waits for a person | yes, once per Setup and once per new statement | no |
| Highest ledger status | `accepted` | `approved` |

The highest status also needs the grade `SUBSTANTIVE` from the result
review (below, "Verdict and grade"). Below it, a sound claim stops at
`verified` in either mode.

The mode is not a global switch. It is a property of each unit, determined
by how that unit was protected. Both kinds can live in one repository, and
a unit can be raised from `agent` to `human` later.

## Units and levels

A *unit* is what gets reviewed and protected as a whole.

*   A **setup** unit, named `<domain>`: `domain.json`, `Setup.lean`,
    `Statements.lean`, and `checkers.py` and the fixtures if the pack has
    them. A pack has them only if they were asked for
    (`docs/domain_packs.md`).
*   A **claim** unit, named `<domain>:<claim>`: one research statement, in
    `domains/<domain>/claims/<claim>.json` and
    `lean/LoopGT/Domains/<Domain>/Claims/<Claim>.lean`. The claim
    name is also the id of its result directory `results/<claim>/`. Its
    proof, in the folder `Claims/<Claim>/`, is not part of the unit: the
    audit checks it against the sealed statement.
*   A **challenge** unit, named `<domain>@<question>`: one open question
    stated in Lean, in `domains/<domain>/challenges/<question>.json` and
    `lean/LoopGT/Domains/<Domain>/Challenges/<Question>.lean`
    (`docs/domain_packs.md`, "Challenges"). A question's review level is
    the level of its challenge, and `draft` while it has none; the site and
    the index of the questions show it. Its calibration is not part of the
    unit: it is evidence about the unit, recorded beside its seal
    (`docs/domain_packs.md`, "Calibration of a challenge").

Every unit is at one level:

| Level | Meaning |
|---|---|
| `draft` | not protected; its files may still change |
| `agent` | sealed after an agent review and automatic checks; no human has compared it with the source |
| `human` | listed in `FROZEN` and locked by a human |

`python -m loopgt levels` lists them. A result takes the lowest
level among its domain's Setup, its claim and every unit that the claim's
statement file imports, at any depth: Setups, challenges and the statement
files of other claims (`seal.result_level`). A module of the library that belongs to no
unit, such as a shared lemma or a proof, counts as `draft`; the Core, which a
human froze, and modules outside the library, such as Mathlib, do not lower
it. For a claim, `levels` prints the level of its result, which the ledger
and the site show as well, and when that is below the claim's own level it
names what lowers it.

The level is computed from `FROZEN`, `frozen.lock` and `sealed.lock`, never
from anything an agent writes inside the unit, and it compares digests: a
unit is `agent` if its seal records exactly the digests of its files now,
and `human` if every one of its files is listed in `FROZEN` and locked with
its digest now, and so is every file that its Lean files import. A unit
whose file changes, or that gains a file, after sealing drops back to
`draft`.

### Stale seals

A seal records, under `imports`, the digest of every file of another unit
that the unit rests on: the files of the library that its Lean files
import, at any depth, except the Core and Mathlib, and a few files besides
Lean, such as the challenge's JSON file of a solution. A sealed unit is
*stale* when what it rests on is no longer what its seal recorded:

*   a file it imports changed or is gone, or its Lean files reach a file
    that the seal does not record;
*   a unit it imports is no longer sealed or frozen;
*   for a solution, a calibration record that it relied on (`relies_on`)
    no longer counts, and no record that counts attests the same bytes in
    its place, as one does after its challenge is sealed again on the same
    files. Whether a record counts is read with the runs that the
    repository publishes, `<unit>/runs/<run id>/run.json`, never with a
    machine's `runs/`, so that every machine and CI judge alike.

A stale unit keeps its level, but counts as `draft` for every result that
rests on it, and a stale challenge is not calibrated. The ledger refuses
`verified`, `approved` and `accepted` for a stale specification and says
which file changed; the index, `python -m loopgt levels` and the site show
the word `stale` with the reason beside the level, and `status` lists the
stale results. Recording evidence never makes anything stale: only a
change of the content of a unit that others import does, or a `revoke`.

A change of content is therefore the owner's, and is made in one change
that leaves no checked result stale. The stage or the pull request that
unseals and reseals a unit, or freezes a new version of it, must pass the
ledger on its own tree. In that change, for each seal that becomes stale,
do one of:

*   set the status of its result to `candidate`, and regenerate the index
    with `python -m loopgt status --write`;
*   review it again and seal it again on the new content.

`unseal` and `revoke` print the seals they leave stale and these two
choices. A unit sealed again with exactly the files it had leaves nothing
stale. To change a unit that is on `main`, open your own pull request from
`main`; `redeliver` undoes a rebase after which a sealed claim is stale
that was not stale before it.

## What the level changes

*   The audit reports each target's level and warns about drafts: a draft
    statement can still be changed to fit a proof.
*   The ledger shows the level in the `Spec review` column, and why a
    specification is stale where it is.
*   The ledger refuses `verified`, `approved` and `accepted` for a `draft`
    or stale specification, and for a result without a sealed or frozen
    claim unit.
*   The ledger refuses `accepted` below `human`. A result whose Setup no
    human has compared with the source is never presented as final.

So the two kinds of results are never mixed, and nothing has to be
remembered: the index says which is which.

## The autonomous path

Each step below is a command of its own, with a pull request of its own.
`python -m loopgt auto-paper <domain> --source notes/sources/<file>.pdf` runs them
in order on one branch, from the Setup to sealed claims, and delivers them
as one pull request that the CI gate reads step by step (`docs/agents.md`,
"A whole paper"; `docs/ci.md`, "Stages of a paper"). Its results are what
the steps make: review level `agent`, which the owner's merge publishes and
does not raise.

### Setup

```bash
python -m loopgt auto-setup <domain> --source notes/sources/<file>.pdf \
  --deliver pr
```

The agents run headless at the permission level `auto` (`docs/agents.md`).
The pipeline starts from what the repository holds:

*   no domain pack: the Modeler writes one;
*   a pack that does not load, or whose checkers fail their fixtures: the
    Modeler answers that failure;
*   a pack whose files the last completed Setup Reviewer run saw
    unchanged: if that review approved, the Setup is sealed at once; if
    not, the Modeler answers that review;
*   any other pack: it goes to the Setup Reviewer as it is.

So the Modeler is called on an existing pack only to answer a review or a
failed check, and a Setup that Provers have already calibrated is never
rewritten from scratch. Running `auto-setup` again after it stopped
continues where it stopped. Then, round by round, until the Setup is sealed
or the round limit is reached:

1.  The **Modeler** revises the domain pack, if it has something to answer.
2.  The pack must load and its checkers must pass their fixtures.
3.  The audit runs again. A target that was proved before the first
    revision and is not any more goes to a **Prover**, which may change
    proofs only.
    The pipeline stops if the target is still not proved afterwards, or if
    the Prover changed a file of the Setup.
4.  The **Setup Reviewer** (`agents/roles/setup_reviewer.md`) compares the
    Setup with the source in a fresh context and ends with a verdict. Run
    it on a different model than the Modeler:
    `LOOPGT_MODEL_SETUP_REVIEWER`, `LOOPGT_BACKEND_SETUP_REVIEWER`. A copy of
    each review is kept in the review run's directory.
5.  On `APPROVE`, `seal` runs. On anything else, the objections go back to
    the Modeler.

With `--deliver commit` (or `push`, `pr`) a sealed Setup becomes two
commits on a `seal/` branch: the revision (everything the agents changed
in the pack and its Lean directory) and then the seal (the review and
`sealed.lock`, and the index of the results, `results/README.md`, if the
seal changes a row). A seal cannot be delivered from an `agent/` branch,
because those may not change `sealed.lock`.

The Modeler writes certificate checkers only with `--checkers`. If the
round limit is reached first, `auto-setup` prints a stall report (below)
of every review of the Setup kept in `runs/`.

The same steps by hand:

```bash
python -m loopgt run --role modeler --task "Domain: ... Source: ..."
python -m loopgt run --role setup_reviewer --unit <domain> \
  --task "Source: ..."
python -m loopgt seal <domain> --review-run <run id>
```

### What `seal` requires

`seal` contains no LLM. It refuses unless:

1.  the unit has no seal, is a draft and all its files exist: a sealed
    unit is sealed again only after `unseal`;
2.  for a Setup, the manifest has a `nonempty` target (the assumptions are
    satisfiable, so theorems are not vacuous) and a `calibration` target (a
    known result is reproduced), and the checkers accept their valid
    fixtures and reject their forged ones; for a claim or a challenge, the
    domain's Setup is sealed or frozen, and a challenge's JSON file has its
    form, in the current layout (`docs/domain_packs.md`, "Calibration of a
    challenge");
3.  a completed run of the reviewing role recorded, when it started, the
    digests of the unit's files and of every file they import, and, when
    it ended, the digest of its review file, and all of them still hold,
    so the reviewer saw exactly the bytes being sealed and what they rest
    on. A run made before runs recorded these cannot seal: review again;
4.  the review file ends with `VERDICT: APPROVE`;
5.  the domain's Lean module builds, and so do a challenge's module and its
    calibration's;
6.  for a challenge, its calibration lacks no kind, the review run saw its
    material and what the material imports, and the audit proves every
    target from the three standard axioms alone.

The seal records the digests of the unit's files, the files they import,
and its review. For a challenge, the same write appends the record of its
calibration, of origin `seal`, with each theorem and its axioms, unless a
record already counts for exactly this content: both are written, or
nothing is. A record of origin `seal` counts for the seal that made it, with
its review run; sealed again after `unseal`, a challenge keeps a calibration
that was attested, and records again one that its earlier seal recorded.
Sealed with the build skipped, a challenge has no record and is not
calibrated.

`seal` reads the review run on the machine that made it, in `runs/`. The
command then records the run and publishes its files in the unit's
directory, `<unit>/runs.json` and `<unit>/runs/<run id>/`, as the pipelines
do; commit them with `sealed.lock`. The gate, the ledger, the index and the
site read a run there alone: a record whose run is not published does not
count, and the gate refuses a seal whose run it cannot read.

### What `attest` requires

`attest` records the calibration of a sealed challenge after its seal,
without changing the seal (`docs/domain_packs.md`, "Calibration of a
challenge"). It contains no LLM, and only the owner runs it by hand,
`python -m loopgt attest <domain>@<question> --review <run id>`;
`auto-challenge` runs it from its own process (below, "Challenge"). It
refuses unless:

1.  the challenge is sealed, at level `agent`, not stale, in the current
    layout with a seal that records its imports (below, "Migrating the
    seals"), and has no calibration record in force. A frozen challenge is
    calibrated before it is frozen;
2.  a completed Setup Reviewer run with the review kind `calibration`
    recorded the digests of the challenge's files, of its material and of
    what both import, and of its review file,
    `<question>/calibration_review_agent.md`, which ends with
    `VERDICT: APPROVE`; all of them still hold;
3.  the calibration lacks no kind, its module builds, and the audit proves
    every target from the three standard axioms alone, with no build
    skipped;
4.  no other record rests on the same review run.

It appends a record of origin `attest`, and the command records and
publishes the review run in `domains/<domain>/runs.json` and
`domains/<domain>/runs/<run id>/`, as `seal` does; commit them with
`sealed.lock`. `revoke <key> --reason <text>` withdraws a record, by a
record of its own: the challenge is then not calibrated, and the solutions
that relied on it are stale.

Sealing fixes the *statements* of the `nonempty` and `calibration` targets.
Their *proofs* come afterwards, from Provers, and the audit checks them.
A Setup whose `nonempty` or `calibration` target cannot be proved is a
Setup that should not be trusted, whatever its level.

### Claims

A research statement goes into its own claim unit, so it can be reviewed
and sealed after the Setup. A claim can be sealed only on a Setup that is
itself sealed or frozen.

```bash
python -m loopgt auto-research <domain> --deliver pr
```

runs one round of the research loop (`agents/prompts/research_loop.md`):
a Researcher develops a claim and commits it, and then `auto-research`
starts a refuter, an Explorer that tries to refute the claim from its English
statement alone, in a work tree that holds neither its proof nor the
Researcher's notes (`agents/prompts/refutation.md`), then a Reviewer run with
`--unit <domain>:<claim>`, which reads the refuter's report, records the
review and commits both (`docs/agents.md`, "The review of a round"). A claim keeps one
branch and one pull request through all its rounds, at most five; run
`auto-research` again on that branch for the next round, or, if the round
waits for its review, for that review alone. The pull request is complete
only at a final verdict: `APPROVE`, whatever the grade, or the status
`rejected` (`docs/ci.md`). When the fifth round ends with `REVISE`,
`auto-research` prints a stall report (below) of the claim's rounds, read
from the review commits on the branch, and adds it to the pull request
description.

### Challenge

An open question becomes a challenge before anyone can solve it on machine
checks alone (`docs/domain_packs.md`, "Challenges"). A challenge can be
sealed only on a Setup that is itself sealed or frozen.

```bash
python -m loopgt auto-challenge <domain> <question> --deliver pr
```

works like `auto-setup`, on the unit `<domain>@<question>`, and continues a
draft that exists, for example one that an outside pull request added
(`agents/prompts/join.md`). On a sealed challenge that has no calibration in
force it records one instead (below, "Attesting a calibration"). First a
**Setup Reviewer** run lists the likely
misreadings of the question, from the question and its sources, without the
challenge's files (`agents/prompts/misreadings.md`). Then, round by round:

1.  The **Modeler** drafts the challenge and its calibration's statements
    (`docs/domain_packs.md`, "Calibration of a challenge"), with a
    `distinguish` target per misreading, or answers a review or a failed
    check. It takes each baseline from the literature and cites it with a
    link, never from the question's bounds in `frontier.md`: otherwise the
    question and the bound to beat would come from the same hand.
2.  The challenge's JSON file and its `<question>/calibration.json` must
    have their form, with a calibration of every kind it needs.
3.  The audit checks the calibration. A **Prover** proves the targets that
    are not proved, without changing a statement; one that stays open goes
    back to the Modeler with the Prover's report.
4.  The **Setup Reviewer** compares the challenge with the question, each
    baseline with the source it cites, and the calibration with the
    misreadings, in a fresh context, and ends with a verdict. Its review is
    `domains/<domain>/challenges/<question>_review_agent.md`.
5.  On `APPROVE`, `seal` runs, and audits and records the calibration. On
    anything else, the objections go back to the Modeler.

With `--deliver commit` or more, a sealed challenge becomes two commits on
a `seal/` branch: the draft, with the domain's record of runs, then the
seal, with the index of the results, `results/README.md`, if the seal
raises the level of a result whose statement imports the challenge.

#### Attesting a calibration

On a challenge that is sealed, not frozen, not stale and in the current
layout, but has no calibration in force, `auto-challenge` records one
without unsealing it. Its content is fixed: the units that import it keep
their level throughout.

1.  The misreadings are listed in a work tree that holds neither the
    challenge's files nor its material, and whose own `sealed.lock` drops
    the challenge and its records.
2.  The **Modeler** writes the material alone, `<question>/calibration.json`
    and `Calibration.lean`. After every role the pipeline checks the
    content's digests: a run that changed the content is void.
3.  After the first check of the material that passes, each target is
    registered: its name, kind, side, note and Lean statement, in
    `targets.json` in the directory of the run after which it was made.
4.  A **Prover** reports on each target, `TARGET <theorem>: proved`,
    `refuted` or `open`. A target counts as refuted only with a proof of its
    negation that the audit proves: the theorem `<theorem>_refuted` of the
    statement `<statement>_refuted`, which the pipeline writes into
    `Calibration/Refuted.lean` for the Prover. After the Prover the
    pipeline puts back the content and the material.
5.  The **Setup Reviewer** reviews the calibration with the content fixed,
    in `<question>/calibration_review_agent.md`, a run of the review kind
    `calibration`; the review of the content stays as it was sealed. A
    target that differs from its registered version is shown with both
    statements.
6.  `attest` records it (above, "What `attest` requires"). With
    `--deliver commit` or more, two commits on a `seal/` branch: the
    material, the proofs and the record of runs, then the review,
    `sealed.lock` and the index.

The pipeline stops for a person, and does not go round again, when a target
is refuted; when one is dropped or renamed, changes its kind or side, is
replaced a second time, or is still open after its replacement (a target
may be replaced once, keeping its name, kind and side, after the Prover
found it open: any change of its statement or note counts as that one
replacement); when a misreading cannot be told apart with the definitions
as they are, which the Modeler writes in `undistinguished.md` in its run's
directory; when the review says `REJECT`; and when a required change is of
another kind than `calibration` or `wording`, has no kind, or is a
`wording` change that names a protected file. Changes of the kind
`calibration`, and `wording` changes that name no protected file, go back
to the Modeler. The pipeline does not resume from a review run that a
record already rests on, and refuses `--skip-build` in this mode. What
stops it may mean that the challenge itself is wrong: then the owner
decides whether to unseal it (above, "Stale seals").

A human raises a challenge to `human` by reviewing its files and its
calibration and freezing its two files. A challenge is calibrated before it
is frozen; freezing it does not take its record out of force.

### Solutions

A solution proves what a sealed or frozen challenge asks: `lower c` or
`upper c` for a value `c`, its conjecture or the negation
(`docs/domain_packs.md`, "Solutions"). `new-solution` writes its claim and
its records from the challenge, so its statement says nothing that the
challenge's review has not seen, and only its proof needs checking. The
gate checks the files byte for byte, CI's audit requires the proof, and
nobody reviews it (`docs/ci.md`, "Solutions").

After its merge the operator runs

```bash
python -m loopgt seal-solutions --deliver pr
```

which, for every solution that is still a draft and `candidate`:

1.  checks HEAD out into a fresh work tree that shares only the built Lean
    packages, and runs Lean there with no credentials in its environment;
2.  seals the claim without a review run (`seal.seal_derived`): its files
    are what `new-solution` writes, its challenge is sealed or frozen, not
    stale and calibrated by a record in force, the audit still proves the
    challenge's calibration, and the audit proves the solution's theorem
    from the three standard axioms alone, or, for a solution that gives a
    certificate, the checker of the side's type accepts it. The seal
    records what the solution imports, and under `relies_on` the
    calibration records it relied on;
3.  sets it `verified` and regenerates `results/README.md`.

A solution that fails stays a draft, and the outcome says why.
`auto-paper --auto-solve` does the same for each solution that its Solvers
prove, in a `seal` stage right after the solution's own stage
(`seal-solutions` for that claim alone), so its solutions reach `main`
sealed (`docs/agents.md`, "Solvers in parallel"). A sealed
solution is at level `agent`, like any seal. It is `verified` at trust
level `L1`, or `L4` with a certificate; `approved` still needs the Reviewer
and the grade `SUBSTANTIVE`, and `accepted` a human who freezes its two
files at sign-off.

A *reduction* is a solution under the hypothesis of a conjecture challenge
(`docs/domain_packs.md`, "Reductions"). Its statement imports both
challenges, so its review level is the lower of theirs, and it is sealed
only once both are sealed or frozen; `seal-solutions` leaves it a draft
until then. A new hypothesis arrives as a draft challenge with its first
reduction. `auto-challenge` reviews it as it was submitted, without a
Modeler, since the reductions rest on its statement: an approving review
seals it and registers its question, and any other verdict ends the
pipeline with the hypothesis a draft. The Setup Reviewer checks that it
is a conjecture about the Setup worth stating, not false by an easy
argument and not the reduction's conclusion in other words.

### Stall reports

A unit that does not get approved within its round limit has stalled. The
stall report shows why, without an LLM: a table with one row per review
round and one column per kind of required change, and whether any
required change recurred. Both reviewer roles number their required
changes and tag each with its kind: `setup`, `statement`, `checker`,
`fixture`, `wording` or `proof`, and, in the review of a calibration,
`calibration`, a change of the calibration's material alone. An item
without a tag counts as `untagged`. Two items of the same kind from
different rounds count as the same change when their titles share most of
their words; the report lists each recurrence with its titles, for a human
to judge (`loopgt/pipelines/stall.py`).

A report in which one kind fills every round, while no item recurs, means
that each review found something new of that kind: the rule for that kind
may be open-ended. Forged fixtures were such a kind: reviews asked for
them one or two at a time, each against a new mutant of its checker. The
Setup Reviewer's rules therefore make fixtures a finite list, one forged
fixture per check, named in full in one review
(`agents/roles/setup_reviewer.md`).

### Verdict and grade

A result review makes two judgements (`agents/prompts/review_rubric.md`)
and ends with exactly two lines:

    SIGNIFICANCE: SUBSTANTIVE | INCREMENTAL | KNOWN
    VERDICT: APPROVE | REVISE | REJECT

The verdict is about soundness: is the claim verified, about the Setup,
and honestly labelled? It decides whether the claim may be sealed. The
grade is about significance: is it new against the strongest known
baseline, meaningful, and more than a standard argument? It decides how
far the status can go. The grade never changes the verdict, so `REVISE`
asks only for changes to soundness, and a sound claim graded
`INCREMENTAL` or `KNOWN` is approved and final: no further round is
required, and none is started to raise its grade.

`result.json` copies both, as `review_verdict` and `review_significance`.
The ledger and the CI gate check that they agree with `review.md`, and
the ledger ties the status to them:

| Status | Needs |
|---|---|
| `verified` | `APPROVE`, any grade; a sealed or frozen claim on a sealed or frozen Setup; the audit holds for the theorem that the claim names, at every trust level, and its certificates verify. Or, for a solution of a challenge, no review: a derived seal (below, "Solutions") at trust level `L1` |
| `approved` | the same, and the grade `SUBSTANTIVE` |
| `accepted` | the same, a human-reviewed specification, a human sign-off and no unverified source |

The index of the results, `results/README.md` (`status --write`), shows
the grade next to the status, the most significant first.

### Claims graded `KNOWN`

The owner's policy for approved claims:

| Grade | What happens to the pull request |
|---|---|
| `SUBSTANTIVE` | merged, then sealed with `seal-claim`: status `approved` |
| `INCREMENTAL` | merged, then sealed with `seal-claim`: status `verified` |
| `KNOWN` | by default closed without merging, after its lesson is recorded |

A claim graded `KNOWN` is sound but already in the literature or a
standard corollary, so it adds nothing to `main` that a reader needs.
What it does teach is how the candidate should have been ruled out
earlier. That lesson goes into
`agents/review_examples/negative_examples.md`, which every Researcher and
Reviewer reads, and which only the owner edits (it is in `FROZEN`).

The Reviewer drafts the entry: a review that grades `KNOWN` has a section
**Negative example** in that file's template (`agents/roles/reviewer.md`).
For such a claim, `auto-research` names no `seal-claim` command. Its next
step says that the pull request is closed without merging, and it prints
the entry, on standard error and in the pull request description. A
review without the section gets an entry built from `result.json`, whose
lesson the owner writes. The owner then:

1.  adds the entry to `negative_examples.md` and locks the frozen files
    (`freeze lock`);
2.  closes the pull request: `gh pr close <branch>`. The branch keeps the
    full review.

"By default": the owner may still merge a `KNOWN` claim, for example one
that later work builds on. `seal-claim` then seals it as below, with the
status `verified`.

### More than one candidate

`auto-research <domain> --candidates <n>` goes on after a final outcome
below `SUBSTANTIVE`: a claim approved but graded `INCREMENTAL` or `KNOWN`,
or a claim with the status `rejected`. It switches back to `main`, starts
a new `agent/` branch and runs a new Researcher there, which gets its own
pull request. The new Researcher is told which candidates came before, on
which branches, and how to read their reviews, and develops a different
one. The pipeline stops at the first claim graded `SUBSTANTIVE`, at a
claim still under review (`REVISE`), at a round that left problems or waits
for its review, and after `<n>` candidates. The default, 1, is one round, as
before.

### Sealing an approved claim

An approved claim cannot be sealed in its own pull request: that pull
request gets the strict rules (`docs/ci.md`, "Whose rules apply") and may
not change `sealed.lock`. Nor can its status be `verified` or `approved` there,
because the ledger refuses both for a draft claim. So the claim is merged
with the status `candidate`, `review_verdict` `APPROVE` and its grade in
`review_significance`, and sealed afterwards:

```bash
git switch main && git pull --ff-only
python -m loopgt seal-claim <claim> --deliver pr
```

`seal-claim`:

1.  reads `review_run` from `results/<claim>/result.json`, and refuses
    unless `review.md` and `result.json` both approve and state the same
    grade. If `result.json` does not exist, the claim's pull request is
    probably not merged yet, and `seal-claim` says so;
2.  runs `seal <domain>:<claim> --review-run <review_run>`, with every
    check of `seal`. The review run's record must be in `runs/`, so this
    happens on the machine that ran the review. Elsewhere the claim needs
    a new review round;
3.  audits the claim's theorem against the now sealed statement and
    verifies its certificates;
4.  only if they hold and the claim is not stale, sets the status by the
    grade: `approved` for `SUBSTANTIVE`, `verified` for `INCREMENTAL` or
    `KNOWN`;
5.  regenerates the index of the results, `results/README.md`, which agent
    pull requests leave alone (`docs/ci.md`);
6.  with `--deliver commit` or more, commits `sealed.lock`, `result.json`
    and the index as one commit on a `seal/` branch. That pull request
    changes a protected path, so the owner approves and merges it.

By hand, the same steps are:

```bash
python -m loopgt run --role reviewer --unit <domain>:<claim> \
  --task "Review results/<claim>"
python -m loopgt seal <domain>:<claim> --review-run <run id>
python -m loopgt audit <domain> --only <theorem>
python -m loopgt status --write   # after setting the status
```

`result.json` names the research run and the review run
(`research_run`, `review_run`), and the ledger checks that they are runs of
different roles and that a seal names the same review run.
`unverified_sources` lists the sources that the Reviewer of record could not
read in full, whoever else read them: `approved` allows them, `accepted` does
not. `sources.json` has a record of each (`docs/source_records.md`).

### A new review under the current rubric

A review written before the rubric split soundness from significance ends
with a verdict and no `SIGNIFICANCE` line. The CI gate and the ledger
refuse such a review, and `seal-claim` does not seal on it, so its claim
needs a new review. `auto-research --re-review <claim>` asks for one. Its
first round develops nothing: the Researcher writes `response.md` (the
rubric changed; the claim is unchanged), sets `research_run` to its own
run and a `rejected` status back to `candidate` and commits that as the
round's research commit, and `auto-research` has a fresh Reviewer judge the
claim under the current rubric. The round counts towards the five. If it
ends without a review, the command it prints repeats `--re-review`.

For a claim whose agent pull request is still open:

```bash
git switch main && git pull --ff-only
python -m loopgt redeliver <branch of the pull request> --bot
python -m loopgt auto-research <domain> \
  --re-review <claim> --deliver pr --bot
```

(`--bot` both times if the bot opened the pull request, neither time if
you did; `redeliver` is in `docs/agents.md`.)

The rebase brings the current rubric onto the branch; a pull request that
touches results must stay linear, so it is a rebase, not a merge. The
pipeline refuses to start unless the claim is a draft on the current
branch, its `review.md` has a verdict but no `SIGNIFICANCE` line, and the
branch contains `main`. A review that already has a grade is never
reviewed again this way: a new review comes only with a new round of
research. Afterwards the pipeline reports, as a problem, any file the round
changed in the repository other than `response.md`, `result.json`,
`summary.md`, `runs.json` and the review files of that claim.

The two new commits go to the same branch and so to the same pull request.
The new verdict counts like any other: `APPROVE` makes the pull request
complete, whatever the grade, `REVISE` asks for a later round
(`auto-research <domain>` on the same branch), and `REJECT` ends the claim.
Run it on the machine where `seal-claim` will run later, because the seal
needs the record of the new review run. With `--candidates <n>` the
pipeline may then go on with new candidates, as above.

### A revision the operator asks for

A later round follows a review that says `REVISE`. On a branch whose last
review says `APPROVE`, `auto-research` develops a new claim. If you find, for
example through a blind review (`docs/agents.md`), that an approved claim
needs changes before it is merged or sealed, ask for a revision:

```bash
python -m loopgt auto-research <domain> \
  --revise <claim> <review file> --deliver pr --bot
```

Run it on the branch of the claim's pull request. The claim must be unsealed
and must have one of its five rounds left. The review file lies in the
repository (`runs/`, `notes/`) and has the form that
`agents/roles/reviewer.md` gives a review; only its section **Required
changes** is used, which must list at least one. If the claim waits for its
review, run that first, without `--revise`.

The round is a later round like any other: the Researcher makes the changes,
answers them in `response.md`, sets `research_run` to its own run and rewrites
`summary.md`, in one research commit, and then a Reviewer reviews the claim as
usual. Its verdict counts as in any round, so a claim that was approved can
end at `REVISE`. The file you name is not committed: the Researcher's task
quotes the changes, and `response.md` quotes them for the Reviewer. Afterwards
the pipeline reports, as a problem, a `response.md` or `summary.md` that the
round did not rewrite and a `research_run` that is not the round's. If the
round changed another claim, no Reviewer starts. An interrupted revision is
continued like any interrupted round, without `--revise`.

### Who runs `seal`

Not the agent that is being judged. An agent started with `run` that seals,
unseals, attests or revokes anything changes `sealed.lock`, and the
launcher voids that run; the Claude Code hook blocks the commands up front.
`seal` and `attest` are run between runs: by `auto-setup`,
`auto-challenge` or `seal-claim`, by a script, or by a person typing one
command. That person is not reviewing anything; the conditions above do
the deciding. `unseal`, `revoke` and `migrate-seals` are the owner's alone.

### Migrating the seals

Seals made before the records of evidence existed record no imports, and a
challenge of that time lists its calibration in its JSON file and the audit
of it in its seal. `python -m loopgt migrate-seals`, which the owner runs
once, moves them to the current form, schema 2 of `sealed.lock`:

*   every such challenge, sealed or a draft, gets its
    `<question>/calibration.json` with its targets as they were, and its JSON
    file is written again without them; the seal of a sealed one keeps its
    content but `Calibration.lean`, and a record of origin `migrate` takes
    over the audit, with the review that the seal named;
*   every seal gets its `imports`, and every seal of a solution its
    `relies_on`; `sealed_at`, `review` and `derived` never change, so the
    site keeps every seal's day and commit;
*   it compares, for every seal, the files it imports with the commit that
    its review run started from, if the trusted revision reaches that
    commit, and refuses if one differs, unless the unit is named with
    `--accept <unit>`. What cannot be compared is listed. The trusted
    revision is `origin/main`, or the one that `--ref` names; the command
    stops if it names no commit here, so fetch it first.

It refuses, and changes nothing, unless `freeze check` passes and the
record of the review run of every seal is published, as the gate reads
it. `--check` computes and reports, and changes nothing; run it first, and
put its report in the description of the pull request. Run again, the command
changes nothing. Then `python -m loopgt status --write`, and commit
`sealed.lock`, the challenges' files and the index together. CI accepts the
change of a seal that records no imports only if it is exactly the
migration of its base (`docs/ci.md`, "Result review"). The command, and the
legacy layout, go once every seal is migrated.

## From `agent` to `human`

When an `agent`-level result looks worth keeping:

1.  A human reviews the Setup against the source, using
    `domains/<domain>/setup_review.md` and the agent's review.
2.  If nothing needs to change: add the unit's files to `FROZEN` and run
    `python -m loopgt freeze lock`. The level becomes `human`.
    The proofs stay valid because the files did not change.
3.  If something must change: `python -m loopgt unseal <unit>`,
    correct the files, then freeze them. Every proof that relied on the old
    files must be audited again, and some will fail. That is the point.
    `unseal` names the seals that import the unit's files: in the same
    change, lower or seal again each one that the correction leaves stale
    (above, "Stale seals").

## What autonomous mode does not give you

*   **Faithfulness.** An agent approved the Setup. Agents share blind
    spots, and two agents can agree on the same misreading of a paper. Use
    different models for the two roles, and treat `agent`-level results as
    leads.
*   **Significance.** The Reviewer grades it, and the grade limits the
    status. Whether a result matters is, in the end, judged by a person.
*   **A reason to skip the human review for anything you publish.** The
    ledger enforces this: `accepted` needs `human`.

One human action remains even in autonomous mode: locking the verification
layer once after cloning (`python -m loopgt freeze lock`). That
is not a review of any mathematics. It pins the checker itself.
