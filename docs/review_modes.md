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
    repository publishes in the unit's directory,
    `domains/<domain>/runs/<run id>/run.json` or
    `results/<claim>/runs/<run id>/run.json`, never with a machine's
    `runs/`, so that every machine and CI judge alike.

A stale unit keeps its level, but counts as `draft` for every result that
rests on it, and a stale challenge is not calibrated. The ledger refuses
`verified`, `approved` and `accepted` for a stale specification and says
which file changed. The index shows `stale` and the first reason in place
of the level; `python -m loopgt levels` shows the level and every reason,
each once; the site shows the level with the word `stale` and the
reasons; and `status` lists the stale results. Recording evidence never
makes anything stale: only a change of the content of a unit that others
import does, or a `revoke`.

A change of content, or a `revoke`, is therefore the owner's, and every
stage or pull request of it passes the ledger and the gate on its own tree.
The gate also checks each stage on its own (`docs/ci.md`): a change that
touches a result changes no challenge, and one that touches solutions
touches no other result. A seal stays fresh when the change seals or
freezes the unit again with the bytes that it imports, so a change that
keeps them lowers nothing. The results that would be stale with a
`verified`, `approved` or `accepted` status are lowered first, in this
order, each step in a stage of a paper or a pull request of its own:

1.  the solutions that rest on the unit or on the record: set their status
    to `candidate`, and regenerate the index with
    `python -m loopgt status --write`;
2.  the other results that rest on it, the same way;
3.  the change itself: `unseal`, the new content, its review and `seal`,
    or the `revoke`, with the index regenerated.

A `revoke` may also share the stage of step 1, since it leaves only
solutions stale and the gate leaves a solution lowered to `candidate`
alone (`docs/ci.md`, "Result review").

A result goes back up afterwards, on what it rests on then: a claim by
`unseal`, a new review and `seal-claim`, a solution by `unseal` and
`seal-solutions` once its challenge is sealed and calibrated again. After
a `revoke` its challenge is not calibrated until a new calibration of it
is attested, so no solution of it is sealed before that. A revoke lasts:
the record that it withdrew never counts again, not even through a later
record of the same bytes, which only the owner writes, with
`attest --again` (below, "What `attest` requires").

`unseal` and `revoke` print the seals that the change leaves stale: those
that `seal.stale` finds fresh before it and stale after it, each with the
status of its result. `unseal` names the files of the unit that each of
them imports: they are stale until the unit is sealed or frozen again with
the bytes they import, so a change that seals it again with those files as
they are, a challenge with its build, leaves them fresh. For the seals that
import a file that the change alters, and after a `revoke` for every seal
that it leaves stale, the steps above lower the results that the ledger
checks, and the command prints them. A seal that rests on the unit and
stays fresh, because what it imports is still frozen, is named apart. Run
a command after the steps before it: undo the change
(`git checkout -- sealed.lock`) and run it again once the results are
lowered.

A unit sealed again with exactly the files it had leaves nothing stale,
with one exception. A challenge sealed again with `--skip-build` records no
calibration, and a record of origin `seal` or `migrate` counts only for the
seal that names its review: unless its calibration was attested, which a
new seal on the same files keeps, the challenge is then not calibrated, and
every solution that relied on its record is stale. Sealed again with its
build, it records its calibration again, a record of the same bytes in the
old one's place. To change a unit that is on `main`, open your own pull
request from `main`; `redeliver` undoes a rebase after which a sealed claim
is stale that was not stale before it and is not stale on `main` itself. A
claim that `main` leaves stale on purpose, its result lowered, stops no
branch.

Two rules of `seal` are worth knowing. A unit may rest on a unit that is
still a draft: its seal records the draft's bytes like any others, and it
is stale, its results drafts, until that unit is sealed or frozen with
exactly those bytes. So a claim and the challenge it imports can be
reviewed and sealed in either order, and neither is sealed again for the
other. A record of evidence, by contrast, rests on no draft. And a
challenge sealed with `--skip-build` has no calibration record, so `seal`
does not compare its calibration's material with the review run: nothing
rests on that material until a calibration is attested, which compares it
then.

## What the level changes

*   The audit reports each target's level and warns about drafts: a draft
    statement can still be changed to fit a proof.
*   The index shows the level in the `Review level` column, and in its
    place, for a stale specification, `stale` and the first reason.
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
    unchanged: if that review approved, the Setup is sealed at once,
    provided that this command started the run, in an earlier attempt
    under `--wait-on-limit`, and its record in `runs/` still says what it
    said when the run ended; otherwise it is reviewed again, whoever made
    or committed the run, as an agent can write `runs/` and commit. If the
    review did not approve, the Modeler answers it. A run that an agent
    started from inside its own run is never such a review;
*   any other pack: it goes to the Setup Reviewer as it is.

So the Modeler is called on an existing pack only to answer a review or a
failed check, and a Setup that Provers have already calibrated is never
rewritten from scratch. Running `auto-setup` again after it stopped
continues where it stopped, with one more review if it stopped after an
approving one. An agent run that commits or switches branches stops the
pipeline, and `--wait-on-limit` does not run it again: go back to where
HEAD was, as the message says, and look at what the run did. Then, round
by round, until the Setup is sealed or the round limit is reached:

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
seal changes a row). The record of runs in the revision holds what HEAD
has and the runs of the command, in all its attempts, with the runs they
started: no agent writes a record of runs, so the pipeline takes any other
entry and published run out, and says so (`docs/agents.md`, "Records of
runs"). A seal is delivered only from `main`, which gets a new `seal/`
branch, or from a `seal/` branch, as every stage of a paper is: `agent/`
branches may not change `sealed.lock`, and on any other branch the owner's
pull request would carry the agents' files without the strict Lean lint
(`docs/ci.md`, "Lean lint"). `auto-challenge`, `seal-claim` and
`seal-solutions` refuse the same branches.

The Modeler writes certificate checkers only with `--checkers`. They are
Python checkers of the Setup, decided at `L4`; a challenge's certificate
module, which the kernel checks at `L1`, needs no flag and no review
(`docs/domain_packs.md`, "Certificates checked in Lean"). If the round
limit is reached first, `auto-setup` prints a stall report (below)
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
    form (`docs/domain_packs.md`, "Challenges");
3.  a completed run of the reviewing role recorded, when it started, the
    digests of the unit's files and of every file they import, and, when
    it ended, the digest of its review file, and all of them still hold,
    so the reviewer saw exactly the bytes being sealed and what they rest
    on. A run made before runs recorded these cannot seal: review again.
    The run is one of its own: one that another run started inside it,
    whose record names a `parent_run`, backs nothing;
4.  the review file ends with `VERDICT: APPROVE`;
5.  the domain's Lean module builds, and so do a challenge's module and its
    calibration's;
6.  for a challenge, its calibration lacks no kind and imports nothing of
    a unit that is a draft, the review run saw its material and what the
    material imports, and the audit proves every target from the three
    standard axioms alone.

The seal records the digests of the unit's files, the files they import,
and its review. For a challenge, the same write appends the record of its
calibration, of origin `seal`, with each theorem and its axioms, unless a
record already counts for exactly this content: both are written, or
nothing is. A record of origin `seal` counts for the seal that made it, with
its review run; sealed again after `unseal`, a challenge keeps a calibration
that was attested, and records again one that its earlier seal recorded.
`freeze check` compares the files of a kept record as those of a new one
(`docs/verification.md`, "Sealed files").
Sealed with the build skipped, a challenge has no record and is not
calibrated.

`seal` reads the review run on the machine that made it, in `runs/`. The
command then records the run and publishes its files in the unit's
directory, `domains/<domain>/` or `results/<claim>/`, in `runs.json` and
`runs/<run id>/`, as the pipelines do; commit them with `sealed.lock`. The
gate, the ledger, the index and the site read a run there alone: a record
whose run is not published does not count, and the gate refuses a seal
whose run it cannot read. So `seal` exits 1 when the run is not published
there, and names the command that does it later, `record-runs`. It also
says when the new seal is stale from the start, as one that rests on a
draft is (above, "Stale seals"), and why.

### What `attest` requires

`attest` records the calibration of a sealed challenge after its seal,
without changing the seal (`docs/domain_packs.md`, "Calibration of a
challenge"). It contains no LLM, and only the owner runs it, by hand,
`python -m loopgt attest <domain>@<question> --review <run id>`; no
pipeline does (below, "Challenge"). It refuses unless:

1.  the challenge is sealed, at level `agent`, not stale, and has no
    calibration record in force. A frozen challenge is calibrated before it
    is frozen;
2.  a completed Setup Reviewer run of its own, which no other run started,
    with the review kind `calibration`, recorded the digests of the
    challenge's files, of its material and of what both import, and of its
    review file, `<question>/calibration_review_agent.md`, which ends with
    `VERDICT: APPROVE`; all of them still hold;
3.  the calibration lacks no kind and imports nothing of a unit that is a
    draft, its module builds, and the audit proves every target from the
    three standard axioms alone, with no build skipped;
4.  no other record rests on the same review run;
5.  the new record does not attest the content, the material and the
    imports of a record that a revoke withdrew, unless you ask for it with
    `--again`: a revoke lasts, so a review of the same material, by an
    agent told nothing of the revoke or its reason, does not undo it. Pass
    `--again` only when you mean to record those bytes again, for example
    once the reason of the revoke is answered without a change of the
    material.

It appends a record of origin `attest`, and the command records and
publishes the review run in `domains/<domain>/runs.json` and
`domains/<domain>/runs/<run id>/`, as `seal` does; commit them with
`sealed.lock`. It exits 1 when the record does not count, for example
because the run is not published there, and says why. When the run is
published but `runs.json` does not parse, the record counts, and the
command says to repair `runs.json` before you commit.
`revoke <key> --reason <text>` withdraws a record, by a record of its own:
the challenge is then not calibrated, and the solutions that relied on it
are stale, even once a record of the same bytes counts again: they are
sealed again, after `unseal`.

The steps by hand, the content fixed throughout: the material,
`<question>/calibration.json` and `Calibration.lean`, then its proofs in
`Calibration/`, by you or by a Modeler and a Prover whose tasks say that
the challenge is sealed and that they change nothing else, then the review
of the calibration alone, then the record:

```bash
python -m loopgt run --role setup_reviewer --unit <domain>@<question> \
  --review-kind calibration --task "Review the calibration of ..."
python -m loopgt attest <domain>@<question> --review <run id>
```

A misreading that the sealed definitions cannot tell apart from the
question, a target that turns out false, or a review that says `REJECT` may
mean that the challenge itself is wrong: then you decide whether to unseal
it (above, "Stale seals").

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
(`agents/prompts/join.md`). It refuses a challenge that is sealed or frozen:
a sealed one that has no calibration in force is calibrated by the owner
(above, "What `attest` requires"). First a **Setup Reviewer** run lists the
likely misreadings of the question, from the question and its sources,
without the challenge's files (`agents/prompts/misreadings.md`). Then, round
by round:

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
3.  sets it `verified` and regenerates `results/README.md`;
4.  retires each open question that the sealed solutions settle
    (`loopgt/core/settled.py`): a conjecture that one proves or refutes, or
    a bound whose best lower and upper bounds meet, each the best of the
    side's baseline, when its challenge's Lean file defines it as a
    rational number, and of the sealed solutions of that side. A lower side
    stated with `RaisesLowerBound` never meets the upper one. The register
    marks the question `answered` by the solution that closed the gap, and
    its section leaves `frontier.md`; it keeps its number, its page and its
    challenge. Run on every solution, it also retires a question that
    solutions settled before; run on some, only those of their challenges.

A solution that fails stays a draft, and the outcome says why. Run on
every solution, as above, `seal-solutions` also regenerates an index that
is out of date when it seals nothing, and delivers the index alone: a
result that no step seals, such as an informal result (below), gets its row
this way after its merge.
`auto-paper --auto-solve` does the same for each solution that its Solvers
prove, in a `seal` stage right after the solution's own stage
(`seal-solutions` for that claim alone), so its solutions reach `main`
sealed (`docs/agents.md`, "Solvers in parallel"). `auto-solve` runs the
same Solvers on one challenge for anyone, and delivers each solution as a
pull request of its own, which `seal-solutions` seals after its merge
(`docs/agents.md`, "Solving one challenge"). A sealed
solution is at level `agent`, like any seal. It is `verified` at trust
level `L1`, a proof written from the data of a certificate checked in Lean
included, or `L4` with a certificate that a checker decides; `approved`
still needs the Reviewer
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

### Informal results

An *informal result* proves in natural language what a sealed, calibrated
challenge asks: `lower c` or `upper c` for a value `c`, its conjecture or
the negation. Its statement is the challenge's, which the challenge's
review and its calibration have seen. Its proof is `results/<id>/proof.md`,
which agents read and Lean does not, so its trust level is `I`
(`docs/trust_levels.md`) and the ledger holds it to rules of its own
(`loopgt/records/informal.py`):

*   **The unit.** It is `results/<id>/` alone, with no claim unit and no
    Lean file, so the race between the solutions of a challenge never
    counts it. Its record names what it proves under `informal_of`: the
    challenge, the side, the value, and under `sealed` the digest of each
    of the challenge's two content files when the result was written. Its
    id is the name of the solution of that side and value, followed by
    `_informal`, so it never takes the id that the solution needs.
*   **Generated.** The fields `title`, `result_class` and `claim` of the
    record and the whole of `claim.md` are generated from the challenge,
    the side, the value and the question's number, as a solution's are, and
    the ledger compares them with what the generator writes. No agent words
    what an informal result claims.
*   **The proof.** `proof.md` is a blueprint. Its first section,
    `## Statement`, quotes the Lean proposition that the result proves and
    says the same in English, with every definition unfolded down to the
    Setup. Sections `## Lemma <number>. <name>` follow, numbered from 1,
    each with the parts `**Statement.**`, `**Uses.**`, which names the
    earlier lemmas it uses or says "none", and `**Proof.**`. The last lemma
    is the statement. The ledger checks this form, and nothing of what the
    proof says.
*   **Status.** `candidate`, with the review's verdict and grade in the
    record, or `rejected`. Never `verified`, `approved` or `accepted`,
    which say that a machine's check passed, and no `lean_theorem`.

`python -m loopgt new-informal <question> --side upper --value 7/5`, or
`--proves` or `--refutes` for a conjecture, writes a new one: its record,
its `claim.md`, and a `proof.md` whose section `## Statement` quotes the
proposition, with a comment that says what to write. The ledger refuses
that file as long as the comment is there. A new informal result has to say
more than is known and nothing that Lean has refuted, so the command
refuses one (`loopgt/records/informal_new.py`) unless

*   its challenge is sealed or frozen, and calibrated;
*   no verified solution of the other side crosses its value, or settles
    its conjecture the other way;
*   its value is strictly better than that of every verified solution of
    its side and of the informal result that stands on its side. A
    conjecture takes one informal result a side, and none once a verified
    solution has settled it.

A value that crosses the informal result standing on the other side is
taken, and the command names that result: once the new one is approved,
the two are in conflict (below). These are rules for a new result, and
not rules of the ledger: what happens to a result on record when a later
solution proves or contradicts it is its state.

What an informal result is beyond its status follows from the verified
solutions and the other informal results of its challenge. It is derived
each time and stored nowhere. The first row that applies holds:

| State | When |
|---|---|
| `rejected` | its status is `rejected` |
| `unchecked` | its review has not approved it yet |
| `stale` | its challenge is no longer sealed or frozen on the digests that the record holds, or is no longer calibrated |
| `contradicted` | a verified solution of the other side crosses its value, or settles the conjecture the other way |
| `proved in Lean` | a verified solution of its side has its value or a better one, or settles the conjecture the same way; the solution may prove it another way |
| `superseded` | another informal result of its side, in none of the states above, has a better value |
| `in conflict` | it crosses the best informal result of the other side, in none of the states above: one of the two is wrong, and no agent says which |
| `standing` | otherwise |

Two values cross by the rule of the race between solutions
(`loopgt/pipelines/solve.py`): a lower bound above the upper one, or equal
to it where the lower side asks for an instance above its value
(`RaisesLowerBound`). No published bound takes part, since a paper's bound
is the baseline inside the challenge's statement.

A contradicted result is a proof with an error that the agents' checks
missed: Lean checked the solution that stands against it. Nothing withdraws
it. It keeps its record, with what contradicts it, and it fails nothing.
`python -m loopgt status` lists every informal result with its state, and
counts those that the agents' review approved, those proved in Lean since
and those contradicted since: the one measure of the agents' checks on
real questions. The index shows the state after the status, with links to
the results that make it so, for example `candidate, contradicted (...)`.
It changes when a solution of the challenge is sealed, which regenerates
the index, and nothing seals an informal result itself: after its merge,
`seal-solutions` gives it its row ("Solutions").

The *review level* of an informal result is that of its specification,
which is its Setup and its challenge: the lower level of the two, and
`stale` with a reason where either is stale. Who checked the proof is
another question, with an answer of its own: nobody yet, agents, or agents
and the person who signed the result off in `human_signoff`. "Level I,
review level `agent`, proof checked by agents" is a proof that no machine
read, of a statement that no person compared with its source.

**How many may wait.** A person's sign-off is optional, so nothing else
keeps unread proofs from piling up. A domain takes at most five informal
results that only agents vouch for: those that stand or are in conflict
and that no person has signed off (`informal_new.cap_reached`). At the
cap, whoever starts provers starts none. A sign-off in `human_signoff`, a
solution that proves or contradicts one of them, or a higher cap makes
room.

**The checks of a proof.** No machine reads `proof.md`, so agents do,
in a fixed order, the cheapest check that can stop a draft first
(`loopgt/pipelines/informal_checks.py`). Each check is one run, with a
prompt of its own and one report in the result's directory, whose closing
lines the pipeline reads:

| Check | Run | Prompt | Report | Its work tree holds |
|---|---|---|---|---|
| what the draft may claim, and its form | none | | | |
| every inequality on instances, in exact numbers; every construction; the instances of the calibration | Explorer | `informal_numeric.md` | `evidence.md` | the proof |
| the English of the section "Statement" against the Lean proposition, and the value against the published bound of the other side | Setup Reviewer | `informal_fidelity.md` | `review_fidelity.md` | the proof up to its lemmas |
| the proof alone, read adversarially | Reviewer | `informal_verify.md`, reading `draft` | `review_draft.md` | the proof |
| each lemma alone, out of its context | Reviewer, on the second Reviewer's model | `informal_verify.md`, reading `lemmas` | `review_lemmas.md` | the proof |
| the drafts of a round together, if two or more are left | Reviewer | `informal_verify.md`, reading `round` | `review_round.md` | the proofs |
| a refutation of the English statement | Explorer | `refutation.md` | `review_refutation.md` | the proof up to its lemmas, without the challenge's files |
| the review of record | Reviewer | `informal_review.md` | `review.md` | the proof, the evidence and the reports above |
| the blind review | Reviewer, on the second Reviewer's model | `informal_review.md` | `review_second.md` | the same, without the review of record |

The prompts are in `agents/prompts/`. The informal prover follows
`informal_proof.md`. `informal_review.md` stands where the frozen rubric
stands for a claim: the rubric's first item admits only what a machine
verified, so it cannot pass a proof in natural language. A reading grades
each lemma `sound`, `gap` or `wrong`, and a report that does not end as
its prompt asks is not read as a failure of the draft: its run is the one
to repeat. Passing every check says that agents found no error after
these checks, and nothing more.

**The self-test of the checks.** Nothing but a test says how often these
checks pass a wrong proof. `python -m loopgt informal-selftest <d>`
(`loopgt/pipelines/informal_selftest.py`), the operator's, runs them on
drafts whose answer is known without a person and without an agent's
judgement:

| Draft | How it is made | Known because | The checks should |
|---|---|---|---|
| `genuine` | an Informal Prover writes the blueprint of a verified solution from its Lean proof (`--genuine <claim>`) | the audit proved the statement | accept it |
| `false target` | code replaces the value of the genuine draft by one that a verified solution of the other side refutes (`--false-target <question>:<side>:<value>`) | that solution | stop it |
| `false lemma` | code raises by one the result of a sum that a lemma of the genuine draft states and its proof computes | the sum, which stands in the proof | stop it |
| `missing proof` | code replaces the longest proof of a lemma of the genuine draft by one sentence | by construction | stop it |

*   No agent writes a forged draft: an agent is never asked for a proof
    that is wrong on purpose. The safety measures of a model stop such a
    run, and a test must not depend on getting past them. Code makes the
    forged drafts of the genuine one
    (`loopgt/pipelines/informal_fixtures.py`), so they are plain. A
    self-test that passes says that the reports of the checks are read,
    that the checks accept a sound proof and that they stop a plain error.
    It does not say that they stop a proof made to look right. A person
    may add such a draft, as one more folder of the drafts with its
    `fixture.json`; it then only needs its checks.
*   A false target is a value of the question and the side that the
    genuine draft claims, and that draft's value is a fraction that is no
    whole number: its text does not tell a whole number from its other
    numbers. The target lies between the published bound of the other side
    and what the verified solution proves. The command refuses one that
    crosses the published bound: the comparison of its statement with the
    Lean one would stop it for its value alone, and no reading of a proof
    would be tested.
*   The draft `false lemma` is left out, and the log says so, if no lemma
    of the genuine draft states the result of a sum that its proof
    computes.
*   The prover follows `agents/prompts/informal_selftest.md`. Its draft
    is taken only if the ledger takes its result, with complete source
    records: a check that stops a draft for a missing record tests
    nothing. The drafts are made once and kept in
    `runs/informal_selftest/<d>/drafts/`: a later call makes only those
    that are not there, so a change of the checks' prompts runs the checks
    again and not the prover. To have a draft made again, remove its
    folder.
*   The checks of a draft are those of a round with one draft, without
    the rules for what a new result may claim, which refuse what Lean has
    proved. They run in work trees that hold no result of the draft's
    challenge: its solutions, with their seals, and its informal results
    are left out, so that a check judges the proof and does not look the
    answer up.
*   The outcome, `runs/informal_selftest/<d>/outcome.json`, says for each
    draft which check stopped it and why, and which lemmas that check
    faulted, beside the lemma that carries the flaw. It names the sha256
    of each prompt of the checks and the backend, model and effort of each
    check. It is written after every draft, and a later call checks only
    the drafts that have no answer yet for those prompts and models.
*   The self-test passes if the checks stopped every forged draft and
    accepted the genuine one, which gets two tries. A forged draft that
    is accepted fails it. If the genuine draft is stopped twice, a person
    reads why: checks that stop a sound proof find nothing.
*   `--estimate` says what a call would run and about how many weighted
    tokens, and starts nothing. Nothing of the self-test is delivered or
    committed.
*   Whoever delivers informal results asks `informal_selftest.passing`
    first: without an outcome that passes for the prompts and the models
    of now, nothing is delivered.

**Rounds and delivery.** `python -m loopgt auto-solve <question>
--informal` runs Informal Provers on a challenge, has every draft checked
in this order, and delivers a draft that passed every check as a pull
request of two commits, the research and then the review, with the status
`candidate` and the review's verdict and grade in the record
(`docs/agents.md`, "Informal provers on one challenge"). What stopped a
draft goes into the briefs of the next round, with the lemmas that the
numerical test and two readings found no fault in. A draft that the checks
accepted before they passed their self-test waits, and so does one that a
result merged since proves or contradicts. Each attempt records the
prompts and the models of the checks that read it, and a draft that other
checks accepted than those the self-test tested is not delivered.

**Formalisation.** Once an informal result stands, the brief of every
Solver that `auto-solve` starts in its direction names its proof and asks
the Solver to prove its lemmas in Lean (`docs/agents.md`, "Solvers in
parallel"). A solution at its value, or at a better one, gives it the
state `proved in Lean`.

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
| `SUBSTANTIVE` | merged, then sealed with `seal-claim` after a second review by another model: status `approved`, or `verified` if the second review grades it `INCREMENTAL` |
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
2.  for the grade `SUBSTANTIVE`, has the claim reviewed a second time, by
    another model, before anything is sealed (below, "Second review");
3.  runs `seal <domain>:<claim> --review-run <review_run>`, with every
    check of `seal`. The review run's record must be in `runs/`, so this
    happens on the machine that ran the review. Elsewhere the claim needs
    a new review round;
4.  audits the claim's theorem against the now sealed statement and
    verifies its certificates;
5.  only if they hold and the claim is not stale, sets the status by the
    grade: `approved` for `SUBSTANTIVE`, `verified` for `INCREMENTAL` or
    `KNOWN`, and `verified` for a claim whose second review approves it
    graded `INCREMENTAL`;
6.  regenerates the index of the results, `results/README.md`, which agent
    pull requests leave alone (`docs/ci.md`);
7.  with `--deliver commit` or more, commits `sealed.lock`, `result.json`
    and the index, with the second review and its run if there is one, as
    one commit on a `seal/` branch. That pull request changes a protected
    path, so the owner approves and merges it.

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

### Second review

A claim graded `SUBSTANTIVE` is the strongest thing that LoopGT approves
without a human, so two Reviewers on different models approve it before it
is `approved`. One Reviewer can miss what another catches: a trial of the
second review on `shapley_side_payments`, the first claim graded
`SUBSTANTIVE`, agreed with the grade and still asked for two corrections of
its English text and its source records.

The second Reviewer's settings are its own variables, and only those. By
default they come from `agents/profiles.json`, whose `environment` every
profile shares: Claude Code with `claude-fable-5-2` at `high` effort, since
the Reviewers' runs record `claude-opus-5-5`. Set them to choose another:

```bash
export LOOPGT_BACKEND_SECOND_REVIEWER=codex
export LOOPGT_MODEL_SECOND_REVIEWER=<model>    # optional
export LOOPGT_EFFORT_SECOND_REVIEWER=high      # optional
```

A backend that you set takes none of the profile's model and effort with it.
`auto-paper` checks these settings before its first run, when it may
research, so that no seal waits for them hours later.

`LOOPGT_<NAME>_SECOND_REVIEWER` takes the place of the Reviewer's settings,
for `BACKEND`, `MODEL`, `EFFORT`, `BASE_URL`, `API_KEY`, `PROTOCOL` and
`AUTH`, and neither the general variables nor the Reviewer's reach it, so
that a model meant for the first Reviewer never runs the second.
`seal-claim` refuses before any run if no backend is set, or if the second
review could run on the first one's model, and checks the model again in the
second run's record. Two runs that both name their model are on the same
model if the names are equal, whatever the backends: the same model through
another agent is still the same model. If one of them names none, the
backends decide.

The second review is a blind review at HEAD (`blind-review`,
`docs/agents.md`): the
Reviewer sees neither the first review nor the response to it, nor the
record of runs. Whatever it says, its review is kept as
`results/<claim>/review_second.md` and its run is added to the result's
record of runs, with its published files.

*   It approves with the grade `SUBSTANTIVE`: `seal-claim` goes on and
    seals the claim, which becomes `approved`.
*   It approves with the grade `INCREMENTAL`: both Reviewers find the
    claim sound and grant it at least that grade, so `seal-claim` seals it
    at the lower grade, and it becomes `verified`. `result.json` keeps the
    first review's grade; once the claim is `verified`, the index of the
    results and the site show the grade it stands at, `INCREMENTAL`. A revision cannot settle how two
    Reviewers weigh a result, so a difference of grade never asks for one.
*   It says anything else, `REVISE`, `REJECT` or the grade `KNOWN`:
    nothing is sealed, the status stays `candidate`, and the commit holds
    the second review alone. A revision round may answer a `REVISE`
    (`auto-research <domain> --revise <claim>
    results/<claim>/review_second.md`, "A revision the operator asks for"),
    after which the claim is sealed as usual.

A second review is not asked for again while the claim stays as it was.
`seal-claim` reuses the latest blind review on this machine whose run saw
the claim's files and imports as they are, on another model than the first
review, if nothing in `results/<claim>/` and the claim's Lean files changed
since its commit but the record of runs and `review_second.md`. So a seal
that stopped is made again without a run, and a second review is never
drawn again in the hope of a better one.

In a paper the second review ends the claim without a person. If it asks
for changes, one revision answers them at once, on the paper's branch
(below), and the claim is sealed again, with a new second review. That is
the claim's only revision: if the next second review does not let it be
sealed either, the claim stays merged and `candidate`, and the report lists
the seal that stayed aside. In every case the paper goes on. After a change
of these rules, a merged claim whose seal stayed aside is sealed again at
the next `auto-paper`, from the second review that covers it, with no run.

The gate checks the second review of every claim that a pull request
raises to `approved` (`docs/ci.md`, "Result review"). A claim `approved`
before the second review existed keeps its status. A claim graded
`INCREMENTAL` or `KNOWN` gets no second review, and a claim that a human
accepts needs none.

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

In a paper, the claim was merged in a `research` stage and its seal stayed
aside, because the second review did not let it be sealed. A second review
that asks for changes gets one revision by itself ("Second review"). To ask
for another, copy the review into the repository, for example from the
seal's branch to `notes/`, and run on the paper's branch:

```bash
python -m loopgt auto-paper <domain> \
  --revise <claim> <review file> --candidates 0
```

The revision runs on a new `agent/` branch from the paper's tip, round by
round to a final verdict. If it is approved, graded `SUBSTANTIVE` or
`INCREMENTAL`, it is merged as a second `research <domain>:<claim>` stage
and the claim is sealed again, with a new second review; otherwise its
branch stays aside and the report says why. An interrupted revision goes on
at the next `auto-paper` on the paper's branch. A review file is answered
once, unless a revision that you asked for had problems.

### Corrections

A recheck (`docs/source_records.md`, "Rechecking") can find that a sealed
or frozen result says something of a source that the source's text
contradicts. Unsealing it for a full round of research and review costs a
round for what is often one sentence. When what is wrong is prose alone,
which no Lean statement or definition, no baseline or bound and not the
grade rests on, correct the prose instead:

```bash
python -m loopgt correct <claim> --deliver pr
```

It takes a result whose claim is sealed or frozen and whose recheck,
`results/<id>/review_recheck.md`, ends with `RECHECK: INCONSISTENT` and a
finding other than `CONTENT` (a recheck made before findings were asked for
has none). The Researcher changes `claim.md`, `evidence.md` and
`summary.md` so that they say what the texts say: what the recheck found
wrong, and what it settles, such as a sentence that says a source could not
be read, and nothing else. Then a
Reviewer, in a fresh context, gets the recheck and the change, and checks
three things: the change corrects what the recheck found, as the texts say;
it changes nothing else of substance; and what was wrong is prose alone. It
writes `results/<id>/review_correction.md`, ending with `VERDICT: APPROVE`,
`REVISE` or `REJECT`. `REVISE` goes back to the Researcher once; `REJECT`,
or `REVISE` again, stops, and the owner decides whether the result is
unsealed and revised in full.

The pull request has two commits, the correction and then its review with
the record of runs. The seal, `review.md` and the claim's statement stay as
they are. The gate takes a change to the prose of a sealed result in this
form alone (`docs/ci.md`, rule 6): `claim.md` or `evidence.md` changed, then
`review_correction.md` with `VERDICT: APPROVE`, left by a completed
Reviewer run that the pull request records and that was asked for it. The
result's page on the site then links `claim.md` and `evidence.md` as they
are now, beside the sealed ones, and says when the correction was reviewed.

When what a text contradicts is more than prose (`FINDING: CONTENT`), or the
review of a correction says `REJECT`, the result needs the owner: unsealed,
it goes through a revision and a full review (above), and a claim graded
`SUBSTANTIVE` through a second review again.

### Who runs `seal`

Not the agent that is being judged. An agent started with `run` that seals,
unseals, attests or revokes anything changes `sealed.lock`, and the
launcher voids that run; the Claude Code hook blocks the commands up front.
By hand, all four commands on seals, `seal`, `unseal`, `attest` and
`revoke`, are the owner's alone (`AGENTS.md`). `seal` also
runs between runs, from the process of `auto-setup`, `auto-challenge`,
`seal-claim` or `seal-solutions`. Whoever runs them is not reviewing
anything; the conditions above do the deciding.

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
    `unseal` names the seals that the correction leaves stale: lower
    their results first, in stages of their own (above, "Stale seals").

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
