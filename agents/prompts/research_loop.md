# Research loop (Researcher = main session)

Start only after the domain's calibration task is done and its Setup is frozen
or sealed (`python -m loopgt levels`). `<d>` is the domain name.

A claim goes through review rounds, at most five. One round is: the
research (step 3, or its revision), a commit, a fresh review (step 4), a
commit. All rounds of a claim stay on one branch and in one pull request
(`AGENTS.md`, Git).

A round is *unattended* if `auto-research` started it; your task then says
so. In an unattended round your part ends with the research commit: skip
step 4, start no Reviewer and write no review file (`review.md`,
`review_*.md`). When your run has ended, `auto-research` starts a refuter,
which tries to refute the claim from `claim.md` alone
(`agents/prompts/refutation.md`), and then the Reviewer, records the review
and makes the review commit. So state in `claim.md` every hypothesis that the
claim needs. In an interactive session you do step 4 yourself.

## 0. Orient

*   Read `AGENTS.md`, `agents/review_examples/negative_examples.md`,
    `agents/review_examples/positive_examples.md`, the domain's frozen Setup
    and Statements, the latest Explorer report, and
    `domains/<d>/frontier.md`, if the domain has one: the open questions on
    its model, with the best known bounds. Agents wrote that file and nobody
    reviewed it. Do not change it: only a survey writes it
    (`agents/prompts/survey.md`), and the gate fails a claim's pull request
    that does.
*   If this branch already holds a claim whose `review.md` ends with
    `VERDICT: REVISE`, this session is that claim's next round: go to
    "Later rounds" in step 4.
*   If the task asks for a new review of a claim under the current rubric,
    go to "New review under the current rubric" in step 4.
*   If the task asks for a revision of a claim by the required changes of a
    review that it quotes, go to "A revision the operator asked for" in
    step 4, whatever the claim's own last review says.
*   If the task names candidates that this session already took to a
    final outcome on other branches, read their reviews first
    (`git show <branch>:results/<id>/review.md`) and develop a different
    candidate in step 2, not a restatement of one of them. If it names
    runs that found no claim, read their reasons in `notes/` as well, and
    do not propose again a candidate they dropped.
*   Keep a checkpoint file `notes/checkpoint_<topic>.md` (current candidate,
    round, open lemmas, last audit output) so you can resume after context
    compaction.

## 1. Literature

If the domain has a `frontier.md`, start from it: the questions it lists, the
bounds and their citations. They are leads, not baselines. Check a bound you
rely on in the source it cites, and search for anything newer than the file.
The file lists the questions in the order of how much an answer would matter,
as its survey judged it; nobody reviewed that order, so weigh it with your
own judgement.

Search for the source's follow-ups and for the strongest known result on the
question you target. Write `notes/literature_<topic>.md` with exact
citations. The baseline for "better" is the strongest result found, not the
source paper. Do this before investing in proofs: a result that the
literature already contains is the most expensive kind of failure.

Getting the text of a source:

*   Try open versions first: arXiv, the authors' pages, working-paper
    series (SSRN, RePEc, the institution's own series), theses, and slides.
*   Read the PDFs a human left in `notes/sources/`.
*   A source you still cannot read is recorded and does not stop you: add
    its exact citation to `unverified_sources` in `result.json`, say in
    `claim.md` what about the claim is unknown because of it, and go on.
    Do not wait for a human to fetch it.
*   Note for each source, while you have it open, what its record needs
    (step 3): authors, title, venue, year, DOI or arXiv id, a link, an open
    copy if there is one, and how far you read it. Commit no PDF.

## 2. Candidates (exactly three)

Prefer candidates on a question that `domains/<d>/frontier.md` lists. For a
candidate on another question, say why that question comes first.

For each candidate write, in `notes/candidates_<topic>.md`:

*   the formal target, as an instance of a Core predicate where possible.
    A claim about a worst case over a family, such as the price of anarchy
    of a class of games, states it with `Exceeds`, `ExceedsInLimit` or
    `NeverExceeds`. Beside `Holds`, `Bounded`, `Weaker`, `StrictlyWeaker`,
    `NeverExceeds` or `LowersUpperBound`, which hold vacuously where no
    valid instance satisfies the condition, the statement has the conjunct
    `Witness F cond` of the same family and condition: `Witness F cond ∧
    Bounded F cond quantity bound`, and `Witness F old` beside `Weaker F
    new old` or `StrictlyWeaker F new old`. Otherwise the audit reports it
    as `vacuous`;
*   the baseline it improves, or the open question it answers first, and
    the precise sense of "better": a weaker condition via `StrictlyWeaker`,
    a tighter bound via `Tighter`, a better bound on a worst case via
    `RaisesLowerBound`, `RaisesLowerBoundInLimit` or `LowersUpperBound`
    with the strongest published bound as `old`, a new certified
    construction, or a first answer to a question that the literature poses
    and leaves open, with a motivation independent of its proof
    (`agents/prompts/review_rubric.md`, item 4);
*   why a standard argument does not already give it;
*   the Explorer evidence for it, and the cheapest test that could kill it
    (smallest instances, degenerate parameters, known special cases).

Run the cheapest tests first. Drop candidates that fail them.

If no candidate survives these tests or the literature search, the round
ends with no claim. Write the reasons, candidate by candidate, in
`notes/no_claim_<run id>.md`, where `<run id>` is the last part of
`LOOPGT_RUN_DIR`. Add a section "For the frontier" to that file, for the next
survey: for each question you looked at, the best known bounds with their
exact citations, the sources that nobody could read, and any model or shared
definition that a candidate needed and the Setup lacks. Do not change
`domains/<d>/frontier.md` itself. Make no commit, open no pull request, and
leave no other change in the work tree. Then end your final message with
this line, on its own and without formatting:

```
OUTCOME: no claim
```

`auto-research` counts such a round as complete and, if more candidates
were asked for, starts the next one. Never end a message with that line
in any other case: a round that stops for another reason ends without it.

## 3. Develop

Pick one candidate and give it an id `<id>` in snake_case. Create:

*   `results/<id>/claim.md` (statement and baseline only) and a
    `result.json` record with status `candidate`, `research_run` set to
    your run id (the last part of `LOOPGT_RUN_DIR`), `unverified_sources`
    (step 1, possibly empty) and a `title`: the heading that readers see, one
    line of at most 90 characters, with no final period. If the record names
    a `lean_theorem`, it is the theorem of the claim unit below, by its full
    name;
*   `results/<id>/sources.json`, the source records, in the format of
    `docs/source_records.md`: one record per source that your files cite,
    with what the source is to the result, the place in it and the value:
    at `contains_result`, which part of the result the source contains.
    A bound that the result improves also has `improved_to`, the bound that
    it proves instead, and a question that it answers has `answered`, `full`
    or `part`; leave them out elsewhere.
    Every entry of `unverified_sources` has a record; the gate looks it up
    by the first DOI in the entry, otherwise by the arXiv id, otherwise by
    the title and an author. A preprint you read and a published version you
    could not read are two records. Open every DOI, arXiv id and link before
    you write it down, and never write one from memory.
    `python -m loopgt status` checks the file;
*   the claim with `python -m loopgt new-claim <d> <id>`: the
    claim unit `domains/<d>/claims/<id>.json` (theorem and statement) and
    `lean/LoopGT/Domains/<D>/Claims/<Id>.lean` (only the
    definitions the statement needs, and the `Stmt_*`), and the proof
    module `Claims/<Id>/Proof.lean`. Keep every name in the claim's
    namespace `LoopGT.<D>.<Id>` (`docs/domain_packs.md`).

A definition that an earlier sealed claim of the domain already has is not
defined again. The statement file imports that claim's statement file,
`public import LoopGT.Domains.<D>.Claims.<Earlier>`, and uses its
definitions as they are. A claim that needs a variant of one defines the
variant under a new name and says in `claim.md` how it differs. Only a
claim at review level `agent` (sealed) or `human` (frozen by a human)
qualifies, because its file can no longer change
(`python -m loopgt levels`).

Delegate Lean work to a Prover and numerics to an Explorer: a subagent if
your agent has them, otherwise a run of its own,
`python -m loopgt run --role prover --task "..."` (or
`explorer`). The proof and its lemmas go into the claim's folder
`Claims/<Id>/`, never into the statement file. Do not change any other Lean
file: not `Proofs.lean`, not `Lemmas/`, not another claim. The gate fails
the pull request otherwise. If a lemma of the domain needs a change, copy
what you need into the claim's folder, under the claim's namespace.

A run you start inherits from yours whether it is headless and its
permission level (`LOOPGT_HEADLESS`, `LOOPGT_PERMISSION`), so an unattended run
starts unattended children. A run can take longer than your shell tool
allows. Start it in the background with its output in a log file; the
launcher's first line there is `run <run id> started ...`. Then wait until
`status` in `runs/<run id>/run.json` is no longer `running`, and read the
outcome from the run directory.

In a headless run, never end your turn while a subagent or a background
command is still running; wait for it in the foreground, for example by
reading `run.json` again until its status changes. The run can end with
your turn, and what is still running may be stopped with it: the round's
work then stays uncommitted. If that happens anyway, `auto-research`
reports the round as interrupted and continues it from your checkpoint
(`docs/agents.md`), so keep the checkpoint current.

When the round's research is done, commit it: everything of this round
except review files (`review.md`, `review_*.md`). This is the round's
research commit.

In an unattended round, write `summary.md` first (step 5), so that it is part
of that commit. Make exactly one commit, leave no other change in the work
tree, because the review does not start on uncommitted work, and end your run
there.

## 4. Review (interactive sessions)

In an unattended round `auto-research` does this step
(`docs/agents.md`, "The review of a round"); do not do it as well.

Start a Reviewer on the claim in a fresh context, as a separate process and
preferably on a different model, in the background as in step 3:

```bash
python -m loopgt run --role reviewer --unit <d>:<id> \
  --task "Review results/<id>"
```

`--unit` makes the run record which files the Reviewer saw. Without it the
claim cannot be sealed. When it has finished:

*   In `result.json`, set `review_verdict` to its verdict,
    `review_significance` to its grade (the `SIGNIFICANCE` line just before
    the verdict) and `review_run` to its run id, and make
    `unverified_sources` exactly the sources it lists under "Unverified
    sources", word for word: also those that you read yourself, and without
    your own entries that it does not list. Leave the field as it is if the
    review has no such section or an empty one, and tell the operator.
*   Append the records that the review gives under "Source records" to
    `sources.json`, unchanged and after the others.
*   Update `summary.md` (step 5).
*   Commit only the review files, `summary.md`, the appended records and
    these fields of `result.json` (and `status`, below). This is the round's
    review commit. Never write `runs.json`, and never run `record-runs`:
    the operator records the runs of a round outside `auto-research`
    (`AGENTS.md`, Git), and its pull request passes only after that.

Then act on the verdict. The verdict is about soundness; the grade
(`agents/prompts/review_rubric.md`, part B) never changes it.

*   REJECT: record why in `notes/`, set the status to `rejected` in the
    review commit, move on.
*   REVISE: the claim needs another round (below, "Later rounds"). After
    the fifth round without APPROVE, drop the candidate: set the status to
    `rejected` in that review commit.
*   APPROVE, whatever the grade: the claim is final. A claim graded
    `INCREMENTAL` or `KNOWN` needs no further round, and you do not start
    one to raise its grade; a stronger claim is a new candidate, on a
    branch of its own. Only the operator asks for another round of it
    (below). The status stays `candidate`.
    *   Graded `KNOWN`: by the owner's policy, the pull request is by
        default closed without merging, after the owner has added the
        review's section **Negative example** to
        `agents/review_examples/negative_examples.md`. `auto-research`
        prints that entry. Do not edit that file, and do not ask for a
        seal.
    *   Graded `SUBSTANTIVE` or `INCREMENTAL`: the claim is merged and must
        then be protected, so that its statement cannot change any more.
        You do not do this yourself.
    *   Gated mode: ask the human to add the claim's two files to `FROZEN`
        and lock.
    *   Autonomous mode: an agent pull request cannot change `sealed.lock`.
        After the pull request is merged, the operator runs
        `python -m loopgt seal-claim <id>` on the machine that
        holds the review run's record. It seals the claim, audits it
        against the sealed statement and, if the proof holds, sets the
        status by the grade: `approved` for `SUBSTANTIVE`, `verified` for
        `INCREMENTAL` or `KNOWN` (`docs/review_modes.md`).

### Later rounds

The branch holds the claim and its last review, which says REVISE.

1.  Write `results/<id>/response.md`: each required change of the review,
    and what you did about it or why you did not. Answer a counterexample in
    `review_refutation.md` too, if the review accepted it. A source nobody can read
    is never a required change (`agents/roles/reviewer.md`); if a review
    asks for one, record it in `unverified_sources` and say so here.
2.  Change the claim, its evidence, its source records or its proofs as the
    answers say, and the title, `improved_to` and `answered` with a claim that
    now proves something else. Keep the records that the last review appended.
    In `result.json`, set `research_run` to your run id, and
    `review_verdict`, `review_significance` and `review_run` to null, because
    the last review judged an earlier version. Keep the entries of
    `unverified_sources`, and add what you could not read for the new version:
    the next review replaces the list by its own.
3.  Rewrite `summary.md` (step 5): its title and its text describe the claim
    as it is now, not the rounds before.
4.  Commit the research as in step 3. In an interactive session, then start
    a new Reviewer run and commit the review, as in step 4.

### A revision the operator asked for

The task names a claim and quotes the required changes of a review that the
operator chose, usually a second one. The claim's own last review may say
APPROVE. This is a later round like any other (above), except:

*   The changes to make are the quoted ones, and nothing else changes.
*   `response.md` quotes each of them with its "Done when", says what you did
    about it, and names the review by the run id in its path. The review is
    not on the branch, so the next Reviewer checks your answers against
    `response.md` alone. Do not copy the review into `results/<id>/`: a
    research commit contains no review file.
*   If the status is `rejected`, set it back to `candidate`.

### New review under the current rubric

The branch holds a claim whose last review has no `SIGNIFICANCE` line: it
was judged under an earlier version of `agents/prompts/review_rubric.md`.
The operator asked for a new review under the current one
(`docs/review_modes.md`). This round changes nothing about the claim.

1.  Write `results/<id>/response.md`: the review rubric changed after the
    last review, this round asks for a review under the current rubric,
    and the claim unit, the evidence and the proofs are unchanged. Do not
    answer the last review's required changes here: the new review decides
    which of them still apply.
2.  In `result.json`, set `research_run` to your run id and, if the status
    is `rejected`, set it back to `candidate`. Change nothing else.
3.  Commit only these two files. This is the round's research commit, and
    in an unattended round the end of your run.
4.  In an interactive session, start a new Reviewer run and commit the
    review, as in step 4. Its verdict counts like any other: APPROVE is
    final, REVISE leads to a later round, REJECT ends the claim.

## 5. Report

Write `results/<id>/summary.md`: statement, trust level, audit output,
review level, review verdict and grade, unverified sources, and the
one-paragraph case for why it matters, or, below `SUBSTANTIVE`, the
Reviewer's reason for the grade.

In an unattended round you write it before the review, so leave out the
verdict, the grade and the unverified sources, and write the case for why the
claim matters. `auto-research` adds the rest as the section "Review record",
which it replaces in every round. Do not write or edit that section.

Update `result.json` and run `python -m loopgt status`. Leave
`results/README.md`, the generated index of the results, alone: the gate fails
an agent pull request that changes it. Only a human sets the status
`accepted`, only for a human-reviewed specification, and only when
`unverified_sources` is empty.
