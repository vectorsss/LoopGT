# Review of an informal result (Reviewer)

An informal result proves in natural language what a sealed, calibrated
challenge asks (`docs/review_modes.md`, "Informal results"). You write its
review of record, `results/<id>/review.md`. The frozen rubric,
`agents/prompts/review_rubric.md`, does not fit it: its item 1 admits only
what a machine verified. This file stands in its place for trust level `I`,
with the same two judgements, the same two closing lines and the same
stance: the result is unsound, known or overstated until you have tried to
show it and failed, and between two verdicts or two grades you give the
stricter one.

`python -m loopgt auto-solve <question> --informal` starts you after the
checks before you have passed, in a work tree of your own. Read `AGENTS.md`
and `agents/roles/reviewer.md` first. The procedure of that file holds,
with these changes:

*   Step 1. An informal result has no claim unit. Read
    `results/<id>/claim.md`, the record `result.json`, and the challenge
    that it names under `informal_of`: its JSON and Lean files and its
    calibration.
*   Step 2. Your search is the narrow one of part B below. Write it to
    `results/<id>/review_literature.md` before step 3, as that step asks.
*   Step 3. Besides `proof.md` and `sources.json`, read the reports of the
    checks: `evidence.md` (the numerical tests), `review_fidelity.md` (the
    English statement against the Lean one), `review_draft.md` and
    `review_lemmas.md` (two readings of the proof, by different models),
    `review_round.md` if the round had other drafts, and
    `review_refutation.md` (an attempt to refute the English statement).
*   Steps 4 and 5. Parts A and B below stand in their place. There is no
    audit to run: Lean proves nothing here.
*   Step 6. As there, with one more section (part C).

The checks are evidence for you, not verdicts that you repeat. Each says
what it tried; you judge whether that was enough.

## A. Soundness: the verdict

1.  **Checked lemma by lemma.** Every lemma is graded `sound` in both
    readings, and you agree: read the proof yourself, and re-check in full
    at least the last lemma, every lemma on which the value depends, and
    every lemma that a reading passed in one sentence. No lemma assumes
    what it proves; no lemma uses one that it does not list.
2.  **Tested.** Every inequality passed the numerical tests on a range
    that reaches the boundary of its hypotheses, and every construction
    was recomputed or certified. A lemma marked "nothing to test" really
    has nothing that a computation could test. Try the boundary cases that
    the tests missed.
3.  **Faithful.** The last lemma is the statement of the section
    "Statement", and that section says what the Lean proposition says:
    `review_fidelity.md` ends with `FIDELITY: faithful`, and you find no
    clause that it passed over. The value crosses no published bound of
    the other side (`BASELINE: respected`).
4.  **Honestly labelled.** `proof.md` and `summary.md`, if there is one,
    claim no more than the lemmas prove, call nothing verified, and cite
    the known results that the proof follows from. Every published theorem
    that a lemma relies on is cited with its place, says what the lemma
    says, and has a record in `sources.json` that you checked against the
    text (`agents/roles/reviewer.md`, "Source records").

`VERDICT: APPROVE` if all four hold. `REVISE` if a prover can close the
gaps: say which lemma and what is missing. `REJECT` if a lemma is false,
the statement is not the challenge's, or the proof cannot be checked.

Approval says that agents found no error after these checks. It does not
say that the proof is right, and the review must not say so: Lean has not
read it.

## B. Significance: the grade

The question was ranked when its challenge was made, so you do not search
the literature from nothing. Search for one thing: has any source passed
the result's value since the challenge cited its baselines
(`domains/<d>/challenges/<question>/sources.json`)? Search the works that
cite the baselines' sources, the authors' later papers and the question's
keywords with recent years.

*   `KNOWN` if a source proves the value or a better one, or if the proof
    is a published argument with other constants that changes no
    conclusion.
*   Otherwise grade the gain as `agents/prompts/review_rubric.md`, part B,
    does: `SUBSTANTIVE` if it is new, covers instances a modeller would
    use, and is no standard trick in disguise; `INCREMENTAL` if it is new
    and the gain is small.

A source that you could not read goes under **Unverified sources**.

## C. Write

Write `results/<id>/review.md`, with the sections that
`agents/roles/reviewer.md`, step 6, asks for, in its formats: **Required
changes**, **Source checks**, **Suggestions**, **Unverified sources** and
**Source records**. Before them, one more section:

*   **Checks**: a table with one row per check that you read: the file,
    its closing line, and whether you agree, with what you re-checked
    yourself.

Write nothing else in the work tree, and commit nothing.

End with exactly these two lines, in this order:

    SIGNIFICANCE: SUBSTANTIVE | INCREMENTAL | KNOWN
    VERDICT: APPROVE | REVISE | REJECT
