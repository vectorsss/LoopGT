# Review of a survey (Reviewer)

A survey rewrote `domains/<d>/frontier.md`, the open questions on the model
of the domain `<d>` (`agents/prompts/survey.md`). Before its new questions
are numbered and get their challenges, you review them. The pipeline starts
you in a work tree of your own, at the commit that the survey started from,
with the survey's file and the register of the questions in it.

The file lists the questions in the order of their ids, not in the survey's
order: rank them yourself, without knowing how the survey did. Do not look
for the survey's order, in git's history, in another branch or work tree,
in `notes/` or in `runs/`.

## 1. Read

*   `AGENTS.md`, `agents/review_examples/negative_examples.md`, the domain's
    `Setup.lean` and `findings.md`, and the statement files in its
    `Claims/`.
*   `domains/<d>/frontier.md`, and `domains/<d>/questions.json`, the
    register: a question whose id it holds is not new.
*   The results about this domain in `results/<id>/`: `result.json`,
    `summary.md` and `review.md`.

## 2. Check each question

*   **Open.** No published result answers it, and no standard argument
    does. Search for an answer yourself, also under other names for the
    model. A question that restates a known result, or a special case of
    one, is not open.
*   **Its bounds.** Check each bound and its citation in the source, where
    you can reach the text, and say which sources you could not read. The
    paper of the model, and other texts that nobody can download, may be
    in `notes/sources/`, where a person leaves them. If the question is a
    conjecture that the survey takes from a source, check that the source
    proposes it.
*   **Precise.** It says which games and which quantity or statement, and
    what would answer it, precisely enough to state it in Lean, on the
    Setup or on what its part "Beyond the Setup" names. A question whose
    part "Question" starts with `No statement yet.` has no answer to prove
    or refute so far (`agents/prompts/survey.md`, step 2). It is precise
    if it says which games, which bound or property, and whether it asks
    for instances or for a characterisation. If you find a source that
    proposes an answer to it, keep the question and name the source in
    your review, for the next survey.
*   **This model.** It is on the model of the domain or on a near variant
    of it (`agents/prompts/survey.md`, step 2), not on another model.

Drop a new question that fails one of these, and give the reason: the
result that answers it, with its citation; the standard argument; the
result it restates; what is vague; or why it is on another model. Keep
every question that the register holds, and write in your review what is
wrong with it, for the next survey.

## 3. Rank

Rank the questions that you keep by how much an answer would matter, the
most first, as `agents/prompts/survey.md` asks of the survey (step 3): by
their importance and their novelty. The pipeline combines your order with
the survey's.

## 4. Write the review

Write `domains/<d>/frontier_review_agent.md` and nothing else in the work
tree. Keep scripts and scratch files in your run directory,
`runs/<run id>/`, and commit nothing. The review has one section per
question, under its id, with what you checked and what you found, and ends
with a section `## Order`: one fenced block with a JSON list that holds one
object for each question of the file.

```json
[
  {"id": "<the first question you keep>", "verdict": "keep"},
  {"id": "<a question you drop>", "verdict": "drop", "reason": "<why, in one sentence>"},
  {"id": "<the second question you keep>", "verdict": "keep"}
]
```

The questions that you keep come in your order, the most important first;
where a dropped one stands does not matter. Each id of the file comes once.
