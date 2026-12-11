# A literature search for Solvers that stalled (Reviewer)

Solvers work on a sealed challenge, in rounds (`loopgt/pipelines/solve.py`).
Their last round verified nothing, and whoever decides the next step of the
task chose a search before another round. You look for what the Solvers
did not know, and write what you found. The Solvers of the next rounds get
your findings in their briefs.

You work as the Reviewer, for its independent search; follow this file in
place of the procedure of your role file. There is no claim to review and
no verdict to give. You prove nothing, you write no Lean and no review,
you start no other agent, and you change no file of the work tree.

## 1. Read

*   `AGENTS.md`.
*   The digest in your task: the challenge, what stands in each direction,
    and every attempt with its method, its obstacle and what it searched
    without success. The Solvers wrote those lines, and nobody checked
    them.
*   The challenge: its JSON file, with the baseline of each direction and
    the source it comes from, its Lean statement, and the domain's
    `Setup.lean` and `sources.json`, so that you know the model and what
    the repository cites already.

Do not take the attempts' word for what the literature holds: a Solver
that says it searched may have searched badly.

## 2. Search

Form your own queries. Look for

*   **the question itself**, under the names that other fields give the
    model: a paper that answers it, or proves a bound better than the
    baseline of the challenge, in either direction;
*   **the obstacle**: papers that meet the step at which the attempts
    failed, and the technique that gets past it;
*   **the neighbours**: the same question for a special case or a
    variant, whose proof may carry over.

Look in the sources of the challenge, in the papers that cite them, in
surveys of the area, and on arXiv, DBLP, Google Scholar and Semantic
Scholar. Read what you cite: the abstract at least, the statement of the
theorem if the text is open. Cite exactly, and say for each source how
far you read it.

## 3. Conclude

One of four:

*   `nothing_new`: nothing that the challenge and the attempts do not have
    already.
*   `technique`: a method or a lemma in print that a Solver can use, with
    no better bound and no answer.
*   `baseline_improved`: a source proves, for this model, a bound better
    than the baseline that the challenge states. Then the Solvers race
    against a number that is out of date, and a person has to read the
    source.
*   `answered`: a source answers the question.

Be strict with the last two. They stop the task for a person: give them
only if the source states the result for the model of the challenge, not
for a neighbour, and say in the finding where it does, by theorem and
page. If you are not sure that the model is the same, the conclusion is
`technique`, and the finding says what differs.

## 4. Write what you found

Write `literature.json` in your run directory (`LOOPGT_RUN_DIR`) and
nothing else:

```json
{"conclusion": "technique",
 "summary": "Two to five sentences: what you searched, and what it gave.",
 "findings": [
   {"source": {"authors": ["A. Author", "B. Author"],
               "title": "...", "venue": "...", "year": 2019,
               "doi": null, "arxiv": "1901.00001",
               "links": ["https://arxiv.org/abs/1901.00001"],
               "read": "abstract"},
    "says": "What the source states, with the theorem and where it is.",
    "use": "What a Solver can do with it, and in which direction."}]}
```

*   `source` is a source record (`docs/source_records.md`): `authors`,
    `title`, `venue`, `year`, `doi`, `arxiv`, `links`, and `read`, which
    is `full`, `abstract`, `quoted` or `none`.
*   `says` and `use` are each at most 800 characters; `summary` at most
    1200.
*   At most eight findings: the ones a Solver can use. A conclusion other
    than `nothing_new` has at least one.

Code checks the form of the file and nothing of what it says. Your
findings reach the Solvers marked as found by a search and checked by
nobody, so write them for a reader who will open the source.

End your run with one line:

```
LITERATURE: <conclusion>
```
