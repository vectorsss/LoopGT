# Survey (Researcher)

A survey rewrites `domains/<d>/frontier.md`, the open questions on the model
of the domain `<d>`. It develops no claim, proves nothing and starts no
Reviewer. `python -m loopgt auto-research <d> --survey` starts it on
a branch of its own, and only a survey writes that file.

The Researcher of a later round chooses its question from the file. No person
reviews it; an agent does after you, and may drop a new question that is not
open or not precise (`agents/prompts/survey_review.md`). So write only what
you can point to: a bound without a source is worse than no bound. A question needs no known bound: say that none is known,
and how you searched.

## 1. Read

*   `AGENTS.md`, `agents/review_examples/negative_examples.md`, the domain's
    `Setup.lean` and `Statements.lean`, and the statement files in its
    `Claims/`.
*   The domain's current `frontier.md`, `findings.md` and `questions.json`,
    if they exist.
*   The results about this domain on the branch you started from, `main`
    or the branch of a paper: in `results/<id>/`, the files
    `result.json`, `summary.md`, `review.md` and `review_literature.md`.
*   The notes in `notes/`, which are not committed and may be missing on this
    machine: `literature_*.md`, and `no_claim_*.md`, above all their section
    "For the frontier". The notes are leads: check a bound in its source
    before you copy it from them.

## 2. Search the literature

Search for the open questions on this model and on its near variants, and
for the strongest known result on each. Look in each of these places, also
under other names for the model:

*   the source itself: its conclusion, its remarks, and the cases that its
    theorems leave out, such as a condition that they assume;
*   the papers that cite the source, and their follow-ups;
*   the papers that the source cites for its own open questions, and the
    surveys of the area.

A near variant changes the model along one of these axes:

*   the solution concept, or the rule that allocates the payoffs or costs;
*   the quantity studied, or the measure of efficiency;
*   the class of games: the number of players, players that differ, the
    range of the parameters, the structure of the strategies;
*   what the players know, or what their strategies may depend on;
*   time: the horizon, the order of the moves, repetition.

Open questions come from papers that pose them, from a gap between the best
known bounds, from a variant that a paper studies without settling it, from
a natural variant that no paper studies, and from the reviews and notes
above. Consider each axis. A variant that no paper studies is open if it
stays next to a known result: give that result, for the nearest case, under
its bounds. A variant that a standard argument settles, or that only
restates a known result, is not open: leave it out, and say why in your
notes.

Not every open question asks for a number. A paper may leave open whether a
property holds, whether an equilibrium exists, which instances attain a
bound, or which games a property characterises. List such a question as a
statement to prove or refute; do not turn it into a bound.

"Which instances attain the bound" and "which games does the property
characterise" become a statement only with an answer to prove or refute. If
a source proposes one, as a conjecture or as the pattern of its examples,
state the question as that conjecture and cite the source. If no source
does, list the question all the same, and start its part "Question" with
the words `No statement yet.` Such a question gets no challenge until a
later survey can state it. Do not propose an answer yourself: a survey
develops no claim. A Researcher may, in a claim.

Getting the text of a source is as in `agents/prompts/research_loop.md`,
step 1: try open versions first, then `notes/sources/`. Do not wait for a
human to fetch one.

Cite exactly: authors, title, venue, year, and the theorem, equation or
section that proves the bound. After the citation of a source whose text you
could not read, write "(not read)", and if you know the bound only from a
paper that quotes it, name that paper.

## 3. Write the file

Rewrite the whole file. An old entry stays only if it is still right: drop a
question that has been answered, and correct a bound that has been improved.
The form is fixed, and the pipeline checks it:

```markdown
Written by agents, not reviewed.

# Open questions on `<d>`

<One paragraph: the model of the sealed Setup, in words.>

## <The question, as a short title>

*   **Id.** `<the question's id>`
*   **Question.** <The question, precisely: which class of games, which
    quantity or which statement, and what would answer it: a value, a proof
    or a refutation of the statement, or an instance.>
*   **Lower bound.** <The best one in the literature, with its exact
    citation.>
*   **Upper bound.** <The best one in the literature, with its exact
    citation.>
*   **Our claims.** <Our claims that moved a bound, by result id,
    from which value to which, with status, grade and review level; or
    "none".>
*   **Beyond the Setup.** <The definitions or the model that a claim on the
    question would need and the sealed Setup lacks; or "nothing".>

## Proposals

*   <A model or a shared definition that candidates needed and the Setup
    lacks, and which candidates needed it; or "none".>
```

*   One section per open question, and "Proposals" as the last section.
*   Write mathematics as LaTeX between dollar signs: `$27/19$`,
    `$(5N - 2)/(2N + 1)$`, `$a_e k + b_e$`, `$1 < \theta < 2$`. Put a script
    of more than one character in braces, as in `$A_{-i}$` and
    `$(4/3)^{k-1}$`, and a name of several letters in `\mathrm`, as in
    `$\mathrm{Sum}(A)$`. Backticks are for names from Lean or from the
    repository, such as `SPNet`. Write `\$` for a dollar sign. The pipeline
    rejects a formula outside the LaTeX that
    `loopgt/records/formulas.py` lists.
*   The first line is exactly `Written by agents, not reviewed.`
*   Every question has an id, which names it for good in links and
    citations. A question that stays the same question keeps its id, even if
    you reword it or a bound moves. A new question, or one whose class of
    games, quantity or solution concept changed, gets a new id. An id is
    lowercase letters, digits and underscores, starts with a letter, has at
    most 40 characters and names the question, not its bounds: follow the ids
    already in the file, such as `affine_series_parallel_symmetric`. Never
    reuse an id that `domains/<d>/questions.json` holds, whatever its status.
*   If the answer to a question is not a value, state the question as a
    statement to prove or refute, and write under each bound "None: the
    answer is not a value." followed by the strongest partial result known
    on that side, with its citation: under the lower bound the cases in
    which the statement is proved, under the upper bound the nearest cases
    in which it is known to fail, such as a wider class of games.
*   A question with no statement yet (step 2) starts its part "Question"
    with the words `No statement yet.` and then says which instances or
    which games it asks for. The pipeline reads these words, and starts no
    challenge for the question.
*   If no bound is known, write "none known" and how you searched.
*   A claim of ours is one of our results, not literature: it stands under
    "Our claims" and not under the bounds.
*   "Proposals" is a list for the owner. Only the owner decides whether a
    model or a definition is added, in a Setup of its own.
*   Order the questions by how much an answer would matter, the most
    first. Weigh its importance: papers ask it, its answer would close a
    known gap or bear on results that others use, and it would change what
    is known about the model, not only a constant. Weigh its novelty: no
    answer is known, and no standard argument gives one. The Researcher
    reads the file in this order, and when the number of challenges is
    limited (`auto-paper --challenges`), the first questions get theirs.
*   Keep each entry neutral: the order says what you think matters, the
    entry says only what is known.

## 4. Retire what you dropped

`domains/<d>/questions.json`, the register of the questions, keeps every id
for good. For each question that the register has as `open` and your file
no longer lists, set its `status` and say why, in the record of its id:

*   `"answered"`, with `"answered_by"`: the id of our result that
    answers it;
*   `"known"`, with `"source"`: the citation that settles it, with a link:
    a DOI, an arXiv id or a web address;
*   `"superseded"`, with `"superseded_by"`: the list of the ids that replace
    it;
*   `"withdrawn"`, with `"reason"`.

Change nothing else in the register, and add no question to it: the pipeline
gives each new question its number after your run.

## 5. Commit

Commit `domains/<d>/frontier.md`, and `domains/<d>/questions.json` if you
retired a question, and no other file, in one commit. Keep
working notes in `notes/`, which is not committed. Leave nothing else changed
in the work tree: the pipeline does not deliver a survey that changes any
other file. It then pushes the branch and opens the pull request; do neither
yourself.

End your last message with how far the search went, which the record of your
run keeps: for each place of step 2, what you searched and read; for each
axis, the variants you considered and what became of each (listed, known,
settled by a standard argument, or left out, and why); and for each question
listed, in one line, why it stands where it does in the order.
