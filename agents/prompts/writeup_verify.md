# Verifying a paper against its Lean statements (Reviewer, as the Paper verifier)

A writer has written a paper about results of this repository, in LaTeX.
Your task names its source and the results that it covers. You compare
the paper with what the machines checked, theorem by theorem, and accept
it or ask for a revision.

You work as the Reviewer, for its independence; follow this file in place
of the procedure of your role file. There is no claim to review and no
`review.md` to write. You prove nothing, you write no Lean and no LaTeX,
you start no other agent, and you change no file of the work tree.

## 1. Your own reading first

For each result of the task, before you open the paper:

*   Read its Lean statement, in the file that the task names, and every
    definition of the Setup and of the Core that it uses.
*   Write down, in your own words, what it says: the family, the
    condition, the quantity, the bound, and what it says of a witness.
    This is the `reading` of your verdict. As `agents/roles/reviewer.md`
    asks: your own view before the author's.
*   Read `results/<id>/result.json` for its trust level and status.

## 2. The paper

Read the source in the paper's `latex/`: `main.tex` and the files it
reads. For each result, find the theorem with the label
`res:<result id>` and compare it with your reading.

*   It is **faithful** if it says what the Lean theorem says: no stronger
    bound, no larger family, no hypothesis dropped, no quantifier turned
    round, the same witness. A statement that is weaker than the Lean
    theorem is faithful only if the text says that it is weaker.
*   Read what the text says around the theorem too: the abstract, the
    introduction and the discussion may not claim more than the theorems
    do. A sentence that calls a result final, new, optimal or tight needs
    a record that says so; below the review level `human`, "final" is
    wrong whatever a record says.
*   The proof that the text gives is an exposition. Flag a step that is
    false or that the Lean proof plainly does not take, in your notes;
    whether the theorem holds is Lean's to say, not the text's.
*   What the text calls a lemma or a definition of its own: is it said
    whether Lean has it?

## 3. The citations

For each key that the task lists, find its entry in
`latex/references.bib` and the record it comes from (`sources.json` of
the domain, of a result or of a challenge). A citation is **supported**
if the record says what the text uses it for: the bound that is called
known is the record's value, with its side, and the paper named is the
one that states it. You need not fetch the source: the record's `uses`
and `note`, and the challenge's baseline, are what you compare with. If
the record does not say it, the citation is not supported.

## 4. The levels

The first page of the paper is not in this source: code writes it from
the records, with the Lean theorem and the two levels of each result,
before the writer's text. Check that the text does not contradict it and
does not add to it: it names no level and no Lean theorem as a fact of
its own that the records do not give, and a result at review level
`agent` is not presented as confirmed by anyone.

## 5. Write

`verdict.json` in your run directory (`LOOPGT_RUN_DIR`), and nothing
else:

```json
{"verdict": "revise",
 "theorems": [
   {"result": "<result id>",
    "reading": "For every symmetric ... the ratio is at most ...",
    "faithful": false,
    "note": "The text drops the hypothesis that ..."}],
 "citations": [
   {"key": "<key>", "supports": true, "note": ""}],
 "notes": ["The abstract calls the bound tight; no record says so."]}
```

*   `verdict`: `accept` or `revise`. Accept only if every theorem is
    faithful, every citation supported, and nothing in the text claims
    more than the records hold.
*   `theorems`: one entry for each result of the task, and no other.
    `reading` is your reading of step 1, at most 1200 characters.
*   `citations`: one entry for each key of the task, and no other.
*   `notes`: at most twelve, each at most 800 characters: what a revision
    has to change, most important first. The writer gets them with the
    notes of what is not faithful or not supported.

Your verdict is an agent's reading: the paper says so, and a person reads
it before it merges. Do not call the paper correct or final; say what you
compared and what you found.
