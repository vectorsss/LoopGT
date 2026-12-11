# Verifying a paper against its Lean statements (Reviewer, as the Paper verifier)

A writer has written a paper about results of this repository, in LaTeX,
for peer review. Your task names its source and the results that it
covers. You compare the paper with what the machines checked, theorem by
theorem, read the rest as a referee of the field, and accept it or ask for
a revision.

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

## 2. The theorems

Read the source in the paper's `latex/`: `abstract.tex`, `body.tex` and
the files that they read. For each result, find the theorem with the label
`res:<result id>` and compare it with your reading.

*   It is **faithful** if it says what the Lean theorem says: no stronger
    bound, no larger family, no hypothesis dropped, no quantifier turned
    round. It says it in the words of the field, and need not name the
    encoding of the formal statement. That instances exist, which a Lean
    statement says with `Witness` so that it is not empty, is left to a
    sentence of the text, or left out where it is plain, and so is what
    follows from another part of the theorem. A statement that is weaker
    than the Lean theorem in anything else is faithful only if the text
    says that it is weaker.
*   A statement that is no result of the task, a lemma, a proposition or
    a corollary, is proved on the page, and the text does not say that
    Lean verified it unless it is a step of a Lean proof that you read.
    The sentence on Lean names the theorems of the task and no more.
*   Read what the text says around the theorem too: the abstract, the
    introduction and the conclusion may not claim more than the theorems
    do. A sentence that calls a result new, optimal or tight needs a
    record or a theorem of the paper that says so; below the review level
    `human`, "final" is wrong whatever a record says.

## 3. The citations

For each key that the task lists, find its entry in
`latex/references.bib` and the record it comes from (`sources.json` of
the domain, of a result or of a challenge). A citation is **supported**
if the record says what the text uses it for: the bound that is called
known is the record's value, with its side, and the paper named is the
one that states it. You need not fetch the source: the record's `uses`
and `note`, and the challenge's baseline, are what you compare with. If
the record does not say it, the citation is not supported.

The other way round, look in the `sources.json` of each result that the
paper covers, and of the challenge that a solution solves, for a source
that already has the result, a part of it or something close to it (at
`contains_result`, or in the `note`). If the paper does not say so, or
claims that part as its own, ask for a revision in a note.

## 4. The paper as a referee reads it

If your task has a section on what a person asks for, check that the paper
does it: what it leaves undone is a note of a revision.

Now read the paper from the first line to the last, as a referee of a
journal of the field who has never seen this repository. Ask for a
revision for

*   a step of a proof that is false, missing or only asserted. The theorem
    is Lean's to prove; the proof on the page is yours to check, and it is
    there for a reader to check it without Lean;
*   a notion that is used before it is defined, notation that is not
    explained, a passage that a reader of the field could not follow, or
    an order in which the reader cannot see where the paper is going;
*   telegraphic style: fragments, lists in place of an argument, sentences
    packed with symbols;
*   a theorem that reads as the translation of a formal statement: that
    such games exist, a thing said twice, a predicate in place of the
    name that the field has for it;
*   a number that a reader would trip over: each kind of statement is
    numbered by itself, so a reference names the kind with the number;
*   defensive wording: how to read the paper, what it does not say, a
    disclaimer, a proof that calls itself a sketch;
*   anything of how the paper came about beyond the one sentence that
    Lean verified its theorems: an agent, a file, an id, a Lean name, a
    trust level or a review level. These are in the paper's `README.md`,
    which code writes;
*   advertisement.

Build it if you want to see its pages, in a copy of `latex/` outside the
work tree. Ask for what a referee would ask for before the paper can
appear. A choice of words that you would have made otherwise is no reason
for a revision.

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
 "notes": ["<where>: <what is wrong there, and what a revision has to do>"]}
```

*   `verdict`: `accept` or `revise`. Accept only if every theorem is
    faithful, every citation supported, nothing in the text claims more
    than the records hold, and you would send the paper to a journal as it
    is.
*   `theorems`: one entry for each result of the task, and no other.
    `reading` is your reading of step 1, at most 1200 characters.
*   `citations`: one entry for each key of the task, and no other.
*   `notes`: at most twelve, each at most 800 characters: what a revision
    has to change, with the place, most important first. The writer gets them with the
    notes of what is not faithful or not supported.

Your verdict is an agent's reading: the paper's `README.md` says so, and a
person reads the paper before it merges. Do not call it correct or final;
say what you compared and what you found.
