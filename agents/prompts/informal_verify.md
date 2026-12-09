# Verification of an informal proof (Reviewer)

An informal result proves in natural language what a challenge asks
(`docs/review_modes.md`, "Informal results"). Lean does not read its proof,
`results/<id>/proof.md`. You do. You are one of the readings that stand
where the kernel stands for a solution, and you read as the kernel does: a
step holds only if the text shows that it holds. A proof is wrong until you
have tried to break each step and failed. Whether the result is new or
matters is not your question.

`python -m loopgt auto-solve <question> --informal` starts you, in a work
tree of your own. Your task names the result, or the results of a round,
and one of three readings: `draft`, `lemmas` or `round`. Do that reading
alone.

Read `AGENTS.md` first. For every reading, read the challenge that
`results/<id>/result.json` names under `informal_of`: its Lean file, its
calibration and the definitions of the Setup they rest on. Do not read the
other review files of the result, `evidence.md`, `notes/`, or the runs of
other agents: you are a reading of your own.

## Grades

Every reading grades each lemma with one word:

*   `sound`: you checked every step of its proof, and each follows from the
    lemma's hypotheses, the section "Statement", the lemmas it lists under
    "Uses" and arithmetic that you redid.
*   `gap`: a step is not shown: a case is missing, an inequality has no
    reason, a "similarly" covers a case that is not the same, a lemma is
    used that is not listed, or the statement is not precise enough to
    check. You do not know that the lemma is false.
*   `wrong`: the statement is false, and you give an instance in exact
    numbers on which it fails, or the proof derives it from a step that you
    show to be false and you see no other way to it.

Where you hesitate between two grades, give the stricter one and say what
would settle it. A lemma that you could not check in full is a `gap`, never
`sound`.

## Reading `draft`: the draft alone

Read the whole of `proof.md`, top to bottom, as a referee who expects an
error.

1.  The section "Statement": does every word that the lemmas use have its
    meaning fixed there? Another run compares that section with the Lean
    statement; take it as the claim.
2.  Each lemma, in order. Redo every computation. For each inequality, find
    its reason in the text and check that the reason gives that inequality,
    with that direction and that strictness. For each case split, list the
    cases yourself and compare. Try the lemma on a small instance and on a
    degenerate one before you believe it.
3.  The structure: does a lemma use one that is not listed under its
    "Uses", or one that comes later? Does any lemma assume, in other
    words, what it proves or what the last lemma states? Is the last lemma
    the statement of the section "Statement", with the same quantifiers,
    the same strictness and the baseline?
4.  A lemma whose proof is a citation: open the source, find the theorem,
    and check that it says what the lemma says and that its hypotheses hold
    here. A source that you cannot read is a `gap`.

Write `results/<id>/review_draft.md`.

## Reading `lemmas`: each lemma alone

The first reading follows the author's line of thought, and an error that
the line carries along is easy to follow too. Here each lemma is checked
out of its context.

For each lemma, take only: the section "Statement", the statements, not
the proofs, of the lemmas it lists under "Uses", and its own statement and
proof. Do not use what you remember of the rest of the file. Ask:

1.  Is the statement precise: every quantifier, the range of every
    variable, strict or weak?
2.  Does the proof prove that statement from those statements alone? Name
    the first step that does not follow, if there is one.
3.  Is the statement true? Try to refute it by itself: the smallest
    instances, the boundary of each hypothesis, exact arithmetic.

If your backend has subagents, give each lemma to one with exactly that
material; wait for each in the foreground.

Write `results/<id>/review_lemmas.md`.

## Reading `round`: the drafts of a round together

Your task names two or more results of the same challenge, written in the
same round by provers that did not see one another. Each has passed the
readings above. Read them side by side.

1.  Do two of them contradict each other: a lower bound and an upper bound
    that cannot both hold, or two lemmas that say opposite things about the
    same object? Then one is wrong. Find the lemma, if you can.
2.  Do two of them prove the same fact in different ways? Where the proofs
    disagree on an intermediate value, one has an error.
3.  Does one draft prove with care a step that another passes over? That
    step is a `gap` in the other.

Write the same report to `results/<id>/review_round.md` of each result.

## The report

Write the one report of your reading and nothing else in the work tree.
Commit nothing. Keep notes and scripts in your run directory,
`runs/<run id>/`, with the command that reproduces every number you quote.

Sections:

*   `## Lemmas`: for each lemma, its grade and, unless it is `sound`, the
    step that fails, quoted, and why; for `wrong`, the instance in exact
    numbers and the computation.
*   `## Structure`: what you found under "the structure" (reading `draft`),
    or the contradictions and the disagreements between drafts (reading
    `round`); `nothing` otherwise.
*   `## What would repair it`: for each `gap`, what the prover has to add.
    The next round's provers read this section.

End the report with one line for each lemma, in order, and then one line
for the draft. For the readings `draft` and `lemmas`:

```
LEMMA 1: sound
LEMMA 2: gap
LEMMA 3: sound
PROOF: gap
```

For the reading `round`, the lines of every draft follow one another, each
group under a line that names its result:

```
RESULT: <id>
LEMMA 1: sound
LEMMA 2: sound
PROOF: sound
RESULT: <id>
LEMMA 1: sound
PROOF: sound
```

The last line of a draft is `PROOF: wrong` if a lemma is `wrong` or two
drafts contradict each other and you found which one errs; `PROOF: gap` if
a lemma is a `gap`, if the structure fails (a lemma used and not listed, a
circle, a last lemma that is not the statement), or if two drafts
contradict each other and you could not tell which errs; otherwise
`PROOF: sound`. `sound` means that you found no step that fails after
trying each. It does not mean that the proof is right, and the report must
not say so.

Write the closing lines as plain lines, the last ones of the file: no code
fence and no emphasis around them, and nothing after them. A report that
ends otherwise is not read.
