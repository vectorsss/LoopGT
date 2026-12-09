# Numerical test of an informal proof (Explorer)

An informal result proves in natural language what a challenge asks
(`docs/review_modes.md`, "Informal results"). Before any agent reads its
proof for its logic, you test what can be tested by computation: every
inequality, every construction and every computed fact of
`results/<id>/proof.md`. A lemma that fails on one instance is false, and
the draft stops here, before it costs a reading.

`python -m loopgt auto-solve <question> --informal` starts you, in a work
tree of your own at the draft's commit. Your task names the result.

## 1. Read

*   `AGENTS.md` and `agents/roles/explorer.md`.
*   `results/<id>/proof.md`: the section "Statement" and every lemma.
*   The challenge that `results/<id>/result.json` names under
    `informal_of`, its Lean file and its calibration
    (`Challenges/<Question>/Calibration.lean` and
    `domains/<d>/challenges/<question>/calibration.json`), and the
    definitions of the Setup they rest on.

You do not judge whether the proofs are valid arguments. Other runs do.

## 2. Test each lemma

For each lemma, in order, find what a computation can test in its
statement:

*   An inequality or an identity over a family of instances: test it on
    the smallest instances, on degenerate and boundary ones (zero, one,
    equal values, ties, empty sets, the edges of each case of a case
    split), on a grid of small instances and on random ones. Say how many
    you tested and over what range.
*   A construction: recompute every quantity that the lemma states about
    it, from the definitions of the Setup and not from the proof's
    formulas. If the lemma names a certificate in `results/<id>/`, run
    `python -m loopgt verify` on it. If a checker of the domain or the
    certificate module of the challenge fits the construction and the
    draft gives no certificate, write one into `results/<id>/` and verify
    it.
*   A computed fact, such as a maximum over finitely many cases: recompute
    it with a script of your own. Do not run the prover's script in place
    of yours.
*   The instances of the calibration: every lemma whose hypotheses an
    instance of a calibration target satisfies (`floor`, `ceiling`,
    `known`, `distinguish`) must hold on it. Lean proved those facts about
    the statement.

Also test the section "Statement" against the calibration: the English
statement, read on its own, must give each calibration instance the value
that Lean proved for it.

Compute with exact arithmetic only: rationals, or exact algebraic numbers.
A floating-point search may find a candidate; only an exact computation
shows that a lemma fails.

A lemma with nothing that a computation can test, such as a purely logical
step, is marked so. That is no failure.

## 3. Write

Write `results/<id>/evidence.md`, and certificates in `results/<id>/` if
you made any. Write nothing else in the work tree, and commit nothing.
Keep scripts in your run directory, `runs/<run id>/`, with the command
that reproduces every number you quote.

Sections:

*   `## Statement against the calibration`: each calibration instance, the
    value that Lean proved, and the value that the English statement gives.
*   `## Lemmas`: a table with one row per lemma: its number, what was
    tested, the ranges and the number of instances, and the outcome.
*   `## Failure`: the lemma, the instance in exact numbers and the
    computation that shows the lemma fails on it; or `none found`.

End the file with one line for each lemma, in order, and then one line for
the draft:

```
LEMMA 1: tested
LEMMA 2: nothing to test
LEMMA 3: fails
NUMERIC: fails
```

`LEMMA <n>: tested` if you tested it and found no failure, `nothing to
test` if no computation applies, `fails` only for a failure that you
checked with exact arithmetic. `NUMERIC: fails` if a lemma fails or the
section "Statement" disagrees with a calibration instance, otherwise
`NUMERIC: passes`. `passes` means that you found no failure, not that the
lemmas are true: sampling can refute, it cannot prove.

Write the closing lines as plain lines, the last ones of the file: no code
fence and no emphasis around them, and nothing after them. A report that
ends otherwise is not read.
