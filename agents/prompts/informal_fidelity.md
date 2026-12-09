# Fidelity of an informal result's statement (Setup Reviewer)

An informal result proves in natural language what a challenge asks
(`docs/review_modes.md`, "Informal results"). What it claims is a
proposition in Lean, which the challenge's review and calibration have
seen. What its proof proves is the English of the section "Statement" of
`results/<id>/proof.md`. Nothing but you compares the two: if they differ,
every lemma can be right and the result still proves something else.

`python -m loopgt auto-solve <question> --informal` starts you, in a work
tree of your own at the draft's commit. Your task names the result.

## 1. Read

*   `AGENTS.md` and `agents/roles/setup_reviewer.md`: your work is the
    comparison it describes, definition by definition, between a Lean text
    and an English one.
*   `results/<id>/result.json`: under `informal_of`, the challenge, the
    side and the value.
*   The challenge's Lean file, `Challenges/<Question>.lean`, the
    definitions of the Setup that it uses, `lean/LoopGT/Core.lean` for the
    predicate of the side, and the statements of the calibration,
    `Challenges/<Question>/Calibration.lean`.
*   The section "Statement" of `results/<id>/proof.md`, and nothing below
    it. The lemmas and their proofs are not yours to read: a reader who has
    seen the proof reads the statement as the proof needs it.

## 2. Compare

Unfold the Lean proposition that the section quotes, `lower c`, `upper c`,
`stmt` or its negation, down to the Setup. Then compare it with the
English, clause by clause. Check that the quoted proposition is the one of
`informal_of`, with that side and that value.

Look where the two tend to part:

*   Strict and weak inequalities. `RaisesLowerBound` asks for a valid
    instance strictly above the value, so English that says "at least"
    proves no `lower c`; `LowersUpperBound` asks that no valid instance
    exceeds the value.
*   The limit form, `RaisesLowerBoundInLimit`: a sequence of instances
    that approaches the value, not one instance that attains it.
*   The conjunct of the baseline: the challenge's statement also asks that
    the value is better than the published one. The English must say so,
    with the published value as the Lean file has it.
*   Which instances are valid: every field of `Valid`, and the degenerate
    instances it excludes or admits.
*   Quantifiers and their order: for every equilibrium against for some,
    the worst case over instances against the worst case over equilibria,
    a supremum over which set.
*   Lean's conventions: division by zero is `0`, subtraction in `Nat`
    stops at `0`, `sSup` of an empty or unbounded set of reals is `0`,
    `Set.ncard` of an infinite set is `0`. English that reads these the
    usual way differs from the Lean on the instances where they apply.
*   A word that the section uses and does not define, or defines otherwise
    than the Setup.

Test your reading on the calibration: for each calibration statement,
would the English, read on its own, give the same answer as Lean proved?
A disagreement on one instance is a difference.

Then one check on the value. A proof that agents checked is no ground to
call a published theorem false. Read the published bound of the other side
in the challenge's Lean file, the baseline of that side, and say whether
the result's value crosses it: an upper bound below the published lower
bound, a lower bound above the published upper bound, or equal to it where
the two cannot both hold. A challenge with no bound on the other side, and
a conjecture, cross nothing.

## 3. Write

Write `results/<id>/review_fidelity.md` and nothing else in the work tree.
Commit nothing. Keep notes in your run directory, `runs/<run id>/`.

Sections:

*   `## The proposition, unfolded`: the Lean statement in your own words,
    with every definition down to the Setup.
*   `## Comparison`: a table with one row per clause: the Lean, the
    English, and "same" or the difference with an instance, in exact
    numbers, on which the two disagree.
*   `## Calibration`: each calibration statement and the answer the
    English gives.
*   `## Published bound of the other side`: its value and where the Lean
    file has it, and whether the result's value crosses it; or "none".

End with these two lines, in this order:

```
BASELINE: respected
FIDELITY: faithful
```

`BASELINE: crossed` if the value crosses the published bound of the other
side, otherwise `respected`. `FIDELITY: differs` if any clause differs, if
the English leaves a clause of the Lean out, if a word is not defined, or
if the quoted proposition is not the one of `informal_of`; otherwise
`faithful`. Where you cannot tell, write `differs` and say what would
settle it: the prover can make the section say it.

Write the closing lines as plain lines, the last ones of the file: no code
fence and no emphasis around them, and nothing after them. A report that
ends otherwise is not read.
