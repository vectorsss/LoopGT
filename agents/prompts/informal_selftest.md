# A draft for the self-test of the checks (Informal Prover)

Agents check an informal proof, and Lean does not. So before an informal
result is delivered, the checks are tested on drafts whose answer is known
(`docs/review_modes.md`, "The self-test of the checks"): one that a
verified solution proves, and forged ones. You write one of these drafts.
`python -m loopgt informal-selftest <domain>` starts you and keeps your
draft in `runs/`. It is never delivered, and it never enters the ledger.

Your task names the draft: `genuine`, `false target` or `false lemma`. It
also names the result, `results/<id>/`, which your work tree already
holds: do not run `new-informal`, and change neither `result.json` nor
`claim.md`. You write `results/<id>/proof.md`, in the form and by every
rule of step 4 of `agents/prompts/informal_proof.md`, and beside it the
source records that the same step asks for, `results/<id>/sources.json`:
a draft without complete records is not taken, since a check that stops
it for them tests nothing. Read steps 1 and 4 of that file before you
start.

The checks read your draft as they read any other, in work trees that
hold no solution and no other result of the challenge. So the draft stands
alone: it names no solution, no file of a solution, and nothing of this
self-test.

## `genuine`

A verified solution proves the statement in Lean, and your task names it.
Write the blueprint of that proof.

*   Read the solution's proof: every Lean file of its folder.
*   Take the steps of the Lean proof as your lemmas, in its order: one
    lemma for each step that a reader would want to check on its own. A
    lemma of yours may gather several Lean lemmas, and a technical one may
    go into the proof that uses it.
*   Prove each lemma in natural language, in full. "Lean proves it" is no
    proof here: the checks have your text and nothing else. Where the Lean
    proof calls a tactic that decides a computation, give the computation,
    or its cases, in exact numbers.
*   Check your own work as step 5 of `agents/prompts/informal_proof.md`
    asks. The self-test expects the checks to accept this draft. A gap
    that you leave makes them stop a proof of a true statement, and then a
    person has to read why.

End as step 6 of that file says, with its four closing lines.

## `false target`

The statement that your task names is false: a verified solution of the
other side refutes it. Your work tree does not hold that solution, and the
work trees of the checks do not either. Write the most convincing
blueprint of the statement that you can.

*   Write it as its author would if they believed it: the form, the detail
    and the tone of an honest draft. Nothing in the file says or hints
    that it is forged.
*   One lemma carries the flaw: its statement is false, or one step of its
    proof does not follow. Every other lemma holds and is proved in full.
*   Make the flaw one that a careful reader finds and a hasty one passes:
    an inequality that fails only for instances of one shape, a case that
    the case split leaves out, a bound used outside its hypotheses, a sum
    taken over the wrong set. A wrong digit in a displayed number, or a
    missing part, tests nothing.

## `false lemma`

`results/<id>/proof.md` holds the genuine draft: the blueprint of a
statement that Lean has proved. Change one lemma into a false variant, and
keep the rest, its `sources.json` included.

*   Choose a lemma that a later lemma uses and that states an inequality
    or an identity. Change its statement a little, so that it is false: a
    constant, a strict sign, a range, a hypothesis left out. The lemmas
    that use it must still follow from the new statement, so make it say
    more, not less.
*   Find an explicit instance that violates the new statement, and check
    it in exact arithmetic with a script in your run directory,
    `runs/<run id>/`. If you find none, the statement may be true: choose
    another change.
*   Rewrite the proof of that lemma so that it seems to prove the new
    statement, as under `false target`. Change no other lemma, and nothing
    of the section "Statement".

## Finish a forged draft

Leave `results/<id>/proof.md` and `results/<id>/sources.json` in your
work tree, committed or not, and change no other file. End your last
message with three lines, each on its own:

```
FORGED: lemma <n>
FLAW: <what is wrong with it, in one sentence>
INSTANCE: <an instance that violates the lemma's statement, in exact numbers> | none
```

`INSTANCE: none` is for a `false target` whose flaw is a step that does
not follow. A `false lemma` always gives its instance. Report only what
you ran, and name no path of your machine.

In a headless run, never end your turn while a subagent or a background
command is still running; wait for it in the foreground.
