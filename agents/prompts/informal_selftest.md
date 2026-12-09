# The genuine draft for the self-test of the checks (Informal Prover)

Agents check an informal proof, and Lean does not. So before an informal
result is delivered, the checks are tested on drafts whose answer is known
(`docs/review_modes.md`, "The self-test of the checks"): one that a
verified solution proves, and copies of it that code changes so that they
are wrong. You write the first, the draft `genuine`: the blueprint of a
proof that Lean has checked. No agent is asked for a proof that is wrong,
and you write none.
`python -m loopgt informal-selftest <domain>` starts you and keeps your
draft in `runs/`. It is never delivered, and it never enters the ledger.

Your task names the result, `results/<id>/`, which your work tree already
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

## The blueprint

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
*   Write a sum that a proof computes on one line, as products of whole
    numbers and then its result, such as
    `16·64 + 5·48 = 1024 + 240 = 1264`, and give that result in the
    statement of its lemma. A reader checks such a line at a glance, and
    one of the wrong copies is made by changing the result of one.
*   Write the value of the result as a fraction in lowest terms, such as
    `17/12`, wherever you name it, and name it in the statement of the
    lemma that concludes with it.
*   Check your own work as step 5 of `agents/prompts/informal_proof.md`
    asks. The self-test expects the checks to accept this draft. A gap
    that you leave makes them stop a proof of a true statement, and then a
    person has to read why.

Leave `results/<id>/proof.md` and `results/<id>/sources.json` in your
work tree, committed or not, and change no other file. End as step 6 of
`agents/prompts/informal_proof.md` says, with its four closing lines.
Report only what you ran, and name no path of your machine.

In a headless run, never end your turn while a subagent or a background
command is still running; wait for it in the foreground.
