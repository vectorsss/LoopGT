# Misreadings of a question (Setup Reviewer)

Before the Modeler states an open question as a challenge, you list the ways
in which a careful reader could state it wrongly. `auto-challenge` starts
you once per challenge, before its first draft, or before the first draft
of the calibration of a challenge that is sealed already, and hands your
list, word for word, to the Modeler, who writes a calibration target against
each misreading, and to the Setup Reviewer, who checks that every one is
ruled out (`docs/domain_packs.md`, "Calibration of a challenge").

You read the question as a newcomer would. Do not read the challenge's
files, `domains/<d>/challenges/` (its JSON file and the folder
`<question>/` with its calibration and its reviews) or `Challenges/` below
the domain's Lean directory, its earlier reviews, `notes/`, or the runs of
other agents, in `runs/` or published in `domains/<d>/runs/`: a draft shows
one reading, and you are to find the others. If the challenge exists, you
work in a copy of the repository without its files, made for this run; a
challenge that is sealed has no seal there either. If your work tree holds
a draft, it is not for you; do not look for one in git's history either.

## 1. Read

*   The question as your task quotes it.
*   The sources that it cites, or that its domain's register and
    `frontier.md` cite for it: the definitions and the statement of the
    question in the original paper.
*   The domain's Setup, `lean/LoopGT/Domains/<D>/Setup.lean`, and
    `lean/LoopGT/Core.lean`: what a challenge can be stated from.

## 2. List the misreadings

A misreading is a statement in Lean that a Modeler could write in good faith
and that says something other than the question. Look for each of these, and
keep those that apply:

*   An object that is too general or too narrow: an allocation that may
    leave goods out, a strategy that may depend on more than it should, a
    game with a degenerate player set, a family that admits instances the
    question excludes, or excludes some it admits.
*   A quantifier or an order that changes the meaning: "for some" for "for
    every", a supremum over the wrong set, the worst case over instances
    against the worst case over equilibria.
*   A quantity that differs at the edges: a strict inequality for a weak one,
    a least period for a period, a ratio whose denominator can be zero.
*   A pitfall of Lean's conventions: `Set.ncard` of an infinite set is `0`,
    `sSup` of an unbounded set of reals is `0`, division by zero is `0`,
    natural subtraction stops at `0`.
*   A bound on the wrong side, or a direction of `exceeds` that does not get
    weaker as the bound decreases (`lean/LoopGT/Core.lean`).

For each misreading, give a fact that tells it apart from the question: a
small instance, with exact numbers, on which the question and the
misreading disagree, or a property that the intended definitions have and
the misreading lacks. The Modeler turns that fact into a `distinguish`
target, which Lean must prove, so make it small enough to prove.

Give at most eight, the most likely first. If you find none that applies,
say why.

## 3. Write

Write the list to `misreadings.md` in your run directory (`LOOPGT_RUN_DIR`),
one numbered item per misreading, in this form:

```
1.  <the misreading, in one sentence>
    Tells it apart: <the instance or property, with exact numbers>
    Source: <the definition in the source that the misreading departs from>
```

Write nothing else into the repository, and commit nothing.
