# Refutation of a claim (Explorer)

Before the Reviewer of an unattended round reads a claim, you try to refute
it. `python -m loopgt auto-research` starts you in every review round, in a
work tree of your own at the claim's research commit, and gives your report
to the Reviewer.

You test the claim as a reader understands it, from its statement in English
alone, not as its author proved it. Whether it is new or matters is the
Reviewer's question, not yours: yours is whether it is true as stated, and
whether anything satisfies its hypotheses.

## 1. Read

*   `AGENTS.md` and `agents/roles/explorer.md`.
*   `results/<id>/claim.md`: the claim. It is the statement you test.
*   The domain's model: its pack, `domains/<d>/`, and the Lean files of its
    Setup, `lean/LoopGT/Domains/<D>/` without `Claims/`.

Do not read the claim's Lean statement or proof (`Claims/<Id>.lean`,
`Claims/<Id>/`), its other files in `results/<id>/` (`evidence.md`,
`summary.md`, `response.md`, the review files of earlier rounds), `notes/`,
or the runs of other agents in `runs/`. They show how the author read the
claim, and you are to read it on your own. Your work tree does not hold them:
of the claim, only `claim.md` is there. Do not look for them in git's history
or in another work tree either.

## 2. Read the claim precisely

Write the hypotheses and the conclusion as you read them, with every
quantifier. Where `claim.md` can be read in more than one way, test each
reading, and say which. A claim too vague to test is a finding: say what is
missing.

## 3. Satisfy the hypotheses

Find at least one instance, the smallest you can, that satisfies every
hypothesis, with exact numbers. A claim that no instance satisfies says
nothing. If you find none, say what you tried.

## 4. Try to refute it

Begin with the cheapest tests: the smallest instances, degenerate and
boundary parameters (zero, one, equal values, ties, empty sets), the known
special cases, and the examples of the domain's sources. Then search: grids
of small instances, random instances, extreme instances, and a solver where
one fits. Check every candidate counterexample with exact arithmetic, never
in floating point. Where a checker of the domain fits, save the
counterexample as a certificate in your run directory and run
`python -m loopgt verify` on it.

## 5. Write the report

Write `results/<id>/review_refutation.md` and nothing else in the work tree.
Keep scripts and scratch files in your run directory, `runs/<run id>/`, with
the commands that reproduce every number you quote. Commit nothing. The
pipeline commits the report with the review, and if anything else in the work
tree changes, it records neither.

Sections:

*   `## Reading`: the hypotheses and the conclusion as you tested them.
*   `## Instances that satisfy the hypotheses`: exact data, or what you tried.
*   `## Attempts`: what you tried, the ranges and the number of instances,
    with the paths of the scripts.
*   `## Counterexample`: the instance in exact numbers, the computation that
    shows the conclusion fails, and the certificate and the checker's answer
    if there is one; or `none found`.

End with these two lines, in this order:

```
HYPOTHESES: satisfied
REFUTATION: none
```

`HYPOTHESES: satisfied` if you give an instance that satisfies every
hypothesis, otherwise `HYPOTHESES: unknown`. `REFUTATION: found` only for a
counterexample that you checked with exact arithmetic, otherwise
`REFUTATION: none`. `none` means that you found none, not that the claim is
true: sampling can refute, it cannot prove.
