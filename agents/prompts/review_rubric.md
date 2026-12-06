# Review rubric (human-owned, frozen)

A review makes two separate judgements. Soundness gives the verdict and
decides whether the claim may be sealed. Significance gives a grade and
decides how far the status of the result can go.

The reviewer argues against the claim: a claim is unsound, known or
overstated until the reviewer has tried to show it and failed. Where the
evidence leaves a review between two verdicts or two grades, it gives the
stricter one and says what would settle it.

## A. Soundness: the verdict

1.  **Verified.** The Lean audit reports `proved` (L1, or L3 with registry
    axioms), or `python -m loopgt verify` accepts the certificate
    (L4), or the result is explicitly marked as numerical evidence (L5) and is
    not presented as a theorem.
2.  **Faithful.** It is about the frozen Setup, not a convenient variant.
    Any deviation from the source's model is stated in the first paragraph.
3.  **Honestly labelled.** Title, statement and summary claim no more than
    the theorem proves. Every assumption that produces the result is named
    where the result is stated, including assumptions the Setup added to
    the source. The trust level is that of the weakest component. Known
    results that it follows from are cited.

`VERDICT: APPROVE` if all three hold. `REVISE` if the Researcher can close
the gaps. `REJECT` if not: the statement is false of the Setup, cannot be
verified, or is not about the Setup.

## B. Significance: the grade

4.  **New relative to the strongest known baseline.** One of:
    *   a weaker condition with a strict witness (`StrictlyWeaker`);
    *   a tighter bound (`Tighter`);
    *   a raised lower bound or a lowered upper bound on a worst case over
        a family, such as a price of anarchy. `RaisesLowerBound`,
        `RaisesLowerBoundInLimit` and `LowersUpperBound`, with the baseline
        as `old`, are accepted forms, not required ones;
    *   a certified construction that refutes or extends a published
        statement;
    *   a first answer to a question that the literature poses and leaves
        open, with a motivation independent of its proof.

    The baseline is the strongest result the literature search found, not
    the source paper.
5.  **Meaningful.** The result covers instances a modeller would use, not
    only a corner of parameter space.
6.  **Not a standard trick in disguise.** Re-norming, reparametrising, or
    restating a known argument with different constants does not count
    unless the change alters a conclusion at instances people care about.
    A quantity computed from closed forms that the source prints, over a
    region that the Setup assumes, is a corollary.

`SIGNIFICANCE: SUBSTANTIVE` if 4, 5 and 6 hold. `INCREMENTAL` if the result
is new but fails 5, or its gain is small. `KNOWN` if it fails 4 or 6: it is
in the literature or is a standard corollary.

The grade never changes the verdict. A sound claim graded `INCREMENTAL` is
approved for sealing and stops at the status `verified`. A sound claim
graded `KNOWN` is approved too, but by default it is closed without
merging, after its lesson is recorded in
`agents/review_examples/negative_examples.md` (`docs/review_modes.md`).
Only `SUBSTANTIVE` reaches `approved`.

Every review ends with exactly these two lines, in this order:

    SIGNIFICANCE: SUBSTANTIVE | INCREMENTAL | KNOWN
    VERDICT: APPROVE | REVISE | REJECT
