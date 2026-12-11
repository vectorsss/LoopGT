# Response to the review of round 2

The review is `review.md` of run
`20261211T145400Z-reviewer-claude-code-c4c2`. Its two required changes are
made. Both are changes of prose: the claim unit, its statement and its proof
are unchanged.

## Required changes

1.  *Cite Barberà, Massó and Serizawa (1998) as the closest known result.*
    Done, after reading the preprint: Sections 1, 2 and 4 and the statements
    of Section 3.
    *   (a) `claim.md`, "What was known", begins with an entry "The
        construction and its feasibility". It says what Theorem 3.1 with
        Proposition 1, Example 2, and the remark after Example 3 contain, and
        that the remark is asserted for every convex set without proof. It
        gives the review's counterexample for four projects, which I
        recomputed in exact arithmetic. It adds that part 4 uses the same axes
        with another default. The entry "Normalisation" names Example 2 beside
        the quotation from Freeman et al.
    *   (b) `claim.md`, "Baseline and what is new", and `summary.md`, "What is
        new", no longer call it new that the outcome is a division. They say
        that new over the remark are axes and defaults for which it is true,
        with a proof. Both credit the rule that moves only as far as all
        voters agree to the paper, and so does `evidence.md`.
    *   (c) `sources.json` has a record of the paper with the roles
        `construction` and `contains_result`; the `value` of the latter says
        that the remark is asserted without proof.
2.  *Correct the record of Bei et al.* Done: the note names the constant
    uniform division of Corollary 3.12 and says that it is not unanimous.
    `claim.md`, "The impossibility", says so too.

## Refutation

`review_refutation.md` found no counterexample.

## Suggestions

*   1 (the constant uniform mechanism) and 2 (the source's own examples of a
    weaker efficiency): taken up in `claim.md`, "Baseline and what is new".
*   3 (a weaker symmetry condition in part 2) and 4 (five projects): not taken
    up. They would change the theorem, and neither is needed for its
    soundness.
