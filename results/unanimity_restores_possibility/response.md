# Response to the review of round 1

The review is `review.md` of run
`20261211T143111Z-reviewer-claude-code-b229`. Its two required changes are
made. Both are changes of prose: the claim unit, its statement and its proof
are unchanged.

## Required changes

1.  *Do not present the feasibility of the outcome for three projects as
    new.* Done, after reading the cited passages in the version that
    `sources.json` links (Section 2, the remark on phantom peaks with its
    footnote 20, Theorem 4 and Theorem 5).
    *   `claim.md` has an entry "Part 1 without its fairness" under "What was
        known". It says that a planar coordinate-wise median of an odd number
        of points lies in their convex hull, citing Gershkov, Moldovanu and
        Shi, and that part 1 without sign proportionality, and part 4 for at
        most three projects, therefore follow from known results. The sentence
        that called it new is gone, and "Baseline and what is new" lists what
        is new.
    *   `summary.md` has a paragraph "What was known" with the same content,
        in place of the sentence that called it new.
    *   `evidence.md` says that the proof in Lean proves the known properties
        again. `sources.json` gives Gershkov, Moldovanu and Shi the role
        `contains_result` for that part.
2.  *State the source's theorem with its condition of two or more voters in
    `summary.md`.* Done: "Why it matters" names it.

## Refutation

`review_refutation.md` found no counterexample. Its remark that the mechanism
of part 4 is sign proportional in degenerate cases (`n = 1` or `m = 1`) is
taken up in `claim.md`, "Limits".

## Suggestions

*   1 (Freeman et al. on normalisation constraints), 2 (what the sealed
    refutation's statement says and what its proof shows) and 5 (Bei et al.,
    Theorem 5.3): taken up in `claim.md`; the fifth has a new source record.
*   From the section "Significance": `claim.md`, "Limits", now says how little
    the mechanisms of parts 2 and 4 respond to single-minded voters.
*   3 (a weaker symmetry condition in part 2) and 4 (five projects): not taken
    up. They would change the theorem, and neither is needed for its soundness.
