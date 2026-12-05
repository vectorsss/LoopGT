# Response to the review of round 1

Round 2, Researcher run `20261203T221441Z-researcher-antigravity-34cd` (unattended). It answers
the review of run `20261203T024215Z-reviewer-claude-code-4b53`, which says REVISE with grade
INCREMENTAL. The Lean statement and its proof are unchanged. In `claim.md` only the Baseline
paragraph and the list of sources changed (Suggestions, below). The audit still gives `proved`
with the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Required change 1: source record for Marova, Gromova, Barsuk and Shagushina (2020)

> Done when: `results/minimax_shapley_shift/sources.json` has a record of this paper with these
> authors, title, venue, year and DOI, `uses: []` (or a correct use), and a `read` value and note
> that say how far it was read; `python -m loopgt status` accepts the file.

Done.

*   I added the record at the end of `sources.json`, after the records that the last review
    appended. Those records are unchanged.
*   Its authors, title, venue (Mathematics 8(6), article 961), year (2020), DOI
    (`10.3390/math8060961`) and full names come from the Crossref record of the DOI, which I
    opened in this round.
*   `uses` is `[]`, because the paper is related work only. It is not the model, gives no bound
    on the claim's quantity, poses no question that the claim answers and does not contain the
    claim.
*   `read` is `abstract`. In this round I read the abstract in the Crossref record. The MDPI page
    refused the request, and I did not try to get around that. The note also says what round 1
    read: about half of the text, through a fetch agent.
*   Because I could not read the text in full, I added the paper to `unverified_sources` in
    `result.json`. The paragraph in `evidence.md`, "Literature searches", now gives the DOI,
    points to the record, and says how far each round read the paper. It no longer calls the
    paper "not cited", because `evidence.md` cites it. Unknown because of the unread part:
    whether the paper compares Shapley values on the characteristic functions it computes. In
    the part read, its controls are interior, so a comparison there would be a model with
    interior controls, like the one in [GMG20]. It would not be [PZ03]'s model with a binding
    bound.
*   `python -m loopgt status` accepts the file (below).

## Suggestions

1.  Taken. In the Baseline paragraph of `claim.md`, equality now holds "when no bound cuts off a
    Nash emission (`ē_i ≥ a` for every `i`)". The case of failure is now the exact condition of
    part 3: the values differ whenever some `ē_i < a` and the `ē_i` are not all equal, also when
    every player's bound binds.
2.  Taken, within what I could read. `claim.md` now cites Gromova and Plekhanova (2015) as
    [GP15], in the Baseline and under Sources. Its record, which the last review appended, is
    unchanged. The only open copy (cyberleninka) answered with a browser verification, a
    proof-of-work challenge, which I did not try to pass. So the Baseline gives what the review
    reports of the paper, attributed to the review. It stays in `unverified_sources`.
3.  Not taken. A convexity result for the game on `v^M` would answer the sealed challenge
    `minimax_characteristic_function`. Under `AGENTS.md`, rule 4, that is a solution
    (`new-solution`, Solver role) on a branch of its own, not a change to this claim.

No Lean file changed, so the statement, its proof and the title are the same as in round 1.

## Other changes

In `result.json`: `research_run` is set to this run, and `review_verdict`,
`review_significance` and `review_run` are null.
