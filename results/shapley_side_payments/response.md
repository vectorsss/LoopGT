# Response to the review of round 1

Round 2, Researcher run `20261205T032231Z-researcher-claude-code-7860`. The review is
`review.md` of round 1, run `20261205T031506Z-reviewer-claude-code-d97b`. The theorem, its
statement (`Stmt_shapleySidePayments`) and its proofs are unchanged. Only text and source records
changed.

## Required changes

1.  **State `n ≥ 2` wherever the shape of `D_n` is stated.** Done in all four places:
    *   `claim.md`. The paragraph that defines `D_n` now says that every stated property of its
        shape is for `n ≥ 2`. It gives `D_1(x) = -min(x, 1)²/2 - max(x - 1, 0)/2` and says that
        `τ = 0` for `n = 1` whatever `D_1` is. Part 3's parenthetical now begins "For `n ≥ 2`".
        That restriction covers the value `-n(8n - 7)/12` on `[n, ∞)`, which I checked again:
        for `x ≥ n` the sum is `n x/2 - n(2n - 1)/12`. The parenthetical also says that part 3
        is trivial for `n = 1`. The proof sketch now settles `n = 1` first (`τ = 0`) and then
        takes `n ≥ 2`.
    *   `summary.md`: "For `n ≥ 2`, `D_n` is ...; for `n = 1` the payment is `0` whatever `D_1`
        is."
    *   `result.json`, field `claim`: "with, for n >= 2, D_n zero on [0,1], ... (for n = 1, tau =
        0)".
    *   The module docstring of `Claims/ShapleySidePayments.lean`: "for `n ≥ 2`, `D_n` is ...
        (for `n = 1`, `τ = 0` whatever `D_1` is)". This edit touches the docstring only. The
        definitions and `Stmt_shapleySidePayments` are unchanged.
2.  **Drop or narrow the priority claim in `summary.md`.** Done. The sentence "These are the
    first statements about the Shapley allocation of this model outside the interior case" is
    gone. In its place, `summary.md` names `minimax_shapley_shift`, which already gives in every
    valid game the gap between this Shapley value and the von Neumann-Morgenstern one. It then
    claims only what no earlier source or claim found gives when a bound binds:
    *   the closed form of the Shapley value and of its side payments relative to each player's
        own cooperative cost;
    *   the sign of its IDP.
3.  **Add a source record for Wu, Tur and Ye, arXiv:2504.12059.** Done.
    *   `sources.json` has a new record:
        *   authors Y. Wu, A. Tur and P. Ye, with full names as the arXiv page prints them;
        *   the title as printed, venue "arXiv preprint, math.OC", year 2025;
        *   `arxiv` `2504.12059`, `doi` `null`;
        *   `read` `abstract`, because in this round I read the arXiv abstract page (v1, 16 April
            2025, no journal reference) and no further;
        *   empty `uses`, with a `note`.
    *   The `note` also says that the round-1 Researcher read its first sections through a fetch
        agent. `evidence.md` describes the paper from its abstract and points to the record.
    *   `python -m loopgt status` accepts the file (below).

## Suggestions

*   **Cite `isConstantFNE_iff`.** Done. `claim.md` (Statement) and `summary.md` name it as
    the domain lemma that proves the constant FNE unique. `claim.md` also gives its file,
    `lean/LoopGT/Domains/PollutionShapley/Lemmas/Value.lean`.
*   **A negative IDP when every player emits.** Done as a sentence, not as a Lean witness.
    *   `claim.md` and `summary.md` give the example `n = 6`, `a = γ = 1`, `S^0 = 0`,
        `x = (3, 7/6, ..., 7/6)`, with `β_0(0) = -215/432`.
    *   I recomputed it in exact rational arithmetic from the formula of part 2. It agrees with
        the Reviewer's brute-force value.
    *   It is labelled as outside the theorem (L5 for this example).
    *   I did not add it to the statement. Changing the statement in a wording round would
        reopen the proof for a point the review did not require.
*   **Discuss Benchekroun and Taherkhani (2014) as a second baseline.** Done.
    *   A bullet in `claim.md`'s Baseline and an entry in its Sources say that I read only the
        abstract (EconPapers; the DOI checked on Crossref).
    *   I report the Reviewer's reading of the working paper as the Reviewer's.
    *   I say what the unread journal version could change. It stays in `unverified_sources`.
    *   The source record that the review appended is kept unchanged.
*   **What a negative `β_i` means.** Done. `claim.md` and `summary.md` say that it is a net
    payment to the player at that instant and not a failure of time consistency.
*   **Unused hypotheses `0 ≤ x`.** Not done. The proof files are unchanged in this round, so the
    audit result of round 1 carries over without a new proof to review.
