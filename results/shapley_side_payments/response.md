# Response to the second review

This is a revision that the operator asked for. Researcher run:
`20261207T063648Z-researcher-claude-code-058c`.

The review answered here is the blind second review of run `20261206T144542Z-reviewer-codex-57f9`.
Its files are in `runs/20261206T144542Z-reviewer-codex-57f9/`, and the operator passed it to this
round as `notes/shapley_side_payments_second_review.md`. It is not on this branch. It gave
`SIGNIFICANCE: SUBSTANTIVE` and `VERDICT: REVISE`. The claim's own last review, round 2, had given
APPROVE.

This round makes the two required changes of that review and nothing else. The claim unit, the
Lean statement `Stmt_shapleySidePayments`, the proofs and `evidence.md` are unchanged. The changed
files are `claim.md`, `summary.md`, `sources.json`, `result.json` and this file.

## Required changes

### 1. [wording] Include active equality cases in the interpretation of `InteriorEmissions`

> In `claim.md` and `summary.md`, replace the assertions that `ē_i≥na` means no emission bound
> binds with a precise description such as "the unconstrained cooperative emissions are feasible,
> including zero at equality." Preserve the non-strict inequalities of the theorem. Check the
> explanatory three-case zero-transfer classification as well as its short parenthetical
> descriptions.
> Done when: both files correctly classify the example `n=2`, `a=1`, `ē=(2,3)` as a zero-transfer
> case with one active cooperative lower bound, and neither equates `ē_i≥na` with strictly interior
> cooperative emissions.

Done. I checked the example first. For `n = 2` and `x ≥ 2`, `D_2(x) = (x - 1/2) - (x - 1) - 2 =
-3/2`, so `τ = (0, 0)` at `x = (2, 3)`. The cooperative emissions `max(0, ē_i - 2)` are `(0, 1)`, and
player `0` emits at its lower bound.

*   `claim.md`, part 4 of the Statement:
    *   it now says that the inequalities are not strict;
    *   it says that `InteriorEmissions` means the unconstrained optimum of every coalition is
        feasible, not that every emission is strictly inside its bounds;
    *   it says that a player with `ē_i = n a` emits `e^I_i = 0` in the grand coalition's optimum,
        at an active lower bound;
    *   it works the example `n = 2`, `a = 1`, `ē = (2, 3)`: capacities differ, not all are at
        most `a`, the cooperative emissions are `(0, 1)` with player `0`'s lower bound active, and
        `τ = (0, 0)`.
*   `claim.md`, the three-case paragraph after the Statement. "when no bound binds in any
    coalition's optimum" is gone. The three cases are now a list:
    *   every `ē_i ≤ a`, where no player emits at the Nash equilibrium;
    *   every `ē_i ≥ n a`, where the unconstrained optimum of every coalition is feasible, with
        zero cooperative emission at an active lower bound at equality, as in the example of
        part 4;
    *   all `ē_i` equal.
*   `claim.md`, Baseline, first bullet. It now writes `InteriorEmissions` as "every `ē_i ≥ n a`,
    equality included". The games outside it are those in which the unconstrained optimum of
    some coalition is infeasible. The text no longer says "the games in which a bound binds".
*   `summary.md`, Statement:
    *   the parenthetical "(no bound binds)" is replaced by "the unconstrained optimum of every
        coalition is feasible, including a zero cooperative emission at equality";
    *   the first case has its parenthetical "no player emits at the Nash equilibrium";
    *   two new sentences say that the inequalities are not strict and that the second case does
        not mean strictly interior emissions;
    *   it gives the example `ē = (2, 3)` with the same classification as `claim.md`.
*   `summary.md`, Why it matters. "Once an emission bound binds unevenly, the Shapley value
    requires a constant stream of payments" is wrong when a lower bound is active at equality, as
    in the example. It now reads "Outside three cases (every `ē_i ≤ a`; every `ē_i ≥ n a`, where
    the unconstrained optimum of every coalition is feasible; all `ē_i` equal), the Shapley value
    requires a constant stream of payments."

The theorem's inequalities stay non-strict, and the Lean files are unchanged. The Lean docstring
of the claim file labels the second case `InteriorEmissions` and does not describe it, so it did not
need the change.

### 2. [wording] Give the Benchekroun–Taherkhani working paper its own source record

> The existing record identifies the 2014 journal article, also links and describes the 2013
> working paper as read, and retains the journal article in `unverified_sources`. Under
> `docs/source_records.md`, "One record, one text," this is precisely when the versions must be
> separate. This does not require obtaining or reading the journal version.
> Done when: `sources.json` has a distinct 2013 CIREQ Cahier 03-2013 record with null DOI and the
> working-paper URL, the 2014 record identifies the unread journal version with DOI
> `10.1007/s13235-013-0085-8`, and the baseline discussion attributes the inspected interior
> restriction to the working paper without claiming that the journal text was checked. The
> records' `read` fields should reflect the Researcher's own access, with any reliance on the
> Reviewer's reading stated in their notes.

Done.

*   **New 2013 record.** `sources.json` has a new record for the working paper:
    *   venue "CIREQ working paper, Cahier 03-2013, Université de Montréal", year 2013;
    *   `doi` and `arxiv` `null`;
    *   one link, https://cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf. It is the
        HTTPS non-`www` URL, which I fetched in this round. The old `http://www.` link is gone.
    *   `read`: `full`. I read the PDF myself in this round: Sections 1 and 2 in full, the
        statements of Sections 3 to 6, the conclusion and Appendix A. I searched the other
        appendices for "interior", "binding", "transfer" and "negative". I read condition (11)
        from a rendered image of page 6, because the text extraction drops the Greek letters. It
        says `π/(γ(ρ+δ)) ≤ ē_i` for all `i`, with `π = Σ_j π_j` ((8)). The inequality is not
        strict, so with common damages (11) is `InteriorEmissions`, equality included.
    *   The note says what I read, why the paper is cited, and that the Reviewer of round 1 also
        read it. My reading does not rely on that Reviewer's.
    *   `full_names` (Hassan Benchekroun, Farnaz Taherkhani) are as the PDF prints them.
*   **The 2014 record.** It now identifies the journal article alone:
    *   DOI `10.1007/s13235-013-0085-8`; venue Dynamic Games and Applications 4(1), pages 32-57;
        year 2014;
    *   links: the DOI and the EconPapers page, both opened in this round;
    *   `read`: `abstract`. I read the abstract on the Springer page and on EconPapers, and the
        metadata on Crossref. I did not read the journal text.
    *   The note no longer describes the working paper. It points to the working paper's own
        record.
    *   The note also mentions the recheck run `20261206T195306Z-reviewer-claude-code-1566`
        (`review_recheck.md`, already in this unit). That run reports reading a copy of the
        journal article. The note gives this as the recheck's reading and says that the record
        does not rely on it.
*   **`unverified_sources`.** I put the journal article back in `unverified_sources`, because I
    could not read it myself. `docs/source_records.md` says that the Researcher starts the list
    with what it could not read. The recheck had emptied the list. The next review replaces it
    with its own.
*   **Baseline.** The `claim.md` bullet is split into [BT13] (the working paper) and [BT14] (the
    journal version).
    *   It attributes the interior restriction, with its quotation and its (11), to the working
        paper, which I read.
    *   For the journal version it says that I read only the abstract, that I did not read its
        text, and that nothing in the claim rests on that text.
    *   It names the recheck's report on the journal copy as that run's reading, not mine.
    *   The Sources list has separate entries [BT13] and [BT14].

## Not changed

The review's suggestions are not part of this round, which makes only the quoted changes:

*   the positive-stock five-player example;
*   the wording "cost at the canonical cooperative emissions";
*   the review-level sentence of `summary.md`. `python -m loopgt levels` now reports the Setup at
    `human`, but `summary.md` still says `agent`.

The Petrosyan–Zaccour (2018) handbook chapter keeps its record. The result's own files do not cite
it, so I did not add it to `unverified_sources`.
