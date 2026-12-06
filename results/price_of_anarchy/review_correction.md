# Review of the correction of `price_of_anarchy`

This review covers the correction alone: the uncommitted change to `results/price_of_anarchy/claim.md`
and `summary.md` that follows the recheck `review_recheck.md` (`RECHECK: INCONSISTENT`). I read the
recheck, the diff, the text the recheck names, `review_literature.md` and `review.md`, and I read the
text myself: `notes/sources/pollution_shapley/parilina-sedakov-2017.pdf`, the accepted manuscript of
[PSZ17] (DOI 10.1016/j.ejor.2016.09.025), extracted with `pdftotext` to `psz17.txt` in my run
directory.

## What changed

*   **`claim.md`, Baseline, the item [PSZ17].** Removed: "and studied numerically on a pollution
    control model, with and without economic interaction between the players", which the recheck
    found contradicted, and "Its full text is paywalled ... it is unknown whether it treats emission
    bounds that bind, or gives a ratio such as `q_n` or `r_n`", with the two conditionals that
    followed. Added, each with the text it rests on:
    *   what the IDEAS abstract and the GERAD page say, now dated "when this claim was written";
    *   what the GERAD abstract of the working paper says ("with and without economic
        interaction"), attributed to that abstract as `review_literature.md` reports it, and no
        longer to the article;
    *   what the article's text says, from the recheck: an analytic study, with a sensitivity
        analysis of the PoA and its bounds, on a pollution model with Cournot interaction
        (Section 4, Remark 5, Theorem 3, Proposition 1); no case without that interaction; no
        numerical computation (Section 5); interior solutions throughout (Remarks 1 and 6); a
        closed form (35) for its own Cournot model, which is not `q_n` or `r_n`; neither
        `n²/(2n-1)` nor the unboundedness for [PZ03]'s model. So part 3 is not a special case of
        it, and parts 1, 2 and 6 are not in it.
*   **`claim.md`, Baseline, last item.** "apart from what [PSZ17] may contain" becomes "the text of
    [PSZ17], read in full in the recheck, contains no such ratio either".
*   **`claim.md`, Sources.** "(abstract only, on IDEAS; unverified)" becomes "abstract read on IDEAS
    when this claim was written; the accepted manuscript read in full in the recheck ..., which does
    not print the volume, issue or pages".
*   **`summary.md`, "Why it matters".** "only its abstract could be read, so whether it treats
    binding emission bounds is unknown" becomes: its text, read in full in the recheck, assumes
    interior solutions throughout, so it treats no binding emission bounds, and it gives neither
    `n²/(2n-1)` nor `(2n²-2n+1)/n²`.

Nothing else changed: `git status` shows these two files alone, and `python -m loopgt freeze check`
reports "frozen files OK".

## 1. It corrects what the recheck found, as the texts say

Each new sentence about [PSZ17], checked against the manuscript:

| Sentence of the correction | Where I found it in the text | Holds |
|---|---|---|
| analytic sensitivity analysis of the PoA and its bounds | abstract ("We conduct a sensitivity analysis to assess the impact on PoA, and its lower and upper bounds"); Theorem 3, (35), (36); Proposition 1 "Sensitivity analysis" | yes |
| pollution model with Cournot interaction between the revenues | Section 4: "We suppose the presence of an interaction term in players' emissions in the benefit function. This model corresponds to an oligopolistic competition à la Cournot", (25)-(27) | yes |
| no case without that interaction | Remark 5: the "usual assumption" of own-emission revenue is contrasted with "the more general case" treated here; no other case in the text | yes |
| computes nothing numerically; "without specifying the parameter numerical values" (Section 5) | Section 5, verbatim: "everything can be characterized analytically, without specifying the parameter numerical values"; numerical simulations named only as future work for linear-quadratic games; no table or figure in the text | yes |
| interior solutions throughout (Remarks 1 and 6) | Remark 1 assumes the joint optimum and the Nash equilibrium at each node lie in the control sets; Remark 6: "to have interior solution in both solutions in all nodes", kept "in the sequel" | yes |
| (35) is a closed form in the number of players for its own model, not `q_n` or `r_n` | (35): `1 + (m-1)² Σ ϱ^t (α + mϱκΔ(t))² / (4m Σ ϱ^t (α - m²ϱκΔ(t))(α - ϱκΔ(t)))`, a ratio of profits that depends on `m` and on `α, κ, ϱ, T, Δ` | yes |
| neither `n²/(2n-1)` nor the unboundedness for [PZ03]'s model, whose continuous-time game is not an instance of its theorems | the text is a discrete-time game on a binary event tree (Sections 2, 2.1); it does not cite Petrosjan and Zaccour (2003); neither value appears | yes |
| the manuscript does not print volume, issue or pages | cover page: "To appear in: European Journal of Operational Research", PII and DOI only | yes |

The sentence that the recheck found contradicted is gone. Its part that comes from the GERAD
working-paper abstract ("with and without economic interaction") is kept, but now said of that
abstract, as `review_literature.md` lines 43-47 report it, and without "numerically", which neither
that report nor the text supports. That is what the recheck said the sentence may have described.

The recheck also settled hedges that were not contradictions: "it is unknown whether ...", the two
conditionals, "apart from what [PSZ17] may contain", "abstract only ... unverified" in `claim.md`,
and "only its abstract could be read, so ... is unknown" in `summary.md`. Each is replaced by what
the recheck found, and each replacement names `review_recheck.md`. No sentence of `claim.md`,
`evidence.md` (which does not mention [PSZ17]) or the Researcher's prose of `summary.md` still says
that the text could not be read or that what it contains is unknown.

One sentence of this kind is left, rightly. The "Review record" of `summary.md` lists [PSZ17]
under "Unverified sources" for round 2. `auto-research` writes that section from the review
(`loopgt/pipelines/claim_review.py`, `_record_summary`), and it records what the review of round 2
listed, which stays true. It is not the Researcher's prose, and a correction should not rewrite it.

## 2. It changes nothing else of substance

The diff touches the [PSZ17] item and the sentence after it in the Baseline, the [PSZ17] entry
under Sources, and one sentence of "Why it matters". The model, the statement, the six parts, the
Lean names, the sketch, the [PZ03] and [BZ11] items, the title and the review record are unchanged.
`result.json`, `sources.json`, `review.md` and the claim unit are untouched, and the seal holds.

The new conclusion, "So part 3 is not a special case of it, and parts 1, 2 and 6 are not in it",
is new text. But it only states that the antecedents of the two conditionals it replaces are
false, which the recheck establishes ("their antecedents are false") and which I confirmed in the
text. It claims nothing about [PZ03], and it does not say that part 3 is new: the Baseline item on
[PZ03] still says that part 3 follows from [PZ03]'s closed forms by a short computation.

## 3. What was wrong is prose alone

The contradicted sentence described what [PSZ17] does with its own model: numerical or analytic,
and with or without interaction. Nothing rests on it:

*   **Lean.** `Stmt_priceOfAnarchy` and the sealed Setup do not refer to [PSZ17]; the sealed hashes
    are unchanged.
*   **Baseline and bounds.** The claim takes no baseline from [PSZ17] (`sources.json`: empty
    `uses`). Its bounds `r_n` and `q_n` are its own, and its stated baseline for part 3 is [PZ03].
*   **Grade.** `review.md` grades INCREMENTAL because the interior half is a corollary of [PZ03],
    (6) and (10), and the binding half is a standard reduction followed by a one-variable
    maximisation. [PSZ17] entered only as an unverified source that, if it gave `n²/(2n-1)` or the
    unboundedness, would lower the grade to KNOWN. The text gives neither, so the grade stands, and
    the reviewer's "moderate" confidence is confirmed, as the recheck says.

## Remarks (no change asked)

*   The last line of the [PSZ17] item in `claim.md` (line 114) is longer than the other lines of
    the file. This is a matter of layout only.
*   "(35), is a function of the number of players" is accurate, but (35) also depends on `α, κ, ϱ,
    T` and the decay rates. It could say "a function of the number of players and the other
    parameters". The recheck uses the same words, and the sentence does not suggest that (35) is
    `q_n` or `r_n`.
*   Outside this correction: `summary.md` says "Review level. `draft`: the claim unit is neither
    sealed nor frozen", which is stale since the seal of 2026-12-05. That sentence does not concern
    a source, the recheck does not settle it, and so it is not part of this correction.

VERDICT: APPROVE
