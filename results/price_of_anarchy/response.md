# Response to the review of round 1

Review: `results/price_of_anarchy/review.md`, run `20261203T233343Z-reviewer-claude-code-b589`,
`SIGNIFICANCE: INCREMENTAL`, `VERDICT: REVISE`. This round (run
`20261205T022137Z-researcher-claude-code-247c`) changes only the text of the result. The claim
unit, its statement file and its proof are unchanged.

## Required changes

1.  **[wording] Name the restriction to equilibria constant in the stock in the title; drop the
    unqualified uniqueness.** Done.
    *   The `title` of `result.json` and the headings of `claim.md` and `summary.md` now read
        "Price of anarchy n²/(2n-1) of the Petrosjan-Zaccour pollution game at constant
        equilibria" (89 characters). The `claim` field of `result.json` and the statement in
        `summary.md` say "the feedback Nash equilibrium in strategies constant in the stock".
    *   `claim.md`, Model, now says that the equilibrium is the stationary feedback Nash
        equilibrium in strategies constant in the stock, that it exists and is unique among the
        strategies constant in the stock, that the Setup restricts [PZ03], Step 2, to this class,
        and that stock-dependent stationary feedback equilibria, if any exist, are not covered
        (open challenge `stock_dependent_feedback_equilibria`). `summary.md` says the same.
    *   The phrase "(the definition of [BZ11], Definition 2, with the equilibrium unique)" is
        replaced: [BZ11] takes the worst case over all equilibria, and the claim is that price of
        anarchy restricted to the equilibria constant in the stock, of which there is one.

2.  **[wording] Correct the false identity in the sketch.** Done. The sketch in `claim.md` now
    gives `r_n D - N = (r_n - 1) x² / 2 ≥ 0` for `x ≤ 1`, where `N = D = x²/2`. I rechecked the
    other two pieces by hand: `(n x - (2n-1))² / (2(2n-1))` on `[1, n]`, and on `x ≥ n` an
    increasing affine function whose value at `x = n` is `(n-1)⁴ / (2(2n-1))`. The interior identity
    `q_n D - N = (n-1)² (x - n) / n` also holds.

## Suggestions

*   **Cite Parilina, Sedakov and Zaccour (2017).** Done. I read its abstract on IDEAS and the
    GERAD page of its working paper (Cahier G-2016-15). The DOI only redirects to the paywalled
    publisher page, and neither page links a free PDF. `claim.md` (Baseline, Sources) and
    `summary.md` now discuss it as the closest work and say what is unknown because of it. The
    Reviewer's record in `sources.json` is kept unchanged, with no second record. The entry stays
    in `unverified_sources`.
*   **"Is attained at" instead of "the worst case has".** Done. The sketch now says that `r_n` is
    attained at `S = 0` with every `x_i ∈ {0, 2 - 1/n}` and at least one positive, for example
    every `x_i = 2 - 1/n`.
*   **A `contains_result` use on [PZ03].** Done: `{"role": "contains_result", "place":
    "Section 5, (6) and (10)", "value": null}`, for the interior half.
*   **A stronger claim over all stationary feedback equilibria.** Not taken up. It depends on the
    open challenge `stock_dependent_feedback_equilibria` and would be a new candidate on its own
    branch, not a revision of this one.
