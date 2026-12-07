# Review: `shapley_side_payments`

Reviewer run `20261207T073706Z-reviewer-claude-code-1795`. This is the review of the operator's
revision round, research run `20261207T073145Z-researcher-claude-code-0935`. That round answers the
review of run `20261207T071906Z-reviewer-codex-2ea8` (`SUBSTANTIVE`, `REVISE`, two wording changes).
The unit reviewed:

*   `domains/pollution_shapley/claims/shapley_side_payments.json`;
*   `lean/LoopGT/Domains/PollutionShapley/Claims/ShapleySidePayments.lean`;

both at commit `9b8e4fb`. `git log` shows that neither file, nor the proof folder
`Claims/ShapleySidePayments/`, has changed since `5983ce6`. The last round changed only `claim.md`,
`summary.md`, `result.json` and `response.md` (`git diff 70e09cd 9b8e4fb --stat`).

## How I worked

1.  I read `claim.md`, the claim unit's JSON and its statement file, nothing else of the result.
2.  I did my own literature search and wrote `review_literature.md`. I replaced the previous
    Reviewer's file of that name. I did not open `domains/pollution_shapley/frontier.md`, then or
    later.
3.  Then I read the rest of `results/shapley_side_payments/`: `response.md`, the previous
    `review.md`, `summary.md`, `result.json`, `sources.json`, `evidence.md` and the Explorer's
    `review_refutation.md` of this round. I also read the sealed `Setup.lean`.
4.  `response.md` answers a review that is not on this branch. That review's files are in this
    work tree, under `runs/20261207T071906Z-reviewer-codex-2ea8/`, so I read its `review.md`
    there. I also read its extracted texts of [BT13], [LPHBA18] and Zaccour's tutorial
    (G-2007-92).

Nobody was watching the run, so I made every decision below myself. One slip, now corrected: my
first write of `review_literature.md` used a wrong absolute path, outside this work tree. I moved
the file into `results/shapley_side_payments/` and removed the empty directories that the write
had created. No other file outside the work tree was touched.

## Earlier required changes

These are the two required changes of the review `20261207T071906Z-reviewer-codex-2ea8`, which
`response.md` quotes. I checked each against its "Done when".

1.  **[wording] Stop calling the stock-dependent-equilibrium challenge open.** Done.
    *   `claim.md` (the bullet on `eN`) and `summary.md` (end of Statement) no longer say "open
        challenge" or "if any exist".
    *   Both now say three things:
        *   stock-dependent feedback equilibria are outside this theorem's scope;
        *   the sealed solution `stock_dependent_feedback_equilibria_proof` proves that some valid
            game has one, in locally Lipschitz stationary strategies, depending on the
            nonnegative stock;
        *   neither that solution nor this claim settles the characteristic function, the Shapley
            value or the IDP built on such an equilibrium.
    *   I checked those three statements against the challenge's `stmt`, which is
        `Witness family (fun G => ∃ φ, IsStationaryFNE G φ ∧ DependsOnStock G φ)`, with
        `DependsOnStock` requiring `0 ≤ S`, `0 ≤ S'`. `sealed.lock` has the entry
        `pollution_shapley:stock_dependent_feedback_equilibria_proof`, and my audit proves the
        challenge's calibration. Accurate.
2.  **[wording] Give the Setup's review level correctly in the summary.** Done.
    *   `summary.md` says that the claim is `draft` and the Setup `human`.
    *   `python -m loopgt levels`, run in this review, prints `pollution_shapley human` and
        `pollution_shapley:shapley_side_payments draft`.

The changes of earlier rounds (the equality cases of `InteriorEmissions`, the separate record of
[BT13]) are still in place. `claim.md` part 4, the three-case list, `summary.md` and the records
in `sources.json` all still carry them.

## Soundness

### Verification

*   `python -m loopgt audit pollution_shapley`, run in this review from the repository root,
    exits 0.
    *   All 38 targets are `proved`.
    *   `LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments` is `proved`. Its axioms
        are `propext`, `Classical.choice` and `Quot.sound`, with no literature axioms.
    *   The only warning is that this unit is a draft.
*   `python -m loopgt freeze check`: "frozen files OK".
*   No certificates are cited, and the domain has no checker, so `verify` has nothing to check.
    The trust level is L1. The one example outside the theorem (`n = 6`, `-215/432`) is labelled
    L5 where `claim.md` states it.

### My reading of the Lean statement

`Stmt_shapleySidePayments`, read from the Lean files alone.

`family` is the Setup's `Game` with `Game.Valid`:

*   `n ≥ 1`;
*   `ρ, δ, γ, π > 0`;
*   `ē_i ≥ 0`;
*   `S^0 ≥ 0`.

The notation:

*   `a = nashThreshold G = π/(γ(ρ+δ))` and `x_i = ē_i/a`.
*   `kink x k = x²/2 - max(x-k, 0)²/2`.
*   `transferIndex n x = (Σ_{k∈[1,n)} kink x k)/(n-1) - (n/2) max(x-1, 0) - min(x, n)²/2`. For
    `n = 1` the sum is empty and Lean's division by `0` gives `0`.
*   `transfer G i = γa²/ρ · (D_n(x_i) - (Σ_j D_n(x_j))/n)`.
*   `coopEmission G i = max(0, ē_i - n a)`.

The statement is a conjunction of six parts.

1.  **`Witness family (∃ i, τ_i ≠ 0)`:** some valid game has a nonzero transfer.
2.  **`Witness family True`:** some valid game exists.
3.  **`Holds family True (…)`.** In every valid game all of the following hold:
    *   there is an `eN` with `IsConstantFNE eN`. That is, the constant profile is admissible,
        and for every `S ≥ 0`, `t ≥ 0` no admissible path of player `i` lowers `playerCost i`
        while the others emit `eN`;
    *   `Σ_i τ_i = 0`;
    *   for every `eN` with `IsConstantFNE eN`:
        *   for all real `S` and `t` (negative too), every `e` with
            `IsCooperativeOptimal e S t` (admissible and minimising the grand coalition's
            discounted cost) and every `i`: `shapley eN i S t = playerCost i e S t + τ_i`.
            `shapley` is the Setup's weighted sum over coalitions of `charFun`. `charFun` gives a
            singleton its Nash cost and any other coalition `K` the infimum of `K`'s cost over
            admissible paths with the outsiders at `eN`.
        *   for every `eI` with `IsCooperativeOptimal eI S^0 0`, every `i` and every `t ≥ 0`:
            `idp eN eI i t = γ/2 (coopEmission i - ē_i)² + π · coopStock eI t + ρ τ_i`. Here
            `idp` is `ρ φ_i(S^I(t), t) - derivWithin (φ_i(S^I(·), ·)) (Ici 0) t`.
    *   for all `i, j`: `ē_i ≤ ē_j → τ_j ≤ τ_i`;
    *   for all `i, j`: `ē_i < ē_j → ē_i < n a → a < ē_j → τ_j < τ_i`;
    *   `(∀ i, τ_i = 0) ↔ (∀ i, ē_i ≤ a) ∨ InteriorEmissions ∨ (∀ i j, ē_i = ē_j)`.
        `InteriorEmissions` is `∀ i, n π/(γ(ρ+δ)) ≤ ē_i`, that is `∀ i, ē_i ≥ n a`, non-strict.
4.  **`Witness family (n ≤ 4)`.**
5.  **`Holds family (n ≤ 4) (…)`.** In every valid game with `n ≤ 4`: for every `eN` with
    `IsConstantFNE`, every `eI` with `IsCooperativeOptimal eI S^0 0`, every `i` and every
    `t ≥ 0`, `0 ≤ idp eN eI i t`.
6.  **For every natural `n ≥ 5`, a `Witness`:** some valid game has `numPlayers = n`, an `eN`
    with `IsConstantFNE`, an `eI` with `IsCooperativeOptimal eI S^0 0`, and some `i` with
    `idp eN eI i 0 < 0`.

How this compares with the text:

*   Parts 1 to 5 of `claim.md`, the docstring, `summary.md` and the `claim` of `result.json` say
    exactly this.
*   The text adds two things that are not in the statement, and it names their sources:
    *   the uniqueness of `eN` (the domain lemma `isConstantFNE_iff`, `Lemmas/Value.lean:97`,
        which states `IsConstantFNE eN ↔ eN = nashEmissions`);
    *   the shape of `D_n` for `n ≥ 2`, which only explains part 3.
*   I checked the shape of `D_n` by hand. On `[n, ∞)`, `g(x, k) = kx - k²/2`. That gives
    `D_n = xn/2 - n(2n-1)/12 - (n/2)(x-1) - n²/2 = -n(8n-7)/12`. On `[0, 1]` every term
    cancels to `0`.
*   The gloss "positive `τ_i`: player `i` pays" is the sign of `φ_i - W_i` for an allocated cost.

I found no place where the text claims more than the statement.

### Faithfulness

*   The statement is about the sealed Setup's own objects, with no added hypothesis.
*   The restriction to equilibria constant in the stock is the Setup's `IsConstantFNE`. It is
    named in the first paragraph of `claim.md` and in the summary's first sentence.
*   No Core predicate expresses the identities of parts 1 and 2, so `Holds` is the right form.
    Each `Holds` has its `Witness` for the same condition (`True`, `n ≤ 4`), as rule 2 asks, and
    the audit reports no `vacuous`.
*   This is not a generalisation, so `Weaker` and `StrictlyWeaker` do not apply.

### Hypotheses

Every hypothesis can hold, and every bound type has an element.

*   **A valid game:** `n = 2`, `ρ = δ = γ = 1`, `π = 2` (so `a = 1`), `ē = (0, 2)`, `S^0 = 0`.
*   **`IsConstantFNE`** holds for `eN_i = max(0, ē_i - a)` (`isConstantFNE_iff`).
*   **`IsCooperativeOptimal e S t`** holds, in every subgame, for the constant profile
    `max(0, ē_i - n a)`. The proof proves this, and the audit checks the proof.
*   **The strict clause of part 3** holds in the game `ē = (0, 2)`: `0 < 2`, `0 < 2a`, `2 > a`.
*   **Each disjunct of part 4** can hold: `ē = (0, 0)`; `ē = (2, 3)` with `a = 1`; equal `ē`.
*   **Part 5** holds for any valid game with `n ≤ 4`.

### The Explorer's refutation attempt, checked

The Explorer of this round (run `20261207T073249Z-explorer-claude-code-dfa7`) reports
`HYPOTHESES: satisfied` and `REFUTATION: none`. It found no counterexample, so there is none to
confirm. I recomputed every instance it gives with my own script,
`runs/20261207T073706Z-reviewer-claude-code-1795/scratch/check.py`; its output is in
`check_out.txt` there.

How the script works:

*   It uses exact rationals.
*   Coalition values come from the raw parameters `(ρ, δ, γ, π, ē, S)`. Members of `K` emit
    `clip(ē_l - |K|a)`, and singletons and outsiders emit `clip(ē_l - a)`. With constant
    emissions `c`, a player's cost is `γ/(2ρ)(c_i - ē_i)² + πS/(ρ+δ) + πΣc/(ρ(ρ+δ))`.
*   The Shapley value is brute force over all `2^n` coalitions with the Setup's weights.
*   The IDP at a point `s` of the cooperative path is `ρ φ_i(s) - φ_i' · (Σ e^I - δ s)`. The slope
    `φ_i'` is taken from the brute-force `φ_i` at `S = 0` and `S = 1`.
*   It uses neither `D_n` nor the claim's formula for `φ`.

The Explorer's instances, all confirmed:

*   `n = 2`, `ē = (0, 2)`, `a = 1`: `τ = (3/4, -3/4)`.
*   Part 4's example, `ē = (2, 3)`: `e^I = (0, 1)`, `τ = (0, 0)`.
*   `n = 5`, `ē = (7/3, 0, 0, 0, 0)`, `S^0 = 0`: `β_0(0) = -2/15`.
*   `n = 6`, `ē = (3, 7/6, …, 7/6)`: `β_0(0) = -215/432`.
*   The witnesses `ē = ((n-1)/2, 0, …)` give `-5/6, -13/7, -203/64, -43/9, -267/40` for
    `n = 6..10`. Each is below the claim's bound `(n-1)(5-n)/8`.

The Explorer did not cover four kinds of case: `n ≥ 8` with arbitrary capacities, the edges of
part 3's strict clause, the point where part 5's `n = 4` bound vanishes, and `S^0 > 0` in part 5.
I tried all four.

*   **`n ≥ 8`.** 260 random games, `n ∈ {1, …, 11}`, about half of them with `n ≥ 8`. The
    parameters `ρ, δ, γ, π` are random rationals, and `ē_i` are random multiples of `a/6`. Ties
    were forced in 30% of games, all-interior profiles in 15%, and all `ē_i ≤ a` in 10%. `S^0` is
    random, and a random `S` (negative too) was used for `n ≤ 9`. I checked parts 1 to 4 and
    part 5 for `n ≤ 4`. The IDP was checked at `S^0` and at a later point of the path. There
    were 0 failures.
*   **The edges of part 3's strict clause.**
    *   With `ē_i = n a < ē_j` (`ē = (3, 4, 5)`, `n = 3`), `τ = 0`.
    *   With `ē_i < ē_j = a` (`ē = (0, 1/2, 1)`), `τ = 0`.

    So the strict clause would be false without either hypothesis, and the claim states both.
*   **Mixtures across the plateaus.** These have nonzero `τ`, and the right-hand side of part 4 is
    false for them, as it must be.
    *   `ē = (1, 3, 3)`, `n = 3`: `τ = (17/6, -17/12, -17/12)`.
    *   `ē = (1, 2)`, `n = 2`: `τ = (3/4, -3/4)`.
*   **`n = 1`.** With `ē = 7`, `τ = 0` and `β = 1/2`. With `ē = 0`, `β = 0`. Lean's `1/0 = 0`
    convention does no harm.
*   **Part 5 at `n = 4`.** The sketch's lower bound `(x-3)²/8` vanishes at `x = 3`, so I looked
    there. `ē = (3, 0, 0, 0)` and `(3, 1, 1, 1)` both give `β_0(0) = 7/8 > 0`: the bound is not
    tight there. A scan of `x_0 ∈ [0, 4]` in steps of `1/48`, with the others at `0`, `1/2` or
    `1`, gives a minimum of `β_0(0) = 0`, at `x_0 = 0`. This agrees with the claim's "`≥ 0` with
    equality at `x = 0`".
*   **`S^0 > 0` for the `n = 5` witness.** At `S^0 = 1/20`, `β_0(0) = -1/30`. In general it is
    `-2/15 + π S^0/(γa²)`. So the `n = 5` witness needs a nearly clean initial stock.
    *   The claim names `S^0 = 0`, so this is not an overstatement.
    *   The previous review's check of `ē = (7/3, 101/100 × 4)`, from run `codex-2ea8`, gives
        `β_0(0) = -33997/300000`, and I confirm that value. So at `n = 5` the effect survives
        players who all emit, though only barely.

No counterexample was found. The Lean proof covers what sampling cannot: real parameters, every
`t ≥ 0`, and optimal profiles that differ from the constant one on a null set.

### Honest labelling

*   **Title.** "Side payments of the Petrosjan-Zaccour Shapley value when emission bounds bind"
    names the subject. The theorem holds in every valid game, and the summary says "whether or
    not an emission bound binds". The text does not suggest that `τ ≠ 0` whenever a bound binds:
    the worked example `(2, 3)` says the opposite.
*   **Assumptions.** Each assumption is named where the result is stated:
    *   `Game.Valid`;
    *   the constant FNE, with the scope note on stock-dependent equilibria;
    *   `n ≥ 2` for the shape of `D_n`;
    *   `S^0 = 0` in the part 5 witness and in the L5 example of `claim.md`.
*   **Trust level.** L1 for the theorem. The one numerical example is labelled L5.
*   **Known results.** The interior case of part 4 is credited to [PZ03] (15) as a short
    corollary, which it is. `claim.md` says that negative IDPs are a known general concern, and
    it says it cites no source for that because it read none. That is honest. A readable source
    for it exists, though: Zaccour's tutorial, G-2007-92, Section 6.1. It is a suggestion below.
    Part 5 does not follow from it, so citing it is not a required change.
*   **Review level.** `draft` for the claim and `human` for the Setup. Both are correct.

### Source records

I checked each record in `sources.json` against Crossref metadata, fetched in this run, and
against the texts I could read (table below).

*   The DOIs resolve to the texts named, with the right authors, titles, venues, volumes, pages
    and years.
*   For [BT14], Crossref's `issued` date is 2013-07-09 (online first). The record's 2014 is the
    year of the issue 4(1), which is acceptable.
*   For [BT13] and [LPHBA18] I read the texts that the previous Reviewer extracted, in this work
    tree. The quoted passages are there: [BT13] "We shall focus on interior solutions" and its
    (11), Appendix A "for an interior solution"; [LPHBA18] (35).
*   The arXiv record 2504.12059 matches the arXiv API: authors, title, and v1 of 16 April 2025.

No record has an `improved_to` or `answered` use. The claim does not say that it improves a
published bound or answers a posed question; it says that no source found treats the binding case.
So none is missing. The title of `result.json` claims no more than the theorem.

## Significance

*   **Novelty (criterion 4).** The strongest baseline is [PZ03] Section 5, with its interior
    closed forms and (15). The same interior restriction, non-strict, is in [BT13] (11) and in the
    restatement [LPHBA18] (35). Iljina and Kozlovskaya (CGTM 3, 2010), on the same game, derive the
    Nash strategy from an unconstrained first-order condition (read through a subagent from an OCR
    copy).
    *   None of these computes the Shapley value when a bound binds, compares it with own
        cooperative cost, or studies the sign of the IDP of this model.
    *   Zaccour's tutorial (G-2007-92, Section 6.1) says in general that IDP values "are not
        constrained to be nonnegative" and "one cannot exclude a priori" negative payments. It
        does not show that they occur in [PZ03]'s own model.
    *   Xu and Tur (Games 17(3) 28, 2026) is the newest neighbour (abstract only). It has emission
        caps, but in another model: a random switch in the damage weight, with a worst-case
        characteristic function. It cannot give this claim's Nash-based Shapley value.
    *   The claim therefore extends a published closed form, [PZ03] (15), to the region that the
        source's own constraints `0 ≤ e_i ≤ ē_i` allow but its formulas exclude. There the
        conclusion differs: transfers are needed, and for `n ≥ 5` the IDP can be negative.
*   **Meaningful (criterion 5).** The new region is the asymmetric one: some `ē_i < n a` with
    capacities not all equal. That is the natural case for countries of different sizes, and it
    widens with `n`. The `iff` of part 4 and the direction of transfers hold throughout it. Part 5
    is sharp at `n = 5`, but at `n = 5` it needs a nearly clean initial stock and small players.
    For `n ≥ 6` the margin is large, and it does not need players that emit nothing.
*   **Not a standard trick (criterion 6).** Each step is standard: the linear-state reduction,
    the clipping of a separable quadratic, Shapley values of a size-dependent additive game and of
    a cut game, and an Abel summation. The rubric's corollary clause is about "closed forms that
    the source prints, over a region that the Setup assumes", and that does not apply here. The
    source prints no closed form outside the interior region, and the Setup does not assume that
    region.

**Strongest reason for a lower grade that I considered.** This is a long but mechanical Shapley
computation in a separable LQ game, like the two sealed siblings that were graded `INCREMENTAL`.
The direction of the transfers is what intuition guesses. Negative IDPs are a known general
possibility (Zaccour 2007). And the exact threshold `n = 5` rests on a witness that is fragile
in `S^0`.

**Why it fails.**

*   The claim is not one quantity in a corner. It gives the whole Shapley allocation of
    [PZ03]'s model in every valid game, as own cost plus an explicit transfer.
*   It characterises exactly when [PZ03]'s allocation is self-financing. [PZ03] presents that
    allocation as its answer to "how to design transfer mechanisms" and never notices that, in the
    case it solves, no transfer is made.
*   It turns a generic "cannot exclude a priori" into a sharp statement for this model. The IDP
    is nonnegative for every game with `n ≤ 4`, and negative in some game for every `n ≥ 5`. For
    `n ≥ 6` the negative IDP is robust: `-215/432 γa²` with every player emitting.
*   No search, mine or the earlier ones, found these conclusions.

**Confidence.** Medium. I could not read [PZ03], the journal text of [BT14], the 2018 Handbook
chapter or the full text of Xu and Tur (below). If the Handbook chapter or [BT14] treated binding
bounds, the grade could fall to `INCREMENTAL`; reading them would settle it.

## Required changes

none

## Source checks

| Source | Text read | Record |
|---|---|---|
| [PZ03] L. Petrosjan, G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | no: paywalled, and `notes/sources/` is absent from this work tree. Crossref metadata read; Section 6.1.1 of Zaccour's tutorial summarises the paper | right: authors, title, venue, volume, issue, pages, year and DOI match Crossref. The `uses` (Section 5; Section 5.6, (15)) I could not check against the text. [LPHBA18] (35) and [BT13] (7) to (11) restate them consistently |
| [LPHBA18] M. Luqman, S. Peng, S. Huang, A. Bibi, N. Ahmad, "Cost allocation for the problem of pollution reduction: a dynamic cooperative game approach", Econ. Research-Ekonomska Istraživanja 31(1) (2018) 1717-1736, DOI 10.1080/1331677X.2018.1515642 | yes: the text that the previous Reviewer extracted from the Hrcak copy, in `runs/20261207T071906Z-reviewer-codex-2ea8/l18.txt`, searched for (35), interior, corner, negative and side payment. Crossref metadata matches | right |
| Y. Wu, A. Tur, P. Ye, "Sustainable cooperation on the hybrid pollution-control game with heterogeneous players", arXiv:2504.12059 (2025) | abstract, through the arXiv API | right: authors, title, v1 of 16 April 2025; `read: abstract` |
| [BT14] H. Benchekroun, F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8 | no: paywalled; Crossref metadata and the EconPapers record read | right: authors, title, 4(1), 32-57 and DOI match. Crossref dates it 2013-07-09, online first, and the issue year 2014 is right; `read: abstract` |
| [BT13] H. Benchekroun, F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", CIREQ Cahier 03-2013 (2013) | yes, in part: the extracted text in `runs/20261207T071906Z-reviewer-codex-2ea8/bt13.txt`, the title page, "We shall focus on interior solutions" before (11), and Appendix A, "for an interior solution" | right |
| L. A. Petrosyan, G. Zaccour, "Cooperative Differential Games with Transferable Payoffs", Handbook of Dynamic Game Theory (2018) 595-632, DOI 10.1007/978-3-319-44374-4_12 | no: Crossref metadata only | right: authors, title, book, pages and year match Crossref; `read: none` |

## Suggestions

*   Cite Zaccour's tutorial for the general point that IDPs may be negative. It is G. Zaccour,
    "Time Consistency in Cooperative Differential Games: A Tutorial", Les Cahiers du GERAD
    G-2007-92 (2007), Section 6.1, https://www.gerad.ca/papers/G-2007-92.pdf. Its words are "the
    values of βi(t) … are not constrained to be nonnegative … one cannot exclude a priori that some
    players may have to pay at some instants of time". Its Section 6.1.1 restates [PZ03]'s IDP.
    Citing it would replace the uncited sentence in `claim.md` and put part 5 in context: the
    general possibility is known, and the threshold for this model is new.
*   In `summary.md`, "Why it matters", the `-215/432 γa²` example is at `S^0 = 0`. Say so, as
    `claim.md` does. Also say that the `n = 5` witness needs `π S^0 < (2/15) γa²`.
*   `summary.md` calls `convex_game_binding_emissions` "the open challenge". `python -m loopgt
    levels` reports it at `draft`, not sealed, so "the draft challenge" would be more exact.
*   Put the `n = 6` example, with every player emitting, into Lean as a second witness, so that
    it becomes L1.
*   A follow-up claim: the exact minimum of `β_i(0)/(γa²)` as a function of `n`. The Explorer's
    values are `-2/15, -11/12, -113/56, -55/16` for `n = 5..8`. The claim could also give the order
    of growth of that minimum.

## Unverified sources

*   L. Petrosjan and G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", Journal of Economic Dynamics and Control 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7.
    *   The text is paywalled, and the human's copy (`notes/sources/pz2003.pdf`, named in the
        record) is not in this work tree. I read Crossref metadata and the summary in Zaccour's
        2007 tutorial, Section 6.1.1.
    *   If [PZ03] treated binding bounds, or remarked that its IDP equals own cooperative cost
        and that transfers are needed otherwise, the grade could fall.
    *   Confidence that it does not: high. [BT13] and [LPHBA18], both read, restate its formulas
        as interior, and the record says that a reader of the full text found no side payment
        and no sign of the IDP.
*   H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.
    *   The journal text is paywalled. I read Crossref and EconPapers metadata, and the working
        paper [BT13] in part.
    *   If the journal version, unlike the working paper, treated binding bounds or compared the
        Shapley value with own cooperative cost, parts 1 to 4 could be partly known.
    *   Confidence that it does not: high. Its abstract matches the working paper's, and the
        recheck run `20261206T195306Z-reviewer-claude-code-1566` reports the same assumption
        (11) in the journal text.
*   L. A. Petrosyan and G. Zaccour, "Cooperative Differential Games with Transferable Payoffs", in Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12.
    *   Not read; I have only its Crossref metadata.
    *   It may restate [PZ03]'s example and the general remark that IDPs can be negative, as the
        2007 tutorial does.
    *   Confidence that it does not give the closed form at binding bounds, the self-financing
        characterisation or the threshold `n = 5`: medium-high.
*   F. Xu and A. Tur, "A Cooperative Pollution Control Differential Game with Randomly Switching Payoffs", Games 17(3) (2026) 28, DOI 10.3390/g17030028.
    *   MDPI refused the fetch (403). I read the abstract on IDEAS/RePEc.
    *   It is another model: a one-time random switch in the damage weight, emission caps, and a
        characteristic function with a worst-case benchmark for outsiders, not [PZ03]'s Nash one.
        It derives a Shapley payment schedule.
    *   It could contain Shapley payments at binding caps, or a remark on their sign. With a
        different characteristic function it cannot give this claim's formulas.
    *   Confidence that it does not anticipate parts 1 to 5: high.

## Source records

```json
[
  {"authors": ["F. Xu", "A. Tur"],
   "title": "A Cooperative Pollution Control Differential Game with Randomly Switching Payoffs",
   "venue": "Games 17(3), article 28", "year": 2026,
   "doi": "10.3390/g17030028", "arxiv": null,
   "links": ["https://doi.org/10.3390/g17030028",
             "https://ideas.repec.org/a/gam/jgames/v17y2026i3p28-d1954736.html"],
   "read": "abstract",
   "note": "Abstract read on IDEAS/RePEc; MDPI refused the full text (403). Cooperative pollution-control differential game with a one-time random increase of the damage weight; under emission caps the characteristic function uses a worst-case benchmark for outsiders, not the Nash-based one of [PZ03]; a Shapley payment schedule along the stochastic path. Might treat binding caps or the sign of the payments in that model.",
   "uses": []}
]
```

**Strongest reason to reject that I considered.** A counterexample to part 4's "only if", or to
the sign dichotomy of part 5 at `n = 4` and `n = 5`. Or an `IsCooperativeOptimal` that no
profile satisfies, which would make parts 1 and 2 vacuous. **Why it fails.**

*   The Explorer's grid and random games found no counterexample, and neither did my 260 random
    games up to `n = 11` and my targeted edge cases.
*   The `n = 4` scan bottoms out at `0`, and the `n = 5` witness gives `-2/15` exactly.
*   The constant clipped profile satisfies the optimality hypothesis in every subgame.
*   The audit proves the statement with standard axioms only.
*   Both required changes of the last review are made, and the records are right as far as I
    could check them.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
