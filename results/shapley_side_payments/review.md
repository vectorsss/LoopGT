# Review: `shapley_side_payments`

Reviewer run `20261207T064501Z-reviewer-claude-code-7bfc`. This is the review of the operator's
revision round, which answers the blind second review `20261206T144542Z-reviewer-codex-57f9`. The
unit reviewed:

*   `domains/pollution_shapley/claims/shapley_side_payments.json`;
*   `lean/LoopGT/Domains/PollutionShapley/Claims/ShapleySidePayments.lean`;

both at commit `74668e6`. `git log` shows that neither file, nor the proof folder
`Claims/ShapleySidePayments/`, has changed since `5983ce6`, the round that the review of round 2
approved.

## How I worked

1.  I read `claim.md`, the claim unit, the sealed `Setup.lean` and the definition of
    `nashThreshold` in `MinimaxShapleyShift.lean`.
2.  I did my own literature search and wrote `review_literature.md`.
3.  Only then did I read the rest of `results/shapley_side_payments/`: the previous `review.md`,
    `response.md`, `summary.md`, `result.json`, `sources.json`, `evidence.md` and the Explorer's
    `review_refutation.md` of this round.

I did not open `domains/pollution_shapley/frontier.md`. Nobody was watching the run, so I made
every decision below myself.

## Earlier required changes

`response.md` answers the blind second review, which is not on this branch. I checked the two
required changes that it quotes, each against its "Done when".

1.  **[wording] The equality cases of `InteriorEmissions`.** Done.
    *   `claim.md`, part 4, says that the inequalities are not strict. It says that
        `InteriorEmissions` means the unconstrained optimum of every coalition is feasible, not
        that every emission is strictly inside its bounds.
    *   It works the example `n = 2`, `a = 1`, `ē = (2, 3)`: cooperative emissions `(0, 1)`,
        player `0`'s lower bound active, `τ = (0, 0)`. The three-case list after the Statement
        and the Baseline ("equality included") say the same.
    *   `summary.md` (Statement, and Why it matters) gives the same classification and the same
        example. Neither file equates `ē_i ≥ n a` with strictly interior emissions. A grep for
        "bind" and "interior" in `claim.md`, `summary.md`, `result.json` and `evidence.md` found
        no remaining place that does.
    *   I checked the example by brute force: `τ = (0, 0)` (below).
2.  **[wording] A separate record for the working paper of Benchekroun and Taherkhani.** Done.
    *   `sources.json` has a 2013 record, CIREQ Cahier 03-2013, with a null DOI and the CIREQ
        URL.
    *   The 2014 record names the journal article alone, with DOI `10.1007/s13235-013-0085-8`,
        `read: abstract`, and puts it in `unverified_sources`.
    *   The Baseline of `claim.md` attributes the interior restriction, with its quotation and
        (11), to [BT13]. It says that the journal text was not read.
    *   I read the working paper myself (below), and the attribution is right.

## Soundness

### Verification

*   `python -m loopgt audit pollution_shapley`, run in this review from the repository root,
    exits 0. `LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments` is `proved`.
    *   Axioms: `propext`, `Classical.choice`, `Quot.sound`. No literature axioms.
    *   All 38 targets of the domain are `proved`.
    *   The audit warns only that the unit is a draft.
*   `python -m loopgt freeze check`: frozen files OK.
*   The claim has no certificates and the domain has no checker, so there is nothing for
    `verify`. The trust level is L1, as `result.json` says. The one example outside the theorem,
    `n = 6` with `-215/432`, is labelled L5 where it is stated.

### My reading of the Lean statement

`Stmt_shapleySidePayments`, from the Lean files alone. `family` is the Setup's games with
`Game.Valid`:

*   `n ≥ 1`;
*   `ρ, δ, γ, π > 0`;
*   `ē_i ≥ 0`;
*   `S^0 ≥ 0`.

`a = nashThreshold G = π/(γ(ρ+δ))` and `x_i = ē_i/a`. `transfer G i` is
`γa²/ρ · (D_n(x_i) - (Σ_j D_n(x_j))/n)`, with `D_n` as defined in the file, where Lean's `1/0 = 0`
applies for `n = 1`. `coopEmission G i = max(0, ē_i - n a)`. The statement is a conjunction of
six parts.

1.  **Some valid game has `τ_i ≠ 0` for some `i`** (`Witness`).
2.  **Some valid game exists** (`Witness … True`).
3.  **For every valid game** (`Holds … True`):
    *   some `eN` satisfies `IsConstantFNE`;
    *   `Σ_i τ_i = 0`;
    *   for every `eN` with `IsConstantFNE`:
        *   for all real `S`, `t` (negative values too), every profile `e` with
            `IsCooperativeOptimal e S t` and every `i`: `shapley eN i S t = playerCost i e S t +
            τ_i`;
        *   for every `eI` with `IsCooperativeOptimal eI S^0 0`, every `i` and every real
            `t ≥ 0`: `idp eN eI i t = γ/2 (coopEmission i - ē_i)² + π · coopStock eI t + ρ τ_i`;
    *   for all `i, j`: `ē_i ≤ ē_j → τ_j ≤ τ_i`;
    *   for all `i, j`: `ē_i < ē_j → ē_i < n a → a < ē_j → τ_j < τ_i`;
    *   `(∀ i, τ_i = 0) ↔ (∀ i, ē_i ≤ a) ∨ InteriorEmissions ∨ (∀ i j, ē_i = ē_j)`.
        `InteriorEmissions` is `∀ i, nπ/(γ(ρ+δ)) ≤ ē_i`.
4.  **Some valid game has `n ≤ 4`** (`Witness`).
5.  **For every valid game with `n ≤ 4`** (`Holds`): for every `eN` with `IsConstantFNE`, every
    `eI` with `IsCooperativeOptimal eI S^0 0`, every `i` and every `t ≥ 0`, `0 ≤ idp eN eI i t`.
6.  **For every natural `n ≥ 5`**, some valid game satisfies all of the following
    (`Witness`):
    *   `numPlayers = n`;
    *   some `eN` satisfies `IsConstantFNE`;
    *   some `eI` satisfies `IsCooperativeOptimal eI S^0 0`;
    *   some `i` has `idp eN eI i 0 < 0`.

The Setup's definitions behind it:

*   `shapley` uses `charFun`: singletons at their Nash cost, other coalitions at the infimum of
    their total cost with outsiders fixed at `eN`, and the weights `(n-k)!(k-1)!/n!`.
*   `playerCost` is the discounted cost of `{i}` alone under the profile.
*   `idp` is `ρ φ_i(S^I(t), t) - d/dt φ_i(S^I(t), t)`, the derivative taken within `[0, ∞)`.

The comparison with the text:

*   Parts 1 to 5 of `claim.md`, the docstring of the claim file, `summary.md` and the `claim`
    field of `result.json` say exactly this.
*   Uniqueness of `eN`, which the text states, is not in the statement. The text attributes it
    to the domain lemma `isConstantFNE_iff` (`Lemmas/Value.lean:97`), outside this theorem, and
    says so.
*   The text's gloss, "positive `τ_i`: player `i` pays", matches part 3 of the statement:
    `φ_i - W_i = τ_i`, and `φ` is an allocated cost.
*   "Players with smaller `ē` pay players with larger ones" follows from the monotonicity in
    part 3.
*   The text's description of `D_n`'s shape for `n ≥ 2` is not in the Lean statement. My exact
    check (below) confirms it for `n = 2..8`. It is used only to explain part 3, which the
    statement proves.

I found no place where the text claims more than the statement.

### Faithfulness

*   The statement is about the sealed Setup's own objects, with no added hypothesis. The
    restriction to equilibria constant in the stock is the Setup's (`IsConstantFNE`). The first
    paragraph and the summary name it, and they point to the open challenge for stock-dependent
    equilibria.
*   No Core predicate expresses the equalities of parts 1 and 2, so `Holds` is the right form.
*   Rule 2 holds: each `Holds` has a `Witness` beside it for the same condition (`True`, and
    `n ≤ 4`).

### Hypotheses

Every hypothesis can hold, and every bound type has an element.

*   A valid game: `n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0, 2)`, `S^0 = 0`.
*   `IsConstantFNE` holds for `eN_i = max(0, ē_i - a)` (`isConstantFNE_iff`).
*   `IsCooperativeOptimal` holds for the constant profile `max(0, ē_i - n a)` in every subgame
    (`Lemmas/Cooperative.lean:32`). So the hypotheses of parts 1, 2 and 5 are satisfiable, and
    none of the equalities holds vacuously.
*   The hypotheses of part 3's strict clause hold in the `τ ≠ 0` witness: `ē_0 = 0 < ē_1 = 2`,
    `0 < 2a = 2` and `2 > a = 1`.
*   Every disjunct of part 4 can hold: `ē = (0, 0)`; `ē = (2, 3)` with `a = 1`; equal `ē`.

### The Explorer's refutation attempt, checked

The Explorer (run `20261207T064138Z-explorer-claude-code-a2c7`) reports `HYPOTHESES: satisfied`,
`REFUTATION: none`. Its 7254 games and its piecewise minimisation reached the boundary cases:

*   `n = 1`;
*   `ē_i ∈ {0, a, n a}` exactly;
*   ties at every kink, and points `±1/12` beside the kinks;
*   all `ē` equal;
*   negative `S` in part 1.

I rechecked every instance it gives with my own script,
`runs/20261207T064501Z-reviewer-claude-code-7bfc/scratch/check.py`.

How the script works:

*   It uses exact rational arithmetic and a brute-force Shapley value over all `2^n`
    coalitions, from the Setup's definitions.
*   Coalition members emit `max(0, ē_l - |K| a)`, and singletons and outsiders emit
    `max(0, ē_l - a)`.
*   The IDP is `ρ φ_i(S) - (φ_i(S+1) - φ_i(S)) · Ṡ^I`. This uses only that `φ` is affine in `S`,
    not the claim's formula.

Results:

*   `n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0, 2)`: `φ(0) = (3/4, 5/4)`, `W = (0, 2)`,
    `τ = (3/4, -3/4)`. Confirmed.
*   Part 4's example, `ē = (2, 3)`, `a = 1`: `τ = (0, 0)`. Confirmed.
*   `n = 5`, `ē = (7/3, 0, 0, 0, 0)`, `S^0 = 0`: `β_0(0) = -2/15`. Confirmed.
*   `n = 6`, `ē = (3, 7/6, …, 7/6)`: `β_0(0) = -215/432`. Confirmed.
*   `ē = ((n-1)/2, 0, …)`: `-5/6, -13/7, -203/64, -43/9` for `n = 6..9`. Confirmed.
*   400 random games of my own (seed 71207):
    *   `n = 1..8`, with games of 7 and 8 players, which the Explorer's random sample did not
        reach;
    *   random rational `ρ, δ, γ, π`, and `x_i` on a `1/6` grid that includes `0`, `1`, `n` and
        ties;
    *   `S ∈ [-20/7, 40/7]`.

    Every part was checked: part 1, `Σ τ = 0`, part 2 at `S^0 = |S|`, both clauses of part 3,
    both directions of part 4, and nonnegativity for `n ≤ 4`. There were 0 failures.

I also tried cases that the report did not.

*   **A positive initial stock for part 5.** In the `n = 5` witness, `β_0(0)` is `-1/30` at
    `S^0 = 1/20`, `0` at `S^0 = 1/15` and `1/105` at `S^0 = 1/14`. So the negative IDP for
    `n = 5` survives only for a small initial stock, `π S^0 < (2/15) γ a²`. This agrees with
    part 2, where `π S^I(t)` enters additively. The claim asserts only that some game exists,
    and it names `S^0 = 0`, so nothing is overstated.
*   **Later times.** Along the path from `S^0 = 0`, `S^I(t)` increases, and `β_0` rises: it is
    `-17/150` at `S^I = 1/100`. The infimum over `t` is at `t = 0`, as part 5 states it.
*   **Five players who all emit.** On a coarse grid, `x_0 ∈ [1, 5]` with the other four players
    at a common `x ∈ [7/6, 19/6]`, the minimum of `β_0(0)` is `+73/360`. That grid excludes
    other `x_j` just above `1`. Since `D_5` is continuous with `D_5(1) = 0`, the witness's value
    `-2/15` is approached as those `x_j` tend to `1` from above. So for `n = 5` a negative IDP is
    possible with every player emitting, but only barely. The claim asserts this for nothing
    beyond its `n = 6` example, so this too is not an overstatement.

No counterexample survives, from the Explorer or from me. The Lean proof covers what sampling
cannot: real parameters, optimal profiles that differ from the constant one on null sets, and
every `t ≥ 0`.

### Honest labelling

*   **Title.** "Side payments of the Petrosjan-Zaccour Shapley value when emission bounds bind"
    names the subject. The theorem holds in every valid game, binding or not, and the text says
    so ("whether or not an emission bound binds"). After this round's change, the text no
    longer suggests that `τ ≠ 0` whenever some bound binds, which the example `(2, 3)` refutes.
*   **Assumptions.** Every assumption is named where the result is stated: `Game.Valid`, the
    constant FNE, and the convention `n ≥ 2` for the shape of `D_n`.
*   **Trust level.** L1 for the theorem. L5 for the one numerical example, labelled where it is
    stated.
*   **Known results.** The interior case of part 4 is credited to [PZ03] (15) as a short
    corollary, which it is. That a negative IDP is a general concern is acknowledged without a
    citation, because the Researcher read none of those papers. That is honest.
*   **Review level.** `summary.md` still says "The Setup is at level `agent`", but
    `python -m loopgt levels` reports `pollution_shapley human`. This understates and does not
    overclaim. The sealed siblings `price_of_anarchy` and `minimax_shapley_shift` carry the same
    stale line, so it is a snapshot from drafting time and not a label of this claim's
    soundness. I list it under Suggestions, not as a required change.

### What the result does with its sources

*   No record has an `improved_to` or `answered` use. The claim does not say that it improves a
    published bound or answers a posed question; it says only that no source treats the
    binding case. So no such use is missing.
*   `result.json`'s title is the one discussed above and claims no more than the theorem.

## Significance

*   **Novelty (criterion 4).** I found nothing close enough to supersede the claim
    (`review_literature.md`). The strongest baseline is [PZ03] itself: its interior closed forms
    and (15), whose IDP equals each player's own cooperative flow cost. I read that only
    through its restatements in [LPHBA18] (35) and [BT13] (9) to (11). Those restatements, and
    the 2013 working paper of Benchekroun and Taherkhani, which I read, all assume interior
    emissions ("We shall focus on interior solutions", (11), non-strict). None computes the
    Shapley value when a bound binds, a side payment relative to own cooperative cost, or the
    sign of the IDP. The working paper's negative quantities are derivatives of the IDP in the
    damage parameters, not the IDP. The general IDP literature (Petrosyan; Yeung's
    irrational-behaviour-proof condition) knows that IDPs can be negative, but gives no result
    for this model and no threshold in `n`.
*   **Meaningful (criterion 5).** The region outside the three zero-transfer cases is open and
    natural: a few large emitters and some small ones, with `ē_i < n a`, which grows with `n`.
    The negative IDP needs a small initial stock, `π S^0 < (2/15) γa²` for the `n = 5`
    witness. That narrows part 5's practical reach, but the threshold `n = 5` is exact and holds
    in an open set of games.
*   **Not a standard trick (criterion 6).** Each step is standard:
    *   the linear-state reduction;
    *   an additive game with size-dependent terms;
    *   a cut game;
    *   an Abel summation.

    The conclusions are not printed closed forms over a region the Setup assumes. They are a
    complete characterisation of when [PZ03]'s allocation needs transfers, their direction, and
    an exact threshold `n = 5` for a qualitative change, found by a piecewise optimisation.
    These change what a modeller concludes at instances people use: [PZ03]'s case suggests that
    the Shapley IDP is just each player's own cost.

**Strongest reason for a lower grade that I considered.** The two sealed siblings,
`minimax_shapley_shift` and `price_of_anarchy`, were graded `INCREMENTAL` for a linear-state
reduction followed by a short computation, and this claim is one more Shapley computation in an
LQ game that separates. The direction of the transfers is what intuition guesses. The negative
IDP for `n = 5` needs a nearly clean initial stock. **Why it fails.**

*   The claim is not one closed form in a corner. It gives the full Shapley allocation in every
    valid game, as own cost plus an explicit transfer, and an exact "if and only if" for
    self-financing.
*   The threshold `n = 5` cannot be guessed without the computation.
*   For `n ≥ 6` the negative IDP holds with every player emitting, at a positive margin
    (`-215/432`).

This is between `SUBSTANTIVE` and `INCREMENTAL` only if one discounts the characterisation and
the threshold as "small gain". I do not. My confidence is medium, because I could not read the
texts of [PZ03], the journal version [BT14] or the 2018 Handbook chapter (below). Reading the
Handbook chapter would settle the remaining doubt, whether a general remark there already gives
the self-financing characterisation.

## Required changes

none

## Source checks

| Source | Text read | Record |
|---|---|---|
| [PZ03] L. Petrosjan, G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | no: full text paywalled, and `notes/sources/` is not in this work tree. IDEAS/RePEc metadata read: "Petrosjan, Leon", "Zaccour, Georges", JEDC 27(3), 381-398, 2003. The DOI resolves to Elsevier's record of PII S0165188901000537 | right as far as checked: authors, title, venue, pages, year, DOI. The `uses`, Section 5 and Section 5.6 (15), I could not check against the text; [LPHBA18] (35) and [BT13] (9) to (11) restate them consistently |
| [LPHBA18] M. Luqman, S. Peng, S. Huang, A. Bibi, N. Ahmad, "Cost allocation for the problem of pollution reduction: a dynamic cooperative game approach", Econ. Research-Ekonomska Istraživanja 31(1) (2018) 1717-1736, DOI 10.1080/1331677X.2018.1515642 | yes: https://hrcak.srce.hr/file/316734, text extracted. Title page, Section 2 (`0 ≤ z_i ≤ z̄_i`, (2)), Section 4.1 with (35) `p y^I(t) + n²p²/(2c(ρ+δ)²)`, and a search of the whole text for interior, corner, binding, negative and side payment | right |
| Y. Wu, A. Tur, P. Ye, "Sustainable cooperation on the hybrid pollution-control game with heterogeneous players", arXiv:2504.12059 (2025) | abstract page, through a fetch agent | right: full names, v1 of 16 April 2025, math.OC, no journal reference; `read: abstract` |
| [BT14] H. Benchekroun, F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8 | no: paywalled; EconPapers page and abstract read | right: authors, title, journal, 4(1), 32-57, 2014, DOI; `read: abstract`; the note does not rely on the journal text |
| [BT13] H. Benchekroun, F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", CIREQ Cahier 03-2013 (May 2013) | yes: the CIREQ PDF, 37 pages, text extracted. Page 6 (PDF page 9) rendered as an image: (7) to (11), "We shall focus on interior solutions", (11) `π/(γ(ρ+δ)) ≤ ē_i`, non-strict, `π = Σ π_i` (8). Appendix A, "for an interior solution". The negative quantities of Sections 4 and 6 and of Appendix F are derivatives of the IDP | right |
| L. A. Petrosyan, G. Zaccour, "Cooperative Differential Games with Transferable Payoffs", Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12 | no: the Springer page redirects to a login; EconPapers metadata and abstract read (Chapter 13, pp. 595-632, Springer) | right: `read: none`, the note is accurate |

## Suggestions

*   Update the review-level sentence of `summary.md`: `python -m loopgt levels` reports the
    Setup `pollution_shapley` at `human`, not `agent`.
*   State in part 5 or the summary that the `n = 5` witness is negative only for a small initial
    stock. In units of the witness, `β_0(0) = -2/15 + π S^0/(γa²)`, so it needs
    `π S^0 < (2/15) γa²`. For `n = 5` with every player emitting, the IDP can be negative only
    as the small players' `ē_j` tend to `a` from above. A reader would otherwise take part 5 to
    be robust at `n = 5`.
*   Put the `n = 6` example, with every player emitting, into Lean as a second witness, so that
    the sentence becomes L1.
*   A sharper follow-up: the exact minimum of `β_i(0)/(γa²)` as a function of `n` (`-2/15`,
    `-11/12`, `-113/56`, `-55/16` for `n = 5..8`) and its order of growth.

## Unverified sources

*   L. Petrosjan and G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", Journal of Economic Dynamics and Control 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7.
    *   The full text is paywalled, and the copy that earlier rounds read is not in this work
        tree. I read only the IDEAS metadata.
    *   I rely on its restatements in [LPHBA18] (35) and in the working paper [BT13] (7) to
        (11), both read, for "interior closed forms only" and for (15).
    *   If [PZ03] treated binding bounds, or remarked that its IDP equals own cooperative cost
        and that transfers are needed otherwise, the grade could fall. Confidence that it does
        not: high. Both restatements and every earlier review that read it agree.
*   H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.
    *   The journal text is paywalled. I read the EconPapers abstract and the working paper
        (CIREQ Cahier 03-2013, which has its own record).
    *   If the journal version, unlike the working paper, treated binding bounds or compared the
        Shapley value with own cooperative cost, parts 1 to 4 could be partly known. Confidence
        that it does not: high. The abstract matches the working paper's, and the recheck run
        `20261206T195306Z-reviewer-claude-code-1566` reports the same (11) in the journal text.
*   L. A. Petrosyan and G. Zaccour, "Cooperative Differential Games with Transferable Payoffs", in Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12.
    *   Unread: the Springer page requires a login. EconPapers gives its abstract and keywords:
        time consistency, IDP, Shapley value, core.
    *   It may restate [PZ03]'s example, remark that the interior Shapley IDP equals own cost
        (part 4's interior case, already labelled a corollary), or remark that IDPs can be
        negative in general. Neither would give the closed form outside the interior case, the
        characterisation or the threshold `n = 5`. Confidence that it does not treat binding
        emission bounds: medium-high.

## Source records

none

**Strongest reason to reject that I considered.** A counterexample to part 4's "only if", or to
part 5's dichotomy at `n = 4` and `n = 5`, or a vacuous hypothesis that empties parts 1 and 2.

*   The Explorer's 7254 games and my 400 games of my own, up to `n = 8` and including
    `S^0 > 0` and later times, found no counterexample.
*   The hypotheses of every part hold in named instances, with existence lemmas of the domain
    for the equilibrium and the cooperative optimum.
*   The Lean audit proves the statement with standard axioms only.
*   Both required changes of the second review are made, and the records I could check are
    right.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
