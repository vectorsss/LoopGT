# Setup review (agent): affine_congestion

Reviewer: Setup Reviewer, run `20261202T064245Z-setup_reviewer-claude-code-c0c2`,
independent of the Modeler. Date: 2026-12-02.

Source: G. Christodoulou and E. Koutsoupias, *The Price of Anarchy of Finite
Congestion Games*, STOC 2005, pages 67-73 (`notes/sources/ck2005.pdf`, seven
pages, read in full, cited as [CK05]). My notes on the source, written before
I opened the unit, are in the run directory (`source_notes.md`).

Unit: `domains/affine_congestion/domain.json`,
`lean/LoopGT/Domains/AffineCongestion/Setup.lean`,
`lean/LoopGT/Domains/AffineCongestion/Statements.lean`.

Commands run:

*   `python -m loopgt status`: ledger OK.
*   `python -m loopgt selftest affine_congestion`: "checkers pass their
    fixtures" (the unit has no checkers).
*   `python -m loopgt freeze check`: frozen files OK.
*   `lake build LoopGT.Domains.AffineCongestion.Setup
    LoopGT.Domains.AffineCongestion.Statements`: build completed
    successfully.
*   My own exact-arithmetic check of the lower-bound constructions under the
    Setup's semantics (weak pure Nash, identity latencies,
    `scratch/check.py` in the run directory): Theorem 2 gives `5/2` and is a
    pure Nash equilibrium for `N = 3..6`; Theorem 4 (`α_1 = N + 2`,
    `α_2 = 2`) gives `(5N-2)/(2N+1)` for `N = 1..4`; Theorem 6 gives `k` for
    `k = 2..4`; Theorem 8 (`α_1 = (N-2)(N+5)`, `α_2 = 2(N-3)`, player 1 on a
    private strategy) gives `(5N+1)/(2N+2)` for `N = 3..5`.
*   A random search over 6,000 small games with nonnegative rational `a_e`,
    `b_e`, empty strategies allowed (`scratch/upper.py`): no pure Nash
    equilibrium violates Theorem 1, Theorem 3, Theorem 5 with
    `1 + √(5N/2)`, or Theorem 7.

## Degenerate instances

| Instance | Passage of the source that rules it out | Field of `Valid` |
|---|---|---|
| no players, `numPlayers = 0` | Section 2: `N = {1, ..., n}` is the set of players; every bound is a function of the number of players `N`, and `Max(A) = max_{i ∈ N} c_i(A)` | `numPlayers_pos` |
| a player without strategies, `Σ_i = ∅` | Section 2: "A pure strategy profile `A = (A_1, ..., A_n)` is a vector of strategies, one for each player" | `strategies_nonempty` |
| a negative slope `a_e < 0` | Section 2: "`f_e(k) = a_e · k + b_e` for nonnegative constants `a_e` and `b_e`"; Section 1.1: "for nonnegative `a` and `b`" | `slope_nonneg` |
| a negative constant term `b_e < 0` | same passages | `intercept_nonneg` |
| a strategy that uses a facility outside `E` | Section 2: `Σ_i ⊆ 2^E` | excluded by the type `Finset (Fin numFacilities)` |
| infinitely many facilities or strategies | title ("finite"), sums over `E` in every proof | excluded by the types `Fin numFacilities` and `Finset` |
| weighted players or split loads | Section 2: `n_e(A)` "is the number of the players using `e`" | excluded by `load`, a count |

Not excluded, and the source does not exclude them either (see "Open
choices"): no facilities, the empty set as a strategy, `a_e = b_e = 0`,
non-integer coefficients.

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Game` | Section 2, tuple `(N, E, (Σ_i), (f_e))`, `Σ_i ⊆ 2^E`; `f_e(k) = a_e k + b_e` | right | players `Fin n` for `{1..n}`, `E = Fin m`, real coefficients |
| `Game.Valid` | Section 2 (table above) | right | the four properties of the source's model, nothing more |
| `Profile`, `IsProfile` | Section 2: `A = (A_1, ..., A_n)`, `A_i ∈ Σ_i` | right | |
| `load` | Section 2: `n_e(A)` | right | |
| `latency` | Section 2: `f_e(k) = a_e k + b_e` | right | |
| `cost` | Section 2: `c_i(A) = Σ_{e ∈ A_i} f_e(n_e(A))` | right | |
| `deviate` | Section 2: `(A_{-i}, S)` | right | `Function.update` |
| `IsPureNash` | Section 2: `∀ i ∈ N, ∀ S ∈ Σ_i, c_i(A) ≤ c_i(A_{-i}, S)` | right | pure, weak inequality, unilateral, own strategies only; requires `A` to be a profile |
| `sumCost` | Section 2: `Sum(A) = Σ_i c_i(A)` | right | |
| `maxCost` | Section 2: `Max(A) = max_i c_i(A)` | right | `⨆` over `Fin n` in `ℝ` is the maximum for `n ≥ 1`, which `Valid` requires |
| `IsSymmetric` | Section 2: `Σ_i = Σ` | right | |
| `family` | | right | |
| `sumExceeds` | Section 2: `PA = sup_{A Nash} Sum(A)/opt`, `opt = min_P Sum(P)` | right | for `r ≥ 0` and `opt > 0` equal to `Sum(A)/opt > r`; if `opt = 0`, each player has a strategy of facilities with `a_e = b_e = 0`, so every pure Nash equilibrium costs `0` and nothing is lost. Weaker as `r` decreases, since `Sum(P) ≥ 0` on valid games |
| `maxExceeds` | Section 2: "Similarly, we define the price of anarchy for the maximum social cost" | right | same argument with `Max`; `opt` minimises `Max` |
| `Stmt_nonempty` | non-emptiness | right | `Witness family (fun _ => True)` says that a valid game exists (one player, one strategy) |
| `Stmt_sumUpperBound` | Theorem 1 | right | "linear" is `a_e k + b_e`, `a_e, b_e ≥ 0` (Section 2); the proof extends: `Sum(A) ≤ Σ_e n_e(P)(a_e(n_e(A)+1)+b_e) ≤ 1/3 Sum(A) + 5/3 Sum(P)` by Lemma 1 (`β(α+1) ≤ α²/3 + 5β²/3`). `Witness` conjunct present |
| `Stmt_sumLowerBound` | Theorem 2, and "for asymmetric games the price of anarchy is exactly 5/2 for every `N ≥ 3`" (Section 3.2) | right | per `N ≥ 3`, `ExceedsInLimit` at `5/2`; the construction attains `5/2` (checked) |
| `Stmt_symmetricSumUpperBound` | Theorem 3 | right | for every `N ≥ 1`; with `b_e` the extra term `Σ b_e n_e(P)` needs `(5N-2)/(3N) ≥ 1`, true for `N ≥ 1`. `Witness` conjunct present for the same condition |
| `Stmt_symmetricSumLowerBound` | Theorem 4 | right | `α_1 = N+2`, `α_2 = 2` gives the exact value for every `N ≥ 1` (checked `N = 1..4`, and by hand in general) |
| `Stmt_maxUpperBound` | Theorem 5 (`O(√N)`) | right | `∃ C, ∀ N ≥ 1`; true for affine latencies with the same `N`: `c_1(A) ≤ c_1(P) + Σ_{P_1} a_e n_e(A) ≤ (1 + √(5N/2)) Max(P)` by Cauchy-Schwarz and Theorem 1, with no extra players needed. `Witness` conjunct present |
| `Stmt_maxLowerBound` | Theorem 6 (`Ω(√N)`) | right | the proof's family `N = k² − k + 1`, ratio `k ≥ √N`; `k ≥ 2` (checked `k = 2..4`) |
| `Stmt_symmetricMaxUpperBound` | Theorem 7 | right | extends to `b_e ≥ 0`: `N c_1(A) ≤ 1/3 Σ a_e n_e(A)² + 5/3 Σ a_e n_e(P)² + Σ b_e n_e(P) ≤ 5/2 Sum(P)`. `Witness` conjunct present |
| `Stmt_symmetricMaxLowerBound` | Theorem 8 | right | `N ≥ 3`: the construction's equation `(N−3)α_1 = (N−2)(N+5)/2 · α_2` has a solution with positive optimum exactly for `N ≥ 3`; false at `N = 1`. Checked `N = 3..5` |
| `domain.json` targets | | right | one `nonempty` target, eight calibration targets, names match the theorems in `Proofs.lean` |

## Checkers

The unit has no checkers and no fixtures. `selftest` passes vacuously.

| Checker | Check | Forged fixture that fails it alone |
|---|---|---|
| none | | |

## Source records

| Source | Text read | Record |
|---|---|---|
| Christodoulou, Koutsoupias, *The Price of Anarchy of Finite Congestion Games*, STOC 2005 | yes, in full (`notes/sources/ck2005.pdf`, 7 pages) | right: authors, title, venue (37th STOC), pages 67-73 and year 2005 agree with the PDF and with the Crossref record of DOI `10.1145/1060590.1060600`; the link resolves (302) to `https://dl.acm.org/doi/10.1145/1060590.1060600` (the ACM page itself refuses automated fetches); `arxiv: null` is right; `read: full` is right |

## Required changes

none

## Suggestions

1.  Theorem 6 is stated only along `N = k² − k + 1`. A form for every `N`
    (padding the construction with players on private unit-cost facilities,
    which leaves `Max(P) = k` and the equilibrium intact) would match the
    `Ω(√N)` of the theorem's wording more closely. The paper proves only the
    subsequence, so the current form is faithful.
2.  The lower bounds use `ExceedsInLimit`, which says the worst case is at
    least the value. The constructions attain it; a statement of
    attainment (a game with a Nash equilibrium `A` and
    `Sum(A) = ρ · opt`) would record that too. Not needed for calibration.
3.  Theorem 5 could also be stated with the explicit bound of its proof,
    `1 + √(5N/2)`, as a sharper calibration target than `O(√N)`.

## Open choices

*   **Scope.** Pure equilibria, affine latencies, Sections 2 and 3 only.
    Polynomial latencies (Section 4), mixed equilibria (Section 5) and the
    network versions of the constructions are not modelled.
*   **Affine instead of identity latencies in the upper bounds.** The paper
    proves Theorems 1, 3, 5, 7 for `f_e(k) = k` and claims the extension to
    `a_e, b_e ≥ 0`; its theorem statements say "linear", which Section 2
    defines as affine. The Setup states the affine versions. I re-derived
    each extension (table above) and found no counterexample in a random
    search. For Theorem 5 the extension holds with the same `N`, without the
    paper's device of adding players.
*   **Finite facilities, real coefficients.** `E = Fin m`; `a_e, b_e ∈ ℝ`
    ("when `a_e` is not an integer").
*   **Empty strategies, `m = 0`, zero latencies allowed.** `Σ_i ⊆ 2^E`
    admits `∅`, and "nonnegative" admits `0`. Harmless, since the price of
    anarchy is stated without division.
*   **Price of anarchy through `exceeds`.** `∃` Nash `A`, `∃` profile `P`,
    `r · Cost(P) < Cost(A)`, equal to the ratio definition for `r ≥ 0`.
*   **Optimum of the maximum social cost.** `min_P Max(P)`, the reading of
    "Similarly" in Section 2 and of Theorem 5's proof.
*   **Ranges of `N`.** Theorem 2: `N ≥ 3` (as stated). Theorems 3, 4:
    `N ≥ 1`. Theorem 5: one constant `C` for all `N ≥ 1`. Theorem 6:
    `N = k² − k + 1`, `k ≥ 2`. Theorem 8: `N ≥ 3`; the theorem names no
    range, the construction works exactly for `N ≥ 3`, the value is false
    for `N = 1`, and the paper proves nothing for `N = 2`.
*   **Readings of garbled formulas** (Lemma 1, the square root in Theorem 5,
    `⌈(i−1)/(k−1)⌉` in Theorem 6, `j ≠ 1` in Theorem 8): I read them the same
    way as `setup_review.md`; none enters a statement.

## Doubts for a human

none

VERDICT: APPROVE
