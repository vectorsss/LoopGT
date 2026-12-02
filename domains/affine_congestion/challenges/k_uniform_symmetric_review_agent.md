# Challenge review: `affine_congestion@k_uniform_symmetric`

Run: `runs/20261202T151506Z-setup_reviewer-claude-code-4446` (Setup Reviewer,
unattended). Before I opened the Lean file I wrote `notes_question.md` in the
run directory. It says what a faithful statement must say and gives the
baselines I took from the cited source.

Files reviewed:

*   `domains/affine_congestion/challenges/k_uniform_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/KUniformSymmetric.lean`

Sources read:

*   [JKSU17] J. de Jong, W. Kern, B. Steenhuisen and M. Uetz, *The asymptotic
    price of anarchy for k-uniform congestion games*. I downloaded the
    authors' final version,
    https://ris.utwente.nl/ws/files/30100390/JKSU2017_final.pdf, and read it
    in full with pdftotext: Sections 1 to 7 and the references. Crossref for
    DOI 10.1007/978-3-319-89441-6_23 gives the same title and authors,
    *Approximation and Online Algorithms*, LNCS, pp. 317-328, 2018.
*   [JKU16] J. de Jong, M. Klimm and M. Uetz, *Efficiency of equilibria in
    uniform matroid congestion games*. I downloaded the published chapter,
    https://ris.utwente.nl/ws/files/5288654/chp_3A10.1007_2F978-3-662-53354-3_9.pdf
    (12 pages, pp. 105-116). I read the abstract, Sections 1 and 2, the
    statements of Theorems 1 and 2, and the references. Crossref for DOI
    10.1007/978-3-662-53354-3_9 gives the same title and authors,
    *Algorithmic Game Theory*, LNCS, pp. 105-116, 2016.

Checks run:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric`:
    the build completed successfully.
*   `loopgt.core.challenges.load(...)`: the JSON file parses. Kind `bound`,
    both sides `Rat`, `RaisesLowerBoundInLimit` on the lower side and
    `LowersUpperBound` on the upper side, no certificate.
*   `ci.gate.lean_lint.findings` on the Lean file: none.
*   `python -m loopgt selftest affine_congestion`: the checkers pass their
    fixtures. `python -m loopgt status`: ledger OK.
    `python -m loopgt freeze check`: frozen files OK.
*   Numerical check, done before reading the Lean file. The supremum of
    [JKSU17], equation (12), over `α, β > 1` is 1.3518847890766, at
    `α ≈ 2.28993`, `β ≈ 2.50618`. That equals `1/(1 - μ)` for the maximum
    `μ = 0.2602920` of equation (11). I also reran the Section 7 sketch with
    `c̄_u ≥ c_O^max/4` in place of `c_O^max/2`, which halves the U term in
    the denominator of (11). It gives `μ' = 0.2923114` and
    `1/(1 - μ') = 1.4130509`. That agrees with "< 1.4131".
*   `scripts/check_jksu_instance.py` in the run directory builds the Section 6
    instance for `α = 7/3`, `β = 5/2`, `|U| = 15`: 27 players, 455
    resources, `k = 35`. It checks the Nash condition exactly against every
    single exchange. Costs are separable, so a profile is Nash exactly when
    no single exchange helps. The ratio of the equilibrium cost to the cost
    of the `OPT` profile is `415/307`, exactly `lowerValue (7/3) (5/2)`.

## The question and the statement

Q7 asks for the pure price of anarchy of the sum social cost of symmetric games
in which every player's strategies are all sets of exactly `k` facilities, with
affine latencies, as a function of `N` and `k`, and for its supremum over all
`N`. My notes asked for:

*   affine latencies `a_e x + b_e` with `a_e, b_e ≥ 0` and `N ≥ 1` players;
*   a common strategy set equal to all `k`-subsets of the facilities;
*   pure Nash equilibria with weak inequalities ([JKSU17], Section 2, "no
    other choice would strictly decrease her cost");
*   the ratio of the cost of an equilibrium to the optimum, and the worst case
    over the class;
*   a lower side that a sequence of instances can meet, since the value
    1.35188… is a supremum and not attained, and an upper side over all
    instances, for every `N` and every `k`.

Definitions, unfolded:

*   `IsKUniformGame G := ∃ k, ∀ i, G.strategies i = Finset.powersetCard k
    Finset.univ`. Every player's strategy set is all `k`-subsets of
    `Fin G.numFacilities`, so the game is symmetric. This is [JKSU17],
    Section 2: "Each player i ∈ N has to pick a prescribed number k of
    resources in R" on a complete bipartite graph. Right.
*   `Valid` (sealed Setup) requires `0 < numPlayers`, nonempty strategy sets
    and `a_e, b_e ≥ 0`. Together with the condition it gives
    `k ≤ numFacilities`. The case `k = 0` is admitted: the only strategy is
    `∅` and every cost is 0. Such a game never satisfies `sumExceeds G r`
    for any `r`, because `r * 0 < 0` is false. It cannot help a solution of
    either side, and the docstring says so.
*   `sumExceeds G r := ∃ A, IsPureNash A ∧ ∃ P, IsProfile P ∧
    r * sumCost P < sumCost A` comes from the sealed Setup. For `r ≥ 0` it
    says that the game's PoA is above `r`. The worst case over the class is
    the supremum over all `N` and `k`.
*   Monotonicity (`lean/LoopGT/Core.lean`): on valid games `sumCost P ≥ 0`,
    so `r' ≤ r` and `r * sumCost P < sumCost A` give
    `r' * sumCost P < sumCost A`. So `sumExceeds G b` gets weaker as `b`
    decreases. Right.
*   `lowerValue α β` is [JKSU17], equation (12), second line, verbatim. The
    docstring's first line (Nash cost and `OPT` cost over `|U|²`) is (12)'s
    first line, and I checked by algebra that multiplying both by
    `2/(α - 1)` gives the second line. Right.
*   `lowerBaseline := ⨆ p : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2}, lowerValue p.1.1
    p.1.2`. In ℝ, `⨆` is the true supremum only if the range is bounded
    above; otherwise it is 0. The docstring proves the range is bounded:
    numerator minus denominator `= 1 + 1/β - 2/β² ∈ (0, 2)` for `β > 1`, and
    denominator `≥ 2/β² + 1 - 1/β ≥ 7/8` (minimum at `1/β = 1/4`). So the
    supremum is real, about 1.3518848. Taking the exact supremum rather than
    a five-decimal truncation leaves no gap that a solution could fill by
    re-proving the known construction. Right.
*   `upperBaseline := 14131/10000`, the value [JKSU17] states (abstract and
    Section 7). Right (see the table and Open choices).
*   `lower c := RaisesLowerBoundInLimit family IsKUniformGame sumExceeds
    (c : ℝ) lowerBaseline` unfolds to `lowerBaseline < c` and, for every
    `b < c`, a valid game of the class whose PoA is above `b`, that is
    `PoA_unif ≥ c`. Right.
*   `upper c := LowersUpperBound family IsKUniformGame sumExceeds (c : ℝ)
    upperBaseline` unfolds to `c < 1.4131` and, for every valid game of the
    class, every PNE `A` and every profile `P`, `sumCost A ≤ c * sumCost P`,
    that is `PoA_unif ≤ c`, for every `N` and `k`. Right. The form is the same
    as in the sealed challenges `paving_matroid_symmetric` and
    `affine_series_parallel_symmetric`.
*   Trivial solutions. The condition admits valid instances (one player, one
    facility, `k = 1`, and the Section 6 instances), so `upper` is not
    vacuous. The quantity is not constant. Can a game of the class have
    optimum 0 and a PNE of positive cost, which would make `lower` trivial?
    No. A zero-cost profile uses only facilities with `a_e = b_e = 0`, at
    least `k` of them. A player of positive cost at `A` uses some facility of
    positive cost, and among those zero facilities there is one it does not
    use. Exchanging the two lowers its cost to 0 on that facility, so `A` is
    not Nash.
*   Imports: only `LoopGT.Domains.AffineCongestion.Setup`. The module builds.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| lower (`RaisesLowerBoundInLimit`, `Rat`) | `lowerBaseline = ⨆_{α,β>1} lowerValue α β ≈ 1.3518848` | [JKSU17], Section 6, equation (12). The parametric symmetric `k`-uniform instances with affine costs have PNE-to-`OPT` ratio `lowerValue α β`, "= 1.35188…" at `α ≈ 2.3`, `β ≈ 2.5`. My numerical supremum is 1.3518847890766. It matches the upper bound of Theorem 1 and (11), so it is tight as `N → ∞`. The hypotheses are the class of the question. | right. I re-checked one instance exactly. The baseline is the exact supremum, not a truncation |
| upper (`LowersUpperBound`, `Rat`) | `upperBaseline = 14131/10000` | [JKSU17], abstract: "an upper bound on the price of anarchy < 1.4131, for all instances"; Section 7: "still leads to a reasonably small PoA < 1.4131 for all instances". This holds for every `N` and every `k`. It is a sketch, not a numbered theorem. My reconstruction gives 1.4130509. The best numbered theorem is [JKU16], Theorem 1, `28/13`. | right (see Open choices) |

## Definitions and statements

| Definition or statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsKUniformGame` | [JKSU17], Section 2; [JKU16], Section 2 | right | symmetric by construction. [JKU16] allows a common `R_i ⊆ R`, and the docstring correctly argues that the classes have the same worst case |
| `lowerValue` | [JKSU17], Section 6, equation (12) | right | both lines of (12) checked algebraically |
| `lowerBaseline` | [JKSU17], Section 6, (11), Theorem 1 | right | bounded range proved in the docstring, so `⨆` is the real supremum |
| `upperBaseline` | [JKSU17], abstract and Section 7 | right | the value the source states |
| `lower` | the question; Core `RaisesLowerBoundInLimit` | right | `PoA_unif ≥ c > lowerBaseline` |
| `upper` | the question; Core `LowersUpperBound` | right | `PoA_unif ≤ c < 1.4131`; the class is not empty |
| module docstring | [JKSU17], Sections 2, 6, 7; [JKU16], Sections 1, 2, Theorems 1 and 2 | right | the quotes match both texts: [JKU16] Theorem 1 is `28/13`, Theorem 2 is `7 - 4√2 ≈ 1.343` "for large enough k", and the `k = 1` value `4/3` is quoted from Lücking et al. [20] and Fotakis [12] of [JKU16] |
| docstring of `lowerBaseline`, realisability | [JKSU17], Section 6 | right | the integrality conditions are what the construction needs. The equilibrium is weak (ties `1 = 1` for `I`'s deviations to `B`), which matches the Setup's weak `IsPureNash` |
| JSON `lower.baseline` | [JKSU17], Section 6, (12), Theorem 1 | right | formula, value, URL and DOI match; pages 317-328 and 2018 match Crossref |
| JSON `upper.baseline` | [JKSU17], abstract and Section 7; [JKU16], Theorem 1 | right | DOIs and pages match Crossref |

## Required changes

none

## Suggestions

1.  [wording] Add to the docstring of `upperBaseline` that redoing the Section
    7 sketch gives about 1.41305. Then a reader knows that a solution with
    `c` in `(1.41305, 1.4131)` may just formalise the sketch of [JKSU17] and
    is not a new bound. That is still worth having, since the source gives
    no full proof.
2.  [wording] `domains/affine_congestion/frontier.md` (not part of this unit)
    still says that [JKSU17] was "not read" and that "the exact constants and
    the theorem numbers are not checked against the source". The challenge
    has now checked them. The next update of the frontier could say so.

## Open choices

*   **The form of the answer.** The question asks for the PoA as a function
    of `N` and `k` and for its supremum over `N`. The challenge states one
    number, the worst case over all `N` and all `k`. Both published bounds
    are about this number. The lower bound is approached only when `|U|`,
    and with it `N` and `k = α|U|`, grows, and the upper bound holds for
    every `N` and `k`. No published bound is specific to a fixed `N`, or to a
    fixed `k ≥ 2` apart from [JKU16]'s `47/35` for `k = 5`, which is below
    both baselines. The docstring says this explicitly. The challenge does
    not count improvements for a fixed `N` or `k`.
*   **Upper baseline 1.4131 rather than 28/13.** 1.4131 is stated in the
    abstract and Section 7 of [JKSU17] with a proof sketch, not as a numbered
    theorem. 28/13 is the best fully proved numbered bound ([JKU16],
    Theorem 1). The challenge takes 1.4131. This is the conservative choice:
    a solution must beat the smaller value, and my reconstruction of the
    sketch confirms it (1.41305).
*   **Exact lower baseline.** The source gives "1.35188…" to five decimals.
    The challenge takes the exact supremum of (12) over `α, β > 1`, an
    irrational-looking real, rather than a rational truncation.
*   **The literal class.** All `k`-subsets of all facilities, as in [JKSU17]
    and the question. [JKU16] allows a common subset `R'`, and the docstring
    shows that the worst case is the same.
*   **`k = 0` and an optimum of cost 0.** These are admitted but harmless:
    `sumExceeds` never counts such a game above any `r`, and an optimum of
    cost 0 forces every PNE to cost 0 (argument above).
*   **Lower side in the limit form.** The supremum of (12) is apparently
    attained only at irrational `α, β`, so no single instance attains it.
    `RaisesLowerBoundInLimit` admits both a single instance and a sequence.

## Doubts for a human

none

VERDICT: APPROVE
