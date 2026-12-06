# Review of the challenge `affine_congestion@k_uniform_symmetric`

Run: `runs/20261206T221939Z-setup_reviewer-claude-code-44af` (Setup Reviewer,
unattended). This review covers the challenge's content and its calibration
together.

Before opening the Lean file I wrote my notes on the question and on both
cited sources, `notes/01_question.md` in the run directory. The decisions I
made without asking are in `notes/02_decisions.md`. The numerical checks are
in `scripts/numerics.py`.

Files reviewed:

*   `domains/affine_congestion/challenges/k_uniform_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/KUniformSymmetric.lean`
*   `domains/affine_congestion/challenges/k_uniform_symmetric/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/KUniformSymmetric/Calibration.lean`

Sources read:

*   [JKSU17] J. de Jong, W. Kern, B. Steenhuisen and M. Uetz, *The
    asymptotic price of anarchy for k-uniform congestion games*, WAOA 2017,
    LNCS, Springer 2018, pp. 317-328,
    https://doi.org/10.1007/978-3-319-89441-6_23. I read the authors' final
    version, https://ris.utwente.nl/ws/files/30100390/JKSU2017_final.pdf, in
    full: the abstract, Sections 1 to 7 and the references. Crossref gives
    the same authors, title, pages and year.
*   [JKU16] J. de Jong, M. Klimm and M. Uetz, *Efficiency of equilibria in
    uniform matroid congestion games*, SAGT 2016, LNCS 9928, pp. 105-116,
    https://doi.org/10.1007/978-3-662-53354-3_9. I read the published
    chapter,
    https://ris.utwente.nl/ws/files/5288654/chp_3A10.1007_2F978-3-662-53354-3_9.pdf:
    the abstract, Sections 1 and 2, Section 3 up to Example 1 and Fig. 1, the
    statement of Theorem 1, the end of its proof, Section 4 (Theorem 2) and
    Section 5. Crossref gives the same authors, title, pages and year.

## The question, from my notes

The quantity is the pure price of anarchy of the sum social cost,
`max over weak PNE A of Sum(A) / min over profiles P of Sum(P)`. The
instances are affine congestion games (`a_e, b_e ≥ 0`, `N ≥ 1`) in which
every player's strategies are all the `k`-subsets of the facilities, with one
`k` for the whole game. The game is therefore symmetric. The number of
players and `k` are free. The worst case is the supremum over the class.

*   A better lower bound `c` is a value above about 1.35188 such that games
    of the class come arbitrarily close to `c` or exceed it.
*   A better upper bound `c` is a value below the best published bound for
    all `N` such that no game of the class exceeds it, whatever its `N`.

Neither [JKSU17] nor [JKU16] gives a bound for a fixed `N`, or a bound for a
fixed `k ≥ 2` above 4/3 apart from [JKU16]'s 47/35 for `k = 5`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = ⨆_{α,β>1} lowerValue α β`, where `lowerValue` is [JKSU17] (12) verbatim. `lower c` means `lowerBaseline < c` and every `b < c` is exceeded (`sumExceeds`) by a valid game with `IsKUniformGame`. | [JKSU17], Section 6: for parameters `α, β > 1` and `|U|`, a symmetric `k`-uniform affine game with `k = α|U|` whose NE-to-`OPT`-profile ratio is (12). The source evaluates it as "= 1.35188…" at `α ≈ 2.3`, `β ≈ 2.5`. I computed the supremum as 1.3518847891 at `α ≈ 2.28993`, `β ≈ 2.50618`. This equals `1/(1-μ)` for the `μ = 0.2602920` of (11), so it is tight with Theorem 1. | right. The class and hypotheses are the same, and the value is the exact supremum, not a truncation. I checked that the Section 6 profile is a weak NE against every exchange for every `α, β > 1`; the ties are at `I`'s deviations to `B`. The `OPT` profile is only a profile, and the true optimum is no larger, so (12) is a valid lower bound. Rational `α, β` give finite instances, and continuity gives the supremum over the reals. |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 14131/10000`. `upper c` means `c < 1.4131` and no valid game with `IsKUniformGame` has `sumExceeds G c`. | [JKSU17], abstract ("an upper bound on the price of anarchy < 1.4131, for all instances") and Section 7 (the analysis of Sections 4 and 5 with `c̄_u ≥ c_O^max/4` from Lemma 5 in place of `c_O^max/2`). I redid (11) with that change and got `μ' = 0.2923114` and `1/(1-μ') = 1.4130509 < 1.4131`. The best fully proved bound for all instances is [JKU16], Theorem 1: `28/13`. | right, an open choice (below). The source claims the value for every `N` and `k`, and I reproduced the outline it gives. |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsKUniformGame G := ∃ k, ∀ i, G.strategies i = Finset.powersetCard k Finset.univ` | [JKSU17], Section 2 ("Each player i ∈ N has to pick a prescribed number k of resources in R", on a complete bipartite graph); Introduction ("any of the k-element subsets"); [JKU16], Section 2 | right | There is one `k` for the game, and it is chosen before `i` is quantified. "All" sets is an equality, not a subfamily, and the game is symmetric by construction. [JKU16] allows a common `R' ⊆ R`. The facilities outside `R'` are in no strategy and change no cost, and the docstring says so correctly. |
| `family`, `Game.Valid` (Setup, sealed) | [JKSU17], Section 2, `a, b ∈ R_+`; [JKU16], `α_r, β_r ≥ 0` | right | `strategies_nonempty` gives `k ≤ numFacilities`, which every instance of the source satisfies. `k = 0` is admitted, but every profile then costs 0 and no `r` is exceeded (`Stmt_strictRatio`), so it cannot help any solution. |
| `IsPureNash`, `sumCost`, `sumExceeds` (Setup, sealed) | [JKU16], Section 2: `πi(s) ≤ πi(s'i, s−i)`, `C(s) = ∑ πi(s)`, `PoA(I) = max_NE C(NE)/C(OPT)`, `PoA(G) = sup_I`. [JKSU17], Section 2: "no other choice would strictly decrease her cost". | right | Weak NE, worst equilibrium, sum, strict comparison, no division. |
| `lowerValue α β` | [JKSU17], (12), second line | right | I checked the first line of (12) at `α = 7/3`, `β = 5/2` exactly: both lines give `415/307`. |
| `lowerBaseline` | [JKSU17], Section 6, (11), (12), Theorem 1 | right | The docstring's proof that the range is bounded holds. The difference is `1 + 1/β - 2/β² ≤ 9/8`, and the denominator is at least `7/8`. So `⨆` is the real supremum, and `Stmt_lowerBaselineSup` confirms that it is not 0. |
| `upperBaseline` | [JKSU17], abstract and Section 7 | right | See Open choices and Suggestion 1. |
| `lower c` | the question; Core `RaisesLowerBoundInLimit` | right | It means `PoA_unif ≥ c > lowerBaseline`. By Theorem 1, a solution needs instances with few players, which is exactly the open question of [JKSU17], Section 7. It is not trivial: a game of the class whose optimum costs 0 has only NE of cost 0. A positive-cost player would swap a positive facility for one of the at least `k` free ones it does not use. |
| `upper c` | the question; Core `LowersUpperBound` | right | It means `PoA_unif ≤ c < 1.4131` for every `N` and `k`. It is not vacuous, because `Stmt_playersFree` proves `Witness`, and it is not trivially won, because of `Stmt_upperFloor`. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge imports only the Setup. `Calibration.lean` imports only the challenge. |
| Module docstring | [JKSU17], Sections 2, 6, 7; [JKU16], Sections 1, 2, Theorems 1 and 2 | right | The quotes match both texts. [JKU16] Theorem 1 is `28/13`, and Theorem 2 is `7 - 4√2 ≈ 1.343` "for large enough k". |
| Docstring of `lowerBaseline`, realisability | [JKSU17], Section 6 | right | The integrality conditions listed are what the construction needs. With them, `k - |O|/β - |U| = (α-1)(1-1/β)|U|` is an integer too. |
| JSON `lower`, `upper` | the Lean file; [JKSU17]; [JKU16] | right | The predicates and the type `Rat` match the Lean file. The citations, pages, DOIs and links are right; I opened both PDFs and checked both DOIs on Crossref. |

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone, lower | `sumExceeds`, the relation of `lower`, gets weaker as `r` decreases on valid games | right |
| `upperMonotone` | monotone, upper | the same for `upper`, which uses the same `sumExceeds` | right |
| `upperFloor` | floor, upper | `∀ c < 8/7, ¬ upper c`, from [JKU16], Example 1 | right. I read Fig. 1. In the NE, players 1 and 2 use `{1,2,4,5}` and player 3 uses `{1,3,6,7}`. In `OPT`, the players use `{1,2,3,4}`, `{1,2,3,5}` and `{1,2,6,7}`. The encoding matches with indices shifted by 1. The instance attains `8/7`, and `sumExceeds` is strict, so the floor is `c < 8/7`. |
| `knownJKUEx1` | known | Example 1 is valid and in the class; the lower profile of Fig. 1 is a PNE of `Sum = 16`; the upper profile has `Sum = 14`; every `r < 8/7` is exceeded | right. Brute force over all `35³` profiles gives an optimum of 14, a worst NE of 16 and a best NE of 14. The source's NE costs are `(6, 6, 4)` and its `OPT` costs `(5, 5, 4)`. |
| `allKSets` | distinguish, misreading 1 | `partialGame` is symmetric with 1-element strategies but is not in the class; `atMostOne` (with `∅`) and `atLeastOne` (with `{0,1}`) are not in the class; `linkGame 2` is, with strategies exactly `{{0},{1}}` | right. Each of the three readings admits a game that the challenge excludes. |
| `oneK` | distinguish, misreading 2 | `mixedK` satisfies `∀ i, ∃ k, …` and is neither symmetric nor in the class | right. It also satisfies the variant that constrains only player 0, with `k = 1`. |
| `playersFree` | distinguish, misreading 3 | `linkGame N` is valid and in the class for every `N ≥ 1`; `linkGame 2` exceeds 1; `Witness`; `upperBaseline = 1.4131`, not 1.35189; `upper` and `lower` unfold to statements over every valid game of the class, whatever its `N` | right. A bound `N₀ ≤ numPlayers` would exclude `linkGame 1`, a limit form would break the two `↔`, and the asymptotic 1.35189 is not the baseline. |
| `kFree` | distinguish, misreading 4 | `soloGame k` is in the class for every `k`, 0 included; `linkGame 2` (`k = 1`) and `g2` (`k = 2`) both exceed 1; `¬ lower (4/3)` | right. A fixed `k`, or the exclusion of `k = 1`, drops one of them. |
| `affineLatencies` | distinguish, misreading 5 | `linkGame 2` exceeds 1 with `f_1 = 2` (slope 0, intercept 2) and different slopes | right. Each of the three restrictions excludes it. |
| `sumNotMax` | distinguish, misreading 6 | `linkGame 2` exceeds 1 for the sum but not for the maximum | right. I checked all four profiles: `Max = 2` in each. |
| `worstEquilibrium` | distinguish, misreading 7 | `linkGame 2` exceeds 1 through the weak PNE `({0},{0})`; the PNE `({0},{1})` has the least `Sum`; there is no strict equilibrium | right. The best-equilibrium, every-equilibrium and strict-equilibrium readings all fail to exceed 1 on `linkGame 2`. |
| `strictRatio` | distinguish, misreading 8 (ratio) | `sumExceeds (linkGame 2) r ↔ r < 4/3`; `zeroGame` and `kZeroGame` (all costs 0) exceed no `r` | right. A weak comparison would exceed at `4/3`, and a ratio with `0/0` or `sSup` would make the zero games exceed some `r`. |
| `lowerBaselineSup` | distinguish, misreading 8 (supremum) | `lowerValue (7/3) (5/2) = 415/307 ≤ lowerBaseline < upperBaseline` | right. The supremum is not the junk value 0, and the two baselines are on the right sides of each other. I confirmed `415/307` exactly. |

Every misreading of the list (1 to 8) has a `distinguish` target that rules
it out. Every hypothesis of a target can hold: the monotone targets
quantify over valid games, and the floor over rationals below `8/7`. No
target assumes the answer to the question on other instances. The JSON file
has all the kinds it needs: `floor` on `upper`, `monotone` on both sides,
`distinguish` and `known`.

## Checks run

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric`:
    the build completed successfully.
*   `lake build LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric.Calibration`:
    the build completed successfully. The same holds for `.Calibration.Proof`.
*   `python -m loopgt selftest affine_congestion`: the checkers pass their
    fixtures. `python -m loopgt status`: the ledger is OK.
    `python -m loopgt freeze check`: the frozen files are OK.
*   `scripts/numerics.py` computes:
    *   the supremum of (12), 1.3518847891;
    *   `μ` of (11), 0.2602920, so `1/(1-μ)` is 1.3518847891;
    *   the Section 7 variant `μ' = 0.2923114`, so `1/(1-μ')` is 1.4130509;
    *   `lowerValue(7/3, 5/2) = 415/307`, exactly, from both lines of (12);
    *   [JKU16], Example 1, by brute force;
    *   every profile of `linkGame 2`.

## Required changes

none

## Suggestions

1.  [wording] The docstring of `upperBaseline` says "The bound holds for every
    number of players and every `k`" without saying that [JKSU17] gives the
    bound only as an outline (Section 7). It could say that, add that redoing
    (11) with `c̄_u ≥ c_O^max/4` gives about 1.41305, and name `28/13`
    ([JKU16], Theorem 1) as the best bound proved in full. A reader would
    then see that a solution with `c` in `(1.41305, 1.4131)` writes out the
    sketch of [JKSU17] rather than finding a new bound.
2.  [calibration] The floor at `8/7` is far below the known `1.35188`. A
    second floor target at `4/3` would be stronger, from Pigou's example of
    [JKSU17], Section 1 and Lemma 3, which is `linkGame 2`. It is almost free
    given `Stmt_strictRatio`.

## Open choices

*   **The form of the answer.** The question asks for the PoA as a function
    of `N` and `k` and for its supremum over `N`. The challenge states one
    number, the supremum over all `N` and all `k`. Both published bounds are
    about this number, and the module docstring says so. Improvements for a
    fixed `N` or a fixed `k` are not counted. Section 7's question, whether
    instances with few players exceed 1.35188, is exactly what `lower c`
    with `c > lowerBaseline` would settle.
*   **Upper baseline 1.4131 rather than 28/13.** [JKSU17] claims `< 1.4131`
    for all instances in its abstract, and in Section 7 it says which
    estimate of its proof to weaken. I reproduced that outline (1.41305).
    `28/13` is the best bound proved in full. The challenge takes 1.4131,
    the conservative choice: a solution must beat the smaller value, and
    `28/13` would count as new a value that the literature already claims to
    beat. No solution's correctness depends on this choice.
*   **The exact lower baseline.** The source gives "1.35188…". The
    challenge takes the exact supremum of (12) over `α, β > 1`, so no
    rational truncation leaves a gap that re-proving the known construction
    would fill.
*   **The literal class.** The challenge takes all `k`-subsets of all
    facilities, as in [JKSU17] and the question. [JKU16]'s common `R' ⊆ R`
    gives the same worst case.
*   **`k = 0`.** It is admitted and harmless: every cost is 0, and no `r` is
    exceeded.
*   **The limit form of the lower side.** The supremum of (12) is
    apparently attained only in the limit, so the lower side admits
    sequences of instances as well as single instances.

## Doubts for a human

none

VERDICT: APPROVE
