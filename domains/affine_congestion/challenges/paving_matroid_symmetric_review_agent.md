# Review of the challenge `affine_congestion@paving_matroid_symmetric`

Reviewer: Setup Reviewer (fresh context), 2026-12-07.

Unit: `domains/affine_congestion/challenges/paving_matroid_symmetric.json`,
`lean/LoopGT/Domains/AffineCongestion/Challenges/PavingMatroidSymmetric.lean`, and the
calibration `domains/affine_congestion/challenges/paving_matroid_symmetric/calibration.json`
with `Challenges/PavingMatroidSymmetric/Calibration.lean`.

Source read before opening the unit: B. Hao and C. Michini, *Price of Anarchy in Paving Matroid
Congestion Games*, the manuscript submitted to ACM TEAC,
https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf: Sections 1, 2, 3
(Lemma 3.4 and Remark 1 with Fig. 1, which I rendered from the PDF), 4 (the proof of Theorem 1.1),
the statements of Section 5 (Theorem 5.1, Remark 2) and Section 6. Crossref confirms the journal
record: ACM Transactions on Economics and Computation 14(3), pp. 1-25, 2026, DOI
10.1145/3787968; and the conference record: Algorithmic Game Theory (LNCS), pp. 353-370, 2024,
DOI 10.1007/978-3-031-71033-9_20.

What a faithful statement must say (my notes, written before reading the unit):

*   Instances: `N ≥ 1` players, a finite set `R` of resources, one matroid `M = (R' ⊆ R, I)`
    whose bases are exactly the strategy set of every player (symmetric, `X_i = X_j`,
    Section 2), `M` paving: every circuit has `r(M)` or `r(M) + 1` elements (Section 2),
    equivalently at least `r(M)` (no circuit exceeds `r(M) + 1`); delays
    `d_r(x) = a_r x + b_r`, `a_r, b_r ≥ 0` (Section 4).
*   Social cost `∑_r s_r d_r(s_r)`, the sum of the players' costs; PNE with a weak inequality;
    PoA "the maximum ratio cost(f)/cost(o) such that o is a SO and f is a PNE" (Section 2); the
    worst case is the supremum over all such games, any `N`.
*   Lower bound: Theorem 1.1, `≥ 13/9`, by one instance (`N = 6`, 13 resources, rank 3,
    `d_{r_1} = 1`, `d_{r_i}(x) = x`), weak PNE of cost 26, SO of cost 18. Attained.
*   Upper bound: Theorem 1.3, `≤ 17/7`, for every such game. Remark 2 and Section 6 conjecture
    it is not tight.

I checked the cited instances by brute force (a script outside the repository): the Section 4
instance has 282 bases, its stated PNE is a weak PNE of cost 26 and its stated optimum costs
18; the Fig. 1 game has optimum 8 and worst PNE 11.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 13/9`; `lower c` = `13/9 < c` and every `b < c` is exceeded (`sumExceeds`) by a valid game with `IsPavingMatroidGame` | Theorem 1.1: worst-case PoA of symmetric paving matroid congestion games with affine delays is at least `13/9` (Section 4, `N = 6`, 26/18) | right: same class, same hypotheses, same value. The limit form is a lower bound on the supremum, as the question asks; it also accepts a solution that attains its value. |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 17/7`; `upper c` = `c < 17/7` and no valid game with `IsPavingMatroidGame` has `sumExceeds G c` | Theorem 1.3: the PoA of symmetric paving matroid congestion games with affine delays is at most `17/7` | right |

The JSON file names the predicates and the type that the Lean file uses, and cites Theorems 1.1
and 1.3 with the DOI, the manuscript and the conference version. Neither side takes a
certificate, so there is no checker to review.

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsPaving M` : `∀ C, M.IsCircuit C → M.eRank ≤ C.encard` | Section 2, "every circuit of M has cardinality r(M) or r(M)+1"; question text "at least as many elements as its rank" | right | Equivalent, since a circuit minus one element is independent. Counted in `ℕ∞`; on `Fin n` everything is finite, so no `encard = ⊤` edge case. Equality allowed (non-strict), as the source says. |
| `IsPavingMatroidGame G` : one paving `M : Matroid (Fin n)` with `T ∈ G.strategies i ↔ M.IsBase T` for every `i` and every `T` | Section 2, matroid congestion game, `M_i = (R_i ⊆ R, I_i)`, symmetric `X_i = X_j` | right | One matroid for every player gives symmetry; `↔` for every Finset gives "exactly the bases", not a subfamily. The ground set of `M` may be a proper subset of the facilities, as `R_i ⊆ R` allows; facilities outside it are in no strategy, not loops, so they do not break the paving condition. |
| `family`, `Game.Valid` (Setup, sealed) | `N ≥ 1` ([N]), `a_r, b_r ≥ 0` (Section 4) | right | Every matroid has a base, so `strategies_nonempty` excludes nothing of the class. |
| `IsPureNash`, `sumCost`, `sumExceeds` (Setup, sealed) | Section 2, PNE with `≤`; `cost(s) = ∑_r s_r d_r(s_r)`; PoA as max of `cost(f)/cost(o)` | right | `sumExceeds` is "some PNE `A` and some profile `P` with `r·Sum(P) < Sum(A)`": the worst equilibrium against the optimum, strict, no division. |
| `lowerBaseline := 13/9` | Theorem 1.1 | right | |
| `upperBaseline := 17/7` | Theorem 1.3 | right | |
| `lower c` | the question, a better lower bound on the supremum | right | Gets weaker as `b` decreases (`Stmt_lowerMonotone`). |
| `upper c` | the question, a better upper bound | right | Not vacuous: the class has valid games (`Stmt_strictRatio` proves `Witness`), and the floor refutes `upper c` below `11/8`. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge imports only the Setup (which imports Mathlib and the Core). `Calibration.lean` imports only the challenge. |
| Docstrings | | right | They quote Theorems 1.1, 1.3, Section 2 and Remark 1 accurately against the manuscript. |

Degenerate instances: rank-0 matroids are admitted (bases `{∅}`, every cost 0). The source does
not exclude them (Lemma 3.4 assumes `t ≥ 1`, Theorems 1.1 and 1.3 do not), and such a game never
satisfies `sumExceeds` for any `r`, so they cannot affect either side. `N = 0` and negative
coefficients are excluded by the sealed `Valid`.

## Calibration

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone, lower | `sumExceeds`, the relation of `lower`, gets weaker as `r` decreases on valid games | right |
| `upperMonotone` | monotone, upper | the same for `upper`, which uses the same `sumExceeds` | right |
| `upperFloor` | floor, upper | `∀ c < 11/8, ¬ upper c`, from the Fig. 1 game of Remark 1 | right. I checked Fig. 1 on the rendered page: delays `4x, 2x, 2x, x, x, 1`, rank 3, only 3-circuit `{r4, r5, r6}`, `f = ({r1,r4,r5},{r2,r3,r6})`, `q = ({r3,r4,r6},{r2,r5,r6})`, all as encoded. The game attains `11/8` and `sumExceeds` is strict, so `c < 11/8` is the floor this instance gives, as in the other challenges of the domain. |
| `knownHMFig1` | known | the Fig. 1 game is valid and in the class, `f` is a PNE of `Sum = 11` (the source calls it "the PNE state f"), `q` a profile of `Sum = 8`, every `r < 11/8` exceeded | right. The source does not state the ratio; the target states what follows from the two states it gives, and says so in `source`. |
| `notOnlyUniform` | distinguish, misreading 1 | a game in the class whose strategies are not all 2-sets, and in which every matroid with these bases has the circuit `{0,1}` of size `2 = rank` | right: a strict-inequality paving condition fails on every such matroid, and "every rank-sized set is a basis" fails on `{0,1}`. |
| `exactlyBases` | distinguish, misreading 2 | `pairGame` (`{{0,1},{2,3}}`, a subfamily of the bases of `U_{2,4}`, equal sizes) is not in the class; `uniform24` is | right |
| `symmetric` | distinguish, misreading 3 | `asymmetric`: each player's strategies are the bases of a paving matroid of its own, but the game is not symmetric and not in the class | right |
| `basesNotIndep` | distinguish, misreading 4 | the independent-set and spanning-set games of `U_{1,2}` are not in the class; the basis game `linkGame 2` is | right |
| `worstEquilibrium` | distinguish, misreading 5 | `linkGame 2` exceeds `1`; its PNE `linkSplit` has the least `Sum` of all profiles (so the best-equilibrium and every-equilibrium readings do not exceed `1`); it has no strict equilibrium | right: each of the three variants fails the fact. |
| `sumNotMax` | distinguish, misreading 6 | `linkGame 2` exceeds `1` for the sum, not for the maximum | right |
| `strictRatio` | distinguish, misreading 7 | `sumExceeds (linkGame 2) r ↔ r < 4/3`; `zeroGame` (in the class, optimum 0) exceeds no `r`; `Witness` of the class; `upper` unfolds to `sumExceeds` with baseline `17/7` | right: a weak comparison exceeds `4/3`, a reversed one fails at small `r`, and a division `0/0 = 0` makes `zeroGame` exceed negative `r`. |
| `playersFree` | distinguish, misreading 8 | `linkGame N` is valid and in the class for every `N ≥ 1`; `linkGame 2` and `linkGame 6` exceed `1`; `lower` unfolds to `sumExceeds` with baseline `13/9` and any number of players | right: a fixed or bounded `N` would exclude some `linkGame N`. I checked by hand that `linkGame 6` has a PNE of `Sum 12` (two players on facility 0) against an optimum `11`. |

Every misreading of the list is ruled out by the `distinguish` target that its `note` names.
Every hypothesis of a target can hold (`r' ≤ r`, `c < 11/8`, `N ≥ 1`, the matroid hypothesis
of `notOnlyUniform`, which the game's own matroid satisfies), every bound variable ranges over a
nonempty type, and no target assumes the answer to the question on other instances. The kinds
required are present: `floor` on the upper side, `monotone` on each side, at least one
`distinguish`, and `known` where the source gives an instance.

## Checks run

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric`,
    `... .PavingMatroidSymmetric.Calibration` and `... .Calibration.Proof`: build completed
    successfully. `Proof.lean` has no `sorry`, `native_decide` or `axiom`; the audit in the task
    reports all twelve targets proved from `propext`, `Classical.choice`, `Quot.sound`.
*   `python -m loopgt selftest affine_congestion`: checkers pass their fixtures.
*   `python -m loopgt status`: no problem reported for the unit.

## Required changes

none

## Suggestions

1.  A floor at the baseline itself, `∀ c < 13/9, ¬ upper c`, with a `baseline` target on the lower
    side from the Section 4 instance, would tie the upper side to the published lower bound
    rather than to `11/8`. The instance needs only `6 × 282` deviations checked for its PNE, so a
    Prover may manage it. Not required: the current floor already shows the side is not empty.
2.  The docstring of `upper` cites the Section 4 instance as the witness of the class, while the
    calibration proves `Witness` with other games; it could name `Stmt_strictRatio` instead.

## Open choices

*   The ground set of the matroid may be a proper subset of the facilities, following
    `R_i ⊆ R` (Section 2); the extra facilities are in no strategy.
*   Rank-0 matroids are in the class, as in the source; they never exceed any `r`, so they change
    no bound.
*   An optimum of cost 0 is handled by the sealed `sumExceeds`, which needs no division; such a
    game exceeds no value.
*   The lower side uses the limit form `RaisesLowerBoundInLimit`, a lower bound on the supremum,
    which admits both an attaining instance and a sequence.
*   The number of players is free (`N ≥ 1`), as in Theorems 1.1 and 1.3.
*   The floor is stated for `c < 11/8`, not `c ≤ 11/8`, because the instance attains `11/8` and
    `sumExceeds` is strict.

## Doubts for a human

*   I read the manuscript submitted to the journal, not the published TEAC article, so Theorems
    1.1 and 1.3, Remark 1 and Fig. 1 are checked against the manuscript's numbering only, as both
    files say. Crossref confirms the journal's volume 14(3), pages 1-25, 2026, but its record of
    the conference version gives no LNCS volume, so the number 15156 is not confirmed.

VERDICT: APPROVE
