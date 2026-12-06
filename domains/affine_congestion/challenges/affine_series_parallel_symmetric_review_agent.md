# Review of the challenge `affine_congestion@affine_series_parallel_symmetric`

Reviewer: Setup Reviewer, run `20261206T151536Z-setup_reviewer-claude-code-b619`
(headless). Kind of review: content and calibration together.

Unit under review:

*   `domains/affine_congestion/challenges/affine_series_parallel_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric.lean`
*   `domains/affine_congestion/challenges/affine_series_parallel_symmetric/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/AffineSeriesParallelSymmetric/Calibration.lean`

The sealed Setup (`Setup.lean`) was read for its definitions and is not
reviewed again.

## What was read, in this order

1.  The question Q4 in `domains/affine_congestion/frontier.md`.
2.  The source that both baselines cite: B. Hao and C. Michini, *The price of
    anarchy in series-parallel network congestion games*, preprint of
    30 September 2021, https://optimization-online.org/wp-content/uploads/2020/11/8108.pdf
    (downloaded and read: abstract, Section 1 with Theorems 1 and 2, Section 2
    in full, Example 1 and Fig. 1, Section 3 up to Corollary 4, Section 5 in
    full with Lemmas 12 and 13 and the proof of Theorem 2, Section 6). Below
    cited as [HM]. The journal record (Mathematical Programming 203,
    pp. 499-529, DOI 10.1007/s10107-022-01803-w, authors Bainian Hao and
    Carla Michini) was checked against Crossref; the journal text was not
    opened.
3.  My notes on what a faithful statement says
    (`runs/20261206T151536Z-setup_reviewer-claude-code-b619/notes/01_question_and_sources.md`),
    written before I opened the Lean files.
4.  The four files of the unit, then `lean/LoopGT/Core.lean` and the Setup.

What a faithful statement must say ([HM], Section 2): the supremum over
`N ≥ 1` players, over directed two-terminal series-parallel `(s, t)`-networks
(single edge, series or parallel composition of two such networks with
disjoint edge sets; parallel edges allowed), with every player's strategy set
equal to the set of all simple `(s, t)`-paths, and affine delays
`d_e(x) = a_e x + b_e`, `a_e, b_e ≥ 0`, of `cost(f)/cost(o)`, with `f` any
pure Nash equilibrium (weak inequality) and `o` a social optimum over all
states, of the sum social cost `cost(f) = Σ_e f_e d_e(f_e)`. A better lower
bound is a `c > 27/19` with every value below `c` exceeded by some game of the
class (27/19 is only approached, Theorem 2); a better upper bound is a `c < 2`
with no game of the class above `c` (Theorem 1).

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 27/19`, compared through `ExceedsInLimit` | [HM], Theorem 2: "at least 27/19 − ε, where ε → 0 as N → ∞"; proof in Section 5, inequality (40) minimised at `r = 4/9`, `l = 1/3` (I re-derived: the minimum of `l²√r − rl − √r + r` on `[0,1)×[0,1]` is `−8/27`, so `cost(h) ≤ 19/27 + O(ε)` against `cost(f) = 1`). Hypotheses: symmetric, series-parallel, affine (the construction uses `b_e = 0`, `a_e > 0`). | right: a limit value, stated in the limit form |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 2` | [HM], Theorem 1: "Suppose that G is a series-parallel (s, t)-graph and that the delay functions are affine. Then the PoA is at most 2", for every `N`. | right, same hypotheses |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsSeriesParallelPaths` | [HM] §2, "Series-parallel networks" and the definitions of the two compositions | right | The three constructors are the decomposition tree of an [HM] network. Series: the joining node is a cut node that a simple directed path passes once, so the paths are `p₁ ∪ p₂`. Parallel: only `s`, `t` are shared and `t` has no out-edge, so a simple path stays in one part. `Disjoint E₁ E₂` in both cases is the "union of G1 and G2". Conversely every derivation builds an [HM] network. No derivation has an empty edge set. A path is identified with its edge set, which is faithful for simple paths in these acyclic networks. |
| `IsSeriesParallelNetworkGame` | [HM] §2, "Network congestion games" ("The strategy set X^i of player i is the set P of (s, t)-paths ... their strategy sets all coincide") | right | All facilities are edges (`Finset.univ`), and the strategies of every player are exactly the path family. |
| `lowerBaseline` | [HM] Theorem 2, §5 | right | Docstring summarises the proof correctly, including `cost(h) ≤ 1 + l²√r − rl − √r + r + O(ε)` and the minimiser. |
| `upperBaseline` | [HM] Theorem 1 | right | |
| `lower c` | the question; Core `RaisesLowerBoundInLimit` | right | `27/19 < c ∧ ∀ b < c, ∃ G` valid in the class with `sumExceeds G b`: the PoA of the class is at least `c`. |
| `upper c` | the question; Core `LowersUpperBound` | right | `c < 2 ∧` no valid game of the class has a PNE `A` and a profile `P` with `Sum(A) > c·Sum(P)`. The class has valid games, so it is not vacuous (also stated in `Stmt_simplePaths`). |
| Use of the Setup | [HM] §2, PNE (weak `≤`), social cost "sum of all players' costs", PoA "maximum ratio ... worst PNE" | right | `sumExceeds`, `IsPureNash`, `IsProfile`, `sumCost` of the Setup, unchanged. `Valid` gives `N ≥ 1` and `a_e, b_e ≥ 0`; nonempty strategy sets hold for every SP network. |
| JSON file | `docs/domain_packs.md`, "Challenges" | right | `kind: bound`, predicates and type `Rat` match the Lean file; both baselines cite [HM] with theorem, section, DOI and the preprint's address. |
| Imports | | right | The challenge imports the Setup alone (which imports Mathlib and the Core); `Calibration.lean` imports the challenge alone. |

Trivial solutions. None: the class is exactly the series-parallel games, and
`sumExceeds` is not degenerate on it. A profile `P` with `Sum(P) = 0` uses a
path whose edges all have `a_e = b_e = 0`; every player at a PNE can deviate
to it at cost `0`, so every PNE has `Sum = 0` too, and no game of the class
exceeds every value. `sumExceeds G b` gets weaker as `b` decreases on valid
games (Setup, and the target `lowerMonotone`).

## Calibration

The kinds required are present: `monotone` on both sides, `floor` on the
upper side, `distinguish` targets, and an optional `known` target. The
audit proved every target from the three standard axioms; I judge what they
say. I rebuilt the challenge, `Calibration` and `Calibration.Proof`: all build.

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone, lower | `sumExceeds G r → sumExceeds G r'` for `r' ≤ r`, valid `G`: the relation that `lower` uses | right |
| `upperMonotone` | monotone, upper | the same relation, which `upper` uses | right |
| `upperFloor` | floor, upper | `∀ c < 15/11, ¬ upper c`, from [HM] Example 1 | right. Strict, because the instance attains `15/11` and `sumExceeds` is strict; this is the floor's form `∀ c ≤ c₀` for every `c₀ < 15/11`, as in the sealed `max_cost_strategy_size`. |
| `knownFotakis` | known | Example 1 in the challenge's terms: valid, in the class, `fotakisA` a PNE of `Sum = 15`, `fotakisO` a profile of `Sum = 11`, every `r < 15/11` exceeded | right as far as it goes. I checked the edge numbering against Fig. 1 (`e1..e7 = 0..6`, paths `p1, p2, p3`), the loads `(2,2,2,1,1,1,0)`, the costs `5, 5, 5`, every deviation costing at least `5`, and the optimum `3 + 3 + 5`. It states the lower half of the value `15/11` only (Suggestion 1). |
| `notWheatstone` | distinguish (1) | the Wheatstone path family `{{0,3},{1,4},{0,2,4}}` is valid, symmetric and not in the class | right: the arbitrary-DAG reading admits it |
| `notTooNarrow` | distinguish (2) | `fotakis` is in the class, has a 3-edge strategy, exceeds `4/3`; `twoLink` is in the class with `b_1 = 2`, `a_1 = 0` | right: fails for parallel links, extension-parallel networks (value `4/3`, [HM] §1) and linear-only latencies |
| `allPaths` | distinguish (3) | `squarePaths` in the class; its subfamily `subPaths` and the asymmetric game are not | right: rules out a subfamily of paths, a condition on player 0 alone, another network per player |
| `disjointParts` | distinguish (4) | every family of `IsSeriesParallelPaths` is an antichain; `chain = {{0},{1},{0,1}}` is not in the class | right: the non-disjoint series composition builds `chain` |
| `sumNotMax` | distinguish (5) | `twoLink` in the class, `sumExceeds 1`, not `sumExceeds 4/3`, not `maxExceeds 1` | right: I re-checked the four profiles (Sum `4, 3, 3, 4`, `({1},{1})` not a PNE, `Max = 2` everywhere). With the unfoldings of `lower` and `upper` in `playersFree` and `simplePaths`, which fix `sumExceeds` as the sides' relation, the max-cost reading is ruled out (Suggestion 2). |
| `worstEquilibrium` | distinguish (6) | `twoLink` exceeds `1` though its optimum is a PNE; no strict equilibrium in `twoLink`; `fotakisO` is a PNE | right: the best-equilibrium reading gives `1`, and the strict reading excludes every profile of `twoLink` |
| `playersFree` | distinguish (7) | no one-player game of the class exceeds `1`; games with 2 and 3 players are in the class; `lower c ↔ 27/19 < c ∧ ∀ b < c, Exceeds …` | right: a fixed `N` excludes `twoLink` or `fotakis`, and the attained reading (`RaisesLowerBound`) fails the equivalence. The hypothesis `numPlayers = 1` can hold (one player on one edge). |
| `simplePaths` | distinguish (8) | `Witness` of the class; on one edge the only family is `{{0}}`, on two edges `{{0},{1}}` or `{{0,1}}`; `upper c ↔ c < 2 ∧ ∀ G …, ¬ sumExceeds G c` | right: walks or path supersets would allow `{0}` with `{0,1}`; other latencies fail the equivalence. Hypotheses can hold. |

Each misreading of the task is ruled out by a `distinguish` target. No target
assumes the answer to the question on other instances; the quantified
targets (`lowerMonotone`, `upperMonotone`, the first conjuncts of
`disjointParts`, `playersFree` and `simplePaths`) have satisfiable
hypotheses over inhabited types.

## Required changes

none

## Suggestions

1.  `knownFotakis` could also state `¬ sumExceeds fotakis (15/11)`, the upper
    half of the value [HM] Example 1 gives. The Modeler left it out because
    it needs all 1000 profiles. A `known` target is meant to state "the value"
    of a small instance, and the exact value of `twoLink` (`sumNotMax`) only
    partly covers this.
2.  Misreadings 5 and 6 are ruled out for the challenge's sides by the
    equivalences in `playersFree` and `simplePaths`, which fix `sumExceeds`
    as the relation of `lower` and `upper`; `sumNotMax` and
    `worstEquilibrium` alone speak of the Setup's relations. The `note` of
    those two targets could say so, so that a later reader need not
    reconstruct the argument.

## Open choices

1.  The network is encoded by an inductive predicate on the edge set and the
    set of `(s, t)`-paths, each path as its edge set, not by a graph with
    nodes. Faithful for the reasons in the table above.
2.  The facilities are exactly the edges (`E = Finset.univ`). A game with
    unused extra facilities is outside the class; such facilities change no
    cost, so the PoA of the class is the same.
3.  One class for every `N ≥ 1` at once: the question asks for the PoA of the
    class, and Theorem 2 is a limit in `N`.
4.  A game whose optimum costs `0` exceeds no `r ≥ 0` (the sealed Setup's
    convention); [HM] does not define the ratio there, and on this class such
    a game has every PNE of cost `0`.
5.  Real coefficients `a_e, b_e`, as in the Setup and in [HM]
    (`d_e : [N] → ℝ≥0`).
6.  The floor is strict (`c < 15/11`), because the cited instance attains
    `15/11` and `sumExceeds` is strict.

## Doubts for a human

*   The theorem numbers were checked against the preprint of 30 September
    2021 only; the journal version was not opened (Crossref confirms its
    authors, title, volume 203 and pages 499-529). Both files say that they
    use the preprint's numbering, so the citation is right as written. A
    human with access may confirm that the journal keeps Theorems 1 and 2,
    Example 1 and Section 5.

VERDICT: APPROVE
