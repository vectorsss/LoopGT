# Review of the challenge `affine_congestion@max_cost_series_parallel_symmetric`

Reviewer: Setup Reviewer (agent), run `20261207T005115Z-setup_reviewer-claude-code-ab7e`.
Kind of review: content and calibration together.

Unit under review (digests checked against the run record, all match):

*   `domains/affine_congestion/challenges/max_cost_series_parallel_symmetric.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric.lean`
*   `domains/affine_congestion/challenges/max_cost_series_parallel_symmetric/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/MaxCostSeriesParallelSymmetric/Calibration.lean`

The question (Q13): "For the symmetric network games of
`affine_series_parallel_symmetric` (paths of a two-terminal series-parallel
graph, affine latencies), what is the pure price of anarchy of the maximum
social cost, as a function of N and in the limit N -> infinity?"

## Procedure

1.  I read the question first and wrote down what a faithful statement must
    say, then read each cited source before opening the Lean file
    (notes in the run directory, `notes/01_question_and_baselines.md`).
    I downloaded and read the sources myself:
    *   [HM21] Hao and Michini, preprint, Optimization Online, Nov. 2021,
        `8685-1.pdf`: Section 1 (Theorems 1 to 4 and the remark after
        Theorem 4), Section 2 (the model, the PoA, series-parallel networks)
        and Section 4 (proofs of Theorems 3 and 4), read in full.
    *   The later version (Feb. 2023 manuscript on Optimization Online):
        Section 1. Theorems 1.4 and 1.5 are Theorems 3 and 4 of [HM21].
    *   [HM24] Hao and Michini, preprint of 30 September 2021 (`8108.pdf`):
        Section 1 (Theorems 1 and 2) and Section 5 (proof of Theorem 2), read
        in full.
    *   [CK05] Christodoulou and Koutsoupias, authors' version
        (`p67-christodoulou.pdf`): Section 2 (the model) and Section 3.4
        (Theorem 6 and its proof). I could not open the ACM proceedings: the
        DOI page answers 403 and a further download was refused in this run.
2.  I then read the challenge, its JSON file, the Setup's definitions that it
    uses (`Game`, `Valid`, `IsPureNash`, `maxCost`, `maxExceeds`,
    `sumExceeds`, `IsSymmetric`, `family`), the Core predicates
    (`Exceeds`, `ExceedsInLimit`, `NeverExceeds`, `RaisesLowerBoundInLimit`,
    `LowersUpperBound`, `Witness`) and the calibration.
3.  I checked every value that the calibration's instances claim by
    exhaustive enumeration with exact arithmetic (`scripts/check.py` in the
    run directory). I also enumerated all 8 series-parallel path families on 3
    labelled edges and all 52 on 4 labelled edges, built by the same recursion
    as `IsSeriesParallelPaths`. Results:
    *   I3 `twoLink`: max PoA 1, sum PoA 4/3; every profile has Max = 2.
    *   I1 `twoPairs`: min Max 3, worst equilibrium Max 4, best equilibrium
        Max 3; `twoPairsA` (4,4) is an equilibrium, `twoPairsO` is (3,3),
        `twoPairsB` (3,3) is an equilibrium.
    *   I2 `twoPairsSteep`: `steepA` (6,4) is an equilibrium, `steepB` is
        (5,5), min Max 5, min Sum 10, and every equilibrium has Sum 10.
    *   `twoPairsN m` for m = 0, 1, 2: max PoA exactly 4/3 (equilibrium
        Max 4(m+1), min Max 3(m+1)).
    *   One player: max PoA 1.
    *   `subPaths` (`{02, 03, 12}`) is not a series-parallel path family on
        4 edges, `squarePaths` is, `triangle` (`{01, 12, 02}`) is not one on
        3 edges, and `{{0},{1}}` is one on 2 edges.
4.  `lake build LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric`:
    success. `lake build ...MaxCostSeriesParallelSymmetric.Calibration`:
    success. `...Calibration.Proof`: success, with no `sorry`, `axiom` or
    `native_decide` in the file. `python -m loopgt selftest affine_congestion`:
    the checkers pass their fixtures. `python -m loopgt status`: ledger OK.

## What a faithful statement must say (from the notes, before reading the Lean file)

*   **Instances.** Games of the Setup (N ≥ 1 players, latencies
    `a_e k + b_e`, `a_e, b_e ≥ 0`) for which some two-terminal series-parallel
    (s,t)-network has exactly the facilities as its edges, one facility per
    edge, and every player's strategy set is the set of all its (s,t)-paths
    ([HM21], Section 2: "The strategy set X^i of player i is the set P of
    (s,t)-paths in G", so the game is symmetric). The parallel composition
    identifies the sources and the sinks, so parallel edges occur.
*   **Quantity.** `max(P) = max_i cost_i(P)` ([HM21], Section 2). The PoA is
    "the maximum ratio max(P_f)/max(P_o) such that P_o is a social optimum
    state and P_f is a PNE", at the worst PNE. A PNE uses a weak
    inequality against every unilateral switch to another path.
*   **N.** Per N: the worst case over games with exactly N players. In the
    limit: `limsup_{N→∞} PoA(N)`. A lower bound c on it says that for every M
    and every b < c a game with at least M players exceeds b. An upper bound
    says that PoA(N) ≤ c for all large N.
*   **Baselines.** Lower: 27/19, in the limit, from [HM24], Theorem 2 (sum
    cost, `27/19 - ε`, `ε → 0` as `N → ∞`, linear delays), carried to the
    maximum cost by [HM21], Theorem 4. That construction composes N copies in
    series, rotates the players, keeps the same N and the same delays, and
    gives `max(P_f') = tot(P_f)` and `max(P_o') = tot(P_o)`. Upper: 5/2 for
    every N, [CK05], Theorem 6 of the authors' version, for all symmetric
    games with `a_e, b_e ≥ 0`.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower`, `RaisesLowerBoundInLimit`, `Rat` | `lowerBaseline = 27/19`. `lower c` is `∀ M, 27/19 < c ∧ ∀ b < c, ∃ G` valid, series-parallel, `numPlayers ≥ M`, `maxExceeds G b`, i.e. `limsup PoA(N) ≥ c` | [HM24], Theorem 2: sum PoA `≥ 27/19 - ε`, `ε → 0` as `N → ∞` (Section 5: `r = m/N → 4/9`, `l = k/m → 1/3`, linear delays). [HM21], Theorem 4 and its proof: the same `N` and delays give a max-cost ratio equal to the sum-cost ratio, on a series composition of series-parallel networks. Together: every `b < 27/19` is exceeded with arbitrarily many players | right: the value, the limit form and the hypotheses (affine, here linear, delays with nonnegative coefficients; the class is closed under series composition) match |
| `upper`, `LowersUpperBound`, `Rat` | `upperBaseline = 5/2`. `upper c` is `∃ M, Witness(class ≥ M) ∧ c < 5/2 ∧` no valid series-parallel game with `≥ M` players `maxExceeds c`, i.e. `PoA(N) ≤ c` for all large `N` | [CK05], Theorem 6 of the authors' version (cited as Theorem 7, p. 71, of the proceedings): "The pure price of anarchy of symmetric linear congestion games for the maximum social cost is at most 5/2", for every N | right. No better published bound on the limit was found: [HM21] Theorem 3 (Theorem 1.4 of the later version) gives `z(D)y(D) = 2·3 = 6` for affine delays. The per-N value `(5N+1)/(2N+2)` tends to 5/2, so 5/2 is the right baseline for the limit |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `IsSeriesParallelPaths` | [HM21], Section 2, "Series-parallel networks" | right | `edge`: a single (s,t)-edge, one path `{e}`. `series`: every (s,t)-path crosses the joining node once, so the paths are `p₁ ∪ p₂`. `parallel`: a simple (s,t)-path stays in one part. `Disjoint E₁ E₂` is the union of two networks. Multi-edges are allowed. A simple path in this DAG is determined by its edge set. My enumeration confirms the recursion separates the instances in question. It is identical to the sealed `affine_series_parallel_symmetric` |
| `IsSeriesParallelNetworkGame` | [HM21], Section 2, "Network congestion games" | right | `E = Finset.univ`: every facility is an edge, and distinct `Fin` labels with disjoint parts give one facility per edge. `∀ i, strategies i = paths`: all players have all (s,t)-paths |
| `seriesParallelWithAtLeast M` | the question, "in the limit N → ∞" | right | `M ≤ numPlayers` |
| `lowerBaseline = 27/19` | [HM24] Thm 2 + [HM21] Thm 4 | right | see the table of sides |
| `upperBaseline = 5/2` | [CK05] Thm 6 (authors' version) / Thm 7 (proceedings) | right | see the table of sides; the numbering of the proceedings is a doubt below |
| `lower c` | the question (limit), Core `RaisesLowerBoundInLimit` | right | `∀ M` outside: `sup_{N ≥ M} PoA(N) ≥ c` for every M, which is `limsup ≥ c` |
| `upper c` | the question (limit), Core `LowersUpperBound`, `AGENTS.md` rule 2 | right | `∃ M` with the `Witness` for the same M. It implies `limsup ≤ c` and follows from `limsup < c`. The `Witness` holds for every M (`playersInLimit`), so it changes nothing |
| `maxExceeds` (Setup, sealed) | [HM21] Section 2, the second definition of the PoA; [CK05] Section 2 | right | worst equilibrium against any profile, strict `<`, weak PNE inequality |
| monotonicity of `maxExceeds` | Core, "worst cases" | right | on valid games `Max(P) ≥ 0` (`numPlayers_pos`, `a_e, b_e ≥ 0`); stated and proved as `Stmt_lowerMonotone` and `Stmt_upperMonotone` |
| imports | `docs/domain_packs.md`, "Challenges" | right | the challenge imports only the Setup (which imports the Core); the calibration imports only the challenge |
| JSON file | `docs/domain_packs.md` | right | `kind: bound`; predicates and type `Rat` match the Lean file. Both baselines cite the theorem and a link (see suggestions on wording) |

No trivial solution. The class has a valid game for every `M` (`twoPairsN`).
The quantity is not constant: it is 1 for one player and 4/3 on `twoPairsN`.
`lower c` needs `c > 27/19` and games with arbitrarily many players.
`upper c` needs `c < 5/2` uniformly for large N. The repository's own claim
`symmetric_max_cost_exact`, `(5N+1)/(2N+2)`, does not give that, because its
supremum over `N ≥ M` is 5/2. For `c < 0`, `upper c` fails on `twoPairsN`,
whose costs are positive, and in any case `upperFloor` excludes every
`c < 4/3`.

Degenerate instances: `numPlayers = 0` is excluded by the Setup's
`numPlayers_pos`. A network with no facilities, or with a facility on no
path, is excluded by `IsSeriesParallelPaths Finset.univ` (every constructor
has a nonempty edge set, and every edge lies on a path). An empty strategy
set cannot occur. Negative coefficients are excluded by the Setup's `Valid`.

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone (lower) | `maxExceeds`, the relation of `lower`, gets weaker as `r` decreases on valid games | right |
| `upperMonotone` | monotone (upper) | the same for `upper`, which uses the same relation | right |
| `upperFloor` | floor (upper) | `∀ c < 4/3, ¬ upper c` | right. The bound is strict because `twoPairsN m` attains 4/3 without exceeding it and `maxExceeds` is strict; I checked by enumeration that its value is exactly 4/3. The instance comes from applying the [HM21] Theorem 4 construction (two copies instead of N) to the N-player two-link game. The construction is cited, but the floor is not an instance printed in a source. Lean proves its values in `playersInLimit` for every m, so the floor does not rest on an unproved value (see suggestions) |
| `knownSeriesCopies` | known | the [HM21] Theorem 4 construction applied to `twoLink` gives `twoPairs`, with `Max(A') = Sum(A) = 4` and `Max(O') = Sum(O) = 3`; `twoPairs` exceeds every `r < 4/3` | right. I re-derived the rotation: player 0 gets `{1,2}`, player 1 gets `{0,3}` |
| `maxNotSum` | distinguish, misreading 1 | I2 exceeds 1 for Max and not for Sum; I3 does the reverse; both are valid and in the class | right. Together with `limitForm`, which pins `maxExceeds` in both sides, a challenge that used `sumExceeds` would fail it |
| `notTooNarrow` | distinguish, misreading 2 | `twoPairs`, a series composition of two parallel pairs, is in the class (through the challenge's own `IsSeriesParallelNetworkGame`), has a two-edge strategy and exceeds 5/4; I2 exceeds 1 | right. Under a parallel-link or extension-parallel class, `IsSeriesParallelNetworkGame twoPairs` would be false |
| `allPaths` | distinguish, misreading 3 | `subPaths` (3 of the 4 paths) is valid and symmetric but not in the class; `twoPairs` is | right (confirmed by enumeration) |
| `oneFacilityPerEdge` | distinguish, misreading 4 | `triangle` is valid and symmetric but not in the class | right (confirmed by enumeration) |
| `symmetricStrategies` | distinguish, misreading 5 | every game of the class is symmetric; `asymmetric` is not in the class | right |
| `worstEquilibrium` | distinguish, misreading 6 | `twoPairs` exceeds 1 although its equilibrium `twoPairsB` attains the least Max | right. A best-equilibrium or price-of-stability relation would not exceed 1 on `twoPairs` |
| `playersInLimit` | distinguish, misreading 7 | one-player games never exceed 1; `twoPairs` (N = 2) exceeds 1 and is outside the class with ≥ 3 players; `twoPairsN m` gives Max 4(m+1) vs 3(m+1) for every m; the class with ≥ M players has a valid game for every M | right. Every hypothesis can hold: valid one-player series-parallel games exist |
| `limitForm` | distinguish, misreading 7 | `lower c` and `upper c` unfold to `∀ M … Exceeds … maxExceeds` and `∃ M … ¬ maxExceeds`; the baselines are 27/19 and 5/2 | right. A side over all N, or over exactly N, would make the equivalence fail or turn it into an open statement |
| `parallelEdges` | distinguish, misreading 8 | `{{0},{1}}` on two edges is a series-parallel path family; `twoLink`, `twoPairs` and every `twoPairsN m` are in the class | right |

Every misreading of the task (1 to 8) is ruled out by a `distinguish` target
named in its `note`. No target assumes the answer to the question on other
instances. Each target states facts about its own instances, or the
unfolding of `lower` and `upper`. Every bound variable has a type with
elements (`Game`, `ℝ`, `ℚ`, `ℕ`). The required kinds are present: `floor` on
the upper side, `monotone` on both sides, at least one `distinguish`, and a
`known`.

## Required changes

none

## Suggestions

1.  The floor's `source` field could also cite a published source for the
    parallel-link instance it starts from (N players on two links with
    latencies `k` and `N`, equilibrium Sum `N²`, split Sum `3N²/4`, the
    standard 4/3 instance on parallel links). The floor would then name a
    published instance and not only a published construction. The values
    are proved in Lean either way.
2.  The JSON file and the docstring give the later version's title as
    "... the impact of symmetry and graph structure". That is the title of
    the 2023 manuscript they link. The journal article
    (ACM TEAC 12(3), 2024, doi 10.1145/3665590, per Crossref) is titled
    "... the impact of symmetry and network structure". It would be clearer
    to say that the title changed in the journal version.
3.  A second challenge could take up the per-N part of the question (below,
    "Open choices"), for example the exact value of PoA(N) for small N on
    this class, if a published per-N bound becomes available.

## Open choices

*   **Only the limit is stated.** The question asks for PoA(N) "as a
    function of N and in the limit". The challenge states only
    `limsup_{N→∞} PoA(N)`, and its docstring says so explicitly, with a
    reason: the published lower bound exists only in the limit, and the
    published upper bound is the same for every N. I accept this choice.
    It is documented, not silent, and the limit is the open part of the
    question (between 27/19 and 5/2). The per-N part remains unstated.
*   **The limit as the upper limit.** PoA(N) is not known to converge, so
    `lower` states `limsup ≥ c` and `upper` states `PoA(N) ≤ c` for all
    large N. The latter is slightly stronger than `limsup ≤ c` at the
    boundary only, and it is implied by `limsup < c`. This is documented.
*   **Paths as edge sets.** A simple (s,t)-path of a series-parallel network
    is determined by its edge set, so the Setup's set-valued strategies lose
    nothing.
*   **Affine delays.** [HM21] works with general nondecreasing delays. The
    question fixes affine delays, the Setup's `a_e k + b_e` with
    `a_e, b_e ≥ 0`, as in [HM24].
*   **Strict exceeding.** The Setup's `maxExceeds` is strict, so the floor is
    `c < 4/3`, not `c ≤ 4/3`.

## Doubts for a human

*   I could not open the STOC 2005 proceedings version of [CK05] (ACM
    returns 403). The citation "Theorem 7, page 71" comes from the
    proceedings, while the authors' version, which I read and which the JSON
    file also cites, numbers the same result Theorem 6. The sealed Setup and
    the earlier sealed challenges of this domain use the same proceedings
    numbering. The value 5/2 and its hypotheses are right in either
    numbering.

VERDICT: APPROVE
