# Review of the challenge `affine_congestion@graphic_matroid_symmetric_n_players`

Reviewer: Setup Reviewer, run `20261206T200340Z-setup_reviewer-claude-code-41b6`, a fresh
context. This review covers the content and the calibration together.

Unit reviewed:

*   `domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers.lean`
*   `domains/affine_congestion/challenges/graphic_matroid_symmetric_n_players/calibration.json`
*   `lean/LoopGT/Domains/AffineCongestion/Challenges/GraphicMatroidSymmetricNPlayers/Calibration.lean`

The sealed Setup `lean/LoopGT/Domains/AffineCongestion/Setup.lean` is not reviewed again.

## What I read

*   The question, in the task and in `domains/affine_congestion/frontier.md`, section "Symmetric
    graphic matroid games with N ≥ 5 players". I read it first and wrote down what a faithful
    statement must say before I opened the Lean file.
*   [FHU24] W. Fokkema, R. Hoeksma and M. Uetz, *Price of anarchy for graphic matroid congestion
    games*, SAGT 2024, LNCS 15156, pp. 371-388, https://doi.org/10.1007/978-3-031-71033-9_21.
    I read the open copy https://ris.utwente.nl/ws/files/461199951/978-3-031-71033-9_21.pdf in
    full (text extracted locally). I also rendered page 374 to compare Fig. 1 with `fig1Ends`.
    Checked: Section 2 (the model, the PoA definition and Instance 1), Theorems 1 to 6, the
    closing remark of Section 4.4 (1.428, …, 2.105) and Section 5.
*   [HM26] B. Hao and C. Michini, *Price of anarchy in paving matroid congestion games*, in the
    manuscript at https://optimization-online.org/wp-content/uploads/2023/11/TEAC_Matroid.pdf.
    I checked the sentence the challenge quotes, in its Conclusion: "For graphic matroids and
    𝑁 = 2, 3, 4 or infinity with affine delay functions, the PoA can be as large as the
    worst-case PoA of symmetric congestion games [16], which is equal to (5N−2)/(2N+1) [11].
    However, for arbitrary 𝑁 or different delay functions we don't know whether the worst-case
    PoA of symmetric congestion games can be achieved by symmetric matroid congestion games."
    The quote is verbatim. The text extraction lost the section number; the challenge calls it
    Section 6.
*   [CK05], Theorem 3, as the sealed calibration target `Stmt_symmetricSumUpperBound` of
    `Statements.lean` states it: for every `N ≥ 1`, a witness and `NeverExceeds` of the symmetric
    games with `N` players at `(5N - 2)/(2N + 1)`, with `sumExceeds`.
*   `lean/LoopGT/Core.lean` (`Exceeds`, `ExceedsInLimit`, `NeverExceeds`, `Witness`), the Setup,
    `docs/domain_packs.md` ("Challenges", "Calibration of a challenge") and
    `docs/verification.md` (the vacuity rule of the audit). I also looked at
    `Calibration/Proof.lean`, only to see how the targets are proved, not to judge it.

Builds, at the repository root:

*   `lake build LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers`:
    Build completed successfully.
*   `lake build LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration`:
    Build completed successfully.

The task's audit reports all ten calibration theorems as proved from `propext`,
`Classical.choice` and `Quot.sound`.

## What a faithful statement must say (notes made before reading the Lean file)

*   The class has, for each `N`, the valid games of the Setup that have exactly `N` players. Its
    facilities are the edges of one graph (a multigraph, since [FHU24] uses parallel edges in
    Fig. 1 and in the fence of Instance 2), and every player's strategy set is exactly the set
    of spanning trees of that graph. The latencies are the Setup's affine `a_e k + b_e` with
    `a_e, b_e ≥ 0`, as the question and [HM26] say. [FHU24] uses linear latencies, a subclass.
*   The quantity is the pure price of anarchy of the sum social cost: the supremum over the class
    of the cost of the worst pure Nash equilibrium (weak inequality) divided by the optimum. In
    the Core this is `sumExceeds`, with a strict comparison `r * Sum(P) < Sum(A)`.
*   The question asks whether this supremum equals `(5N - 2)/(2N + 1)` for every `N ≥ 5`.
    [CK05], Theorem 3, gives `≤` for all symmetric games, and [FHU24], Theorem 4, says no finite
    graph attains the value. So "equal" means the value is reached in the limit
    (`ExceedsInLimit`), not attained (`Exceeds`). It is a yes-or-no question for all `N ≥ 5`
    together, so it is a conjecture with no sides and no baseline.
*   Instances the class must not contain: no players, a player with no strategy (a disconnected
    graph, or the graph on `0` vertices), strategy sets that differ between players, strategy
    sets that are only part of the spanning trees or larger than them, and negative
    coefficients. `Valid` excludes the first two and the last. `IsGraphicMatroidGame` must
    exclude the other two.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| conjecture `stmt` (no side) | `symmetricValue N = (5 * (N : ℝ) - 2) / (2 * (N : ℝ) + 1)`, for every `N ≥ 5`, `NeverExceeds ∧ ExceedsInLimit` with `sumExceeds` | `(5N − 2)/(2N + 1)`: [CK05], Theorem 3 (upper bound for symmetric games); [FHU24], Theorems 3 and 5 (reached in the limit for `N = 2, 3, 4`), Theorem 4 (never attained), Section 5 (open for `N ≥ 5`) | right |
| baselines | none (the JSON file has `"kind": "conjecture"` and no side) | none, since a conjecture has no baseline | right |

## Definitions and statements

| Definition | Source reference | Verdict | Note |
|---|---|---|---|
| `adjacent ends T x y` | "graph G(V, E)", undirected ([FHU24], §2) | right | Either direction of an edge of `T` counts. |
| `IsSpanningTree ends T` | "each player must choose a spanning tree in G" ([FHU24], §2) | right | `T.card + 1 = m` and every two vertices are joined in `T`. A connected multigraph on `m` vertices with `m - 1` edges (distinct facilities) is a tree. A loop, or two parallel edges in `T`, would leave too few edges to connect `m` vertices. `m = 0` has no tree, and `Valid` then fails. With `m = 1` the only tree is `∅`, a harmless game. |
| `IsGraphicMatroidGame G` | "symmetric graphic matroid congestion games … resources are edges in a graph … each player must choose a spanning tree" ([FHU24], §2); the question | right | One `ends` for every player, and `∀ i T, T ∈ G.strategies i ↔ IsSpanningTree ends T`. So the game is symmetric, every strategy is exactly a spanning tree, and every facility is an edge. Multigraphs and loops are allowed (Open choices). |
| `symmetricValue N` | [CK05], Theorems 3 and 4; the question | right | Computed in ℝ with the casts in the right place. `calibration` checks `23/11` and `38/17`. |
| `graphicWithPlayers N G` | "with exactly N players" | right | `IsGraphicMatroidGame G ∧ G.numPlayers = N`. |
| `stmt` | the question; [CK05], Theorem 3; [FHU24], Theorem 4 and Section 5 | right | `∀ N, 5 ≤ N → NeverExceeds … ∧ ExceedsInLimit …` over `family`, so the games are valid. The quantity is the Setup's `sumExceeds` (worst pure Nash equilibrium of the sum, weak NE inequality). The `NeverExceeds` half follows from [CK05] and makes `stmt` the equality. `ExceedsInLimit` is the open half. The value is reached in the limit, as [FHU24], Theorem 4, requires. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge imports only the Setup (which imports Mathlib and the Core). `Calibration.lean` imports only the challenge. |
| Module docstring | [FHU24], [HM26], [CK05] | right | The quotes of [FHU24] (Theorems 3 to 6 and Section 5) and of [HM26] agree with the texts I read. The identity `(5N − 2)(2N + 3) − 5N(2N + 1) = 6(N − 1)` is right. |

`sumExceeds` gets weaker as `r` decreases on valid games, since `Sum(P) ≥ 0` there. A solution
cannot satisfy the statement trivially. The class is not empty for any `N ≥ 1` (`witness`).
`¬ stmt` is not refutable from [CK05] alone, since the `NeverExceeds` half holds. And
`ExceedsInLimit` at a value `b > 0` needs a game with an equilibrium of positive cost.

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | For every `N ≥ 1`, `graphicWithPlayers N` has a valid game, `triangleGame N`. This covers every `N ≥ 5` that `stmt` quantifies over. | right |
| `knownFig1` | known | [FHU24], Instance 1 (Fig. 1): it is valid and in `graphicWithPlayers 2`, and `sumExceeds` holds at every `r < 3/2`. I checked `fig1Ends` against the rendered figure: vertices left 0, top left 1, bottom left 2, top right 3, bottom right 4; the edges `01, 02, 13, 24`; the diagonals `14, 23`; the parallel pair `34, 34`. The optimum `({e0,e2,e5,e7}, {e1,e3,e4,e6})` and the equilibrium `({e0,e1,e2,e4}, {e0,e1,e3,e5})` are the orange and blue trees of the figure. The source says "at least 12/8 = 1.5", and the target states exactly that lower bound. The equilibrium property is checked against every spanning tree of a multigraph, as `IsSpanningTree` defines it. | right |
| `limitNotAttained` | distinguish (misreading 1) | For `N ≥ 1`, the attained form `Exceeds … (symmetricValue N)` is false, and the class has a valid game on which `NeverExceeds` holds. It states facts about `graphicWithPlayers` and `symmetricValue` only. If `stmt` were written with `Exceeds` at the value, the target would still hold, so it does not rule out misreading 1 in `stmt` (Required change 1). | revise |
| `graphicNotMatroid` | distinguish (misreading 2) | `U(2,4)` and `pairGame` are symmetric and not graphic. The triangle game is in the class. A matroid-wide or all-symmetric reading of `IsGraphicMatroidGame` would admit them. | right |
| `exactlySpanningTrees` | distinguish (misreading 3) | The triangle's trees are exactly its three pairs of edges. Neither the connected-subgraph game nor the two-tree subset `pairGame` is graphic. | right |
| `exactlyNPlayers` | distinguish (misreading 4) | At `N = 5` the class has 5 players, not 4 or 6. This rules out "at least", "at most" and a free count. | right |
| `oneGraph` | distinguish (misreading 5) | In `asymmetricGame`, each player's strategies are the spanning trees of its own graph, and the game is not in the class. | right |
| `worstNashSum` | distinguish (misreading 6) | `triangleGame 2`, in the class, satisfies `sumExceeds` at `1` and not `maxExceeds` at `1`. It has an equilibrium at the optimum, so the every-equilibrium reading fails, and it has no strict equilibrium. I checked the description of the game: `A = ({e0,e2},{e0,e2})` with sum `4` against the optimum `3`. The target tests the Setup's relations on a game of the class. That `stmt` uses `sumExceeds` is tied to `stmt` only in the direction `stmt → …` (`valueAndRange`); Required change 1 adds the other direction. | right |
| `affineLatencies` | distinguish (misreading 7) | `triangleGame 2` has intercept `2` on `e1` and is valid, in the class, and exceeds `1`. A linear restriction placed in `graphicWithPlayers` would fail this target. | right |
| `valueAndRange` | distinguish (misreading 8) | `symmetricValue 5 = 23/11` (natural division gives `2`) and `symmetricValue 8 = 38/17`. `stmt` implies its `ExceedsInLimit` instance at `N = 5` and at `N = 6` separately, which rules out "for some `N`" and a range that starts after 5. A range that starts before 5 adds only true instances (`N = 2, 3, 4`, [FHU24]), so no target can exclude it. I checked by reading that `stmt` has `5 ≤ N`. | right |

Hypotheses: no target has a hypothesis that cannot hold. The only implications are
`stmt → …` in `valueAndRange`, which is about what `stmt` implies and is allowed. Every bound
variable ranges over `ℕ` or `ℝ`. No target assumes the answer to the question on another
instance.

## Required changes

1.  [calibration] Add a `distinguish` target saying that `¬ stmt` refutes the in-the-limit part
    for some `N ≥ 5`.
    `Stmt_limitNotAttained` is stated only about `graphicWithPlayers` and `symmetricValue`. If
    `stmt` were written in the attained form, `∀ N, 5 ≤ N → Exceeds family (graphicWithPlayers N)
    sumExceeds (symmetricValue N)`, the target would still be provable. So it does not rule out
    misreading 1 in `stmt`, and the calibration has no other target that does.

    `Calibration.lean` says that "no target can show that the attained reading is false while
    `stmt` is open", and that an equivalence with `stmt` would be reported `vacuous`. Both are
    true. Still, the following statement can be proved and passes the audit:

        def Stmt_notRefutedByUpperBound : Prop :=
          ¬ stmt → ∃ N : ℕ, 5 ≤ N ∧
            ¬ LoopGT.ExceedsInLimit family (graphicWithPlayers N) sumExceeds (symmetricValue N)

    *   `stmt` appears only under `¬` to the left of an implication, which the vacuity check
        allows (`docs/verification.md`).
    *   It follows from the `NeverExceeds` half of `Stmt_limitNotAttained`.
    *   Under the attained misreading, `¬ stmt` is provable from [CK05], so the target would
        amount to the negation of the open conjecture, which no one can prove today.
    *   It also completes `valueAndRange`, which shows only `stmt → ExceedsInLimit …`. Some
        variants of `stmt` imply the sum limit, so they pass `valueAndRange`, but the sum limit
        does not imply them. This target rules those variants out: a strict-equilibrium or
        every-equilibrium relation in place of `sumExceeds`, or a linear restriction added in
        `stmt` rather than in `graphicWithPlayers`.

    Its `note` names misreading 1. The docstring's remark on misreading 1 is then updated to
    match.
    Done when: `calibration.json` lists a target of kind `distinguish` whose `note` names
    misreading 1, and whose statement in `Calibration.lean` is
    `¬ stmt → ∃ N : ℕ, 5 ≤ N ∧ ¬ LoopGT.ExceedsInLimit family (graphicWithPlayers N) sumExceeds
    (symmetricValue N)` (up to the names of bound variables). Its theorem is proved in
    `Calibration/Proof.lean` from the three standard axioms, and the audit does not report it
    `vacuous`.

## Suggestions

1.  `domains/affine_congestion/sources.json` has no records for [FHU24] and [HM26]. This is
    outside the unit. A later pull request could add them, with the open copies named above, so
    that `python -m loopgt status` checks their form.
2.  `knownFig1` defines the strategies of `fig1Game` through `IsSpanningTree`, so its
    `graphicWithPlayers 2` part holds by construction. A conjunct giving the number of spanning
    trees of `fig1Ends` (the docstring says 36) would test `IsSpanningTree` on the multigraph
    directly, independent of the equilibrium check.
3.  The module docstring of the challenge could say in one sentence that a construction with
    linear latencies is enough for `stmt` at an `N`, while `¬ stmt` must also hold against
    affine instances.

## Open choices

*   **Affine versus linear latencies.** [FHU24] uses linear costs `w_e n_e`. The question and
    [HM26] say affine. The challenge takes the Setup's affine class, as the question says.
    Linear games are in the class, and [CK05], Theorem 3, bounds the affine class too.
*   **Multigraphs and loops.** The graph is a map `ends : Fin numFacilities → Fin m × Fin m`, so
    parallel edges are allowed, as [FHU24] needs. Loops are allowed too: a loop lies in no
    spanning tree, so it is an unused facility. Facilities are all edges.
*   **Disconnected graphs.** A disconnected graph has no spanning tree, so `Valid`
    (`strategies_nonempty`) excludes it. Its spanning forests are the spanning trees of a
    connected graph obtained by gluing the components, so allowing them would not change the
    class of values.
*   **One statement for all `N ≥ 5`.** The question says "for every N ≥ 5", so `stmt`
    quantifies over all `N` at once. A result for a single `N` is progress, but it is not a
    solution.
*   **Limit, not attainment, and the `NeverExceeds` half.** These follow [FHU24], Theorem 4,
    and [CK05], Theorem 3, as described above.

## Doubts for a human

none

VERDICT: REVISE
