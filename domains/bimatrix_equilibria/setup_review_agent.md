# Setup review (agent): bimatrix_equilibria

Reviewer: Setup Reviewer, run `20261205T020730Z-setup_reviewer-antigravity-df91`,
independent of the Modeler. Date: 2026-12-05.

Source: Constantin Ickstadt, Thorsten Theobald, and Bernhard von Stengel, *A
Stable-Set Bound and Maximal Numbers of Nash Equilibria in Bimatrix Games*,
arXiv:2411.12385v3 [cs.GT], 22 September 2025 (`notes/sources/2411.12385v3.pdf`,
21 pages, read in full, cited below as [ITvS25]). My notes on the source,
written before opening the unit, are in the run directory (`source_notes.md`).

Unit: `domains/bimatrix_equilibria/domain.json`,
`lean/LoopGT/Domains/BimatrixEquilibria/Setup.lean`,
`lean/LoopGT/Domains/BimatrixEquilibria/Statements.lean`.

Commands run:

*   `python -m loopgt status`: ledger OK.
*   `python -m loopgt selftest bimatrix_equilibria`: "checkers pass their
    fixtures" (the unit has no checkers).
*   `python -m loopgt freeze check`: frozen files OK.
*   `lake build LoopGT.Domains.BimatrixEquilibria`: build completed
    successfully.
*   Exact-arithmetic verification of the Setup's polyhedra, labels,
    `equilibriumNormal`, `equilibriumIndex`, `stableSetBound`, and
    `Stmt_facetStableSetBound` (`scratch/check_setup.py` and
    `scratch/random_check.py` in the run directory): verified on `1 x 1`,
    `2 x 2`, and `3 x 3` coordination games (`2^n - 1` Nash equilibria),
    positive-payoff `3 x 3` coordination, `2 x 2` matching pennies, a `3 x 2`
    game with a strictly dominated pure strategy (never-binding redundant
    inequality), an asymmetric `2 x 3` game, and 120 randomly generated
    non-degenerate games across sizes `2 x 2`, `2 x 3`, `3 x 2`, and `3 x 3`.

## Degenerate instances

| Instance | Passage of the source that rules it out | Field of `Valid` |
|---|---|---|
| no players or player count `≠ 2` | Section 1 (p. 1) and Section 2 (p. 4): "A bimatrix game is a two-player game in strategic form"; "An `m × n` bimatrix game is a pair of `m × n` matrices `(A, B)`" | excluded by `Game` structure (two players: row and column) |
| player 1 without pure strategies, `numRows = 0` | Section 2 (p. 4): "`[k] = {1, ..., k}` for any positive integer `k`"; "The `m` rows and `n` columns are the pure strategies of player 1 and 2"; probability vectors sum to `1` and eq. (1) takes `max_{k ∈ [m]} (A y)_k` | `Game.Valid.numRows_pos` |
| player 2 without pure strategies, `numCols = 0` | Section 2 (p. 4): same passages, with `n` columns `[n]` for player 2 and probability vectors summing to `1` | `Game.Valid.numCols_pos` |
| infinite pure strategy sets | Section 2 (p. 4): `m × n` matrices for positive integers `m, n` | excluded by types `Fin numRows` and `Fin numCols` |
| a degenerate bimatrix game, `¬ G.IsNondegenerate` | Section 1 (p. 2): "Throughout this paper, all the games that we talk about are assumed to be non-degenerate"; Section 2 (p. 5): "We only consider non-degenerate games" | `Game.Valid.nondegenerate` |
| non-probability vectors as mixed strategies (negative entries or sum `≠ 1`) | Section 2 (p. 4): "A mixed strategy is a probability vector over the player's pure strategies" | `Game.IsMixedRow`, `Game.IsMixedCol` |
| labeled polytope of zero dimension, `dim = 0` | Section 2 (p. 4): "`[k] = {1, ..., k}` for any positive integer `k`"; Section 4, Definition 2 (p. 9): labels and missing label `h` belong to `[d]` (at `d = 0`, `{0}` has `1` completely labeled point, violating Theorem 1) | `LabeledPolytope.Valid.dim_pos` |
| unbounded or non-simple labeled polyhedron | Section 4, Definition 2 (p. 9): "A labeled polytope `Z` is a simple `d`-polytope of the form `Z = {z ∈ ℝ^d \| -z ≤ 0, C z ≤ 1}`" | `LabeledPolytope.Valid.isSimple` |
| labeled polytope with a redundant inequality | Section 4, Definition 2 (p. 9) and proof of Theorem 1 (p. 9): "for some `k × d` matrix `C` without redundant inequalities"; "Because no inequality is redundant, every facet is defined by a binding inequality and has a unique label" | `LabeledPolytope.Valid.noRedundant` |

Not excluded by `Game.Valid`, because Section 2's general game model admits
them (see "Open choices"): non-positive payoff entries in `A` or `B` ("All
matrices have real entries", p. 4), unshifted games whose polyhedra `P` or `Q`
in eq. (3) are unbounded (boundedness is required explicitly via
`Game.HasBestResponsePolytopes` where `P` and `Q` are assumed to be polytopes,
and positivity via `Game.HasPositivePayoffs` in Theorem 4), rectangular games
(`m ≠ n`), and never-binding pure strategies (p. 8).

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `HasAffineDim` | Section 2 (p. 5): "A convex set has dimension `d` if and only if it has `d + 1`, but no more, affinely independent points" | right | `S.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ S) = k`; excludes `∅` from having dimension `0` |
| `HPolyhedron` | Section 2 (p. 5): `P = {z ∈ ℝ^d \| C z ≤ q}` for `C ∈ ℝ^{ℓ × d}`, `q ∈ ℝ^ℓ` | right | keeps inequality system explicit for eq. (2), Lemma 3(c), and Definition 2 |
| `HPolyhedron.eval` | Section 2 (p. 5): `(C z)_r = ∑_j C_{r j} z_j` | right | |
| `HPolyhedron.carrier` | Section 2 (p. 5): `{z ∈ ℝ^d \| C z ≤ q}` | right | |
| `HPolyhedron.IsBindingAt` | Section 3 (p. 6): "binding (holds as equality)" | right | `P.eval r z = P.rhs r` |
| `HPolyhedron.IsRedundantIneq` | Section 3, Lemma 3(c) (p. 7): "redundant inequality (which can be omitted without changing the polytope)" | right | omitting `r` leaves `carrier` unchanged |
| `HPolyhedron.HasNoBindingRedundantIneq` | Section 3, Lemma 3(c) (p. 7): "any redundant inequality ... is never binding" | right | |
| `HPolyhedron.faceOf`, `HPolyhedron.IsFace` | Section 2, eq. (2) (p. 5): `F = {z ∈ ℝ^d \| C z ≤ q, (C z)_i = q_i for i ∈ S}` | right | |
| `HPolyhedron.IsPolytope`, `HPolyhedron.IsPolytopeOfDim` | Section 2 (p. 5): "A polytope is a bounded polyhedron"; "`d`-polytope" | right | `Bornology.IsBounded P.carrier` |
| `HPolyhedron.IsFacet` | Section 2 (p. 5): face of dimension `d - 1` | right | `∃ p, HasAffineDim P.carrier (p + 1) ∧ IsFace F ∧ HasAffineDim F p`, avoiding `0 - 1 = 0` truncation |
| `HPolyhedron.IsRidge` | Section 2 (p. 5): face of dimension `d - 2` | right | `∃ p, HasAffineDim P.carrier (p + 2) ∧ IsFace F ∧ HasAffineDim F p` |
| `HPolyhedron.IsEdge` | Section 2 (p. 5): face of dimension `1` | right | |
| `HPolyhedron.IsVertex`, `HPolyhedron.vertices` | Section 2 (p. 5): face of dimension `0`, singleton `{v}` identified with `v` | right | `P.IsFace {v}` |
| `HPolyhedron.IsSimplePolytopeOfDim`, `HPolyhedron.IsSimplePolytope` | Section 2 (p. 5): `d`-polytope in which every vertex belongs to exactly `d` facets | right | uses `Set.encard` in `ℕ∞` |
| `HPolyhedron.IsDualNeighborlyOfDim` | Section 2 (p. 6): simple `d`-polytope in which any `⌊d / 2⌋` facets have non-empty intersection | right | |
| `HPolyhedron.Adj` | Section 2 (p. 6): unordered pair of distinct endpoints of an edge of `P` | right | symmetric and irreflexive (`u ≠ v`) |
| `HPolyhedron.IsStableSet` | Section 5 (p. 12): set of vertices no two of which are adjacent | right | |
| `HPolyhedron.IsStableSetOn` | Section 5, Theorem 4 (pp. 12-13): stable set in the facet graph `G_F` (vertices in `F`, edges of `P` with endpoints in `F`) | right | agrees with intrinsic polytope graph of face `F` |
| `HPolyhedron.IsClique` | Section 5 (p. 12): set of vertices every two distinct elements of which are adjacent | right | |
| `HPolyhedron.stableSetBound` | Section 5, Theorem 3 (p. 12) and Lemma 6 (p. 15): maximal `2 \|S₁\|` over disjoint equal-size stable sets `(S₁, S₂)` | right | `sSup` in `ℕ`; always non-empty (`0`) and bounded above (`|vertices| ≤ 2 ^ numIneqs`) |
| `signInt` | Section 4, Definition 3, eq. (7) (p. 10) | right | `-1`, `0`, `1` in `ℤ` |
| `LabeledPolytope`, `LabeledPolytope.toHPolyhedron` | Section 4, Definition 2, eq. (5) (p. 9): `Z = {z ∈ ℝ^d \| -z ≤ 0, C z ≤ 1}` with label map `ℓ : [k] → [d]` | right | `-z_i ≤ 0` first (`Sum.inl i`), `(C z)_j ≤ 1` second (`Sum.inr j`) |
| `LabeledPolytope.Valid` | Section 4, Definition 2 (p. 9) | right | `0 < Z.dim`, `IsSimplePolytopeOfDim Z.dim`, and no redundant inequalities (note `-z_i ≤ 0` is never redundant on `{z ≥ 0, C z ≤ 1}`) |
| `LabeledPolytope.HasLabel` | Section 4, Definition 2 (p. 9): `-z_i = 0` or `(C z)_j = 1` with `ℓ(j) = i` | right | |
| `LabeledPolytope.IsCompletelyLabeled`, `completelyLabeledPoints`, `completelyLabeledVertices` | Section 4, Definition 2 (p. 9) and Definition 3 (p. 10) | right | |
| `LabeledPolytope.IsAlmostCompletelyLabeled` | Section 4, Definition 2 (p. 9): `z ∈ Z` having all labels in `[d] \ {h}` | right | |
| `LabeledPolytope.IsAlmostCompletelyLabeledEdge` | Section 4, proof of Theorem 1 (p. 9) | right | quantifying over `z ∈ conv{u, v}` (in particular midpoint) ensures the `d - 1` containing facets of the edge carry the distinct labels `[d] \ {h}` |
| `LabeledPolytope.IsAlmostCompletelyLabeledPath` | Section 4, proofs of Theorems 1 and 2 (pp. 9-11) | right | duplicate-free chain `u :: (mid ++ [w])` of `h`-almost completely labeled edges between completely labeled endpoints through non-completely-labeled internal vertices |
| `LabeledPolytope.facetNormal`, `facetNormalMatrix`, `index` | Section 4, Definition 3, eq. (7) (p. 10): `index(z) = (-1)^{d + 1} sign(\|a_1 ⋯ a_d\|)` | right | unique binding inequality per label on valid `Z` at any completely labeled vertex; `index(0) = -1` |
| `labeledPolytopeFamily` | Section 4, Definition 2 (p. 9) | right | `Inst := LabeledPolytope`, `valid := LabeledPolytope.Valid` |
| `support` | Section 2 (p. 4): `supp(z) = {i \| z_i > 0}` | right | |
| `Game` | Section 2 (p. 4): `m × n` real bimatrix game `(A, B)` | right | 0-indexed `Fin numRows` and `Fin numCols` |
| `Game.MixedRow`, `MixedCol`, `IsMixedRow`, `IsMixedCol` | Section 2 (p. 4): probability vectors `x ≥ 0, ∑ x_i = 1` and `y ≥ 0, ∑ y_j = 1` | right | |
| `Game.rowPurePayoff`, `colPurePayoff`, `rowExpectedPayoff`, `colExpectedPayoff` | Section 2 (pp. 4-5) and Section 3 (p. 6): `(A y)_i`, `(Bᵀ x)_j`, `xᵀ A y`, `xᵀ B y` | right | |
| `Game.IsBestResponseRow`, `IsBestResponseCol`, `IsNash`, `nashEquilibria`, `nashEncard` | Section 2 (p. 4): mutual mixed-strategy best responses (weak inequalities) | right | `nashEncard` uses `Set.encard` in `ℕ∞` |
| `Game.IsPureBestResponseRow`, `IsPureBestResponseCol` | Section 2, eq. (1) (pp. 4-5): pure strategy attaining `max_k (A y)_k` or `max_l (Bᵀ x)_l` | right | |
| `Game.IsNondegenerate` | Section 2 (p. 5): for every mixed strategy `z` of either player, at most `\|supp(z)\|` pure best responses of the other player | right | |
| `Game.Valid` | Sections 1 and 2 (pp. 2, 4-5) | right | `0 < numRows`, `0 < numCols`, `IsNondegenerate` |
| `Game.IsSquare` | Abstract, Section 1 (p. 2), Section 6 (p. 13): `n × n` game | right | |
| `Game.HasPositivePayoffs` | Section 3, Lemma 4(b) (p. 8) and Section 5, Theorem 4 (p. 12): all entries of `A` and `B` positive | right | |
| `Game.Label` | Section 3 (p. 7): labels `[m + n]` identifying player 1 (`1..m`) and player 2 (`m+1..m+n`) pure strategies | right | `Fin numRows ⊕ Fin numCols` |
| `Game.rowHPolyhedron`, `colHPolyhedron`, `rowPolyhedron`, `colPolyhedron` | Section 3, eq. (3) and p. 7: `P = {x ≥ 0, Bᵀ x ≤ 1}`, `Q = {A y ≤ 1, y ≥ 0}`, inequalities ordered by `[m + n]` | right | |
| `Game.HasBestResponsePolytopes` | Section 3 (p. 6) and Definition 1 (p. 7): `P` and `Q` are polytopes (bounded polyhedra) | right | |
| `Game.HasRowLabel`, `HasColLabel`, `rowLabels`, `colLabels` | Section 3 (p. 7): binding-inequality labels on `P` and `Q` | right | `x_i = 0` or `(Bᵀ x)_j = 1` on `P`; `(A y)_i = 1` or `y_j = 0` on `Q` |
| `Game.rowLabelFace`, `colLabelFace` | Section 5, Theorem 4 (pp. 12-13) and Section 6 (p. 15): face of `P` or `Q` defined by binding inequality of label `l` | right | |
| `Game.IsEquilibrium`, `equilibria`, `equilibriumEncard` | Section 3, Definition 1 (p. 7): completely labeled pairs `(x, y) ∈ P × Q`, including `(0, 0)` | right | `Set.encard` in `ℕ∞` |
| `Game.IsRowEquilibriumVertex`, `IsColEquilibriumVertex` | Section 5 (p. 11): equilibrium vertex of `P` or `Q` | right | |
| `Game.equilibriumNormal`, `equilibriumIndex` | Section 4, eqs. (6)-(7) (pp. 9-10) and Section 5 (p. 11) | right | matches `Z.index` on `P × Q` (tested on deterministic and 120 random games) |
| `family` | Sections 1 and 2 | right | `Inst := Game`, `valid := Game.Valid` |
| `nashCountExceeds` | Section 1 (p. 2) and Section 6 (p. 13): maximal number of Nash equilibria | right | monotone weaker as `b` decreases; `NeverExceeds ... n` is equivalent to `nashEncard ≤ n` |
| `Stmt_nonempty` | non-emptiness | right | `Witness family (fun _ => True)` witnessed e.g. by `1 × 1` game `A = [[1]], B = [[1]]` |
| `Stmt_labeledPolytopeEven` | Theorem 1 (p. 9) | right | `Witness` and `Holds` on `labeledPolytopeFamily` that `completelyLabeledPoints.encard = 2 * m` |
| `Stmt_labeledPolytopeIndex` | Theorem 2 (p. 10) | right | `Witness` and `Holds` on `labeledPolytopeFamily` covering opposite-index path endpoints, `0 ∈ completelyLabeledVertices`, `index 0 = -1`, `index ∈ {1, -1}`, and equal `encard` of `+1` and `-1` sets |
| `Stmt_stableSetBound` | Theorem 3 (p. 12) | right | `Witness` and `Bounded` on `family` under `HasBestResponsePolytopes`; holds even when `P` or `Q` has never-binding redundant inequalities (by Lemma 3(c) and deleting redundant rows of `C`) |
| `Stmt_disjointCliqueBound` | Corollary 1 (p. 12) | right | `Witness` and `Holds` on `family` under `HasBestResponsePolytopes`; natural subtraction `(C r).card - 2` equals `\|C_r\| - min(\|C_r\|, 2)` for all sizes `≥ 0` and agrees with integer subtraction for all `\|C_r\| ≥ 2` |
| `FacetBoundCond`, `Stmt_facetStableSetBound` | Theorem 4 (pp. 12-13) | right | `Witness` and `Holds` on `family` under `2 ≤ numRows ∧ HasPositivePayoffs ∧ HasBestResponsePolytopes`; states containment of equilibrium vertices on `rowLabelFace l` in two disjoint equal-size stable sets of `G_F` |
| `domain.json` targets | | right | one `nonempty` target and five `calibration` targets; names match `Statements.lean` and `Proofs.lean` |

## Checkers

The unit has no checkers and no fixtures. `selftest` passes vacuously.

| Checker | Check | Forged fixture that fails it alone |
|---|---|---|
| none | | |

## Source records

| Source | Text read | Record |
|---|---|---|
| Ickstadt, Theobald, von Stengel, *A Stable-Set Bound and Maximal Numbers of Nash Equilibria in Bimatrix Games*, arXiv:2411.12385v3, 2025 | yes, in full (`notes/sources/2411.12385v3.pdf`, 21 pages) | right: `authors`, `full_names`, `title`, `venue` (`arXiv preprint`), `year` (`2025`), `doi: null` (preprint record), `arxiv` (`2411.12385v3`), and `read` (`full`) match `2411.12385v3.pdf`; both arXiv links (`abs` and `pdf`) resolve with HTTP 200 |

## Required changes

none

## Suggestions

1.  A journal version of [ITvS25] has appeared online in *Mathematics of
    Operations Research* (DOI `10.1287/moor.2024.0809`, published online
    21 November 2025). The current record accurately describes the arXiv
    preprint `2411.12385v3` from which the Setup was built (`doi: null` per
    `docs/source_records.md` for a preprint record); a maintainer may record
    the published version separately later if needed.
2.  Section 3's bijection between mixed-strategy Nash equilibria of `G` and
    non-zero equilibria in `P × Q` (Definition 1, p. 7) and Lemma 3 (p. 7)
    will be needed as helper lemmas when proving `Stmt_stableSetBound` and
    `Stmt_facetStableSetBound`; exposing them in `Lemmas/` during calibration
    will also make downstream `n × n` Nash-count claims convenient to prove.

## Open choices

*   **Scope.** Sections 2 to 5 of [ITvS25] are formalised and calibrated
    (Theorems 1, 2, 3, and 4, and Corollary 1). Section 6's `5 × 5` bound
    (Theorem 5) and polytope-catalog bounds (Theorems 6 and 7) depend on
    external SageMath computations over Firsching's (2017) classifications of
    `159,375` dual-neighborly `5`-polytopes and `1,142` simple `4`-polytopes
    and are appropriately left outside the Setup's calibration targets, while
    `IsSquare`, `nashEncard`, `nashCountExceeds`, and `IsDualNeighborlyOfDim`
    are provided so claims and challenges on `n × n` equilibrium numbers can
    be stated from the Setup.
*   **Placement of `IsNondegenerate` vs `HasBestResponsePolytopes` and
    `HasPositivePayoffs`.** Following [ITvS25] pp. 2, 4-5, `Game.Valid`
    requires `0 < numRows`, `0 < numCols`, and `IsNondegenerate` while allowing
    arbitrary real payoff matrices; `HasBestResponsePolytopes` (Section 3,
    eq. (3)) and `HasPositivePayoffs` (Theorem 4) are stated as explicit
    conditions on the theorems that use `P` and `Q` as polytopes or delete a
    row while preserving boundedness of `Q'`.
*   **Explicit linear inequality descriptions (`HPolyhedron`).** Polyhedra keep
    `(numIneqs, lhs, rhs)` so that faces (eq. (2)), binding and redundant
    inequalities (Lemma 3(c)), and labeled polytopes (Definition 2) are
    expressed directly without losing duplicate or never-binding inequalities.
*   **Zero-based `Fin` indexing and `Fin m ⊕ Fin n` labels.** Pure strategies
    use `Fin numRows` and `Fin numCols` and labels use `Fin numRows ⊕
    Fin numCols`, mapped in `[m + n]` order via `finSumFinEquiv` where matrix
    determinants require linear indexing.
*   **Cardinalities via `Set.encard : ℕ∞`.** Vertex-facet incidences and
    equilibrium sets are measured with `Set.encard`, avoiding `Set.ncard = 0`
    on infinite sets.
*   **Formalisation of `h`-almost completely labeled paths.** Theorem 2
    quantifies over `IsAlmostCompletelyLabeledPath`, defined as duplicate-free
    vertex chains of `h`-almost completely labeled edges between completely
    labeled endpoints with non-completely-labeled internal vertices, matching
    the path components constructed in the proofs of Theorems 1 and 2.
*   **Natural subtraction in `Stmt_disjointCliqueBound`.** Using `ℕ`
    subtraction in `V - ∑ r, ((C r).card - 2)` agrees with integer subtraction
    for all cliques of size `≥ 2` (and in particular `≥ 3` as in Section 5)
    while remaining valid without side conditions when `(C r).card ≤ 1`.

## Doubts for a human

none

VERDICT: APPROVE
