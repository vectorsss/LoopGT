# Setup review: bimatrix_equilibria

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: Constantin Ickstadt, Thorsten Theobald, and Bernhard von Stengel, *A
Stable-Set Bound and Maximal Numbers of Nash Equilibria in Bimatrix Games*,
arXiv:2411.12385v3 [cs.GT], 22 September 2025,
https://arxiv.org/abs/2411.12385v3, cited below as [ITvS25]. Read in full (21
pages) from `notes/sources/2411.12385v3.pdf`.

Scope. The Setup formalises the strategic-form bimatrix game model, mixed
strategies, Nash equilibria, best-response polyhedra and polytopes, labeled
polytopes, Shapley's equilibrium index, and the stable-set and disjoint-clique
bounds of [ITvS25], Sections 2 to 5. Calibration targets cover the self-contained
results of Sections 4 and 5: Theorems 1 and 2 on labeled polytopes, Theorem 3
(stable-set bound), Corollary 1 (disjoint-clique bound), and Theorem 4
(facet-stable-set bound). Out of calibration scope, and not listed in
`Statements.lean`: Section 6's analysis of `5 x 5` games (Theorems 5, 6, and 7,
and Lemmas 7, 8, and 9), whose proofs rely on external SageMath calculations over
Firsching's (2017) classifications of all 159,375 dual-neighborly simple
5-polytopes with 10 facets and all 1,142 simple 4-polytopes with 9 facets
(documented in the external dataset `10.5281/zenodo.17064079`), as well as
textbook polyhedral preliminaries recalled as Lemmas 1 and 2 and the auxiliary
lemmas (Lemmas 3, 4, 5, and 6) used to prove Theorems 3 and 4. `Setup.lean`
nevertheless defines `Game.IsSquare`, `Game.nashEncard`, `nashCountExceeds`, and
`HPolyhedron.IsDualNeighborlyOfDim` so that research claims and challenges on
equilibrium numbers in `m x n` or `n x n` games can be stated directly from the
Setup.

Solution concept: two-player complete-information game in strategic form with
simultaneous pure strategy choices, mixed strategies (probability distributions
over pure strategies), expected-payoff maximisation, and mixed-strategy Nash
equilibrium with weak best-response inequalities ([ITvS25], Section 2, p. 4).

## Degenerate instances

| Excluded instance | Source passage | Field of `Valid` | Status |
|---|---|---|---|
| no players (`numPlayers = 0`) | Section 1 (p. 1) and Section 2 (p. 4): "A bimatrix game is a two-player game in strategic form"; "An `m x n` bimatrix game is a pair of `m x n` matrices `(A, B)`" | structural (`Game` has player 1 and player 2) | [ ] |
| player 1 without pure strategies (`numRows = 0`) | Section 2 (p. 4): "`[k] = {1, ..., k}` for any positive integer `k`"; "The `m` rows and `n` columns are the pure strategies of player 1 and 2"; eq. (1) quantifies over `i in [m]` and `max_{k in [m]} (A y)_k`; mixed strategies sum to `1` | `Game.Valid.numRows_pos` | [ ] |
| player 2 without pure strategies (`numCols = 0`) | Section 2 (p. 4): same passages, with `n` columns `[n]` for player 2 and mixed strategies summing to `1` | `Game.Valid.numCols_pos` | [ ] |
| a degenerate bimatrix game (`¬ G.IsNondegenerate`) | Section 1 (p. 2): "Throughout this paper, all the games that we talk about are assumed to be non-degenerate"; Section 2 (p. 5): "We only consider non-degenerate games" | `Game.Valid.nondegenerate` | [ ] |
| a mixed strategy with negative weight or total weight `≠ 1` | Section 2 (p. 4): "A mixed strategy is a probability vector over the player's pure strategies" | `Game.IsMixedRow`, `Game.IsMixedCol` | [ ] |
| a labeled polytope of zero dimension (`dim = 0`), unbounded or non-simple polyhedron, or with a redundant inequality | Section 2 (p. 4): "`[k] = {1, ..., k}` for any positive integer `k`"; Section 4, Definition 2 (p. 9): "A labeled polytope `Z` is a simple `d`-polytope of the form `Z = {z in R^d | -z <= 0, C z <= 1}` for some `k x d` matrix `C` without redundant inequalities where each binding inequality has a label in `[d]`" | `LabeledPolytope.Valid.dim_pos`, `LabeledPolytope.Valid.isSimple`, `LabeledPolytope.Valid.noRedundant` | [ ] |

Not excluded by `Game.Valid`, because the source's general game model in Section 2
admits them (see "Open choices"):

*   negative or zero entries in `A` or `B` ("All matrices have real entries",
    Section 2, p. 4; coordination game `A = B = I_n` has zero entries, p. 2);
*   games whose unshifted polyhedra `P` and `Q` in eq. (3) are unbounded:
    boundedness of `P` and `Q` is introduced in Section 3 (p. 6) and Definition 1
    (p. 7) and is stated explicitly as `Game.HasBestResponsePolytopes` where
    best-response polytopes are used, while strict positivity of `A` and `B` is
    stated explicitly as `Game.HasPositivePayoffs` in Theorem 4;
*   rectangular games (`m ≠ n`) and pure strategies that are never best responses
    (Section 2 defines general `m x n` games, and Section 3, p. 8 notes that a
    never-binding inequality "does not affect non-degeneracy and may exist in a
    generic game").

## Definitions

| Item | Source (equation or theorem number) | Status | Notes |
|---|---|---|---|
| `HasAffineDim S k` | Section 2 (p. 5): "A convex set has dimension `d` if and only if it has `d + 1`, but no more, affinely independent points" | [ ] | `S.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ S) = k`; `S.Nonempty` rules out `∅` having dimension `0` |
| `HPolyhedron d`: `numIneqs`, `lhs`, `rhs` | Section 2 (p. 5): `P = {z in R^d | C z <= q}` for `C in R^{l x d}` and `q in R^l` | [ ] | keeps `(C, q)` explicit for eq. (2), Lemma 3(c), and Definition 2 |
| `HPolyhedron.eval`, `HPolyhedron.carrier` | Section 2 (p. 5): `(C z)_r = sum_j C_{r j} z_j` and `{z in R^d | C z <= q}` | [ ] | |
| `HPolyhedron.IsBindingAt` | Section 3 (p. 6): "binding (holds as equality)" | [ ] | `P.eval r z = P.rhs r` |
| `HPolyhedron.IsRedundantIneq`, `HPolyhedron.HasNoBindingRedundantIneq` | Section 3, Lemma 3(c) (p. 7): "redundant inequality (which can be omitted without changing the polytope) is never binding" | [ ] | |
| `HPolyhedron.faceOf`, `HPolyhedron.IsFace` | Section 2, eq. (2) (p. 5): `F = {z in R^d | C z <= q, (C z)_i = q_i for i in S}` | [ ] | |
| `HPolyhedron.IsPolytope`, `HPolyhedron.IsPolytopeOfDim` | Section 2 (p. 5): "A polytope is a bounded polyhedron"; "`d`-polytope" | [ ] | `Bornology.IsBounded P.carrier` |
| `HPolyhedron.IsFacet`, `HPolyhedron.IsRidge`, `HPolyhedron.IsEdge`, `HPolyhedron.IsVertex`, `HPolyhedron.vertices` | Section 2 (p. 5): facet (`d - 1`), ridge (`d - 2`), edge (`1`), vertex (`0`, singleton `{v}`) | [ ] | `IsFacet` requires `dim = p + 1` (`p >= 0`), avoiding natural-number truncation at `dim = 0`; likewise `IsRidge` requires `dim = p + 2` |
| `HPolyhedron.IsSimplePolytopeOfDim`, `HPolyhedron.IsSimplePolytope` | Section 2 (p. 5): "A `d`-polytope `P` is called simple if every vertex of `P` belongs to exactly `d` facets" | [ ] | uses `Set.encard` in `ℕ∞` |
| `HPolyhedron.IsDualNeighborlyOfDim` | Section 2 (p. 6): "A simple `d`-polytope is dual-neighborly if any `floor(d / 2)` of its facets have a non-empty intersection" | [ ] | |
| `HPolyhedron.Adj` | Section 2 (p. 6): graph of a polytope, unordered pair of endpoints of an edge | [ ] | `IsVertex u ∧ IsVertex v ∧ u ≠ v ∧ IsEdge (convexHull ℝ {u, v})` |
| `HPolyhedron.IsStableSet`, `HPolyhedron.IsStableSetOn`, `HPolyhedron.IsClique` | Section 5 (pp. 12-13): stable set, stable set on a facet graph `G_F`, clique (`u ≠ v -> Adj u v`) | [ ] | |
| `HPolyhedron.stableSetBound` | Section 5, Theorem 3 (p. 12): maximal `2 |S_1|` over disjoint equal-size stable sets `(S_1, S_2)` | [ ] | `sSup` in `ℕ`; attained because `0` is in the set and `2 ^ numIneqs` bounds `|vertices|` |
| `signInt` | Section 4, Definition 3, eq. (7) (p. 10) | [ ] | `-1`, `0`, `1` in `ℤ` |
| `LabeledPolytope`, `LabeledPolytope.toHPolyhedron`, `LabeledPolytope.Valid` | Section 4, Definition 2, eq. (5) (p. 9): `Z = {z in R^d | -z <= 0, C z <= 1}` | [ ] | `dim_pos`, `isSimple`, `noRedundant` |
| `LabeledPolytope.HasLabel`, `IsCompletelyLabeled`, `completelyLabeledPoints`, `completelyLabeledVertices`, `IsAlmostCompletelyLabeled` | Section 4, Definition 2 (p. 9) and Definition 3 (p. 10) | [ ] | |
| `LabeledPolytope.IsAlmostCompletelyLabeledEdge`, `IsAlmostCompletelyLabeledPath` | Section 4, proofs of Theorems 1 and 2 (pp. 9-10) | [ ] | simple vertex chain of `h`-almost completely labeled edges between two completely labeled endpoints with non-completely-labeled internal vertices |
| `LabeledPolytope.facetNormal`, `facetNormalMatrix`, `index` | Section 4, Definition 3, eq. (7) (p. 10): `index(z) = (-1)^{d + 1} sign(\|a_1 ... a_d\|)` | [ ] | `-e_i` if `z_i = 0`, else row `j` of `C` with `l(j) = i` and `(C z)_j = 1` |
| `labeledPolytopeFamily` | Section 4, Definition 2 (p. 9) | [ ] | `Inst := LabeledPolytope`, `valid := LabeledPolytope.Valid` |
| `support` | Section 2 (p. 4): `supp(z) = {i | z_i > 0}` | [ ] | |
| `Game`: `numRows`, `numCols`, `rowPayoff`, `colPayoff` | Section 2 (p. 4): `m x n` bimatrix game `(A, B)` with real entries | [ ] | pure strategies `Fin m` and `Fin n` (0-indexed for `[m]` and `[n]`) |
| `Game.MixedRow`, `MixedCol`, `IsMixedRow`, `IsMixedCol` | Section 2 (p. 4): probability vectors `x >= 0, sum x_i = 1` and `y >= 0, sum y_j = 1` | [ ] | |
| `Game.rowPurePayoff`, `colPurePayoff`, `rowExpectedPayoff`, `colExpectedPayoff` | Section 2 (pp. 4-5): `(A y)_i`, `(B^T x)_j`, `x^T A y`, `x^T B y` | [ ] | |
| `Game.IsBestResponseRow`, `IsBestResponseCol`, `IsNash`, `nashEquilibria`, `nashEncard` | Section 2 (pp. 4-5): mutual best responses over mixed strategies (weak inequalities) | [ ] | `nashEncard` uses `Set.encard` in `ℕ∞` |
| `Game.IsPureBestResponseRow`, `IsPureBestResponseCol`, `IsNondegenerate` | Section 2, eq. (1) and non-degeneracy definition (p. 5): at most `|supp(z)|` pure best responses to any mixed strategy `z` | [ ] | |
| `Game.Valid` | Sections 1 and 2 (pp. 2, 4-5) | [ ] | `0 < numRows`, `0 < numCols`, `IsNondegenerate` |
| `Game.IsSquare`, `Game.HasPositivePayoffs` | Section 1 (p. 2), Lemma 4(b) (p. 8), Theorem 4 (p. 12), Section 6 (p. 13) | [ ] | |
| `Game.Label`, `rowHPolyhedron`, `colHPolyhedron`, `rowPolyhedron`, `colPolyhedron`, `HasBestResponsePolytopes` | Section 3, eq. (3) and Definition 1 (pp. 6-7): `P = {x >= 0, B^T x <= 1}`, `Q = {A y <= 1, y >= 0}` | [ ] | `Label := Fin m ⊕ Fin n` |
| `Game.HasRowLabel`, `HasColLabel`, `rowLabels`, `colLabels`, `rowLabelFace`, `colLabelFace` | Section 3 (p. 7) and Section 5, Theorem 4 (pp. 12-13): binding inequalities and labeled faces | [ ] | |
| `Game.IsEquilibrium`, `equilibria`, `equilibriumEncard`, `IsRowEquilibriumVertex`, `IsColEquilibriumVertex` | Section 3, Definition 1 (p. 7) and Section 5 (p. 11) | [ ] | includes the artificial equilibrium `(0, 0)` |
| `Game.equilibriumNormal`, `equilibriumIndex` | Section 4, eqs. (6) and (7) (pp. 9-10) and Section 5 (p. 11) | [ ] | |
| `family` | Sections 1 and 2 | [ ] | `Inst := Game`, `valid := Game.Valid` |
| `nashCountExceeds G b` | Abstract, Section 1 (p. 2), Section 6 (p. 13): maximal number of Nash equilibria | [ ] | `∃ E : Finset ..., (∀ p ∈ E, G.IsNash p.1 p.2) ∧ b < (E.card : ℝ)`; monotone weaker as `b` decreases |

## Statements

Every universal statement (`Holds` or `Bounded`) is paired with `Witness` for the
same family and condition (`AGENTS.md`, rule 2).

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty`: `Witness family (fun _ => True)` | non-emptiness target | [ ] | e.g. the `1 x 1` game `A = [[1]], B = [[1]]` |
| `Stmt_labeledPolytopeEven`: `Witness` and `Holds` on `labeledPolytopeFamily` that `completelyLabeledPoints.encard = 2 * m` for some `m : ℕ` | Theorem 1 (p. 9) | [ ] | proves both finiteness and even cardinality |
| `Stmt_labeledPolytopeIndex`: `Witness` and `Holds` on `labeledPolytopeFamily` that `h`-almost completely labeled path endpoints are completely labeled vertices of opposite index, `0` has index `-1`, indices lie in `{1, -1}`, and index `+1` and `-1` sets have equal `encard` | Theorem 2 (p. 10) | [ ] | |
| `Stmt_stableSetBound`: `Witness` and `Bounded family HasBestResponsePolytopes equilibriumEncard stableSetBound` | Theorem 3 (p. 12) | [ ] | |
| `Stmt_disjointCliqueBound`: `Witness` and `Holds family HasBestResponsePolytopes` that every clique has `≤ 2` equilibrium vertices, `equilibriumEncard ≤ V - ∑ (c_r - 2)`, and `stableSetBound ≤ V - ∑ (c_r - 2)` | Corollary 1 (p. 12) | [ ] | |
| `Stmt_facetStableSetBound`: `Witness` and `Holds family FacetBoundCond` that equilibrium vertices on a facet `F` with label `l` of `P` are contained in two disjoint equal-size stable sets of `G_F` | Theorem 4 (pp. 12-13) | [ ] | `FacetBoundCond`: `2 ≤ numRows ∧ HasPositivePayoffs ∧ HasBestResponsePolytopes` |

## Open choices made by the Modeler

*   **Scope of calibration targets**: Calibration targets cover Sections 4 and 5
    (Theorems 1, 2, 3, and 4, and Corollary 1). Section 6 (Theorems 5, 6, and 7)
    relies on external SageMath calculations over Firsching's (2017) databases
    of 159,375 dual-neighborly 5-polytopes with 10 facets and 1,142 simple
    4-polytopes with 9 facets, which are external to the paper and to Lean;
    textbook polyhedral preliminaries (Lemmas 1 and 2) and intermediate lemmas
    (Lemmas 3, 4, 5, and 6) are likewise not listed as separate manifest
    targets.
*   **Standing assumptions (`Game.Valid`) vs `HasBestResponsePolytopes` and
    `HasPositivePayoffs`**: Section 2 defines bimatrix games over arbitrary real
    matrices ("All matrices have real entries", p. 4) and restricts globally to
    non-degenerate games ("We only consider non-degenerate games", p. 5; also
    p. 2). Section 3 introduces `P` and `Q` in eq. (3) and assumes they are
    bounded polytopes (w.l.o.g. by shifting payoffs), and Theorem 4 further
    assumes positive payoff matrices. Accordingly, `Game.Valid` requires
    `0 < numRows`, `0 < numCols`, and `IsNondegenerate`, while
    `HasBestResponsePolytopes` and `HasPositivePayoffs` are explicit conditions
    used in the statements of Section 3 and Section 5.
*   **Explicit inequality systems (`HPolyhedron`)**: Lemma 3(c) and Definition 2
    refer to redundant inequalities of the linear description `(C, q)` ("which
    may not affect whether the polytope as a set is simple", p. 7). Representing
    polyhedra by `(numIneqs, lhs, rhs)` preserves both the geometric carrier and
    the inequality system.
*   **Zero-based indexing and sum labels**: Pure strategies are indexed by
    `Fin numRows` and `Fin numCols` (`0, ..., m - 1` and `0, ..., n - 1` for the
    paper's `1, ..., m` and `1, ..., n`), and labels in `[m + n]` are typed as
    `Fin numRows ⊕ Fin numCols` (mapped in order to `Fin (numRows + numCols)` via
    `finSumFinEquiv` where linear ordering is needed for determinants).
*   **Cardinality in `ℕ∞` (`Set.encard`)**: Equilibrium sets and vertex-facet
    incidence sets are subsets of `ℝ^d`. Using `Set.encard : ℕ∞` ensures that an
    infinite set evaluates to `⊤` rather than `0` (unlike `Set.ncard`), so upper
    bounds are never satisfied vacuously by infinite sets.
*   **Positive dimension in `LabeledPolytope.Valid`**: Section 2 defines `[k] =
    {1, ..., k}` for positive integers `k`, and Definition 2 takes labels in
    `[d]` and missing labels `h ∈ [d]`. Requiring `0 < dim` excludes `d = 0`,
    where `ℝ^0` is a singleton with `1` (odd) completely labeled point.
*   **Definition of `h`-almost completely labeled paths**: Section 4 (proof of
    Theorem 1, p. 9, and Theorem 2, p. 10) describes these paths as connected
    path components of the `h`-almost completely labeled subgraph of the graph
    of `Z` between degree-1 endpoints (completely labeled vertices) through
    degree-2 internal vertices (not completely labeled). `IsAlmostCompletelyLabeledPath`
    formalises this directly as a duplicate-free vertex chain `u :: (mid ++ [w])`
    of `h`-almost completely labeled edges with `u, w` completely labeled and
    internal vertices in `mid` not completely labeled.
*   **Natural-number subtraction in Corollary 1**: In `V - ∑_r (c_r - 2)`,
    `c_r - 2` uses natural-number subtraction (`0` for `c_r ≤ 2`), which agrees
    with integer arithmetic for every clique of size `c_r ≥ 2` (the paper
    applies Corollary 1 to cliques of size `≥ 3`, p. 12) and remains valid for
    `c_r ∈ {0, 1}` as well.

## Formulas that could not be read cleanly from the source

None. All 21 pages of `notes/sources/2411.12385v3.pdf` rendered cleanly. Minor
typographic slips in the prose of [ITvS25] that do not create mathematical
ambiguity:

*   Page 6, Section 2: "dual-neighorly" for "dual-neighborly".
*   Page 7, Lemma 3(d): "is a vertex `Q`" for "is a vertex of `Q`".
*   Page 15, proof of Lemma 6: "twice of size" for "twice the size".
*   Page 16, Section 6: "from each of the of the square faces" (repeated "of the").
*   Page 18, Lemma 9: "is 4-cube" for "is a 4-cube".

Reviewer: ____  Date: ____
