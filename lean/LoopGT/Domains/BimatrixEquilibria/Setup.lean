module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `bimatrix_equilibria`: Setup

Definitions only: finite two-player bimatrix games in strategic form, mixed strategies, best
responses, Nash equilibria, non-degeneracy, polyhedra and best-response polytopes, labeled
polytopes, equilibrium index, and the stable-set and disjoint-clique structures, after

  C. Ickstadt, T. Theobald, and B. von Stengel, *A Stable-Set Bound and Maximal Numbers of Nash
  Equilibria in Bimatrix Games*, arXiv:2411.12385v3 [cs.GT], 22 September 2025 (cited below as
  [ITvS25]).

Scope: the game-theoretic and polyhedral model and general structural theory of [ITvS25],
Sections 2 to 5 (mixed-strategy Nash equilibria of non-degenerate `m × n` bimatrix games,
best-response polyhedra and polytopes, labeled polytopes, Shapley's equilibrium index, the
stable-set bound, the disjoint-clique bound, and the facet-stable-set bound). Section 6's
case analysis of `5 × 5` games (Theorems 5 to 7 and Lemmas 7 to 9), whose proof relies on external
SageMath calculations over Firsching's (2017) classifications of the `159,375` dual-neighborly
simple `5`-polytopes with `10` facets and the `1,142` simple `4`-polytopes with `9` facets, is
outside the calibration targets; the definitions here still express equilibrium-count bounds and
dual-neighborliness for arbitrary dimensions, including `5 × 5` games.

Solution concept: two-player complete-information strategic-form game with simultaneous pure
strategy choices, mixed strategies (probability vectors), expected-payoff maximisation, and
mixed-strategy Nash equilibrium with weak best-response inequalities ([ITvS25], Section 2).

Degenerate instances excluded by the standing assumptions (`Game.Valid` and
`LabeledPolytope.Valid`, see `domains/bimatrix_equilibria/setup_review.md`):

* no players: fixed at two players (player 1 choosing rows, player 2 choosing columns; [ITvS25],
  Sections 1 and 2);
* a player without pure strategies (`m = 0` or `n = 0`): [ITvS25], Section 2, writes `[k] =
  {1, ..., k}` for a positive integer `k`, with `m` rows `[m]` and `n` columns `[n]`, and mixed
  strategies as probability vectors over them (`Game.Valid.numRows_pos`, `Game.Valid.numCols_pos`);
* degenerate bimatrix games: [ITvS25], Section 1 ("Throughout this paper, all the games that we
  talk about are assumed to be non-degenerate") and Section 2 ("We only consider non-degenerate
  games") (`Game.Valid.nondegenerate`);
* for labeled polytopes, zero ambient dimension (`d = 0`), non-simple or unbounded polyhedra, and
  redundant inequalities ([ITvS25], Section 4, Definition 2; `LabeledPolytope.Valid`).

Payoff entries in Section 2 are arbitrary real numbers ("All matrices have real entries", p. 4);
boundedness of the best-response polyhedra `P` and `Q` (Section 3, eq. (3)) and strict positivity
of all payoff entries (Theorem 4) are stated explicitly as `Game.HasBestResponsePolytopes` and
`Game.HasPositivePayoffs` where the source assumes them.

DRAFT until reviewed in `domains/bimatrix_equilibria/setup_review.md` or sealed after autonomous
review.
-/

@[expose] public section

namespace LoopGT.BimatrixEquilibria

/-!
## Convex polyhedra, faces, simple polytopes, and polytope graphs ([ITvS25], Sections 2 and 5)
-/

/-- A subset `S` of `ℝ^d` has affine dimension `k`: `S` is non-empty and the direction
`vectorSpan ℝ S` of its affine span has dimension `k`, equivalently `S` has `k + 1`, and no more,
affinely independent points ([ITvS25], Section 2). -/
def HasAffineDim {d : ℕ} (S : Set (Fin d → ℝ)) (k : ℕ) : Prop :=
  S.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ S) = k

/-- A polyhedron `P = {z ∈ ℝ^d | C z ≤ q}` defined by `numIneqs` linear inequalities in `ℝ^d`
([ITvS25], Section 2). Keeping `(lhs, rhs)` explicit records the inequality description needed for
faces in eq. (2), redundant and binding inequalities in Lemma 3(c), and labeled polytopes in
Definition 2. -/
structure HPolyhedron (d : ℕ) where
  /-- Number of linear inequalities `ℓ`. -/
  numIneqs : ℕ
  /-- Left-hand side matrix `C ∈ ℝ^{ℓ × d}`. -/
  lhs : Matrix (Fin numIneqs) (Fin d) ℝ
  /-- Right-hand side vector `q ∈ ℝ^ℓ`. -/
  rhs : Fin numIneqs → ℝ

namespace HPolyhedron

/-- Value `(C z)_r = ∑_j C_{r j} z_j` of the `r`-th linear form at `z ∈ ℝ^d`. -/
def eval {d : ℕ} (P : HPolyhedron d) (r : Fin P.numIneqs) (z : Fin d → ℝ) : ℝ :=
  ∑ j, P.lhs r j * z j

/-- Point set `{z ∈ ℝ^d | C z ≤ q}` of the polyhedron `P` ([ITvS25], Section 2). -/
def carrier {d : ℕ} (P : HPolyhedron d) : Set (Fin d → ℝ) :=
  {z | ∀ r, P.eval r z ≤ P.rhs r}

/-- The `r`-th inequality `(C z)_r ≤ q_r` is binding (holds with equality) at `z`
([ITvS25], Section 3). -/
def IsBindingAt {d : ℕ} (P : HPolyhedron d) (r : Fin P.numIneqs) (z : Fin d → ℝ) : Prop :=
  P.eval r z = P.rhs r

/-- The `r`-th inequality of `P` is redundant if omitting it does not change the polyhedron
([ITvS25], Section 3, Lemma 3(c)). -/
def IsRedundantIneq {d : ℕ} (P : HPolyhedron d) (r : Fin P.numIneqs) : Prop :=
  {z | ∀ r', r' ≠ r → P.eval r' z ≤ P.rhs r'} = P.carrier

/-- Every redundant inequality in the description of `P` is never binding on `P`
([ITvS25], Section 3, Lemma 3(c)). -/
def HasNoBindingRedundantIneq {d : ℕ} (P : HPolyhedron d) : Prop :=
  ∀ r, P.IsRedundantIneq r → ∀ z ∈ P.carrier, ¬ P.IsBindingAt r z

/-- Subset `{z ∈ ℝ^d | C z ≤ q, (C z)_r = q_r for r ∈ S}` obtained by converting the inequalities
indexed by `S` into equalities ([ITvS25], Section 2, eq. (2)). -/
def faceOf {d : ℕ} (P : HPolyhedron d) (S : Set (Fin P.numIneqs)) : Set (Fin d → ℝ) :=
  {z ∈ P.carrier | ∀ r ∈ S, P.IsBindingAt r z}

/-- `F` is a face of `P` ([ITvS25], Section 2, eq. (2)). -/
def IsFace {d : ℕ} (P : HPolyhedron d) (F : Set (Fin d → ℝ)) : Prop :=
  ∃ S : Set (Fin P.numIneqs), F = P.faceOf S

/-- `P` is a polytope: a bounded polyhedron ([ITvS25], Section 2). -/
def IsPolytope {d : ℕ} (P : HPolyhedron d) : Prop :=
  Bornology.IsBounded P.carrier

/-- `P` is a `p`-polytope: a polytope of affine dimension `p` ([ITvS25], Section 2). -/
def IsPolytopeOfDim {d : ℕ} (P : HPolyhedron d) (p : ℕ) : Prop :=
  P.IsPolytope ∧ HasAffineDim P.carrier p

/-- `F` is a facet of `P`: a face of dimension `p - 1` when `P` has dimension `p ≥ 1`
([ITvS25], Section 2). -/
def IsFacet {d : ℕ} (P : HPolyhedron d) (F : Set (Fin d → ℝ)) : Prop :=
  ∃ p : ℕ, HasAffineDim P.carrier (p + 1) ∧ P.IsFace F ∧ HasAffineDim F p

/-- `F` is a ridge of `P`: a face of dimension `p - 2` when `P` has dimension `p ≥ 2`
([ITvS25], Section 2). -/
def IsRidge {d : ℕ} (P : HPolyhedron d) (F : Set (Fin d → ℝ)) : Prop :=
  ∃ p : ℕ, HasAffineDim P.carrier (p + 2) ∧ P.IsFace F ∧ HasAffineDim F p

/-- `E` is an edge of `P`: a face of `P` of affine dimension `1` ([ITvS25], Section 2). -/
def IsEdge {d : ℕ} (P : HPolyhedron d) (E : Set (Fin d → ℝ)) : Prop :=
  P.IsFace E ∧ HasAffineDim E 1

/-- `v` is a vertex of `P`: the singleton `{v}` is a `0`-dimensional face of `P`
([ITvS25], Section 2). -/
def IsVertex {d : ℕ} (P : HPolyhedron d) (v : Fin d → ℝ) : Prop :=
  P.IsFace {v}

/-- Set of vertices of `P` ([ITvS25], Section 2). -/
def vertices {d : ℕ} (P : HPolyhedron d) : Set (Fin d → ℝ) :=
  {v | P.IsVertex v}

/-- `P` is a simple `p`-polytope: `P` is a `p`-polytope and every vertex of `P` belongs to
exactly `p` facets of `P` ([ITvS25], Section 2). -/
def IsSimplePolytopeOfDim {d : ℕ} (P : HPolyhedron d) (p : ℕ) : Prop :=
  P.IsPolytopeOfDim p ∧ ∀ v, P.IsVertex v → {F | P.IsFacet F ∧ v ∈ F}.encard = (p : ℕ∞)

/-- `P` is a simple polytope of some affine dimension `p` ([ITvS25], Section 2). -/
def IsSimplePolytope {d : ℕ} (P : HPolyhedron d) : Prop :=
  ∃ p : ℕ, P.IsSimplePolytopeOfDim p

/-- A simple `p`-polytope `P` is dual-neighborly if any `⌊p / 2⌋` of its facets have a non-empty
intersection ([ITvS25], Section 2). -/
def IsDualNeighborlyOfDim {d : ℕ} (P : HPolyhedron d) (p : ℕ) : Prop :=
  P.IsSimplePolytopeOfDim p ∧
    ∀ 𝒮 : Finset (Set (Fin d → ℝ)),
      (∀ F ∈ 𝒮, P.IsFacet F) → 𝒮.card = p / 2 → (⋂ F ∈ 𝒮, F).Nonempty

/-- Vertices `u` and `v` of `P` are adjacent in the graph of `P` if `u ≠ v` and the segment
`convexHull ℝ {u, v}` with endpoints `u` and `v` is an edge of `P` ([ITvS25], Section 2). -/
def Adj {d : ℕ} (P : HPolyhedron d) (u v : Fin d → ℝ) : Prop :=
  P.IsVertex u ∧ P.IsVertex v ∧ u ≠ v ∧ P.IsEdge (convexHull ℝ ({u, v} : Set (Fin d → ℝ)))

/-- `S` is a finite stable set in the graph of `P`: a set of vertices of `P` no two of which are
adjacent ([ITvS25], Section 5). -/
def IsStableSet {d : ℕ} (P : HPolyhedron d) (S : Finset (Fin d → ℝ)) : Prop :=
  (∀ v ∈ S, P.IsVertex v) ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ P.Adj u v

/-- `S` is a finite stable set in the graph `G_F` of a face `F` of `P`, whose vertices are the
vertices of `P` lying in `F` and whose edges are the edges of `P` with endpoints in `F`
([ITvS25], Section 5, Theorem 4). -/
def IsStableSetOn {d : ℕ} (P : HPolyhedron d) (F : Set (Fin d → ℝ))
    (S : Finset (Fin d → ℝ)) : Prop :=
  (∀ v ∈ S, P.IsVertex v ∧ v ∈ F) ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ P.Adj u v

/-- `C` is a finite clique in the graph of `P`: a set of vertices of `P` every two distinct
elements of which are adjacent ([ITvS25], Section 5). -/
def IsClique {d : ℕ} (P : HPolyhedron d) (C : Finset (Fin d → ℝ)) : Prop :=
  (∀ v ∈ C, P.IsVertex v) ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → P.Adj u v

/-- The stable-set bound of `P`: the maximum value of `2 |S₁|` over all pairs `(S₁, S₂)` of
disjoint stable sets of equal size in the graph of `P` ([ITvS25], Section 5, Theorem 3). The set
of attained values contains `0` (`S₁ = S₂ = ∅`) and is bounded above by `2 ^ P.numIneqs`. -/
noncomputable def stableSetBound {d : ℕ} (P : HPolyhedron d) : ℕ :=
  sSup {b : ℕ | ∃ S₁ S₂ : Finset (Fin d → ℝ),
    P.IsStableSet S₁ ∧ P.IsStableSet S₂ ∧ Disjoint S₁ S₂ ∧ S₁.card = S₂.card ∧ b = 2 * S₁.card}

end HPolyhedron

/-!
## Labeled polytopes and equilibrium index ([ITvS25], Section 4, Definitions 2 and 3)
-/

/-- Integer sign `sign(r) ∈ {-1, 0, 1}` of a real number `r`, used in the determinant sign of
[ITvS25], Definition 3, eq. (7). -/
noncomputable def signInt (r : ℝ) : ℤ :=
  open Classical in
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Description of a labeled polyhedron `Z = {z ∈ ℝ^d | -z ≤ 0, C z ≤ 1}` with label assignment
`labelOf : Fin numRows → Fin dim` ([ITvS25], Section 4, Definition 2, eq. (5)). -/
structure LabeledPolytope where
  /-- Dimension `d` of `Z` and number of labels `[d] = {1, ..., d}` (indexed `0, ..., d - 1`). -/
  dim : ℕ
  /-- Number of rows `k` of the matrix `C`. -/
  numRows : ℕ
  /-- The `k × d` matrix `C` in `C z ≤ 1`. -/
  matrix : Matrix (Fin numRows) (Fin dim) ℝ
  /-- Assigned label `ℓ(j) ∈ [d]` of the `j`-th inequality `(C z)_j ≤ 1`. -/
  labelOf : Fin numRows → Fin dim

namespace LabeledPolytope

/-- Underlying polyhedron `{z ∈ ℝ^d | -z ≤ 0, C z ≤ 1}` of `Z` ([ITvS25], eq. (5)), with the `d`
inequalities `-z_i ≤ 0` first and the `k` inequalities `(C z)_j ≤ 1` second, indexed through
`finSumFinEquiv : Fin dim ⊕ Fin numRows ≃ Fin (dim + numRows)`. -/
def toHPolyhedron (Z : LabeledPolytope) : HPolyhedron Z.dim where
  numIneqs := Z.dim + Z.numRows
  lhs := Matrix.of fun r m =>
    match finSumFinEquiv.symm r with
    | Sum.inl i => if m = i then -1 else 0
    | Sum.inr j => Z.matrix j m
  rhs := fun r =>
    match finSumFinEquiv.symm r with
    | Sum.inl _ => 0
    | Sum.inr _ => 1

/-- Standing assumptions of a labeled polytope ([ITvS25], Section 4, Definition 2): positive
label count `d ≥ 1`, `Z` is a simple `d`-polytope, and the inequality system `-z ≤ 0, C z ≤ 1`
has no redundant inequalities. -/
structure Valid (Z : LabeledPolytope) : Prop where
  /-- At least one label and positive dimension: `d ≥ 1` (`[d] = {1, ..., d}`). -/
  dim_pos : 0 < Z.dim
  /-- `Z` is a simple `d`-polytope. -/
  isSimple : Z.toHPolyhedron.IsSimplePolytopeOfDim Z.dim
  /-- None of the `d + k` inequalities in `-z ≤ 0, C z ≤ 1` is redundant. -/
  noRedundant : ∀ r, ¬ Z.toHPolyhedron.IsRedundantIneq r

/-- Point `z` has label `i ∈ [d]` if `-z_i = 0` is binding or `(C z)_j = 1` is binding for some
row `j` with `ℓ(j) = i` ([ITvS25], Definition 2). -/
def HasLabel (Z : LabeledPolytope) (z : Fin Z.dim → ℝ) (i : Fin Z.dim) : Prop :=
  z i = 0 ∨ ∃ j : Fin Z.numRows, Z.labelOf j = i ∧ (∑ m, Z.matrix j m * z m) = 1

/-- Point `z` is completely labeled: `z ∈ Z` and `z` has all labels in `[d]`
([ITvS25], Definition 2). -/
def IsCompletelyLabeled (Z : LabeledPolytope) (z : Fin Z.dim → ℝ) : Prop :=
  z ∈ Z.toHPolyhedron.carrier ∧ ∀ i : Fin Z.dim, Z.HasLabel z i

/-- Set of completely labeled points of `Z` ([ITvS25], Definition 2 and Theorem 1). -/
def completelyLabeledPoints (Z : LabeledPolytope) : Set (Fin Z.dim → ℝ) :=
  {z | Z.IsCompletelyLabeled z}

/-- Set of completely labeled vertices of `Z` ([ITvS25], Definition 3 and Theorem 2). -/
def completelyLabeledVertices (Z : LabeledPolytope) : Set (Fin Z.dim → ℝ) :=
  {z | Z.toHPolyhedron.IsVertex z ∧ Z.IsCompletelyLabeled z}

/-- Point `z` is `h`-almost completely labeled: `z ∈ Z` and `z` has all labels in `[d] \ {h}`
([ITvS25], Definition 2). -/
def IsAlmostCompletelyLabeled (Z : LabeledPolytope) (h : Fin Z.dim)
    (z : Fin Z.dim → ℝ) : Prop :=
  z ∈ Z.toHPolyhedron.carrier ∧ ∀ i : Fin Z.dim, i ≠ h → Z.HasLabel z i

/-- Vertices `u` and `v` of `Z` form an `h`-almost completely labeled edge if `u` and `v` are
adjacent in the graph of `Z` and every point of the edge `convexHull ℝ {u, v}` is `h`-almost
completely labeled ([ITvS25], Section 4, proof of Theorem 1). -/
def IsAlmostCompletelyLabeledEdge (Z : LabeledPolytope) (h : Fin Z.dim)
    (u v : Fin Z.dim → ℝ) : Prop :=
  Z.toHPolyhedron.Adj u v ∧
    ∀ z ∈ convexHull ℝ ({u, v} : Set (Fin Z.dim → ℝ)), Z.IsAlmostCompletelyLabeled h z

/-- `vs` is an `h`-almost completely labeled path in `Z` with endpoints `u` and `w`: a simple
path of `h`-almost completely labeled edges whose endpoints `u` and `w` are completely labeled
and whose internal vertices are not completely labeled ([ITvS25], Section 4, Theorems 1 and 2). -/
def IsAlmostCompletelyLabeledPath (Z : LabeledPolytope) (h : Fin Z.dim)
    (vs : List (Fin Z.dim → ℝ)) (u w : Fin Z.dim → ℝ) : Prop :=
  ∃ mid : List (Fin Z.dim → ℝ),
    vs = u :: (mid ++ [w]) ∧
    vs.Nodup ∧
    vs.IsChain (Z.IsAlmostCompletelyLabeledEdge h) ∧
    Z.IsCompletelyLabeled u ∧
    Z.IsCompletelyLabeled w ∧
    ∀ v ∈ mid, ¬ Z.IsCompletelyLabeled v

/-- Facet normal vector `a_i ∈ ℝ^d` for label `i ∈ [d]` at a completely labeled vertex `z`
([ITvS25], Section 4, Definition 3): `-e_i` when `-z_i = 0` is binding, and the `j`-th row of `C`
when `(C z)_j = 1` is binding with `ℓ(j) = i`. On a valid `LabeledPolytope`, a completely labeled
vertex has a unique binding inequality per label. -/
noncomputable def facetNormal (Z : LabeledPolytope) (z : Fin Z.dim → ℝ)
    (i : Fin Z.dim) : Fin Z.dim → ℝ :=
  open Classical in
  if z i = 0 then
    fun m => if m = i then -1 else 0
  else if h : ∃ j : Fin Z.numRows, Z.labelOf j = i ∧ (∑ m, Z.matrix j m * z m) = 1 then
    Z.matrix (Classical.choose h)
  else
    0

/-- Matrix `[a_1 ⋯ a_d]` whose `i`-th column is the facet normal `a_i` for label `i` at `z`
([ITvS25], Section 4, Definition 3). -/
noncomputable def facetNormalMatrix (Z : LabeledPolytope)
    (z : Fin Z.dim → ℝ) : Matrix (Fin Z.dim) (Fin Z.dim) ℝ :=
  Matrix.of fun m i => Z.facetNormal z i m

/-- Index `index(z) = (-1)^{d + 1} sign(|a_1 ⋯ a_d|)` of a completely labeled vertex `z` of `Z`
([ITvS25], Section 4, Definition 3, eq. (7)). -/
noncomputable def index (Z : LabeledPolytope) (z : Fin Z.dim → ℝ) : ℤ :=
  (-1 : ℤ) ^ (Z.dim + 1) * signInt (Z.facetNormalMatrix z).det

end LabeledPolytope

/-- Labeled polytopes packaged as a `LoopGT.Family` under `LabeledPolytope.Valid`. -/
def labeledPolytopeFamily : LoopGT.Family where
  Inst := LabeledPolytope
  valid := LabeledPolytope.Valid

/-!
## Bimatrix games, Nash equilibria, and best-response polytopes ([ITvS25], Sections 2, 3, and 5)
-/

/-- Support `supp(z) = {i | z_i > 0}` of a strategy vector `z` ([ITvS25], Section 2). -/
noncomputable def support {k : ℕ} (z : Fin k → ℝ) : Finset (Fin k) :=
  open Classical in
  Finset.univ.filter fun i => 0 < z i

/-- An `m × n` bimatrix game `(A, B)` with real payoff matrices ([ITvS25], Section 2). Player 1
chooses among `numRows` (`m`) rows with payoffs `rowPayoff` (`A`), and player 2 chooses among
`numCols` (`n`) columns with payoffs `colPayoff` (`B`). Pure strategies are indexed `0, ..., m - 1`
and `0, ..., n - 1` for the source's `1, ..., m` and `1, ..., n`. -/
structure Game where
  /-- Number of pure strategies `m` of player 1 (the row player). -/
  numRows : ℕ
  /-- Number of pure strategies `n` of player 2 (the column player). -/
  numCols : ℕ
  /-- Payoff matrix `A ∈ ℝ^{m × n}` of player 1. -/
  rowPayoff : Matrix (Fin numRows) (Fin numCols) ℝ
  /-- Payoff matrix `B ∈ ℝ^{m × n}` of player 2. -/
  colPayoff : Matrix (Fin numRows) (Fin numCols) ℝ

namespace Game

/-- Vectors over the pure strategies of player 1 (`ℝ^m`). -/
abbrev MixedRow (G : Game) : Type := Fin G.numRows → ℝ

/-- Vectors over the pure strategies of player 2 (`ℝ^n`). -/
abbrev MixedCol (G : Game) : Type := Fin G.numCols → ℝ

/-- `x` is a mixed strategy of player 1: a probability vector `x ≥ 0`, `∑_i x_i = 1`
([ITvS25], Section 2). -/
def IsMixedRow (G : Game) (x : G.MixedRow) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- `y` is a mixed strategy of player 2: a probability vector `y ≥ 0`, `∑_j y_j = 1`
([ITvS25], Section 2). -/
def IsMixedCol (G : Game) (y : G.MixedCol) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1

/-- Expected payoff `(A y)_i = ∑_j A_{i j} y_j` of player 1's pure strategy `i` against `y`
([ITvS25], Section 2, eq. (1)). -/
def rowPurePayoff (G : Game) (y : G.MixedCol) (i : Fin G.numRows) : ℝ :=
  ∑ j, G.rowPayoff i j * y j

/-- Expected payoff `(Bᵀ x)_j = ∑_i x_i B_{i j}` of player 2's pure strategy `j` against `x`
([ITvS25], Section 2 and Section 3). -/
def colPurePayoff (G : Game) (x : G.MixedRow) (j : Fin G.numCols) : ℝ :=
  ∑ i, x i * G.colPayoff i j

/-- Expected payoff `xᵀ A y` to player 1 under `(x, y)` ([ITvS25], Section 2). -/
def rowExpectedPayoff (G : Game) (x : G.MixedRow) (y : G.MixedCol) : ℝ :=
  ∑ i, ∑ j, x i * G.rowPayoff i j * y j

/-- Expected payoff `xᵀ B y` to player 2 under `(x, y)` ([ITvS25], Section 2). -/
def colExpectedPayoff (G : Game) (x : G.MixedRow) (y : G.MixedCol) : ℝ :=
  ∑ i, ∑ j, x i * G.colPayoff i j * y j

/-- Mixed strategy `x` of player 1 is a best response to `y`: `x` maximises `x'ᵀ A y` over all
mixed strategies `x'` of player 1 ([ITvS25], Section 2). The inequality is weak. -/
def IsBestResponseRow (G : Game) (x : G.MixedRow) (y : G.MixedCol) : Prop :=
  G.IsMixedRow x ∧ ∀ x', G.IsMixedRow x' → G.rowExpectedPayoff x' y ≤ G.rowExpectedPayoff x y

/-- Mixed strategy `y` of player 2 is a best response to `x`: `y` maximises `xᵀ B y'` over all
mixed strategies `y'` of player 2 ([ITvS25], Section 2). The inequality is weak. -/
def IsBestResponseCol (G : Game) (x : G.MixedRow) (y : G.MixedCol) : Prop :=
  G.IsMixedCol y ∧ ∀ y', G.IsMixedCol y' → G.colExpectedPayoff x y' ≤ G.colExpectedPayoff x y

/-- `(x, y)` is a mixed-strategy Nash equilibrium of `G`: a pair of mixed strategies that are
mutual best responses ([ITvS25], Section 2). -/
def IsNash (G : Game) (x : G.MixedRow) (y : G.MixedCol) : Prop :=
  G.IsBestResponseRow x y ∧ G.IsBestResponseCol x y

/-- Set of mixed-strategy Nash equilibria of `G` ([ITvS25], Section 2). -/
def nashEquilibria (G : Game) : Set (G.MixedRow × G.MixedCol) :=
  {p | G.IsNash p.1 p.2}

/-- Cardinality in `ℕ∞` of the set of Nash equilibria of `G` (`⊤` if infinite; finite natural
number otherwise). -/
noncomputable def nashEncard (G : Game) : ℕ∞ :=
  G.nashEquilibria.encard

/-- Pure strategy `i` of player 1 is a pure best response to `y`: `(A y)_k ≤ (A y)_i` for every
row `k` ([ITvS25], Section 2, eq. (1)). -/
def IsPureBestResponseRow (G : Game) (y : G.MixedCol) (i : Fin G.numRows) : Prop :=
  ∀ k, G.rowPurePayoff y k ≤ G.rowPurePayoff y i

/-- Pure strategy `j` of player 2 is a pure best response to `x`: `(Bᵀ x)_l ≤ (Bᵀ x)_j` for every
column `l` ([ITvS25], Section 2). -/
def IsPureBestResponseCol (G : Game) (x : G.MixedRow) (j : Fin G.numCols) : Prop :=
  ∀ l, G.colPurePayoff x l ≤ G.colPurePayoff x j

/-- `G` is non-degenerate: for every mixed strategy `z` of either player, the number of pure
strategies of the other player that are best responses to `z` is at most `|supp(z)|`
([ITvS25], Section 2). -/
def IsNondegenerate (G : Game) : Prop :=
  open Classical in
  (∀ x, G.IsMixedRow x →
    (Finset.univ.filter fun j => G.IsPureBestResponseCol x j).card ≤ (support x).card) ∧
  (∀ y, G.IsMixedCol y →
    (Finset.univ.filter fun i => G.IsPureBestResponseRow y i).card ≤ (support y).card)

/-- Standing assumptions of [ITvS25], Sections 1 and 2: both players have at least one pure
strategy (`m ≥ 1`, `n ≥ 1`), and the bimatrix game is non-degenerate. -/
structure Valid (G : Game) : Prop where
  /-- Player 1 has at least one pure strategy (`m ≥ 1`). -/
  numRows_pos : 0 < G.numRows
  /-- Player 2 has at least one pure strategy (`n ≥ 1`). -/
  numCols_pos : 0 < G.numCols
  /-- The game is non-degenerate ("We only consider non-degenerate games", Section 2). -/
  nondegenerate : G.IsNondegenerate

/-- `G` is an `n × n` square bimatrix game ([ITvS25], Abstract, Section 1, and Section 6). -/
def IsSquare (G : Game) (n : ℕ) : Prop :=
  G.numRows = n ∧ G.numCols = n

/-- Every entry of both payoff matrices `A` and `B` is strictly positive ([ITvS25], Lemma 4(b)
and Theorem 4). -/
def HasPositivePayoffs (G : Game) : Prop :=
  (∀ i j, 0 < G.rowPayoff i j) ∧ ∀ i j, 0 < G.colPayoff i j

/-- Label set `[m + n]` of `G` ([ITvS25], Section 3): `Sum.inl i` identifies pure strategy `i` of
player 1 (labels `1, ..., m` in the source) and `Sum.inr j` identifies pure strategy `j` of
player 2 (labels `m + 1, ..., m + n` in the source). -/
abbrev Label (G : Game) : Type := Fin G.numRows ⊕ Fin G.numCols

/-- Best-response polyhedron `P = {x ∈ ℝ^m | -x ≤ 0, Bᵀ x ≤ 1}` of player 1, with its `m + n`
inequalities ordered by `[m + n]` ([ITvS25], Section 3, eq. (3)). -/
def rowHPolyhedron (G : Game) : HPolyhedron G.numRows where
  numIneqs := G.numRows + G.numCols
  lhs := Matrix.of fun r i =>
    match finSumFinEquiv.symm r with
    | Sum.inl i' => if i = i' then -1 else 0
    | Sum.inr j => G.colPayoff i j
  rhs := fun r =>
    match finSumFinEquiv.symm r with
    | Sum.inl _ => 0
    | Sum.inr _ => 1

/-- Best-response polyhedron `Q = {y ∈ ℝ^n | A y ≤ 1, -y ≤ 0}` of player 2, with its `m + n`
inequalities ordered by `[m + n]` ([ITvS25], Section 3, eq. (3)). -/
def colHPolyhedron (G : Game) : HPolyhedron G.numCols where
  numIneqs := G.numRows + G.numCols
  lhs := Matrix.of fun r j =>
    match finSumFinEquiv.symm r with
    | Sum.inl i => G.rowPayoff i j
    | Sum.inr j' => if j = j' then -1 else 0
  rhs := fun r =>
    match finSumFinEquiv.symm r with
    | Sum.inl _ => 1
    | Sum.inr _ => 0

/-- Underlying set `P ⊆ ℝ^m` of player 1's best-response polyhedron ([ITvS25], Section 3,
eq. (3)). -/
abbrev rowPolyhedron (G : Game) : Set G.MixedRow := G.rowHPolyhedron.carrier

/-- Underlying set `Q ⊆ ℝ^n` of player 2's best-response polyhedron ([ITvS25], Section 3,
eq. (3)). -/
abbrev colPolyhedron (G : Game) : Set G.MixedCol := G.colHPolyhedron.carrier

/-- Both `P` and `Q` in eq. (3) are polytopes (bounded polyhedra), called the best-response
polytopes of `G` ([ITvS25], Section 3, eq. (3) and Definition 1). -/
def HasBestResponsePolytopes (G : Game) : Prop :=
  G.rowHPolyhedron.IsPolytope ∧ G.colHPolyhedron.IsPolytope

/-- Point `x` (of `P`) has label `l ∈ [m + n]` if the `l`-th inequality of `P` is binding:
`x_i = 0` for `l = Sum.inl i`, or `(Bᵀ x)_j = 1` for `l = Sum.inr j` ([ITvS25], Section 3). -/
def HasRowLabel (G : Game) (x : G.MixedRow) : G.Label → Prop
  | Sum.inl i => x i = 0
  | Sum.inr j => G.colPurePayoff x j = 1

/-- Point `y` (of `Q`) has label `l ∈ [m + n]` if the `l`-th inequality of `Q` is binding:
`(A y)_i = 1` for `l = Sum.inl i`, or `y_j = 0` for `l = Sum.inr j` ([ITvS25], Section 3). -/
def HasColLabel (G : Game) (y : G.MixedCol) : G.Label → Prop
  | Sum.inl i => G.rowPurePayoff y i = 1
  | Sum.inr j => y j = 0

/-- Finite set of labels in `[m + n]` of `x` in `P` ([ITvS25], Section 3). -/
noncomputable def rowLabels (G : Game) (x : G.MixedRow) : Finset G.Label :=
  open Classical in
  Finset.univ.filter (G.HasRowLabel x)

/-- Finite set of labels in `[m + n]` of `y` in `Q` ([ITvS25], Section 3). -/
noncomputable def colLabels (G : Game) (y : G.MixedCol) : Finset G.Label :=
  open Classical in
  Finset.univ.filter (G.HasColLabel y)

/-- Face of `P` defined by making the inequality of label `l` binding ([ITvS25], Section 5,
Theorem 4, and Section 6). -/
def rowLabelFace (G : Game) (l : G.Label) : Set G.MixedRow :=
  G.rowHPolyhedron.faceOf {finSumFinEquiv l}

/-- Face of `Q` defined by making the inequality of label `l` binding ([ITvS25], Section 6). -/
def colLabelFace (G : Game) (l : G.Label) : Set G.MixedCol :=
  G.colHPolyhedron.faceOf {finSumFinEquiv l}

/-- `(x, y)` is completely labeled, and called an equilibrium of `G` ([ITvS25], Section 3,
Definition 1): `x ∈ P`, `y ∈ Q`, and every label in `[m + n]` appears as a label of `x` or of
`y`. This includes the artificial equilibrium `(0, 0)`. -/
def IsEquilibrium (G : Game) (x : G.MixedRow) (y : G.MixedCol) : Prop :=
  x ∈ G.rowPolyhedron ∧ y ∈ G.colPolyhedron ∧ ∀ l : G.Label, G.HasRowLabel x l ∨ G.HasColLabel y l

/-- Set of all equilibria `(x, y) ∈ P × Q` of `G`, including `(0, 0)` ([ITvS25], Section 3,
Definition 1). -/
def equilibria (G : Game) : Set (G.MixedRow × G.MixedCol) :=
  {p | G.IsEquilibrium p.1 p.2}

/-- Cardinality in `ℕ∞` of the set of equilibria of `G` (`⊤` if infinite; finite natural number
otherwise). -/
noncomputable def equilibriumEncard (G : Game) : ℕ∞ :=
  G.equilibria.encard

/-- `x` is an equilibrium vertex of `P`: a vertex of `P` belonging to an equilibrium `(x, y)` of
`G` ([ITvS25], Section 5). -/
def IsRowEquilibriumVertex (G : Game) (x : G.MixedRow) : Prop :=
  G.rowHPolyhedron.IsVertex x ∧ ∃ y, G.IsEquilibrium x y

/-- `y` is an equilibrium vertex of `Q`: a vertex of `Q` belonging to an equilibrium `(x, y)` of
`G` ([ITvS25], Section 5). -/
def IsColEquilibriumVertex (G : Game) (y : G.MixedCol) : Prop :=
  G.colHPolyhedron.IsVertex y ∧ ∃ x, G.IsEquilibrium x y

/-- Facet normal vector `a_r ∈ ℝ^{m + n}` on `P × Q` for the `r`-th label at `(x, y)` according
to [ITvS25], Section 4, eqs. (6) and (7). -/
noncomputable def equilibriumNormal (G : Game) (x : G.MixedRow) (y : G.MixedCol)
    (r : Fin (G.numRows + G.numCols)) : Fin (G.numRows + G.numCols) → ℝ :=
  open Classical in
  match finSumFinEquiv.symm r with
  | Sum.inl i =>
      if x i = 0 then
        fun s => if s = r then -1 else 0
      else
        fun s =>
          match finSumFinEquiv.symm s with
          | Sum.inl _ => 0
          | Sum.inr j => G.rowPayoff i j
  | Sum.inr j =>
      if y j = 0 then
        fun s => if s = r then -1 else 0
      else
        fun s =>
          match finSumFinEquiv.symm s with
          | Sum.inl i => G.colPayoff i j
          | Sum.inr _ => 0

/-- Index `index(x, y) = (-1)^{m + n + 1} sign(|a_1 ⋯ a_{m + n}|)` of an equilibrium `(x, y)` of
`G` ([ITvS25], Section 4, eqs. (6) and (7), and Section 5). -/
noncomputable def equilibriumIndex (G : Game) (x : G.MixedRow) (y : G.MixedCol) : ℤ :=
  let d := G.numRows + G.numCols
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun s r => G.equilibriumNormal x y r s
  (-1 : ℤ) ^ (d + 1) * signInt M.det

end Game

/-- Non-degenerate bimatrix games packaged as the primary `LoopGT.Family` of the domain. -/
def family : LoopGT.Family where
  Inst := Game
  valid := Game.Valid

/-- Game `G` has strictly more than `b` mixed-strategy Nash equilibria: some finite set `E` of
mixed-strategy Nash equilibria of `G` satisfies `b < |E|`. This relation gets weaker as `b`
decreases (`b' ≤ b` implies `b' < |E|`), allowing maximal Nash-equilibrium counts over classes of
valid games to be stated with `Exceeds`, `ExceedsInLimit`, `NeverExceeds`, `RaisesLowerBound`,
`RaisesLowerBoundInLimit` and `LowersUpperBound` in `LoopGT.Core`. -/
def nashCountExceeds (G : Game) (b : ℝ) : Prop :=
  ∃ E : Finset (G.MixedRow × G.MixedCol), (∀ p ∈ E, G.IsNash p.1 p.2) ∧ b < (E.card : ℝ)

end LoopGT.BimatrixEquilibria
