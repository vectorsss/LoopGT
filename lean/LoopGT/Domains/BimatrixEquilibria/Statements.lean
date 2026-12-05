module

public import LoopGT.Domains.BimatrixEquilibria.Setup

/-!
# Domain `bimatrix_equilibria`: target statements

Each `Stmt_*` is a `Prop` built from `Setup.lean`. The audit checks every proof against these
definitions. Sealed or listed in `FROZEN` after the Setup review.

The calibration targets restate the self-contained theorems and corollary of Sections 4 and 5 of
[ITvS25] (C. Ickstadt, T. Theobald, and B. von Stengel, *A Stable-Set Bound and Maximal Numbers
of Nash Equilibria in Bimatrix Games*, arXiv:2411.12385v3 [cs.GT], 22 September 2025): Theorems 1
and 2 on labeled polytopes and their equilibrium indices, Theorem 3 (stable-set bound), Corollary 1
(disjoint-clique bound), and Theorem 4 (facet-stable-set bound). Every universal predicate
(`Holds` or `Bounded`) is paired with `Witness` for the same family and condition (`AGENTS.md`,
rule 2).
-/

@[expose] public section

namespace LoopGT.BimatrixEquilibria

/-- Non-emptiness: some bimatrix game satisfies the standing assumptions `Game.Valid`, so results
about `family` are not vacuously true. Required before the Setup can be sealed. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- Calibration, [ITvS25], Theorem 1: any labeled polytope has an even number of completely
labeled points. Paired with `Witness` on `labeledPolytopeFamily`. -/
def Stmt_labeledPolytopeEven : Prop :=
  LoopGT.Witness labeledPolytopeFamily (fun _ => True) ∧
    LoopGT.Holds labeledPolytopeFamily (fun _ => True) fun Z =>
      ∃ m : ℕ, Z.completelyLabeledPoints.encard = (2 * m : ℕ∞)

/-- Calibration, [ITvS25], Theorem 2 (Shapley, 1974): for a labeled polytope `Z`, the endpoints of
any `h`-almost completely labeled path are completely labeled vertices of opposite index, and half
of the completely labeled vertices have index `+1` while the other half, including `0`, have index
`-1`. -/
def Stmt_labeledPolytopeIndex : Prop :=
  LoopGT.Witness labeledPolytopeFamily (fun _ => True) ∧
    LoopGT.Holds labeledPolytopeFamily (fun _ => True) fun Z =>
      (∀ (h : Fin Z.dim) (vs : List (Fin Z.dim → ℝ)) (u w : Fin Z.dim → ℝ),
        Z.IsAlmostCompletelyLabeledPath h vs u w →
          u ∈ Z.completelyLabeledVertices ∧
            w ∈ Z.completelyLabeledVertices ∧
            (Z.index u = 1 ∨ Z.index u = -1) ∧
            Z.index u = -Z.index w) ∧
      (0 : Fin Z.dim → ℝ) ∈ Z.completelyLabeledVertices ∧
      Z.index 0 = -1 ∧
      (∀ z ∈ Z.completelyLabeledVertices, Z.index z = 1 ∨ Z.index z = -1) ∧
      {z ∈ Z.completelyLabeledVertices | Z.index z = 1}.encard =
        {z ∈ Z.completelyLabeledVertices | Z.index z = -1}.encard

/-- Calibration, [ITvS25], Theorem 3 (Stable-set bound): for a non-degenerate bimatrix game with
best-response polytopes `P` and `Q`, if `S₁` and `S₂` are two disjoint stable sets of the graph of
`P` of equal size `|S₁|` with `|S₁|` maximal among all such pairs, then the game has at most
`2 |S₁|` (`P.stableSetBound`) equilibria. -/
def Stmt_stableSetBound : Prop :=
  LoopGT.Witness family Game.HasBestResponsePolytopes ∧
    LoopGT.Bounded family Game.HasBestResponsePolytopes
      Game.equilibriumEncard (fun G => (G.rowHPolyhedron.stableSetBound : ℕ∞))

/-- Calibration, [ITvS25], Corollary 1 (Disjoint-clique bound): for a non-degenerate bimatrix game
with best-response polytopes `P` and `Q`, if the graph of `P` has `V` vertices and `k` pairwise
disjoint cliques of sizes `c₁, ..., c_k`, then every clique contains at most two equilibrium
vertices, the game has at most `V - ∑_{r=1}^k (c_r - 2)` equilibria, and this bound is at least as
large as the stable-set bound. -/
def Stmt_disjointCliqueBound : Prop :=
  LoopGT.Witness family Game.HasBestResponsePolytopes ∧
    LoopGT.Holds family Game.HasBestResponsePolytopes fun G =>
      ∀ (V k : ℕ) (C : Fin k → Finset G.MixedRow),
        G.rowHPolyhedron.vertices.encard = (V : ℕ∞) →
        (∀ r, G.rowHPolyhedron.IsClique (C r)) →
        Pairwise (fun r s => Disjoint (C r) (C s)) →
          (∀ r, {x | x ∈ C r ∧ G.IsRowEquilibriumVertex x}.encard ≤ 2) ∧
          G.equilibriumEncard ≤ ((V - ∑ r, ((C r).card - 2) : ℕ) : ℕ∞) ∧
          G.rowHPolyhedron.stableSetBound ≤ V - ∑ r, ((C r).card - 2)

/-- Extra hypotheses of [ITvS25], Theorem 4: `m ≥ 2`, strictly positive payoff matrices `A` and
`B`, and bounded best-response polytopes `P` and `Q`. -/
def FacetBoundCond (G : Game) : Prop :=
  2 ≤ G.numRows ∧ G.HasPositivePayoffs ∧ G.HasBestResponsePolytopes

/-- Calibration, [ITvS25], Theorem 4 (Facet-stable-set bound): for a non-degenerate `m × n`
bimatrix game with `m ≥ 2`, positive payoff matrices, and best-response polytopes `P` and `Q`, and
for any facet `F` with label `l` of `P`, the equilibrium vertices in the graph `G_F` of `F` are
contained in two disjoint stable sets in `G_F` of equal size. -/
def Stmt_facetStableSetBound : Prop :=
  LoopGT.Witness family FacetBoundCond ∧
    LoopGT.Holds family FacetBoundCond fun G =>
      ∀ l : G.Label,
        G.rowHPolyhedron.IsFacet (G.rowLabelFace l) →
          ∃ S₁ S₂ : Finset G.MixedRow,
            G.rowHPolyhedron.IsStableSetOn (G.rowLabelFace l) S₁ ∧
            G.rowHPolyhedron.IsStableSetOn (G.rowLabelFace l) S₂ ∧
            Disjoint S₁ S₂ ∧
            S₁.card = S₂.card ∧
            ∀ x, G.IsRowEquilibriumVertex x → x ∈ G.rowLabelFace l → x ∈ S₁ ∪ S₂

end LoopGT.BimatrixEquilibria
