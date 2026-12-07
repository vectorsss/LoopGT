module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Calibration of the challenge `max_cost_series_parallel_symmetric`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

Three facts about `IsSeriesParallelPaths E F` decide that a concrete family is not
series-parallel (`not_isSeriesParallelPaths`): `F` is nonempty and its paths are nonempty subsets
of `E` (`sp_basic`), and at the top step `E` is a single edge, or a set `T ⊆ E` cuts every path
into two nonempty parts and `F` holds every path made of the part in `T` of one path and the part
outside `T` of another (series), or a nonempty proper subfamily of `F` meets no other path of `F`
(parallel) (`sp_split`).

The latencies of the games with two players have natural coefficients, so a player's cost is
the natural number `natCost` (`cost_eq_natCost`), and their equilibria and costs are decided on
natural numbers over their finitely many profiles. The games `twoPairsN m` are treated by hand:
the facilities `0` and `2` cost `2(m + 1)` whatever their load, and the facilities `1` and `3`
cost their load, which is `2(m + 1)` when every player uses them.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration

open LoopGT.AffineCongestion

/-! ### Series-parallel path families -/

section Paths

variable {α : Type} [DecidableEq α]

/-- A series-parallel path family is nonempty, and its paths are nonempty subsets of the edge
set. -/
theorem sp_basic {E : Finset α} {F : Finset (Finset α)}
    (h : IsSeriesParallelPaths E F) : F.Nonempty ∧ ∀ p ∈ F, p.Nonempty ∧ p ⊆ E := by
  induction h with
  | edge e =>
    refine ⟨Finset.singleton_nonempty _, fun p hp => ?_⟩
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨Finset.singleton_nonempty _, le_rfl⟩
  | series _ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.image₂ ih₂.1, fun p hp => ?_⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_image₂.1 hp
    exact ⟨(ih₁.2 p₁ hp₁).1.mono Finset.subset_union_left,
      Finset.union_subset_union (ih₁.2 p₁ hp₁).2 (ih₂.2 p₂ hp₂).2⟩
  | parallel _ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.mono Finset.subset_union_left, fun p hp => ?_⟩
    rcases Finset.mem_union.1 hp with hp | hp
    · exact ⟨(ih₁.2 p hp).1, (ih₁.2 p hp).2.trans Finset.subset_union_left⟩
    · exact ⟨(ih₂.2 p hp).1, (ih₂.2 p hp).2.trans Finset.subset_union_right⟩

/-- A path of a series-parallel path family is a nonempty subset of the edge set. -/
theorem sp_mem {E : Finset α} {F : Finset (Finset α)} (h : IsSeriesParallelPaths E F)
    {p : Finset α} (hp : p ∈ F) : p.Nonempty ∧ p ⊆ E :=
  (sp_basic h).2 p hp

/-- The part in `E₁` of a path `p₁ ∪ p₂` of a series composition is `p₁`. -/
theorem union_inter_left {E₁ E₂ p₁ p₂ : Finset α} (hd : Disjoint E₁ E₂) (h₁ : p₁ ⊆ E₁)
    (h₂ : p₂ ⊆ E₂) : (p₁ ∪ p₂) ∩ E₁ = p₁ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxE⟩
    · exact hx
    · exact absurd (h₂ hx) (Finset.disjoint_left.1 hd hxE)
  · intro hx
    exact ⟨Or.inl hx, h₁ hx⟩

/-- The part outside `E₁` of a path `p₁ ∪ p₂` of a series composition is `p₂`. -/
theorem union_sdiff_left {E₁ E₂ p₁ p₂ : Finset α} (hd : Disjoint E₁ E₂) (h₁ : p₁ ⊆ E₁)
    (h₂ : p₂ ⊆ E₂) : (p₁ ∪ p₂) \ E₁ = p₂ := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxE⟩
    · exact absurd (h₁ hx) hxE
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun hxE => Finset.disjoint_left.1 hd hxE (h₂ hx)⟩

/-- The top step of a series-parallel path family: a single edge, a series composition, seen
through the cut `T` of every path, or a parallel composition, seen through the subfamily `S`
of the paths of one side. -/
theorem sp_split {E : Finset α} {F : Finset (Finset α)}
    (h : IsSeriesParallelPaths E F) :
    (∃ e, E = {e}) ∨
      (∃ T ∈ E.powerset, (∀ p ∈ F, (p ∩ T).Nonempty ∧ (p \ T).Nonempty) ∧
        ∀ p ∈ F, ∀ q ∈ F, p ∩ T ∪ q \ T ∈ F) ∨
      (∃ S ∈ F.powerset, S.Nonempty ∧ S ≠ F ∧ ∀ p ∈ S, ∀ q ∈ F, q ∉ S → Disjoint p q) := by
  cases h with
  | edge e => exact Or.inl ⟨e, rfl⟩
  | @series E₁ E₂ F₁ F₂ h₁ h₂ hd =>
    refine Or.inr (Or.inl ⟨E₁, Finset.mem_powerset.2 Finset.subset_union_left, ?_, ?_⟩)
    · intro p hp
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_image₂.1 hp
      rw [union_inter_left hd (sp_mem h₁ hp₁).2 (sp_mem h₂ hp₂).2,
        union_sdiff_left hd (sp_mem h₁ hp₁).2 (sp_mem h₂ hp₂).2]
      exact ⟨(sp_mem h₁ hp₁).1, (sp_mem h₂ hp₂).1⟩
    · intro p hp q hq
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_image₂.1 hp
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Finset.mem_image₂.1 hq
      rw [union_inter_left hd (sp_mem h₁ hp₁).2 (sp_mem h₂ hp₂).2,
        union_sdiff_left hd (sp_mem h₁ hq₁).2 (sp_mem h₂ hq₂).2]
      exact Finset.mem_image₂_of_mem hp₁ hq₂
  | @parallel E₁ E₂ F₁ F₂ h₁ h₂ hd =>
    refine Or.inr (Or.inr ⟨F₁, Finset.mem_powerset.2 Finset.subset_union_left,
      (sp_basic h₁).1, ?_, ?_⟩)
    · intro heq
      obtain ⟨q, hq⟩ := (sp_basic h₂).1
      have hq₁ : q ∈ F₁ := heq ▸ Finset.mem_union_right _ hq
      obtain ⟨x, hx⟩ := (sp_mem h₂ hq).1
      exact Finset.disjoint_left.1 hd ((sp_mem h₁ hq₁).2 hx) ((sp_mem h₂ hq).2 hx)
    · intro p hp q hq hqS
      have hq₂ : q ∈ F₂ := (Finset.mem_union.1 hq).resolve_left hqS
      exact hd.mono (sp_mem h₁ hp).2 (sp_mem h₂ hq₂).2

end Paths

/-- A family of paths on all of `Fin n`, `n ≠ 1`, is not series-parallel if no cut `T` makes it
a series composition and no subfamily `S` makes it a parallel composition. -/
theorem not_isSeriesParallelPaths {n : ℕ} (F : Finset (Finset (Fin n))) (hn : n ≠ 1)
    (hT : ¬ ∃ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∀ p ∈ F, (p ∩ T).Nonempty ∧ (p \ T).Nonempty) ∧ ∀ p ∈ F, ∀ q ∈ F, p ∩ T ∪ q \ T ∈ F)
    (hS : ¬ ∃ S ∈ F.powerset, S.Nonempty ∧ S ≠ F ∧ ∀ p ∈ S, ∀ q ∈ F, q ∉ S → Disjoint p q) :
    ¬ IsSeriesParallelPaths Finset.univ F := by
  intro h
  rcases (sp_split h) with ⟨e, he⟩ | hT' | hS'
  · have := congrArg Finset.card he
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at this
    exact hn this
  · exact hT hT'
  · exact hS hS'

/-- The two parallel edges `0 ‖ 1` on `Fin 2`. -/
theorem twoEdges_sp : IsSeriesParallelPaths (Finset.univ : Finset (Fin 2)) {{0}, {1}} := by
  have h := IsSeriesParallelPaths.parallel (.edge (0 : Fin 2)) (.edge 1) (by decide)
  convert h using 1 <;> decide

/-- The network `(0 ‖ 1) ∘ (2 ‖ 3)` on `Fin 4`, whose paths are `squarePaths`. -/
theorem squarePaths_sp : IsSeriesParallelPaths (Finset.univ : Finset (Fin 4)) squarePaths := by
  have h := IsSeriesParallelPaths.series
    (IsSeriesParallelPaths.parallel (.edge (0 : Fin 4)) (.edge 1) (by decide))
    (IsSeriesParallelPaths.parallel (.edge 2) (.edge 3) (by decide)) (by decide)
  convert h using 1 <;> decide

theorem mem_squarePaths_02 : ({0, 2} : Finset (Fin 4)) ∈ squarePaths := by decide

theorem mem_squarePaths_03 : ({0, 3} : Finset (Fin 4)) ∈ squarePaths := by decide

theorem mem_squarePaths_12 : ({1, 2} : Finset (Fin 4)) ∈ squarePaths := by decide

theorem mem_squarePaths_13 : ({1, 3} : Finset (Fin 4)) ∈ squarePaths := by decide

/-! ### General facts on `maxExceeds` -/

/-- `maxExceeds G r` gets weaker as `r` decreases on valid games. -/
theorem maxExceeds_anti {G : Game} (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : maxExceeds G r) : maxExceeds G r' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  exact ⟨A, hA, P, hP, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (G.maxCost_nonneg hG P)) hlt⟩

/-- An equilibrium `A` and a profile `P` with `Max(A) = a`, `Max(P) = b`, `0 < b` and
`t * b < a` show `maxExceeds G t`. -/
theorem maxExceeds_of_eq {G : Game} {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) {a b t : ℝ} (ha : G.maxCost A = a) (hb : G.maxCost P = b)
    (h : t * b < a) : maxExceeds G t :=
  ⟨A, hA, P, hP, by rw [ha, hb]; exact h⟩

/-- In a valid game with one player, `maxExceeds G t` gives `t < 1`: the equilibrium's cost is
at most the cost of the profile `P`, which the player may switch to. -/
theorem lt_one_of_maxExceeds {G : Game} (hG : G.Valid) (hN : G.numPlayers = 1) {t : ℝ}
    (h : maxExceeds G t) : t < 1 := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  have hsub : ∀ i j : Fin G.numPlayers, i = j := fun i j =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have hle : G.maxCost A ≤ G.maxCost P := G.maxCost_le hG fun i => by
    have h1 := hA.2 i (P i) (hP i)
    have h2 : G.deviate A i (P i) = P := by
      funext j
      rw [hsub j i]
      simp [Game.deviate]
    rw [h2] at h1
    exact h1.trans (G.cost_le_maxCost P i)
  have h0 := G.maxCost_nonneg hG P
  by_contra ht
  nlinarith [not_lt.1 ht]

/-- If every player costs `c` at `X`, then `Max(X) = c`. -/
theorem maxCost_eq_of_forall {G : Game} (hG : G.Valid) {X : G.Profile} {c : ℝ}
    (h : ∀ i, G.cost X i = c) : G.maxCost X = c := by
  refine le_antisymm (G.maxCost_le hG fun i => (h i).le) ?_
  rw [← h ⟨0, hG.numPlayers_pos⟩]
  exact G.cost_le_maxCost X _

/-! ### Natural costs -/

/-- A player's cost for natural latency coefficients `a` and `b`. -/
def natCost (G : Game) (a b : Fin G.numFacilities → ℕ) (A : G.Profile) (i : Fin G.numPlayers) :
    ℕ :=
  ∑ e ∈ A i, (a e * G.load A e + b e)

section NatCost

variable {G : Game} {a b : Fin G.numFacilities → ℕ}

theorem cost_eq_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    (A : G.Profile) (i : Fin G.numPlayers) : G.cost A i = natCost G a b A i := by
  simp [Game.cost, Game.latency, natCost, ha, hb]

theorem sumCost_eq_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    (A : G.Profile) : G.sumCost A = ((∑ i, natCost G a b A i : ℕ) : ℝ) := by
  simp only [Game.sumCost, cost_eq_natCost ha hb, Nat.cast_sum]

theorem isPureNash_of_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    {A : G.Profile} (hA : G.IsProfile A)
    (h : ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i) :
    G.IsPureNash A := by
  refine ⟨hA, fun i S hS => ?_⟩
  rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb]
  exact_mod_cast h i S hS

theorem natCost_le_of_isPureNash (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    {A : G.Profile} (hA : G.IsPureNash A) :
    ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i := by
  intro i S hS
  have := hA.2 i S hS
  rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb] at this
  exact_mod_cast this

/-- If every player's `natCost` is at most `c` and player `i₀`'s is `c`, then `Max = c`. -/
theorem maxCost_eq_of_natCost (hG : G.Valid) (ha : ∀ e, G.slope e = a e)
    (hb : ∀ e, G.intercept e = b e) {A : G.Profile} {c : ℕ}
    (h : ∀ i, natCost G a b A i ≤ c) (i₀ : Fin G.numPlayers) (h₀ : natCost G a b A i₀ = c) :
    G.maxCost A = c := by
  refine le_antisymm (G.maxCost_le hG fun i => ?_) ?_
  · rw [cost_eq_natCost ha hb]
    exact_mod_cast h i
  · have := G.cost_le_maxCost A i₀
    rw [cost_eq_natCost ha hb, h₀] at this
    exact this

/-- `Max` is at least each player's `natCost`. -/
theorem natCost_le_maxCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    (A : G.Profile) (i : Fin G.numPlayers) : (natCost G a b A i : ℝ) ≤ G.maxCost A := by
  rw [← cost_eq_natCost ha hb]
  exact G.cost_le_maxCost A i

end NatCost

/-! ### `twoLink` -/

/-- The slopes of `twoLink`. -/
def twoLinkSlope (e : Fin 2) : ℕ := if e = 0 then 1 else 0

/-- The intercepts of `twoLink`. -/
def twoLinkIntercept (e : Fin 2) : ℕ := if e = 0 then 0 else 2

theorem twoLink_slope (e : Fin 2) : twoLink.slope e = twoLinkSlope e := by
  fin_cases e <;> simp [twoLinkSlope]

theorem twoLink_intercept (e : Fin 2) : twoLink.intercept e = twoLinkIntercept e := by
  fin_cases e <;> simp [twoLinkIntercept]

theorem twoLink_valid : twoLink.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, show {0} ∈ ({{0}, {1}} : Finset (Finset (Fin 2))) by decide⟩
  slope_nonneg e := by rw [twoLink_slope]; positivity
  intercept_nonneg e := by rw [twoLink_intercept]; positivity

theorem twoLink_sp : IsSeriesParallelNetworkGame twoLink :=
  ⟨{{0}, {1}}, twoEdges_sp, fun _ => rfl⟩

theorem twoLink_eta (X : twoLink.Profile) : ![X 0, X 1] = X := by
  funext i
  fin_cases i <;> rfl

/-- The natural cost of a player of `twoLink`. -/
abbrev twoLinkCost (X : twoLink.Profile) (i : Fin 2) : ℕ :=
  natCost twoLink twoLinkSlope twoLinkIntercept X i

theorem twoLink_cost (X : twoLink.Profile) (i : Fin 2) :
    twoLink.cost X i = twoLinkCost X i :=
  cost_eq_natCost twoLink_slope twoLink_intercept X i

theorem twoLink_sumCost (X : twoLink.Profile) :
    twoLink.sumCost X = ((∑ i, twoLinkCost X i : ℕ) : ℝ) :=
  sumCost_eq_natCost twoLink_slope twoLink_intercept X

/-- A property of the four profiles of `twoLink` holds of every profile. -/
theorem twoLink_forall {Q : twoLink.Profile → Prop}
    (h : ∀ a ∈ twoLink.strategies 0, ∀ b ∈ twoLink.strategies 1, Q ![a, b])
    {X : twoLink.Profile} (hX : twoLink.IsProfile X) : Q X := by
  have := h _ (hX 0) _ (hX 1)
  rwa [twoLink_eta] at this

theorem twoLinkSame_isPureNash : twoLink.IsPureNash twoLinkSame :=
  isPureNash_of_natCost twoLink_slope twoLink_intercept (by unfold Game.IsProfile; decide)
    (by decide)

theorem twoLinkSplit_isProfile : twoLink.IsProfile twoLinkSplit := by
  unfold Game.IsProfile; decide

theorem twoLinkSame_sumCost : twoLink.sumCost twoLinkSame = 4 := by
  rw [twoLink_sumCost]
  have h : (∑ i, twoLinkCost twoLinkSame i) = 4 := by decide
  rw [h]
  norm_num

theorem twoLinkSplit_sumCost : twoLink.sumCost twoLinkSplit = 3 := by
  rw [twoLink_sumCost]
  have h : (∑ i, twoLinkCost twoLinkSplit i) = 3 := by decide
  rw [h]
  norm_num

/-- `twoLink` exceeds `1` for the sum, through `twoLinkSame` and `twoLinkSplit`. -/
theorem twoLink_sumExceeds_one : sumExceeds twoLink 1 :=
  ⟨twoLinkSame, twoLinkSame_isPureNash, twoLinkSplit, twoLinkSplit_isProfile, by
    rw [twoLinkSame_sumCost, twoLinkSplit_sumCost]; norm_num⟩

/-- Every profile of `twoLink` has `Max = 2`, so `twoLink` does not exceed `1` for the maximum. -/
theorem twoLink_not_maxExceeds : ¬ maxExceeds twoLink 1 := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have key : ∀ X : twoLink.Profile, twoLink.IsProfile X →
      (∀ i, twoLinkCost X i ≤ 2) ∧ ∃ i, 2 ≤ twoLinkCost X i :=
    fun X hX => twoLink_forall (Q := fun X => (∀ i, twoLinkCost X i ≤ 2) ∧
      ∃ i, 2 ≤ twoLinkCost X i) (by decide) hX
  have hA2 : twoLink.maxCost A ≤ 2 := twoLink.maxCost_le twoLink_valid fun i => by
    rw [twoLink_cost]
    exact_mod_cast (key A hA.1).1 i
  obtain ⟨i, hi⟩ := (key P hP).2
  have hP2 : (2 : ℝ) ≤ twoLink.maxCost P := by
    refine le_trans ?_ (twoLink.cost_le_maxCost P i)
    rw [twoLink_cost]
    exact_mod_cast hi
  linarith

/-! ### The games on `(0 ‖ 1) ∘ (2 ‖ 3)` with two players -/

/-- The natural slopes of `twoPairs`. -/
def twoPairsSlope : Fin 4 → ℕ := ![0, 1, 0, 1]

/-- The natural intercepts of `twoPairs` and of `twoPairsSteep`. -/
def twoPairsIntercept : Fin 4 → ℕ := ![2, 0, 2, 0]

/-- The natural slopes of `twoPairsSteep`. -/
def steepSlope : Fin 4 → ℕ := ![1, 2, 1, 2]

theorem twoPairs_slope (e : Fin 4) : twoPairs.slope e = twoPairsSlope e := by
  fin_cases e <;> simp [twoPairsSlope]

theorem twoPairs_intercept (e : Fin 4) : twoPairs.intercept e = twoPairsIntercept e := by
  fin_cases e <;> simp [twoPairsIntercept]

theorem steep_slope (e : Fin 4) : twoPairsSteep.slope e = steepSlope e := by
  fin_cases e <;> simp [steepSlope]

theorem steep_intercept (e : Fin 4) : twoPairsSteep.intercept e = twoPairsIntercept e := by
  fin_cases e <;> simp [twoPairsIntercept]

theorem twoPairs_valid : twoPairs.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 2}, mem_squarePaths_02⟩
  slope_nonneg e := by rw [twoPairs_slope]; positivity
  intercept_nonneg e := by rw [twoPairs_intercept]; positivity

theorem twoPairsSteep_valid : twoPairsSteep.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 2}, mem_squarePaths_02⟩
  slope_nonneg e := by rw [steep_slope]; positivity
  intercept_nonneg e := by rw [steep_intercept]; positivity

theorem twoPairs_sp : IsSeriesParallelNetworkGame twoPairs :=
  ⟨squarePaths, squarePaths_sp, fun _ => rfl⟩

theorem twoPairsSteep_sp : IsSeriesParallelNetworkGame twoPairsSteep :=
  ⟨squarePaths, squarePaths_sp, fun _ => rfl⟩

/-- The natural cost of a player of `twoPairs`. -/
abbrev twoPairsCost (X : twoPairs.Profile) (i : Fin 2) : ℕ :=
  natCost twoPairs twoPairsSlope twoPairsIntercept X i

/-- The natural cost of a player of `twoPairsSteep`. -/
abbrev steepCost (X : twoPairsSteep.Profile) (i : Fin 2) : ℕ :=
  natCost twoPairsSteep steepSlope twoPairsIntercept X i

theorem twoPairs_eta (X : twoPairs.Profile) : ![X 0, X 1] = X := by
  funext i
  fin_cases i <;> rfl

theorem steep_eta (X : twoPairsSteep.Profile) : ![X 0, X 1] = X := by
  funext i
  fin_cases i <;> rfl

/-- A property of the sixteen profiles of `twoPairs` holds of every profile. -/
theorem twoPairs_forall {Q : twoPairs.Profile → Prop}
    (h : ∀ a ∈ squarePaths, ∀ b ∈ squarePaths, Q ![a, b])
    {X : twoPairs.Profile} (hX : twoPairs.IsProfile X) : Q X := by
  have := h _ (hX 0) _ (hX 1)
  rwa [twoPairs_eta] at this

/-- A property of the sixteen profiles of `twoPairsSteep` holds of every profile. -/
theorem steep_forall {Q : twoPairsSteep.Profile → Prop}
    (h : ∀ a ∈ squarePaths, ∀ b ∈ squarePaths, Q ![a, b])
    {X : twoPairsSteep.Profile} (hX : twoPairsSteep.IsProfile X) : Q X := by
  have := h _ (hX 0) _ (hX 1)
  rwa [steep_eta] at this

theorem twoPairsA_isPureNash : twoPairs.IsPureNash twoPairsA :=
  isPureNash_of_natCost twoPairs_slope twoPairs_intercept (by unfold Game.IsProfile; decide)
    (by decide)

theorem twoPairsB_isPureNash : twoPairs.IsPureNash twoPairsB :=
  isPureNash_of_natCost twoPairs_slope twoPairs_intercept (by unfold Game.IsProfile; decide)
    (by decide)

theorem twoPairsO_isProfile : twoPairs.IsProfile twoPairsO := by
  unfold Game.IsProfile; decide

theorem twoPairsA_maxCost : twoPairs.maxCost twoPairsA = 4 := by
  have := maxCost_eq_of_natCost twoPairs_valid twoPairs_slope twoPairs_intercept
    (A := twoPairsA) (c := 4) (by decide) 0 (by decide)
  rw [this]
  norm_num

theorem twoPairsO_maxCost : twoPairs.maxCost twoPairsO = 3 := by
  have := maxCost_eq_of_natCost twoPairs_valid twoPairs_slope twoPairs_intercept
    (A := twoPairsO) (c := 3) (by decide) 0 (by decide)
  rw [this]
  norm_num

theorem twoPairsB_maxCost : twoPairs.maxCost twoPairsB = 3 := by
  have := maxCost_eq_of_natCost twoPairs_valid twoPairs_slope twoPairs_intercept
    (A := twoPairsB) (c := 3) (by decide) 0 (by decide)
  rw [this]
  norm_num

/-- `twoPairs` exceeds every `r < 4/3`, through `twoPairsA` and `twoPairsO`. -/
theorem twoPairs_maxExceeds {r : ℝ} (hr : r < 4 / 3) : maxExceeds twoPairs r :=
  maxExceeds_of_eq twoPairsA_isPureNash twoPairsO_isProfile twoPairsA_maxCost twoPairsO_maxCost
    (by linarith)

/-- Every profile of `twoPairs` has `Max ≥ 3`. -/
theorem three_le_twoPairs_maxCost {Q : twoPairs.Profile} (hQ : twoPairs.IsProfile Q) :
    3 ≤ twoPairs.maxCost Q := by
  have key : ∀ X : twoPairs.Profile, twoPairs.IsProfile X → ∃ i, 3 ≤ twoPairsCost X i :=
    fun X hX => twoPairs_forall (Q := fun X => ∃ i, 3 ≤ twoPairsCost X i) (by decide) hX
  obtain ⟨i, hi⟩ := key Q hQ
  refine le_trans ?_ (natCost_le_maxCost twoPairs_slope twoPairs_intercept Q i)
  exact_mod_cast hi

theorem steepA_isPureNash : twoPairsSteep.IsPureNash steepA :=
  isPureNash_of_natCost steep_slope steep_intercept (by unfold Game.IsProfile; decide)
    (by decide)

theorem steepB_isProfile : twoPairsSteep.IsProfile steepB := by
  unfold Game.IsProfile; decide

theorem steepA_maxCost : twoPairsSteep.maxCost steepA = 6 := by
  have := maxCost_eq_of_natCost twoPairsSteep_valid steep_slope steep_intercept
    (A := steepA) (c := 6) (by decide) 0 (by decide)
  rw [this]
  norm_num

theorem steepB_maxCost : twoPairsSteep.maxCost steepB = 5 := by
  have := maxCost_eq_of_natCost twoPairsSteep_valid steep_slope steep_intercept
    (A := steepB) (c := 5) (by decide) 0 (by decide)
  rw [this]
  norm_num

theorem steep_maxExceeds_one : maxExceeds twoPairsSteep 1 :=
  maxExceeds_of_eq steepA_isPureNash steepB_isProfile steepA_maxCost steepB_maxCost
    (by norm_num)

/-- Every pure Nash equilibrium of `twoPairsSteep` has `Sum ≤ 10` and every profile `Sum ≥ 10`,
so `twoPairsSteep` does not exceed `1` for the sum. -/
theorem steep_not_sumExceeds_one : ¬ sumExceeds twoPairsSteep 1 := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have key : ∀ X : twoPairsSteep.Profile, twoPairsSteep.IsProfile X →
      ((∀ i, ∀ S ∈ squarePaths, steepCost X i ≤ steepCost (twoPairsSteep.deviate X i S) i) →
        (∑ i, steepCost X i) ≤ 10) ∧ 10 ≤ (∑ i, steepCost X i) :=
    fun X hX => steep_forall (Q := fun X =>
      ((∀ i, ∀ S ∈ squarePaths, steepCost X i ≤ steepCost (twoPairsSteep.deviate X i S) i) →
        (∑ i, steepCost X i) ≤ 10) ∧ 10 ≤ (∑ i, steepCost X i)) (by decide) hX
  have hA10 := (key A hA.1).1 (natCost_le_of_isPureNash steep_slope steep_intercept hA)
  have hP10 := (key P hP).2
  rw [sumCost_eq_natCost steep_slope steep_intercept,
    sumCost_eq_natCost steep_slope steep_intercept] at hlt
  have h1 : ((∑ i, steepCost A i : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hA10
  have h2 : (10 : ℝ) ≤ ((∑ i, steepCost P i : ℕ) : ℝ) := by exact_mod_cast hP10
  linarith

/-! ### `twoPairsN m` -/

section TwoPairsN

variable {m : ℕ}

theorem twoPairsN_valid (m : ℕ) : (twoPairsN m).Valid where
  numPlayers_pos := by simp
  strategies_nonempty _ := ⟨{0, 2}, mem_squarePaths_02⟩
  slope_nonneg e := by fin_cases e <;> simp
  intercept_nonneg e := by fin_cases e <;> simp <;> positivity

theorem twoPairsN_sp (m : ℕ) : IsSeriesParallelNetworkGame (twoPairsN m) :=
  ⟨squarePaths, squarePaths_sp, fun _ => rfl⟩

/-- The facilities `0` and `2` of `twoPairsN m` cost `2(m + 1)` whatever their load. -/
theorem twoPairsN_latency_const (e : Fin 4) (he : e = 0 ∨ e = 2) (k : ℕ) :
    (twoPairsN m).latency e k = 2 * ((m : ℝ) + 1) := by
  rcases he with rfl | rfl <;> simp [Game.latency]

/-- The facilities `1` and `3` of `twoPairsN m` cost their load. -/
theorem twoPairsN_latency_id (e : Fin 4) (he : e = 1 ∨ e = 3) (k : ℕ) :
    (twoPairsN m).latency e k = k := by
  rcases he with rfl | rfl <;> simp [Game.latency]

/-- A facility that every player uses has the load `2(m + 1)`. -/
theorem twoPairsN_load_full (X : (twoPairsN m).Profile) (e : Fin 4) (h : ∀ j, e ∈ X j) :
    (twoPairsN m).load X e = 2 * (m + 1) := by
  unfold Game.load
  rw [Finset.filter_true_of_mem fun j _ => h j, Finset.card_univ, Fintype.card_fin]

/-- A player whose facilities `1` and `3` are used by every player pays `2(m + 1)` on each of its
facilities. -/
theorem twoPairsN_cost_of_full (X : (twoPairsN m).Profile) (i : Fin (2 * (m + 1)))
    (h : ∀ e ∈ X i, (e = 1 ∨ e = 3) → ∀ j, e ∈ X j) :
    (twoPairsN m).cost X i = (X i).card * (2 * ((m : ℝ) + 1)) := by
  unfold Game.cost
  rw [Finset.sum_congr rfl (g := fun _ => 2 * ((m : ℝ) + 1)), Finset.sum_const, nsmul_eq_mul]
  intro e he
  have hcases : (e = 0 ∨ e = 2) ∨ (e = 1 ∨ e = 3) := by
    fin_cases e <;> simp
  rcases hcases with h02 | h13
  · exact twoPairsN_latency_const e h02 _
  · rw [twoPairsN_latency_id e h13, twoPairsN_load_full X e (h e he h13)]
    push_cast
    ring

theorem squarePaths_card : ∀ S ∈ squarePaths, S.card = 2 := by decide

theorem twoPairsNA_cost (i : Fin (2 * (m + 1))) :
    (twoPairsN m).cost (twoPairsNA m) i = 4 * ((m : ℝ) + 1) := by
  rw [twoPairsN_cost_of_full _ i fun e he _ j => he]
  have h2 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
  have : ((twoPairsNA m i).card : ℝ) = 2 := by exact_mod_cast h2
  rw [this]
  ring

theorem twoPairsNA_isPureNash (m : ℕ) : (twoPairsN m).IsPureNash (twoPairsNA m) := by
  refine ⟨fun _ => mem_squarePaths_13, fun i S hS => ?_⟩
  have hS' : S ∈ squarePaths := hS
  rw [twoPairsNA_cost]
  have hdi : (twoPairsN m).deviate (twoPairsNA m) i S i = S := Function.update_self _ _ _
  rw [twoPairsN_cost_of_full _ i, hdi, squarePaths_card S hS']
  · push_cast
    ring_nf
    exact le_rfl
  · intro e he h13 j
    rw [hdi] at he
    by_cases hj : j = i
    · subst hj
      rw [hdi]
      exact he
    · simp only [Game.deviate, Function.update_of_ne hj]
      show e ∈ ({1, 3} : Finset (Fin 4))
      rcases h13 with rfl | rfl <;> simp

theorem twoPairsNA_maxCost (m : ℕ) :
    (twoPairsN m).maxCost (twoPairsNA m) = 4 * ((m : ℝ) + 1) :=
  maxCost_eq_of_forall (twoPairsN_valid m) twoPairsNA_cost

theorem twoPairsNB_isProfile (m : ℕ) : (twoPairsN m).IsProfile (twoPairsNB m) := by
  intro i
  show twoPairsNB m i ∈ squarePaths
  unfold twoPairsNB
  split_ifs
  · exact mem_squarePaths_03
  · exact mem_squarePaths_12

/-- The facility `3` of `twoPairsNB m` carries the first `m + 1` players. -/
theorem twoPairsNB_load_three (m : ℕ) : (twoPairsN m).load (twoPairsNB m) 3 = m + 1 := by
  unfold Game.load
  have : (Finset.univ.filter fun i : Fin (2 * (m + 1)) => (3 : Fin 4) ∈ twoPairsNB m i) =
      Finset.univ.filter fun i : Fin (2 * (m + 1)) => (i : ℕ) < m + 1 := by
    apply Finset.filter_congr
    intro i _
    unfold twoPairsNB
    split_ifs with h <;> simp [h]
  rw [this, Fin.card_filter_val_lt]
  omega

/-- The facility `1` of `twoPairsNB m` carries the last `m + 1` players. -/
theorem twoPairsNB_load_one (m : ℕ) : (twoPairsN m).load (twoPairsNB m) 1 = m + 1 := by
  unfold Game.load
  have : (Finset.univ.filter fun i : Fin (2 * (m + 1)) => (1 : Fin 4) ∈ twoPairsNB m i) =
      Finset.univ.filter fun i : Fin (2 * (m + 1)) => ¬ (i : ℕ) < m + 1 := by
    apply Finset.filter_congr
    intro i _
    unfold twoPairsNB
    split_ifs with h <;> simp [h]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * (m + 1))))) (fun i : Fin (2 * (m + 1)) => (i : ℕ) < m + 1)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hsum
  rw [this]
  omega

theorem twoPairsNB_cost (i : Fin (2 * (m + 1))) :
    (twoPairsN m).cost (twoPairsNB m) i = 3 * ((m : ℝ) + 1) := by
  unfold Game.cost
  by_cases h : (i : ℕ) < m + 1
  · have hi : twoPairsNB m i = {0, 3} := ite_eq_left_iff.2 fun h' => absurd h h'
    rw [hi, Finset.sum_pair (show (0 : Fin 4) ≠ 3 by decide),
      twoPairsN_latency_const 0 (Or.inl rfl),
      twoPairsN_latency_id 3 (Or.inr rfl), twoPairsNB_load_three]
    push_cast
    ring
  · have hi : twoPairsNB m i = {1, 2} := ite_eq_right_iff.2 fun h' => absurd h' h
    rw [hi, Finset.sum_pair (show (1 : Fin 4) ≠ 2 by decide),
      twoPairsN_latency_const 2 (Or.inr rfl),
      twoPairsN_latency_id 1 (Or.inl rfl), twoPairsNB_load_one]
    push_cast
    ring

theorem twoPairsNB_maxCost (m : ℕ) :
    (twoPairsN m).maxCost (twoPairsNB m) = 3 * ((m : ℝ) + 1) :=
  maxCost_eq_of_forall (twoPairsN_valid m) twoPairsNB_cost

/-- `twoPairsN m` exceeds every `r < 4/3`, through `twoPairsNA m` and `twoPairsNB m`. -/
theorem twoPairsN_maxExceeds (m : ℕ) {r : ℝ} (hr : r < 4 / 3) : maxExceeds (twoPairsN m) r := by
  refine maxExceeds_of_eq (twoPairsNA_isPureNash m) (twoPairsNB_isProfile m)
    (twoPairsNA_maxCost m) (twoPairsNB_maxCost m) ?_
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  nlinarith

end TwoPairsN

/-! ### The other games -/

theorem subPaths_valid : subPaths.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0, 2}, show {0, 2} ∈ ({{0, 2}, {0, 3}, {1, 2}} : Finset (Finset (Fin 4))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem triangle_valid : triangle.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0, 1}, show {0, 1} ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem asymmetric_valid : asymmetric.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> exact ⟨{0}, by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-! ### The targets -/

theorem lowerMonotone : Stmt_lowerMonotone := fun _ hG _ _ hr h => maxExceeds_anti hG hr h

theorem upperMonotone : Stmt_upperMonotone := fun _ hG _ _ hr h => maxExceeds_anti hG hr h

theorem upperFloor : Stmt_upperFloor := by
  rintro c hc ⟨M, -, -, hnever⟩
  exact hnever (twoPairsN M) (twoPairsN_valid M) ⟨twoPairsN_sp M, by simp; omega⟩
    (twoPairsN_maxExceeds M hc)

theorem knownSeriesCopies : Stmt_knownSeriesCopies := by
  refine ⟨twoLink_valid, twoLink_sp, twoLinkSame_isPureNash, twoLinkSame_sumCost,
    twoLinkSplit_isProfile, twoLinkSplit_sumCost, twoPairs_valid, twoPairs_sp,
    twoPairsA_isPureNash, ?_, twoPairsO_isProfile, ?_, fun _ hr => twoPairs_maxExceeds hr⟩
  · rw [twoPairsA_maxCost, twoLinkSame_sumCost]
  · rw [twoPairsO_maxCost, twoLinkSplit_sumCost]

theorem maxNotSum : Stmt_maxNotSum :=
  ⟨twoPairsSteep_valid, twoPairsSteep_sp, steepA_isPureNash, steepA_maxCost, steepB_isProfile,
    steepB_maxCost, steep_maxExceeds_one, steep_not_sumExceeds_one, twoLink_valid, twoLink_sp,
    twoLink_sumExceeds_one, twoLink_not_maxExceeds⟩

theorem notTooNarrow : Stmt_notTooNarrow :=
  ⟨twoPairs_valid, twoPairs_sp, by decide, twoPairs_maxExceeds (by norm_num),
    twoPairsSteep_valid, twoPairsSteep_sp, steep_maxExceeds_one⟩

theorem allPaths : Stmt_allPaths := by
  refine ⟨twoPairs_sp, subPaths_valid, fun _ _ => rfl, ?_⟩
  rintro ⟨paths, hp, hs⟩
  rw [← hs 0] at hp
  exact not_isSeriesParallelPaths _ (by decide) (by decide) (by decide) hp

theorem oneFacilityPerEdge : Stmt_oneFacilityPerEdge := by
  refine ⟨triangle_valid, fun _ _ => rfl, ?_⟩
  rintro ⟨paths, hp, hs⟩
  rw [← hs 0] at hp
  exact not_isSeriesParallelPaths _ (by decide) (by decide) (by decide) hp

theorem symmetricStrategies : Stmt_symmetricStrategies := by
  refine ⟨fun G ⟨_, _, hs⟩ i j => (hs i).trans (hs j).symm, asymmetric_valid, ?_⟩
  rintro ⟨paths, -, hs⟩
  exact absurd ((hs 0).trans (hs 1).symm) (by decide)

theorem worstEquilibrium : Stmt_worstEquilibrium := by
  refine ⟨twoPairs_maxExceeds (by norm_num), twoPairsB_isPureNash, fun Q hQ => ?_⟩
  rw [twoPairsB_maxCost]
  exact three_le_twoPairs_maxCost hQ

theorem playersInLimit : Stmt_playersInLimit := by
  refine ⟨fun G hG _ hN h => (lt_one_of_maxExceeds hG hN h).false, twoPairs_valid, twoPairs_sp,
    rfl, twoPairs_maxExceeds (by norm_num), fun h => absurd h.2 (by decide), fun m => ?_,
    fun M => ⟨twoPairsN M, twoPairsN_valid M, twoPairsN_sp M, by simp; omega⟩⟩
  exact ⟨twoPairsN_valid m, ⟨twoPairsN_sp m, le_rfl⟩, twoPairsNA_isPureNash m,
    twoPairsNA_maxCost m, twoPairsNB_isProfile m, twoPairsNB_maxCost m,
    fun _ hr => twoPairsN_maxExceeds m hr⟩

theorem limitForm : Stmt_limitForm := by
  refine ⟨rfl, rfl, fun c => ⟨fun h => ⟨(h 0).1, fun M b hb => (h M).2 b hb⟩,
    fun h M => ⟨h.1, fun b hb => h.2 M b hb⟩⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨M, -, hc, hnever⟩
    exact ⟨hc, M, hnever⟩
  · rintro ⟨hc, M, hnever⟩
    exact ⟨M, ⟨twoPairsN M, twoPairsN_valid M, twoPairsN_sp M, by simp; omega⟩, hc, hnever⟩

theorem parallelEdges : Stmt_parallelEdges :=
  ⟨twoEdges_sp, twoLink_sp, twoPairs_sp, twoPairsN_sp⟩

end LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric.Calibration
