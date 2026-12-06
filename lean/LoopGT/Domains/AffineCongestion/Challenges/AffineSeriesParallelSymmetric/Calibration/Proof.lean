module

public import LoopGT.Domains.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Calibration of the challenge `affine_series_parallel_symmetric`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

Three facts about `IsSeriesParallelPaths E F` carry the targets on the class:

* `sp_basic`: `F` is nonempty and its paths are nonempty subsets of `E`;
* `sp_antichain`: no path of `F` is a proper subset of another;
* `sp_split`: `E` is a single edge, or a set `T ⊆ E` cuts every path into two
  nonempty parts and `F` holds every path made of the part in `T` of one path and the part outside
  `T` of another (series), or a nonempty proper subfamily of `F` meets no other path of `F`
  (parallel). For a concrete family on few edges, the negation of the last two is decided.

The latencies of the concrete games have natural coefficients, so a player's cost is the natural
number `natCost` (`cost_eq_natCost`), and the equilibria and the costs are decided on natural
numbers.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration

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

/-- The edge set of a series-parallel path family is nonempty. -/
theorem sp_card_pos {E : Finset α} {F : Finset (Finset α)}
    (h : IsSeriesParallelPaths E F) : 0 < E.card := by
  obtain ⟨p, hp⟩ := (sp_basic h).1
  obtain ⟨hne, hsub⟩ := (sp_basic h).2 p hp
  exact Finset.card_pos.2 (hne.mono hsub)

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

/-- No path of a series-parallel path family is a proper subset of another. -/
theorem sp_antichain {E : Finset α} {F : Finset (Finset α)}
    (h : IsSeriesParallelPaths E F) : ∀ p ∈ F, ∀ q ∈ F, p ⊆ q → p = q := by
  induction h with
  | edge e =>
    intro p hp q hq _
    rw [Finset.mem_singleton] at hp hq
    rw [hp, hq]
  | @series E₁ E₂ F₁ F₂ h₁ h₂ hd ih₁ ih₂ =>
    intro p hp q hq hpq
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_image₂.1 hp
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Finset.mem_image₂.1 hq
    have sp₁ := (sp_mem h₁ hp₁).2
    have sp₂ := (sp_mem h₂ hp₂).2
    have sq₁ := (sp_mem h₁ hq₁).2
    have sq₂ := (sp_mem h₂ hq₂).2
    have k₁ : p₁ ⊆ q₁ := by
      have := Finset.inter_subset_inter_right (u := E₁) hpq
      rwa [union_inter_left hd sp₁ sp₂, union_inter_left hd sq₁ sq₂] at this
    have k₂ : p₂ ⊆ q₂ := by
      have := Finset.sdiff_subset_sdiff hpq (le_refl E₁)
      rwa [union_sdiff_left hd sp₁ sp₂, union_sdiff_left hd sq₁ sq₂] at this
    rw [ih₁ p₁ hp₁ q₁ hq₁ k₁, ih₂ p₂ hp₂ q₂ hq₂ k₂]
  | parallel h₁ h₂ hd ih₁ ih₂ =>
    intro p hp q hq hpq
    have cross : ∀ {E₁ E₂ : Finset α} {p q : Finset α}, Disjoint E₁ E₂ → p.Nonempty →
        p ⊆ E₁ → q ⊆ E₂ → ¬ p ⊆ q := by
      intro E₁ E₂ p q hd hne hp hq hpq
      obtain ⟨x, hx⟩ := hne
      exact Finset.disjoint_left.1 hd (hp hx) (hq (hpq hx))
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact ih₁ p hp q hq hpq
    · exact absurd hpq (cross hd (sp_mem h₁ hp).1 (sp_mem h₁ hp).2 (sp_mem h₂ hq).2)
    · exact absurd hpq (cross hd.symm (sp_mem h₂ hp).1 (sp_mem h₂ hp).2 (sp_mem h₁ hq).2)
    · exact ih₂ p hp q hq hpq

/-- The edge set of a series or a parallel composition has at least two edges, so a family on
one edge is the single edge's. -/
theorem sp_eq_of_card_eq_one {E : Finset α} {F : Finset (Finset α)}
    (h : IsSeriesParallelPaths E F) (hE : E.card = 1) : F = {E} := by
  cases h with
  | edge e => rfl
  | series h₁ h₂ hd =>
    rw [Finset.card_union_of_disjoint hd] at hE
    have := sp_card_pos h₁
    have := sp_card_pos h₂
    omega
  | parallel h₁ h₂ hd =>
    rw [Finset.card_union_of_disjoint hd] at hE
    have := sp_card_pos h₁
    have := sp_card_pos h₂
    omega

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

end NatCost

/-! ### General facts on `sumExceeds` -/

/-- `sumExceeds G r` gets weaker as `r` decreases on valid games. -/
theorem sumExceeds_anti {G : Game} (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : sumExceeds G r) : sumExceeds G r' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  exact ⟨A, hA, P, hP, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (G.sumCost_nonneg hG P)) hlt⟩

/-- A game with one player does not exceed `1`: the equilibrium costs at most the profile `P`,
which the player may switch to. -/
theorem not_sumExceeds_one {G : Game} (hN : G.numPlayers = 1) : ¬ sumExceeds G 1 := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have hsub : ∀ i j : Fin G.numPlayers, i = j := fun i j =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega)
  obtain ⟨i₀⟩ : Nonempty (Fin G.numPlayers) := ⟨⟨0, by omega⟩⟩
  have h1 := hA.2 i₀ (P i₀) (hP i₀)
  have h2 : G.deviate A i₀ (P i₀) = P := by
    funext j
    rw [hsub j i₀]
    simp [Game.deviate]
  rw [h2] at h1
  have hs : ∀ X : G.Profile, G.sumCost X = G.cost X i₀ := fun X => by
    unfold Game.sumCost
    exact Fintype.sum_eq_single i₀ fun j hj => absurd (hsub j i₀) hj
  rw [hs, hs] at hlt
  linarith


/-! ### `fotakis` -/

/-- The slopes of `fotakis`, `1` on the facilities `0, ..., 5` and `5` on the facility `6`. -/
def fotakisSlope (e : Fin 7) : ℕ := if e = 6 then 5 else 1

theorem fotakis_slope (e : Fin 7) : fotakis.slope e = fotakisSlope e := by
  fin_cases e <;> simp [fotakisSlope]

theorem fotakis_intercept (e : Fin 7) : fotakis.intercept e = (fun _ => 0 : Fin 7 → ℕ) e := by
  simp

theorem fotakis_valid : fotakis.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{6}, show {6} ∈ fotakisPaths by decide⟩
  slope_nonneg e := by rw [fotakis_slope]; positivity
  intercept_nonneg _ := le_rfl

theorem fotakis_sp : IsSeriesParallelNetworkGame fotakis := by
  refine ⟨fotakisPaths, ?_, fun _ => rfl⟩
  have h := IsSeriesParallelPaths.parallel
    (IsSeriesParallelPaths.series
      (IsSeriesParallelPaths.series
        (IsSeriesParallelPaths.parallel (.edge (0 : Fin 7)) (.edge 3) (by decide))
        (IsSeriesParallelPaths.parallel (.edge 1) (.edge 4) (by decide)) (by decide))
      (IsSeriesParallelPaths.parallel (.edge 2) (.edge 5) (by decide)) (by decide))
    (.edge 6) (by decide)
  convert h using 1 <;> decide

theorem fotakisA_isPureNash : fotakis.IsPureNash fotakisA :=
  isPureNash_of_natCost fotakis_slope fotakis_intercept (by unfold Game.IsProfile; decide)
    (by decide +kernel)

theorem fotakisO_isPureNash : fotakis.IsPureNash fotakisO :=
  isPureNash_of_natCost fotakis_slope fotakis_intercept (by unfold Game.IsProfile; decide)
    (by decide +kernel)

theorem fotakisA_sumCost : fotakis.sumCost fotakisA = 15 := by
  rw [sumCost_eq_natCost fotakis_slope fotakis_intercept]
  have : (∑ i, natCost fotakis fotakisSlope (fun _ => 0) fotakisA i) = 15 := by decide
  rw [this]
  norm_num

theorem fotakisO_sumCost : fotakis.sumCost fotakisO = 11 := by
  rw [sumCost_eq_natCost fotakis_slope fotakis_intercept]
  have : (∑ i, natCost fotakis fotakisSlope (fun _ => 0) fotakisO i) = 11 := by decide
  rw [this]
  norm_num

/-- `fotakis` exceeds every `r < 15/11`, through `fotakisA` and `fotakisO`. -/
theorem fotakis_sumExceeds {r : ℝ} (hr : r < 15 / 11) : sumExceeds fotakis r := by
  refine ⟨fotakisA, fotakisA_isPureNash, fotakisO, fotakisO_isPureNash.1, ?_⟩
  rw [fotakisA_sumCost, fotakisO_sumCost]
  linarith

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

theorem twoLink_sp : IsSeriesParallelNetworkGame twoLink := by
  refine ⟨{{0}, {1}}, ?_, fun _ => rfl⟩
  have h := IsSeriesParallelPaths.parallel (.edge (0 : Fin 2)) (.edge 1) (by decide)
  convert h using 1 <;> decide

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

/-- `twoLink` exceeds every `r < 4/3`, through `({0}, {0})`, of `Sum = 4`, and `twoLinkSplit`,
of `Sum = 3`. -/
theorem twoLink_sumExceeds {r : ℝ} (hr : r < 4 / 3) : sumExceeds twoLink r := by
  have hA : twoLink.IsPureNash ![{0}, {0}] :=
    isPureNash_of_natCost twoLink_slope twoLink_intercept (by unfold Game.IsProfile; decide)
      (by decide)
  refine ⟨_, hA, twoLinkSplit, by unfold Game.IsProfile; decide, ?_⟩
  rw [twoLink_sumCost, twoLink_sumCost]
  have h4 : (∑ i, twoLinkCost ![{0}, {0}] i) = 4 := by decide
  have h3 : (∑ i, twoLinkCost twoLinkSplit i) = 3 := by decide
  rw [h4, h3]
  push_cast
  linarith

/-- Every profile of `twoLink` has `3 ≤ Sum ≤ 4`, so `twoLink` does not exceed `4/3`. -/
theorem twoLink_not_sumExceeds : ¬ sumExceeds twoLink (4 / 3) := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have key : ∀ X : twoLink.Profile, twoLink.IsProfile X →
      3 ≤ (∑ i, twoLinkCost X i) ∧ (∑ i, twoLinkCost X i) ≤ 4 :=
    fun X hX => twoLink_forall (Q := fun X => 3 ≤ (∑ i, twoLinkCost X i) ∧
      (∑ i, twoLinkCost X i) ≤ 4) (by decide) hX
  rw [twoLink_sumCost, twoLink_sumCost] at hlt
  have h1 : ((∑ i, twoLinkCost A i : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (key A hA.1).2
  have h2 : (3 : ℝ) ≤ ((∑ i, twoLinkCost P i : ℕ) : ℝ) := by exact_mod_cast (key P hP).1
  linarith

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

/-- No profile of `twoLink` is a strict equilibrium: at each one some player can switch to
another strategy at no extra cost. -/
theorem twoLink_no_strict : ¬ ∃ A, twoLink.IsProfile A ∧
    ∀ i, ∀ S ∈ twoLink.strategies i, S ≠ A i →
      twoLink.cost A i < twoLink.cost (twoLink.deviate A i S) i := by
  rintro ⟨A, hA, h⟩
  have key : ∀ X : twoLink.Profile, twoLink.IsProfile X →
      ∃ i, ∃ S ∈ twoLink.strategies i, S ≠ X i ∧
        twoLinkCost (twoLink.deviate X i S) i ≤ twoLinkCost X i :=
    fun X hX => twoLink_forall (Q := fun X => ∃ i, ∃ S ∈ twoLink.strategies i, S ≠ X i ∧
      twoLinkCost (twoLink.deviate X i S) i ≤ twoLinkCost X i) (by decide) hX
  obtain ⟨i, S, hS, hne, hle⟩ := key A hA
  have := h i S hS hne
  rw [twoLink_cost, twoLink_cost] at this
  have hle' : (twoLinkCost (twoLink.deviate A i S) i : ℝ) ≤ twoLinkCost A i := by
    exact_mod_cast hle
  linarith

/-! ### The other games -/

theorem wheatstone_valid : wheatstone.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0, 3}, show {0, 3} ∈ ({{0, 3}, {1, 4}, {0, 2, 4}} : Finset (Finset (Fin 5))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem subPaths_valid : subPaths.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0, 2}, show {0, 2} ∈ ({{0, 2}, {0, 3}, {1, 2}} : Finset (Finset (Fin 4))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem squarePaths_valid : squarePaths.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 2}, show {0, 2} ∈
    ({{0, 2}, {0, 3}, {1, 2}, {1, 3}} : Finset (Finset (Fin 4))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem asymmetric_valid : asymmetric.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> exact ⟨{0}, by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem chain_valid : chain.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0}, show {0} ∈ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- Two disjoint nonempty sets whose union is all of `Fin 2` have one element each. -/
theorem card_eq_one_of_union {E₁ E₂ : Finset (Fin 2)} (hE : Finset.univ = E₁ ∪ E₂)
    (hd : Disjoint E₁ E₂) (h₁ : 0 < E₁.card) (h₂ : 0 < E₂.card) :
    E₁.card = 1 ∧ E₂.card = 1 := by
  have := congrArg Finset.card hE
  rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ### The targets -/

theorem lowerMonotone : Stmt_lowerMonotone := fun _ hG _ _ hr h => sumExceeds_anti hG hr h

theorem upperMonotone : Stmt_upperMonotone := fun _ hG _ _ hr h => sumExceeds_anti hG hr h

theorem upperFloor : Stmt_upperFloor := by
  rintro c hc ⟨-, hnever⟩
  have hc' : (c : ℝ) < 15 / 11 := by
    have := (Rat.cast_lt (K := ℝ)).2 hc
    push_cast at this
    exact this
  exact hnever fotakis fotakis_valid fotakis_sp (fotakis_sumExceeds hc')

theorem knownFotakis : Stmt_knownFotakis :=
  ⟨fotakis_valid, fotakis_sp, fotakisA_isPureNash, fotakisA_sumCost, fotakisO_isPureNash.1,
    fotakisO_sumCost, fun _ hr => fotakis_sumExceeds hr⟩

theorem notWheatstone : Stmt_notWheatstone := by
  refine ⟨wheatstone_valid, fun _ _ => rfl, ?_⟩
  rintro ⟨paths, hp, hs⟩
  rw [← hs 0] at hp
  exact not_isSeriesParallelPaths _ (by decide) (by decide) (by decide) hp

theorem notTooNarrow : Stmt_notTooNarrow :=
  ⟨fotakis_valid, fotakis_sp, by decide, fotakis_sumExceeds (by norm_num), twoLink_valid,
    twoLink_sp, by simp, by simp⟩

theorem allPaths : Stmt_allPaths := by
  refine ⟨squarePaths_valid, ⟨_, ?_, fun _ => rfl⟩, subPaths_valid, fun _ _ => rfl, ?_,
    asymmetric_valid, fun h => absurd (h 0 1) (by decide), ?_⟩
  · have h := IsSeriesParallelPaths.series
      (IsSeriesParallelPaths.parallel (.edge (0 : Fin 4)) (.edge 1) (by decide))
      (IsSeriesParallelPaths.parallel (.edge 2) (.edge 3) (by decide)) (by decide)
    convert h using 1 <;> decide
  · rintro ⟨paths, hp, hs⟩
    rw [← hs 0] at hp
    exact not_isSeriesParallelPaths _ (by decide) (by decide) (by decide) hp
  · rintro ⟨paths, -, hs⟩
    exact absurd ((hs 0).trans (hs 1).symm) (by decide)

theorem disjointParts : Stmt_disjointParts := by
  refine ⟨fun _ _ _ _ h => sp_antichain h, chain_valid, fun _ _ => rfl, ?_⟩
  rintro ⟨paths, hp, hs⟩
  rw [← hs 0] at hp
  have := sp_antichain hp {0} (by decide) {0, 1} (by decide) (by decide)
  exact absurd this (by decide)

theorem sumNotMax : Stmt_sumNotMax :=
  ⟨twoLink_valid, twoLink_sp, twoLink_sumExceeds (by norm_num), twoLink_not_sumExceeds,
    twoLink_not_maxExceeds⟩

theorem worstEquilibrium : Stmt_worstEquilibrium := by
  refine ⟨twoLink_sumExceeds (by norm_num),
    isPureNash_of_natCost twoLink_slope twoLink_intercept (by unfold Game.IsProfile; decide)
      (by decide), fun Q hQ => ?_, twoLink_no_strict, fotakisO_isPureNash⟩
  have key : ∀ X : twoLink.Profile, twoLink.IsProfile X → 3 ≤ (∑ i, twoLinkCost X i) :=
    fun X hX => twoLink_forall (Q := fun X => 3 ≤ (∑ i, twoLinkCost X i)) (by decide) hX
  rw [twoLink_sumCost, twoLink_sumCost]
  have h3 : (∑ i, twoLinkCost twoLinkSplit i) = 3 := by decide
  rw [h3]
  exact_mod_cast key Q hQ

theorem playersFree : Stmt_playersFree :=
  ⟨fun _ _ _ hN => not_sumExceeds_one hN, twoLink_valid, twoLink_sp, rfl,
    twoLink_sumExceeds (by norm_num), fotakis_valid, fotakis_sp, rfl,
    fotakis_sumExceeds (by norm_num), rfl, fun _ => Iff.rfl⟩

theorem simplePaths : Stmt_simplePaths := by
  refine ⟨⟨twoLink, twoLink_valid, twoLink_sp⟩, fun paths h => ?_, fun paths h => ?_, rfl,
    fun _ => Iff.rfl⟩
  · rw [sp_eq_of_card_eq_one h (by decide)]
    decide
  · generalize hE : (Finset.univ : Finset (Fin 2)) = E at h
    cases h with
    | edge e =>
      have := congrArg Finset.card hE
      simp at this
    | @series E₁ E₂ F₁ F₂ h₁ h₂ hd =>
      obtain ⟨h₁', h₂'⟩ := card_eq_one_of_union hE hd (sp_card_pos h₁) (sp_card_pos h₂)
      rw [sp_eq_of_card_eq_one h₁ h₁', sp_eq_of_card_eq_one h₂ h₂', Finset.image₂_singleton,
        ← hE]
      exact Or.inr (by decide)
    | @parallel E₁ E₂ F₁ F₂ h₁ h₂ hd =>
      obtain ⟨h₁', h₂'⟩ := card_eq_one_of_union hE hd (sp_card_pos h₁) (sp_card_pos h₂)
      rw [sp_eq_of_card_eq_one h₁ h₁', sp_eq_of_card_eq_one h₂ h₂']
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h₁'
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h₂'
      fin_cases x <;> fin_cases y <;> simp_all [Finset.pair_comm]

end LoopGT.AffineCongestion.Challenges.AffineSeriesParallelSymmetric.Calibration
