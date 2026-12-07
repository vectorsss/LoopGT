module

public import LoopGT.Domains.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration
public import LoopGT.Domains.AffineCongestion.Proofs

/-!
# Calibration of the challenge `graphic_matroid_symmetric_n_players`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

General facts carry the targets:

* `forall_reflTransGen_iff`: a relation on a finite type connects every two points exactly when
  every nonempty set closed under it is everything. So `isSpanningTree_iff` states
  `IsSpanningTree` in a form that `decide` evaluates on a given small graph;
* `pair_iff`: on three vertices, two distinct edges form a spanning tree exactly when neither is a
  loop and they do not join the same two vertices (`Good`). A graph with three vertices and four
  edges in which every pair of edges, or the two pairs `{0, 1}` and `{2, 3}` but no other pair,
  is a spanning tree does not exist, which rules out `uniformGame` and `pairGame`;
* `IsGraphicMatroidGame.isSymmetric`: a graphic matroid game is symmetric, so [CK05], Theorem 3
  (`symmetricSumUpperBound` of the domain) bounds it;
* `natCost`: when the latencies have natural coefficients, a player's cost is a natural number,
  and the equilibria and costs of the concrete games are decided on natural numbers.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration

open LoopGT.AffineCongestion
open LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers

/-! ### Spanning trees, decided -/

/-- A set closed under `R` contains every point that `R` reaches from one of its points. -/
theorem mem_of_reflTransGen {α : Type*} {R : α → α → Prop} {S : Finset α}
    (hS : ∀ x ∈ S, ∀ y, R x y → y ∈ S) {x y : α} (hx : x ∈ S)
    (h : Relation.ReflTransGen R x y) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact hS _ ih _ hbc

/-- `R` connects every two points of a finite type exactly when every nonempty set closed under
`R` is the whole type. -/
theorem forall_reflTransGen_iff {α : Type*} [Fintype α] [DecidableEq α] {R : α → α → Prop} :
    (∀ x y, Relation.ReflTransGen R x y) ↔
      ∀ S : Finset α, S.Nonempty → (∀ x ∈ S, ∀ y, R x y → y ∈ S) → S = Finset.univ := by
  refine ⟨fun h S ⟨x, hx⟩ hS =>
    Finset.eq_univ_of_forall fun y => mem_of_reflTransGen hS hx (h x y), fun h x y => ?_⟩
  classical
  have hU := h (Finset.univ.filter (Relation.ReflTransGen R x))
    ⟨x, by simpa using Relation.ReflTransGen.refl⟩ fun a ha b hab => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.tail hab
  have hy : y ∈ Finset.univ.filter (Relation.ReflTransGen R x) := by
    rw [hU]
    exact Finset.mem_univ y
  simpa using hy

/-- `IsSpanningTree` in a form that `decide` evaluates. -/
theorem isSpanningTree_iff {m k : ℕ} (ends : Fin k → Fin m × Fin m) (T : Finset (Fin k)) :
    IsSpanningTree ends T ↔ T.card + 1 = m ∧ ∀ S : Finset (Fin m), S.Nonempty →
      (∀ x ∈ S, ∀ y, (∃ e ∈ T, ends e = (x, y) ∨ ends e = (y, x)) → y ∈ S) →
        S = Finset.univ :=
  and_congr_right' (forall_reflTransGen_iff (R := adjacent ends T))

/-- Two edges with the ends `p` and `q` on three vertices: neither is a loop, and they do not join
the same two vertices. -/
abbrev Good (p q : Fin 3 × Fin 3) : Prop :=
  p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ p ≠ q ∧ p ≠ q.swap

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- On three vertices, two distinct edges form a spanning tree exactly when they are `Good`. -/
theorem pair_iff {k : ℕ} (ends : Fin k → Fin 3 × Fin 3) {a b : Fin k} (hab : a ≠ b) :
    IsSpanningTree ends {a, b} ↔ Good (ends a) (ends b) := by
  rw [isSpanningTree_iff, Finset.card_pair hab]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    true_and]
  generalize ends a = p
  generalize ends b = q
  revert p q
  decide

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Three vertices have only three pairs, so no four edges are pairwise `Good`. -/
theorem good_four : ∀ p0 p1 : Fin 3 × Fin 3, Good p0 p1 → ∀ p2 : Fin 3 × Fin 3, Good p0 p2 →
    Good p1 p2 → ∀ p3 : Fin 3 × Fin 3, Good p0 p3 → Good p1 p3 → ¬ Good p2 p3 := by
  decide

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- An edge that is no loop is `Good` with one of two `Good` edges: it joins the same two
vertices as at most one of them. -/
theorem good_cross : ∀ p0 p1 : Fin 3 × Fin 3, Good p0 p1 → ∀ p2 p3 : Fin 3 × Fin 3,
    Good p2 p3 → Good p0 p2 ∨ Good p0 p3 := by
  decide

/-- The facilities of a graphic matroid game with a strategy of `c` edges form a graph on
`c + 1` vertices. -/
theorem numVertices_eq {k m : ℕ} {ends : Fin k → Fin m × Fin m} {T : Finset (Fin k)} {c : ℕ}
    (hT : IsSpanningTree ends T) (hc : T.card = c) : m = c + 1 := by
  rw [← hT.1, hc]

/-- A graphic matroid game is symmetric. -/
theorem IsGraphicMatroidGame.isSymmetric {G : Game} (h : IsGraphicMatroidGame G) :
    G.IsSymmetric := by
  obtain ⟨m, ends, h⟩ := h
  intro i j
  ext T
  rw [h, h]

/-! ### Natural costs -/

/-- A player's cost as a natural number, for latencies `f_e(k) = a e * k + b e` with natural
coefficients. -/
def natCost (G : Game) (a b : Fin G.numFacilities → ℕ) (A : G.Profile)
    (i : Fin G.numPlayers) : ℕ :=
  ∑ e ∈ A i, (a e * G.load A e + b e)

section NatCost

variable {G : Game} {a b : Fin G.numFacilities → ℕ}

theorem cost_eq_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    (A : G.Profile) (i : Fin G.numPlayers) : G.cost A i = natCost G a b A i := by
  simp [Game.cost, Game.latency, natCost, ha, hb]

theorem sumCost_eq_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    (A : G.Profile) : G.sumCost A = ((∑ i, natCost G a b A i : ℕ) : ℝ) := by
  simp [Game.sumCost, cost_eq_natCost ha hb]

/-- A profile at which no player lowers its `natCost` is a pure Nash equilibrium. -/
theorem isPureNash_of_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    {A : G.Profile} (hA : G.IsProfile A)
    (h : ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i) :
    G.IsPureNash A := by
  refine ⟨hA, fun i S hS => ?_⟩
  rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb]
  exact_mod_cast h i S hS

/-- At a pure Nash equilibrium no player lowers its `natCost`. -/
theorem natCost_le_of_isPureNash (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    {A : G.Profile} (hA : G.IsPureNash A) :
    ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i := by
  intro i S hS
  have h := hA.2 i S hS
  rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb] at h
  exact_mod_cast h

/-- An equilibrium `A` and a profile `P` with natural sums `s` and `t` and `r * t < s` show
`sumExceeds G r`. -/
theorem sumExceeds_of_natCost (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e)
    {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P) {s t : ℕ}
    (hs : ∑ i, natCost G a b A i = s) (ht : ∑ i, natCost G a b P i = t) {r : ℝ}
    (h : r * t < s) : sumExceeds G r :=
  ⟨A, hA, P, hP, by rw [sumCost_eq_natCost ha hb, sumCost_eq_natCost ha hb, hs, ht]; exact h⟩

end NatCost

/-! ### The triangle -/

/-- The slopes of `triangleGame`. -/
abbrev triA : Fin 3 → ℕ := ![1, 0, 0]

/-- The intercepts of `triangleGame`. -/
abbrev triB : Fin 3 → ℕ := ![0, 2, 0]

theorem triangle_slope (N : ℕ) (e : Fin 3) : (triangleGame N).slope e = triA e := by
  fin_cases e <;> simp

theorem triangle_intercept (N : ℕ) (e : Fin 3) : (triangleGame N).intercept e = triB e := by
  fin_cases e <;> simp

/-- The spanning trees of the triangle are its three pairs of edges. -/
theorem isSpanningTree_triangle_iff (T : Finset (Fin 3)) :
    IsSpanningTree triangleEnds T ↔ T ∈ triangleTrees := by
  rw [isSpanningTree_iff]
  revert T
  decide

theorem triangleGame_isGraphic (N : ℕ) : IsGraphicMatroidGame (triangleGame N) :=
  ⟨3, triangleEnds, fun _ T => (isSpanningTree_triangle_iff T).symm⟩

theorem triangleGame_graphicWithPlayers (N : ℕ) : graphicWithPlayers N (triangleGame N) :=
  ⟨triangleGame_isGraphic N, rfl⟩

theorem triangleGame_valid {N : ℕ} (hN : 1 ≤ N) : (triangleGame N).Valid where
  numPlayers_pos := hN
  strategies_nonempty _ := ⟨{0, 1}, Finset.mem_insert_self _ _⟩
  slope_nonneg e := by rw [triangle_slope]; positivity
  intercept_nonneg e := by rw [triangle_intercept]; positivity

/-- The natural cost of a player of `triangleGame 2`. -/
abbrev tc (X : (triangleGame 2).Profile) (i : Fin 2) : ℕ :=
  natCost (triangleGame 2) triA triB X i

/-- All nine profiles of `triangleGame 2`: at an equilibrium both players pay at most `2`; some
player pays at least `2`; the sum is at least `3`; and some player has a deviation that does not
cost more. -/
theorem triangle_key : ∀ a ∈ triangleTrees, ∀ b ∈ triangleTrees,
    ((∀ i, ∀ S ∈ triangleTrees,
        tc ![a, b] i ≤ tc ((triangleGame 2).deviate ![a, b] i S) i) →
      ∀ i, tc ![a, b] i ≤ 2) ∧
    (∃ i, 2 ≤ tc ![a, b] i) ∧
    3 ≤ ∑ i, tc ![a, b] i ∧
    ∃ i, ∃ S ∈ triangleTrees, S ≠ ![a, b] i ∧
      tc ((triangleGame 2).deviate ![a, b] i S) i ≤ tc ![a, b] i := by
  decide

theorem triangle_key' {X : (triangleGame 2).Profile} (hX : (triangleGame 2).IsProfile X) :
    ((∀ i, ∀ S ∈ triangleTrees, tc X i ≤ tc ((triangleGame 2).deviate X i S) i) →
      ∀ i, tc X i ≤ 2) ∧
    (∃ i, 2 ≤ tc X i) ∧
    3 ≤ ∑ i, tc X i ∧
    ∃ i, ∃ S ∈ triangleTrees, S ≠ X i ∧ tc ((triangleGame 2).deviate X i S) i ≤ tc X i := by
  have eta : ![X 0, X 1] = X := by
    funext i
    fin_cases i <;> rfl
  have h := triangle_key _ (hX 0) _ (hX 1)
  rwa [eta] at h

/-- The equilibrium `({e0, e2}, {e0, e2})` of `triangleGame 2`, of sum `4`. -/
abbrev triEq : (triangleGame 2).Profile := ![{0, 2}, {0, 2}]

/-- The optimum `({e0, e2}, {e1, e2})` of `triangleGame 2`, of sum `3`; an equilibrium too. -/
abbrev triOpt : (triangleGame 2).Profile := ![{0, 2}, {1, 2}]

theorem triEq_isPureNash : (triangleGame 2).IsPureNash triEq :=
  isPureNash_of_natCost (triangle_slope 2) (triangle_intercept 2)
    (by unfold Game.IsProfile; decide) (by decide)

theorem triOpt_isPureNash : (triangleGame 2).IsPureNash triOpt :=
  isPureNash_of_natCost (triangle_slope 2) (triangle_intercept 2)
    (by unfold Game.IsProfile; decide) (by decide)

theorem triangle_sumExceeds_one : sumExceeds (triangleGame 2) 1 :=
  sumExceeds_of_natCost (triangle_slope 2) (triangle_intercept 2) triEq_isPureNash
    triOpt_isPureNash.1 (s := 4) (t := 3) (by decide) (by decide) (by norm_num)

/-! ### [FHU24], Instance 1 -/

/-- The equilibrium of `fig1Game`: `({e0, e1, e2, e4}, {e0, e1, e3, e5})`. -/
abbrev fig1Eq : fig1Game.Profile := ![{0, 1, 2, 4}, {0, 1, 3, 5}]

/-- The optimum of `fig1Game`: `({e0, e2, e5, e7}, {e1, e3, e4, e6})`. -/
abbrev fig1Opt : fig1Game.Profile := ![{0, 2, 5, 7}, {1, 3, 4, 6}]

theorem mem_fig1_strategies {i : Fin 2} {T : Finset (Fin 8)} :
    T ∈ fig1Game.strategies i ↔ T.card + 1 = 5 ∧ ∀ S : Finset (Fin 5), S.Nonempty →
      (∀ x ∈ S, ∀ y, (∃ e ∈ T, fig1Ends e = (x, y) ∨ fig1Ends e = (y, x)) → y ∈ S) →
        S = Finset.univ := by
  rw [← isSpanningTree_iff]
  simp

/-- No player of `fig1Eq` lowers its cost by a switch to any spanning tree. -/
theorem fig1_nash : ∀ i : Fin 2, ∀ T : Finset (Fin 8),
    (T.card + 1 = 5 ∧ ∀ S : Finset (Fin 5), S.Nonempty →
      (∀ x ∈ S, ∀ y, (∃ e ∈ T, fig1Ends e = (x, y) ∨ fig1Ends e = (y, x)) → y ∈ S) →
        S = Finset.univ) →
    natCost fig1Game 1 0 fig1Eq i ≤ natCost fig1Game 1 0 (fig1Game.deviate fig1Eq i T) i := by
  decide +kernel

theorem fig1_valid : family.valid fig1Game where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 2, 5, 7}, mem_fig1_strategies.2 (by decide)⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem fig1Eq_isPureNash : fig1Game.IsPureNash fig1Eq := by
  refine isPureNash_of_natCost (a := 1) (b := 0) (fun _ => by simp) (fun _ => by simp)
    (fun i => ?_) fun i T hT => fig1_nash i T (mem_fig1_strategies.1 hT)
  rw [mem_fig1_strategies]
  fin_cases i <;> decide

theorem fig1Opt_isProfile : fig1Game.IsProfile fig1Opt := by
  intro i
  rw [mem_fig1_strategies]
  fin_cases i <;> decide

/-! ### The targets -/

theorem witness : Stmt_witness := fun N hN =>
  ⟨triangleGame N, triangleGame_valid hN, triangleGame_graphicWithPlayers N⟩

theorem knownFig1 : Stmt_knownFig1 := by
  refine ⟨fig1_valid, ⟨⟨5, fig1Ends, fun _ T => by simp⟩, rfl⟩, fun r hr => ?_⟩
  exact sumExceeds_of_natCost (a := 1) (b := 0) (fun _ => by simp) (fun _ => by simp)
    fig1Eq_isPureNash fig1Opt_isProfile (s := 12) (t := 8) (by decide) (by decide)
    (by push_cast; linarith)

theorem limitNotAttained : Stmt_limitNotAttained := by
  have h1 : ∀ N : ℕ, 1 ≤ N →
      ¬ LoopGT.Exceeds family (graphicWithPlayers N) sumExceeds (symmetricValue N) := by
    rintro N hN ⟨G, hG, ⟨hgr, hGN⟩, hex⟩
    exact (symmetricSumUpperBound N hN).2 G hG ⟨IsGraphicMatroidGame.isSymmetric hgr, hGN⟩ hex
  exact ⟨h1, fun N hN => ⟨witness N hN, fun G hG hc hex => h1 N hN ⟨G, hG, hc, hex⟩⟩⟩

theorem notRefutedByUpperBound : Stmt_notRefutedByUpperBound := by
  intro hs
  by_contra hc
  have h1 := limitNotAttained.2
  exact hs fun N hN =>
    ⟨(h1 N (by omega)).1, (h1 N (by omega)).2, not_not.1 fun h => hc ⟨N, hN, h⟩⟩

theorem graphicNotMatroid : Stmt_graphicNotMatroid := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, triangleGame_graphicWithPlayers 2⟩
  · rintro ⟨m, ends, h⟩
    obtain rfl := numVertices_eq ((h 0 {0, 1}).1 (by decide)) (c := 2) (by decide)
    have g : ∀ a b : Fin 4, a ≠ b → Good (ends a) (ends b) := fun a b hab =>
      (pair_iff ends hab).1 ((h 0 _).1 (by revert a b; decide))
    exact good_four _ _ (g 0 1 (by decide)) _ (g 0 2 (by decide)) (g 1 2 (by decide)) _
      (g 0 3 (by decide)) (g 1 3 (by decide)) (g 2 3 (by decide))
  · rintro ⟨m, ends, h⟩
    obtain rfl := numVertices_eq ((h 0 {0, 1}).1 (by decide)) (c := 2) (by decide)
    have g : ∀ a b : Fin 4, a ≠ b → (Good (ends a) (ends b) ↔ {a, b} ∈ pairGame.strategies 0) :=
      fun a b hab => (pair_iff ends hab).symm.trans (h 0 _).symm
    rcases good_cross _ _ ((g 0 1 (by decide)).2 (by decide)) _ _
      ((g 2 3 (by decide)).2 (by decide)) with h02 | h03
    · exact absurd ((g 0 2 (by decide)).1 h02) (by decide)
    · exact absurd ((g 0 3 (by decide)).1 h03) (by decide)

theorem exactlySpanningTrees : Stmt_exactlySpanningTrees := by
  refine ⟨isSpanningTree_triangle_iff, ?_, ?_, ?_⟩
  · rintro ⟨m, ends, h⟩
    have h2 := numVertices_eq ((h 0 {0, 1}).1 (by decide)) (c := 2) (by decide)
    have h3 := numVertices_eq ((h 0 {0, 1, 2}).1 (by decide)) (c := 3) (by decide)
    omega
  · intro T hT
    rw [isSpanningTree_iff]
    revert T
    decide
  · exact (graphicNotMatroid.2.2.2.1)

theorem exactlyNPlayers : Stmt_exactlyNPlayers :=
  ⟨triangleGame_graphicWithPlayers 5, fun h => absurd h.2 (by decide),
    fun h => absurd h.2 (by decide)⟩

theorem oneGraph : Stmt_oneGraph := by
  refine ⟨fun T => ?_, fun T => ?_, ?_⟩
  · rw [isSpanningTree_iff]
    revert T
    decide
  · rw [isSpanningTree_iff]
    revert T
    decide
  · rintro ⟨m, ends, h⟩
    exact absurd ((h 1 {0}).2 ((h 0 {0}).1 (by decide))) (by decide)

theorem worstNashSum : Stmt_worstNashSum := by
  have ha := triangle_slope 2
  have hb := triangle_intercept 2
  have hG := triangleGame_valid (N := 2) (by norm_num)
  refine ⟨triangleGame_graphicWithPlayers 2, triangle_sumExceeds_one, ?_, ⟨triOpt,
    triOpt_isPureNash, fun P hP => ?_⟩, ?_⟩
  · rintro ⟨A, hA, P, hP, hlt⟩
    have hA2 : (triangleGame 2).maxCost A ≤ 2 := by
      refine (triangleGame 2).maxCost_le hG fun i => ?_
      rw [cost_eq_natCost ha hb]
      exact_mod_cast (triangle_key' hA.1).1 (natCost_le_of_isPureNash ha hb hA) i
    obtain ⟨i, hi⟩ := (triangle_key' hP).2.1
    have hP2 : (2 : ℝ) ≤ (triangleGame 2).maxCost P := by
      refine le_trans ?_ ((triangleGame 2).cost_le_maxCost P i)
      rw [cost_eq_natCost ha hb]
      exact_mod_cast hi
    linarith
  · rw [sumCost_eq_natCost ha hb, sumCost_eq_natCost ha hb]
    have h3 : ∑ i, natCost (triangleGame 2) triA triB triOpt i = 3 := by decide
    rw [h3]
    exact_mod_cast (triangle_key' hP).2.2.1
  · rintro ⟨A, hA, hstrict⟩
    obtain ⟨i, S, hS, hne, hle⟩ := (triangle_key' hA).2.2.2
    have h := hstrict i S hS hne
    rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb] at h
    have h' : (tc ((triangleGame 2).deviate A i S) i : ℝ) ≤ tc A i := by exact_mod_cast hle
    linarith

theorem affineLatencies : Stmt_affineLatencies :=
  ⟨triangleGame_valid (by norm_num), triangleGame_graphicWithPlayers 2, by simp,
    triangle_sumExceeds_one⟩

theorem valueAndRange : Stmt_valueAndRange := by
  refine ⟨?_, ?_, fun h => (h 5 le_rfl).2.2, fun h => (h 6 (by norm_num)).2.2⟩ <;>
    · unfold symmetricValue
      norm_num

end LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers.Calibration
