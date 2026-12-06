module

public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Calibration of the challenge `paving_matroid_symmetric`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

Three general facts carry the proofs:

* `exists_paving`: a nonempty family `B` of `r`-element sets of facilities with the basis
  exchange property, in which every set of fewer than `r` facilities lies in a member, is the set
  of bases of a paving matroid (`Matroid.ofIsBaseOfFinite`). A circuit is dependent, so it lies in
  no member of `B`, and has at least `r` elements, the rank.
* `cost_eq_natCost`: in a game whose latency coefficients are natural numbers, a player's cost is
  the natural number `natCost`, so the equilibria and the costs of the concrete games are decided
  on natural numbers.
* `sumExceeds_anti`: `sumExceeds G r` gets weaker as `r` decreases on valid games, since
  `Sum(P) ≥ 0` there.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration

open LoopGT.AffineCongestion

/-! ### Paving matroids from their bases -/

/-- A nonempty family `B` of `r`-element sets of `Fin n` with the basis exchange property, in
which every set of fewer than `r` elements lies in a member, is the set of bases of a paving
matroid on `Fin n`. -/
theorem exists_paving {n : ℕ} (B : Finset (Finset (Fin n))) (r : ℕ) (hne : B.Nonempty)
    (hcard : ∀ T ∈ B, T.card = r)
    (hex : ∀ T ∈ B, ∀ T' ∈ B, ∀ e ∈ T, e ∉ T' → ∃ f ∈ T', f ∉ T ∧ insert f (T.erase e) ∈ B)
    (hsmall : ∀ S : Finset (Fin n), S.card < r → ∃ T ∈ B, S ⊆ T) :
    ∃ M : Matroid (Fin n), IsPaving M ∧
      ∀ T : Finset (Fin n), T ∈ B ↔ M.IsBase (T : Set (Fin n)) := by
  obtain ⟨T₀, hT₀⟩ := hne
  let M : Matroid (Fin n) := Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ
    (fun X => ∃ T ∈ B, (T : Set (Fin n)) = X) ⟨_, T₀, hT₀, rfl⟩
    (by
      rintro _ _ ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩ a ⟨ha, ha'⟩
      obtain ⟨f, hf, hf', hB⟩ := hex T hT T' hT' a ha ha'
      exact ⟨f, ⟨hf, hf'⟩, _, hB, by simp [Finset.coe_erase]⟩)
    (fun _ _ => Set.subset_univ _)
  have hbase : ∀ T : Finset (Fin n), T ∈ B ↔ M.IsBase (T : Set (Fin n)) := fun T =>
    ⟨fun h => ⟨T, h, rfl⟩, fun ⟨T', hT', h⟩ => Finset.coe_inj.1 h ▸ hT'⟩
  refine ⟨M, fun C hC => ?_, hbase⟩
  rw [← ((hbase T₀).1 hT₀).encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard, hcard T₀ hT₀]
  by_contra hlt
  have hCS : ((Set.toFinite C).toFinset : Set (Fin n)) = C := Set.Finite.coe_toFinset _
  rw [not_le, ← hCS, Set.encard_coe_eq_coe_finsetCard] at hlt
  obtain ⟨T, hT, hsub⟩ := hsmall _ (by exact_mod_cast hlt)
  refine hC.dep.not_indep (Matroid.indep_iff.2 ⟨T, (hbase T).1 hT, ?_⟩)
  rw [← hCS]
  exact Finset.coe_subset.2 hsub

/-- A game whose players all have the strategies `B` of `exists_paving` is in the class. -/
theorem isPavingMatroidGame_of {G : Game} (B : Finset (Finset (Fin G.numFacilities))) (r : ℕ)
    (hS : ∀ i, G.strategies i = B) (hne : B.Nonempty) (hcard : ∀ T ∈ B, T.card = r)
    (hex : ∀ T ∈ B, ∀ T' ∈ B, ∀ e ∈ T, e ∉ T' → ∃ f ∈ T', f ∉ T ∧ insert f (T.erase e) ∈ B)
    (hsmall : ∀ S : Finset (Fin G.numFacilities), S.card < r → ∃ T ∈ B, S ⊆ T) :
    IsPavingMatroidGame G := by
  obtain ⟨M, hM, hB⟩ := exists_paving B r hne hcard hex hsmall
  exact ⟨M, hM, fun i T => by rw [hS]; exact hB T⟩

/-! ### Costs on natural numbers -/

/-- A player's cost as a natural number, for latencies `f_e(k) = a e * k + b e` with natural
coefficients. -/
def natCost (G : Game) (a b : Fin G.numFacilities → ℕ) (A : G.Profile)
    (i : Fin G.numPlayers) : ℕ :=
  ∑ e ∈ A i, (a e * G.load A e + b e)

/-- With natural latency coefficients, a player's cost is `natCost`. -/
theorem cost_eq_natCost {G : Game} {a b : Fin G.numFacilities → ℕ}
    (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e) (A : G.Profile)
    (i : Fin G.numPlayers) : G.cost A i = natCost G a b A i := by
  simp [Game.cost, Game.latency, natCost, ha, hb]

/-- With natural latency coefficients, `Sum` is the sum of the `natCost`. -/
theorem sumCost_eq_natCost {G : Game} {a b : Fin G.numFacilities → ℕ}
    (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e) (A : G.Profile) :
    G.sumCost A = ((∑ i, natCost G a b A i : ℕ) : ℝ) := by
  simp only [Game.sumCost, cost_eq_natCost ha hb, Nat.cast_sum]

/-- With natural latency coefficients, a profile at which no player lowers its `natCost` is a
pure Nash equilibrium. -/
theorem isPureNash_of_natCost {G : Game} {a b : Fin G.numFacilities → ℕ}
    (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e) {A : G.Profile}
    (hA : G.IsProfile A)
    (h : ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i) :
    G.IsPureNash A := by
  refine ⟨hA, fun i S hS => ?_⟩
  rw [cost_eq_natCost ha hb, cost_eq_natCost ha hb]
  exact_mod_cast h i S hS

/-- With natural latency coefficients, an equilibrium `A` and a profile `P` with
`r * Sum(P) < Sum(A)` on natural numbers show `sumExceeds G r`. -/
theorem sumExceeds_of_natCost {G : Game} {a b : Fin G.numFacilities → ℕ}
    (ha : ∀ e, G.slope e = a e) (hb : ∀ e, G.intercept e = b e) {A P : G.Profile}
    (hA : G.IsProfile A)
    (hN : ∀ i, ∀ S ∈ G.strategies i, natCost G a b A i ≤ natCost G a b (G.deviate A i S) i)
    (hP : G.IsProfile P) {r : ℝ}
    (h : r * ((∑ i, natCost G a b P i : ℕ) : ℝ) < ((∑ i, natCost G a b A i : ℕ) : ℝ)) :
    sumExceeds G r :=
  ⟨A, isPureNash_of_natCost ha hb hA hN, P, hP, by
    rwa [sumCost_eq_natCost ha hb, sumCost_eq_natCost ha hb]⟩

/-- A function on `Fin 2` is the vector of its two values. -/
theorem vec_two_eta {α : Type} (X : Fin 2 → α) : ![X 0, X 1] = X := by
  funext i
  fin_cases i <;> rfl

/-! ### Monotonicity -/

/-- `sumExceeds G r` gets weaker as `r` decreases on valid games. -/
theorem sumExceeds_anti {G : Game} (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : sumExceeds G r) : sumExceeds G r' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  exact ⟨A, hA, P, hP,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (G.sumCost_nonneg hG P)) hlt⟩

theorem lowerMonotone : Stmt_lowerMonotone :=
  fun _ hG _ _ hr h => sumExceeds_anti hG hr h

theorem upperMonotone : Stmt_upperMonotone :=
  fun _ hG _ _ hr h => sumExceeds_anti hG hr h

/-! ### `hmFig1` -/

/-- The slopes of `hmFig1` as natural numbers. -/
abbrev hmFig1A : Fin 6 → ℕ := ![4, 2, 2, 1, 1, 0]

/-- The intercepts of `hmFig1` as natural numbers. -/
abbrev hmFig1B : Fin 6 → ℕ := ![0, 0, 0, 0, 0, 1]

theorem hmFig1_slope (e : Fin 6) : hmFig1.slope e = hmFig1A e := by
  fin_cases e <;> simp

theorem hmFig1_intercept (e : Fin 6) : hmFig1.intercept e = hmFig1B e := by
  fin_cases e <;> simp

theorem hmFig1_valid : hmFig1.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 1, 2}, show {0, 1, 2} ∈ hmFig1Bases by decide +kernel⟩
  slope_nonneg e := by rw [hmFig1_slope]; positivity
  intercept_nonneg e := by rw [hmFig1_intercept]; positivity

theorem hmFig1_paving : IsPavingMatroidGame hmFig1 :=
  isPavingMatroidGame_of hmFig1Bases 3 (fun _ => rfl) ⟨{0, 1, 2}, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hmFig1F_profile : hmFig1.IsProfile hmFig1F := by
  unfold Game.IsProfile
  decide +kernel

theorem hmFig1Q_profile : hmFig1.IsProfile hmFig1Q := by
  unfold Game.IsProfile
  decide +kernel

theorem hmFig1F_natNash : ∀ i, ∀ S ∈ hmFig1.strategies i,
    natCost hmFig1 hmFig1A hmFig1B hmFig1F i ≤
      natCost hmFig1 hmFig1A hmFig1B (hmFig1.deviate hmFig1F i S) i := by
  decide +kernel

theorem hmFig1F_sum : (∑ i, natCost hmFig1 hmFig1A hmFig1B hmFig1F i) = 11 := by
  decide +kernel

theorem hmFig1Q_sum : (∑ i, natCost hmFig1 hmFig1A hmFig1B hmFig1Q i) = 8 := by
  decide +kernel

theorem hmFig1_sumExceeds {r : ℝ} (hr : r < 11 / 8) : sumExceeds hmFig1 r :=
  sumExceeds_of_natCost hmFig1_slope hmFig1_intercept hmFig1F_profile hmFig1F_natNash
    hmFig1Q_profile (by rw [hmFig1F_sum, hmFig1Q_sum]; push_cast; linarith)

theorem knownHMFig1 : Stmt_knownHMFig1 := by
  refine ⟨hmFig1_valid, hmFig1_paving,
    isPureNash_of_natCost hmFig1_slope hmFig1_intercept hmFig1F_profile hmFig1F_natNash, ?_,
    hmFig1Q_profile, ?_, fun r hr => hmFig1_sumExceeds hr⟩
  · rw [sumCost_eq_natCost hmFig1_slope hmFig1_intercept, hmFig1F_sum]
    norm_num
  · rw [sumCost_eq_natCost hmFig1_slope hmFig1_intercept, hmFig1Q_sum]
    norm_num

theorem upperFloor : Stmt_upperFloor := by
  intro c hc hup
  exact hup.2 hmFig1 hmFig1_valid hmFig1_paving (hmFig1_sumExceeds hc)

/-! ### `linkGame` -/

/-- The slopes of `linkGame N` as natural numbers. -/
abbrev linkA : Fin 2 → ℕ := ![1, 0]

/-- The intercepts of `linkGame N` as natural numbers. -/
abbrev linkB : Fin 2 → ℕ := ![0, 2]

theorem link_slope (N : ℕ) (e : Fin 2) : (linkGame N).slope e = linkA e := by
  fin_cases e <;> simp

theorem link_intercept (N : ℕ) (e : Fin 2) : (linkGame N).intercept e = linkB e := by
  fin_cases e <;> simp

theorem link_valid {N : ℕ} (hN : 1 ≤ N) : (linkGame N).Valid where
  numPlayers_pos := hN
  strategies_nonempty _ := ⟨{0}, Finset.mem_insert_self _ _⟩
  slope_nonneg e := by rw [link_slope]; positivity
  intercept_nonneg e := by rw [link_intercept]; positivity

theorem link_paving (N : ℕ) : IsPavingMatroidGame (linkGame N) := by
  obtain ⟨M, hM, hB⟩ := exists_paving (n := 2) {{0}, {1}} 1 ⟨{0}, by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨M, hM, fun _ T => hB T⟩

/-- `linkGame 2` exceeds every `r < 4/3`, through `A = ({0}, {0})`, `Sum(A) = 4`, and
`P = ({0}, {1})`, `Sum(P) = 3`. -/
theorem link2_sumExceeds {r : ℝ} (hr : r < 4 / 3) : sumExceeds (linkGame 2) r := by
  refine sumExceeds_of_natCost (link_slope 2) (link_intercept 2) (A := ![{0}, {0}])
    (P := linkSplit) (by unfold Game.IsProfile; decide +kernel) (by decide +kernel)
    (by unfold Game.IsProfile; decide +kernel) ?_
  have h1 : (∑ i, natCost (linkGame 2) linkA linkB linkSplit i) = 3 := by decide +kernel
  have h2 : (∑ i, natCost (linkGame 2) linkA linkB ![{0}, {0}] i) = 4 := by decide +kernel
  rw [h1, h2]
  push_cast
  linarith

/-- Every profile of `linkGame 2` has `3 ≤ Sum ≤ 4`. -/
theorem link2_sum_bounds {X : (linkGame 2).Profile} (hX : (linkGame 2).IsProfile X) :
    3 ≤ (linkGame 2).sumCost X ∧ (linkGame 2).sumCost X ≤ 4 := by
  have key : ∀ x ∈ (linkGame 2).strategies 0, ∀ y ∈ (linkGame 2).strategies 1,
      3 ≤ ∑ i, natCost (linkGame 2) linkA linkB ![x, y] i ∧
        ∑ i, natCost (linkGame 2) linkA linkB ![x, y] i ≤ 4 := by
    decide +kernel
  have h := key _ (hX 0) _ (hX 1)
  rw [vec_two_eta] at h
  rw [sumCost_eq_natCost (link_slope 2) (link_intercept 2)]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- `linkGame 2` exceeds exactly the values below `4/3`. -/
theorem link2_sumExceeds_iff (r : ℝ) : sumExceeds (linkGame 2) r ↔ r < 4 / 3 := by
  refine ⟨fun ⟨A, hA, P, hP, h⟩ => ?_, link2_sumExceeds⟩
  obtain ⟨hA3, hA4⟩ := link2_sum_bounds hA.1
  obtain ⟨hP3, hP4⟩ := link2_sum_bounds hP
  by_contra hr
  rw [not_lt] at hr
  nlinarith

/-! ### The targets on misreadings -/

/-! #### Misreading 1 -/

theorem nonUniform_valid : nonUniform.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 2}, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem notOnlyUniform : Stmt_notOnlyUniform := by
  refine ⟨nonUniform_valid,
    isPavingMatroidGame_of (G := nonUniform) {{0, 2}, {1, 2}} 2 (fun _ => rfl) ⟨{0, 2}, by decide⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide, fun M hM => ?_⟩
  have hB02 : M.IsBase ({0, 2} : Set (Fin 3)) := by
    have := (hM {0, 2}).1 (by decide)
    rwa [Finset.coe_pair] at this
  have hB12 : M.IsBase ({1, 2} : Set (Fin 3)) := by
    have := (hM {1, 2}).1 (by decide)
    rwa [Finset.coe_pair] at this
  refine ⟨?_, ?_, Set.encard_pair (by decide)⟩
  · rw [Matroid.isCircuit_iff_forall_ssubset]
    refine ⟨⟨fun hI => ?_, ?_⟩, fun I hI => ?_⟩
    · obtain ⟨B, hB, hsub⟩ := Matroid.indep_iff.1 hI
      have hT : (Set.toFinite B).toFinset ∈ nonUniform.strategies 0 :=
        (hM _).2 (by rwa [Set.Finite.coe_toFinset])
      have h0 : (0 : Fin 3) ∈ (Set.toFinite B).toFinset := by simp [hsub (Set.mem_insert _ _)]
      have h1 : (1 : Fin 3) ∈ (Set.toFinite B).toFinset := by
        simp [hsub (Set.mem_insert_of_mem _ rfl)]
      have key : ∀ T ∈ nonUniform.strategies 0, (0 : Fin 3) ∈ T → (1 : Fin 3) ∉ T := by
        decide
      exact key _ hT h0 h1
    · rintro x (rfl | rfl)
      · exact hB02.subset_ground (by simp)
      · exact hB12.subset_ground (by simp)
    · obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.1 hI
      by_cases h0 : (0 : Fin 3) ∈ I
      · have h1 : (1 : Fin 3) ∉ I := fun h1 =>
          hne (Set.Subset.antisymm hsub (Set.insert_subset h0 (Set.singleton_subset_iff.2 h1)))
        refine hB02.indep.subset fun x hx => ?_
        rcases hsub hx with rfl | rfl
        · simp
        · exact absurd hx h1
      · refine hB12.indep.subset fun x hx => ?_
        rcases hsub hx with rfl | rfl
        · exact absurd hx h0
        · simp
  · rw [← hB02.encard_eq_eRank]
    exact Set.encard_pair (by decide)

/-! #### Misreading 2 -/

theorem pairGame_valid : pairGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 1}, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem uniform24_valid : uniform24.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{0, 1}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem pairGame_not_paving : ¬ IsPavingMatroidGame pairGame := by
  rintro ⟨M, -, hM⟩
  have hB01 := (hM 0 {0, 1}).1 (by decide)
  have hB23 := (hM 0 {2, 3}).1 (by decide)
  obtain ⟨y, ⟨hy, -⟩, hB⟩ := hB01.exchange hB23 (e := 0) (by simp)
  have hset : insert y ((({0, 1} : Finset (Fin 4)) : Set (Fin 4)) \ {0}) =
      ((insert y (({0, 1} : Finset (Fin 4)).erase 0) : Finset (Fin 4)) : Set (Fin 4)) := by
    simp
  rw [hset] at hB
  have key : ∀ y ∈ ({2, 3} : Finset (Fin 4)),
      insert y (({0, 1} : Finset (Fin 4)).erase 0) ∉ pairGame.strategies 0 := by
    decide
  exact key y (Finset.mem_coe.1 hy) ((hM 0 _).2 hB)

theorem exactlyBases : Stmt_exactlyBases :=
  ⟨pairGame_valid, fun _ _ => rfl, by decide +kernel, pairGame_not_paving, uniform24_valid,
    isPavingMatroidGame_of (G := uniform24) (Finset.univ.powersetCard 2) 2 (fun _ => rfl)
      ⟨{0, 1}, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! #### Misreading 3 -/

theorem asymmetric_valid : asymmetric.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> exact ⟨_, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem symmetric : Stmt_symmetric := by
  refine ⟨asymmetric_valid, fun i => ?_, fun h => ?_, ?_⟩
  · fin_cases i
    · exact exists_paving {{0}} 1 ⟨{0}, by decide⟩ (by decide) (by decide) (by decide +kernel)
    · exact exists_paving {{1}} 1 ⟨{1}, by decide⟩ (by decide) (by decide) (by decide +kernel)
  · have h01 := h 0 1
    revert h01
    decide
  · rintro ⟨M, -, hM⟩
    have h0 := (hM 0 {0}).1 (by decide)
    have h1 := (hM 1 {0}).2 h0
    revert h1
    decide

/-! #### Misreading 4 -/

theorem indepGame_valid : indepGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨∅, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem spanGame_valid : spanGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem basesNotIndep : Stmt_basesNotIndep := by
  refine ⟨indepGame_valid, fun _ _ => rfl, ?_, spanGame_valid, fun _ _ => rfl, ?_,
    link_valid (by decide), link_paving 2⟩
  · rintro ⟨M, -, hM⟩
    have hE := (hM 0 ∅).1 (by decide)
    have h0 := (hM 0 {0}).1 (by decide)
    have := Finset.coe_inj.1 (hE.eq_of_subset_isBase h0 (by simp))
    revert this
    decide
  · rintro ⟨M, -, hM⟩
    have h0 := (hM 0 {0}).1 (by decide)
    have h01 := (hM 0 {0, 1}).1 (by decide)
    have := Finset.coe_inj.1 (h0.eq_of_subset_isBase h01 (Finset.coe_subset.2 (by decide)))
    revert this
    decide

/-! #### Misreading 5 -/

theorem worstEquilibrium : Stmt_worstEquilibrium := by
  have hS : (linkGame 2).IsProfile linkSplit := by unfold Game.IsProfile; decide +kernel
  refine ⟨link_paving 2, link2_sumExceeds (by norm_num),
    isPureNash_of_natCost (link_slope 2) (link_intercept 2) hS (by decide +kernel),
    fun Q hQ => ?_, ?_⟩
  · have h3 : (∑ i, natCost (linkGame 2) linkA linkB linkSplit i) = 3 := by decide +kernel
    rw [sumCost_eq_natCost (link_slope 2) (link_intercept 2) linkSplit, h3]
    exact_mod_cast (link2_sum_bounds hQ).1
  · rintro ⟨A, hA, h⟩
    have key : ∀ x ∈ (linkGame 2).strategies 0, ∀ y ∈ (linkGame 2).strategies 1,
        ∃ i, ∃ T ∈ (linkGame 2).strategies i, T ≠ ![x, y] i ∧
          natCost (linkGame 2) linkA linkB ((linkGame 2).deviate ![x, y] i T) i ≤
            natCost (linkGame 2) linkA linkB ![x, y] i := by
      decide +kernel
    obtain ⟨i, T, hT, hne, hle⟩ := key _ (hA 0) _ (hA 1)
    rw [vec_two_eta] at hne hle
    have hlt := h i T hT hne
    rw [cost_eq_natCost (link_slope 2) (link_intercept 2),
      cost_eq_natCost (link_slope 2) (link_intercept 2)] at hlt
    have : (natCost (linkGame 2) linkA linkB ((linkGame 2).deviate A i T) i : ℝ) ≤
        natCost (linkGame 2) linkA linkB A i := by exact_mod_cast hle
    linarith

/-! #### Misreading 6 -/

/-- Every profile of `linkGame 2` has `Max = 2`: every player costs at most `2`, and one costs
exactly `2`. -/
theorem link2_natCost_bounds {X : (linkGame 2).Profile} (hX : (linkGame 2).IsProfile X) :
    (∀ i, natCost (linkGame 2) linkA linkB X i ≤ 2) ∧
      ∃ i, natCost (linkGame 2) linkA linkB X i = 2 := by
  have key : ∀ x ∈ (linkGame 2).strategies 0, ∀ y ∈ (linkGame 2).strategies 1,
      (∀ i, natCost (linkGame 2) linkA linkB ![x, y] i ≤ 2) ∧
        ∃ i, natCost (linkGame 2) linkA linkB ![x, y] i = 2 := by
    decide +kernel
  have h := key _ (hX 0) _ (hX 1)
  rwa [vec_two_eta] at h

theorem sumNotMax : Stmt_sumNotMax := by
  refine ⟨link_valid (by decide), link_paving 2, link2_sumExceeds (by norm_num), ?_⟩
  rintro ⟨A, hA, P, hP, h⟩
  have hG := link_valid (N := 2) (by decide)
  have hA2 : (linkGame 2).maxCost A ≤ 2 := (linkGame 2).maxCost_le hG fun i => by
    rw [cost_eq_natCost (link_slope 2) (link_intercept 2)]
    exact_mod_cast (link2_natCost_bounds hA.1).1 i
  obtain ⟨i, hi⟩ := (link2_natCost_bounds hP).2
  have hP2 : (2 : ℝ) ≤ (linkGame 2).maxCost P := by
    have := (linkGame 2).cost_le_maxCost P i
    rw [cost_eq_natCost (link_slope 2) (link_intercept 2), hi] at this
    exact_mod_cast this
  linarith

/-! #### Misreading 7 -/

theorem zeroGame_valid : zeroGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := le_rfl
  intercept_nonneg _ := le_rfl

theorem strictRatio : Stmt_strictRatio := by
  refine ⟨link2_sumExceeds_iff, zeroGame_valid,
    isPavingMatroidGame_of (G := zeroGame) {{0}} 1 (fun _ => rfl) ⟨{0}, by decide⟩
      (by decide) (by decide) (by decide +kernel), ?_,
    ⟨linkGame 2, link_valid (by decide), link_paving 2⟩, rfl, fun c => Iff.rfl⟩
  rintro r ⟨A, -, P, -, h⟩
  simp [Game.sumCost, Game.cost, Game.latency] at h

/-! #### Misreading 8 -/

/-- `linkGame 6` exceeds `1`, through `A` with two players on facility `0`, `Sum(A) = 12`, and
`P` with one, `Sum(P) = 11`. -/
theorem link6_sumExceeds : sumExceeds (linkGame 6) 1 := by
  refine sumExceeds_of_natCost (link_slope 6) (link_intercept 6)
    (A := ![{0}, {0}, {1}, {1}, {1}, {1}]) (P := ![{0}, {1}, {1}, {1}, {1}, {1}])
    (by unfold Game.IsProfile; decide +kernel) (by decide +kernel)
    (by unfold Game.IsProfile; decide +kernel) ?_
  have h1 : (∑ i, natCost (linkGame 6) linkA linkB ![{0}, {1}, {1}, {1}, {1}, {1}] i) = 11 := by
    decide +kernel
  have h2 : (∑ i, natCost (linkGame 6) linkA linkB ![{0}, {0}, {1}, {1}, {1}, {1}] i) = 12 := by
    decide +kernel
  rw [h1, h2]
  norm_num

theorem playersFree : Stmt_playersFree :=
  ⟨fun _ hN => ⟨link_valid hN, link_paving _⟩, rfl, link2_sumExceeds (by norm_num), rfl,
    link6_sumExceeds, rfl, fun _ => Iff.rfl⟩

end LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration
