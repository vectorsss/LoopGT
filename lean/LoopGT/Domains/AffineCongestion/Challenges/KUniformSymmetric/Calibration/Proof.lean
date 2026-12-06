module

public import LoopGT.Domains.AffineCongestion.Challenges.KUniformSymmetric.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Calibration of the challenge `k_uniform_symmetric`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

Three general facts carry the proofs:

* `cost_eq_natCost`: in a game whose latency coefficients are natural numbers, a player's cost is
  the natural number `natCost`, so the equilibria and the costs of the concrete games are decided
  on natural numbers.
* `sumExceeds_anti`: `sumExceeds G r` gets weaker as `r` decreases on valid games, since
  `Sum(P) ≥ 0` there.
* `lowerValue_le`: `lowerValue α β ≤ 7/5` for all `α, β > 1`, so the supremum `lowerBaseline` is
  that of a set bounded above, and it is at most `7/5 < 1.4131`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.KUniformSymmetric.Calibration

open LoopGT.AffineCongestion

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

/-! ### `jkuEx1` -/

/-- The slopes of `jkuEx1` as natural numbers. -/
abbrev jkuA : Fin 7 → ℕ := ![0, 0, 1, 1, 1, 1, 1]

/-- The intercepts of `jkuEx1` as natural numbers. -/
abbrev jkuB : Fin 7 → ℕ := ![1, 1, 0, 0, 0, 0, 0]

theorem jku_slope (e : Fin 7) : jkuEx1.slope e = jkuA e := by
  fin_cases e <;> simp

theorem jku_intercept (e : Fin 7) : jkuEx1.intercept e = jkuB e := by
  fin_cases e <;> simp

theorem jku_valid : jkuEx1.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 1, 2, 3}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  slope_nonneg e := by rw [jku_slope]; positivity
  intercept_nonneg e := by rw [jku_intercept]; positivity

theorem jku_kUniform : IsKUniformGame jkuEx1 := ⟨4, fun _ => rfl⟩

theorem jkuNE_profile : jkuEx1.IsProfile jkuEx1NE := by
  unfold Game.IsProfile
  decide +kernel

theorem jkuOpt_profile : jkuEx1.IsProfile jkuEx1Opt := by
  unfold Game.IsProfile
  decide +kernel

theorem jkuNE_natNash : ∀ i, ∀ S ∈ jkuEx1.strategies i,
    natCost jkuEx1 jkuA jkuB jkuEx1NE i ≤
      natCost jkuEx1 jkuA jkuB (jkuEx1.deviate jkuEx1NE i S) i := by
  decide +kernel

theorem jkuNE_sum : (∑ i, natCost jkuEx1 jkuA jkuB jkuEx1NE i) = 16 := by
  decide +kernel

theorem jkuOpt_sum : (∑ i, natCost jkuEx1 jkuA jkuB jkuEx1Opt i) = 14 := by
  decide +kernel

theorem jku_sumExceeds {r : ℝ} (hr : r < 8 / 7) : sumExceeds jkuEx1 r :=
  sumExceeds_of_natCost jku_slope jku_intercept jkuNE_profile jkuNE_natNash
    jkuOpt_profile (by rw [jkuNE_sum, jkuOpt_sum]; push_cast; linarith)

theorem knownJKUEx1 : Stmt_knownJKUEx1 := by
  refine ⟨jku_valid, jku_kUniform,
    isPureNash_of_natCost jku_slope jku_intercept jkuNE_profile jkuNE_natNash, ?_,
    jkuOpt_profile, ?_, fun r hr => jku_sumExceeds hr⟩
  · rw [sumCost_eq_natCost jku_slope jku_intercept, jkuNE_sum]
    norm_num
  · rw [sumCost_eq_natCost jku_slope jku_intercept, jkuOpt_sum]
    norm_num

theorem upperFloor : Stmt_upperFloor := by
  intro c hc hup
  exact hup.2 jkuEx1 jku_valid jku_kUniform (jku_sumExceeds hc)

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
  strategies_nonempty _ := ⟨{0}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  slope_nonneg e := by rw [link_slope]; positivity
  intercept_nonneg e := by rw [link_intercept]; positivity

theorem link_kUniform (N : ℕ) : IsKUniformGame (linkGame N) := ⟨1, fun _ => rfl⟩

theorem linkBoth_profile : (linkGame 2).IsProfile linkBoth := by
  unfold Game.IsProfile
  decide +kernel

theorem linkSplit_profile : (linkGame 2).IsProfile linkSplit := by
  unfold Game.IsProfile
  decide +kernel

theorem linkBoth_natNash : ∀ i, ∀ S ∈ (linkGame 2).strategies i,
    natCost (linkGame 2) linkA linkB linkBoth i ≤
      natCost (linkGame 2) linkA linkB ((linkGame 2).deviate linkBoth i S) i := by
  decide +kernel

theorem linkSplit_natNash : ∀ i, ∀ S ∈ (linkGame 2).strategies i,
    natCost (linkGame 2) linkA linkB linkSplit i ≤
      natCost (linkGame 2) linkA linkB ((linkGame 2).deviate linkSplit i S) i := by
  decide +kernel

theorem linkBoth_sum : (∑ i, natCost (linkGame 2) linkA linkB linkBoth i) = 4 := by
  decide +kernel

theorem linkSplit_sum : (∑ i, natCost (linkGame 2) linkA linkB linkSplit i) = 3 := by
  decide +kernel

/-- `linkGame 2` exceeds every `r < 4/3`, through `linkBoth = ({0}, {0})`, `Sum = 4`, and
`linkSplit = ({0}, {1})`, `Sum = 3`. -/
theorem link2_sumExceeds {r : ℝ} (hr : r < 4 / 3) : sumExceeds (linkGame 2) r :=
  sumExceeds_of_natCost (link_slope 2) (link_intercept 2) linkBoth_profile linkBoth_natNash
    linkSplit_profile (by rw [linkBoth_sum, linkSplit_sum]; push_cast; linarith)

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

/-! ### `lowerBaseline` -/

/-- The quadratic `2 v x² + (14 v² - 19 v + 4) x + 2` is nonnegative for `x > 0` and
`0 < v < 1`: where the linear coefficient `b` is negative, `b² ≤ 16 v`, so the discriminant is
not positive. -/
theorem quad_nonneg {x v : ℝ} (hx : 0 < x) (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ 2 * v * x ^ 2 + (14 * v ^ 2 - 19 * v + 4) * x + 2 := by
  rcases le_or_gt 0 (14 * v ^ 2 - 19 * v + 4) with hb | hb
  · positivity
  · have h16 : (14 * v ^ 2 - 19 * v + 4) ^ 2 ≤ 16 * v := by
      nlinarith [mul_pos hv0 (sub_pos.2 hv1), sq_nonneg (v - 1 / 2), sq_nonneg (v - 3 / 4)]
    nlinarith [sq_nonneg (4 * v * x + (14 * v ^ 2 - 19 * v + 4))]

/-- `lowerValue α β ≤ 7/5` for all `α, β > 1`. With `x = α - 1`, `y = 1/x` and `u = 1/β`, the
claim is `14 u² - 9 u - 1 + 2 y + 2 x (1 - u) ≥ 0`, which is `quad_nonneg` at `v = 1 - u`,
divided by `x`. -/
theorem lowerValue_le {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) : lowerValue α β ≤ 7 / 5 := by
  have hx : 0 < α - 1 := sub_pos.2 hα
  have hb : 0 < β := by linarith
  have hu0 : 0 < 1 / β := by positivity
  have hu1 : 1 / β < 1 := by rw [div_lt_one hb]; exact hβ
  have hD : 0 < 2 / β ^ 2 + 1 - 1 / β + 1 / (α - 1) + α * (1 - 1 / β) := by
    have h2 : 0 < 1 / (α - 1) := by positivity
    have h3 : 0 < 2 / β ^ 2 := by positivity
    nlinarith
  unfold lowerValue
  rw [div_le_iff₀ hD]
  have hk := quad_nonneg (x := α - 1) (v := 1 - 1 / β) hx (by linarith) (by linarith)
  have hy : (α - 1) * (1 / (α - 1)) = 1 := by field_simp
  have hsq : 2 / β ^ 2 = 2 * (1 / β) ^ 2 := by ring
  rw [hsq]
  set u := 1 / β
  set y := 1 / (α - 1)
  set x := α - 1
  have hα' : α = x + 1 := by simp [x]
  rw [hα']
  have : 0 ≤ (2 * (1 - u) * x ^ 2 + (14 * (1 - u) ^ 2 - 19 * (1 - u) + 4) * x + 2) * y :=
    mul_nonneg hk (by positivity)
  nlinarith

theorem lowerValue_bddAbove :
    BddAbove (Set.range fun p : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2} => lowerValue p.1.1 p.1.2) :=
  ⟨7 / 5, by
    rintro _ ⟨p, rfl⟩
    exact lowerValue_le p.2.1 p.2.2⟩

theorem lowerValue_seven_thirds : lowerValue (7 / 3) (5 / 2) = 415 / 307 := by
  unfold lowerValue
  norm_num

theorem le_lowerBaseline : (415 / 307 : ℝ) ≤ lowerBaseline := by
  rw [← lowerValue_seven_thirds]
  exact le_ciSup lowerValue_bddAbove
    (⟨(7 / 3, 5 / 2), by norm_num⟩ : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2})

theorem lowerBaseline_le : lowerBaseline ≤ 7 / 5 := by
  have : Nonempty {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2} := ⟨⟨(2, 2), by norm_num⟩⟩
  exact ciSup_le fun p => lowerValue_le p.2.1 p.2.2

theorem lowerBaselineSup : Stmt_lowerBaselineSup :=
  ⟨lowerValue_seven_thirds, le_lowerBaseline, by
    have := lowerBaseline_le
    unfold upperBaseline
    linarith⟩

/-! ### The targets on misreadings -/

/-! #### Misreading 1 -/

theorem partialGame_valid : partialGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := le_rfl
  intercept_nonneg _ := le_rfl

theorem atMostOne_valid : atMostOne.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨∅, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem atLeastOne_valid : atLeastOne.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- If a set `T` of facilities is among the `k`-element sets, then `k` is its size. -/
theorem eq_card_of_mem {n k : ℕ} {T : Finset (Fin n)} {B : Finset (Finset (Fin n))}
    (hB : B = Finset.univ.powersetCard k) (hT : T ∈ B) : k = T.card := by
  rw [hB, Finset.mem_powersetCard] at hT
  exact hT.2.symm

theorem allKSets : Stmt_allKSets := by
  refine ⟨partialGame_valid, fun _ _ => rfl, by decide, ?_, atMostOne_valid, fun _ _ => rfl, ?_,
    atLeastOne_valid, fun _ _ => rfl, ?_, link_valid (by decide), link_kUniform 2, by decide⟩
  · rintro ⟨k, hk⟩
    have h := hk 0
    obtain rfl := eq_card_of_mem h (T := {0}) (by decide)
    revert h
    decide
  · rintro ⟨k, hk⟩
    have h := hk 0
    obtain rfl := eq_card_of_mem h (T := ∅) (by decide)
    revert h
    decide
  · rintro ⟨k, hk⟩
    have h := hk 0
    obtain rfl := eq_card_of_mem h (T := {0}) (by decide)
    revert h
    decide

/-! #### Misreading 2 -/

theorem mixedK_valid : mixedK.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by
    fin_cases i
    · exact ⟨{0}, by decide⟩
    · exact ⟨{0, 1}, by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem oneK : Stmt_oneK := by
  refine ⟨mixedK_valid, fun i => ?_, fun h => ?_, ?_⟩
  · fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · have h01 := h 0 1
    revert h01
    decide
  · rintro ⟨k, hk⟩
    have h0 := eq_card_of_mem (hk 0) (T := {0}) (by decide)
    have h1 := eq_card_of_mem (hk 1) (T := {0, 1}) (by decide)
    rw [h0] at h1
    revert h1
    decide

/-! #### Misreading 3 -/

theorem playersFree : Stmt_playersFree :=
  ⟨fun _ hN => ⟨link_valid hN, link_kUniform _⟩, rfl, link2_sumExceeds (by norm_num),
    ⟨linkGame 2, link_valid (by decide), link_kUniform 2⟩, rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl⟩

/-! #### Misreading 4 -/

theorem soloGame_valid (k : ℕ) : (soloGame k).Valid where
  numPlayers_pos := Nat.one_pos
  strategies_nonempty _ :=
    ⟨Finset.univ, Finset.mem_powersetCard.2 ⟨subset_rfl, by simp⟩⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- The slopes of `g2` as natural numbers. -/
abbrev g2A : Fin 3 → ℕ := ![1, 0, 0]

/-- The intercepts of `g2` as natural numbers. -/
abbrev g2B : Fin 3 → ℕ := ![0, 2, 0]

theorem g2_slope (e : Fin 3) : g2.slope e = g2A e := by
  fin_cases e <;> simp

theorem g2_intercept (e : Fin 3) : g2.intercept e = g2B e := by
  fin_cases e <;> simp

theorem g2_valid : g2.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 1}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  slope_nonneg e := by rw [g2_slope]; positivity
  intercept_nonneg e := by rw [g2_intercept]; positivity

/-- `g2` exceeds `1`, through `A = ({0, 2}, {0, 2})`, `Sum(A) = 4`, and `P = ({0, 2}, {1, 2})`,
`Sum(P) = 3`. -/
theorem g2_sumExceeds : sumExceeds g2 1 := by
  refine sumExceeds_of_natCost g2_slope g2_intercept (A := ![{0, 2}, {0, 2}])
    (P := ![{0, 2}, {1, 2}]) (by unfold Game.IsProfile; decide +kernel) (by decide +kernel)
    (by unfold Game.IsProfile; decide +kernel) ?_
  have h1 : (∑ i, natCost g2 g2A g2B ![{0, 2}, {1, 2}] i) = 3 := by decide +kernel
  have h2 : (∑ i, natCost g2 g2A g2B ![{0, 2}, {0, 2}] i) = 4 := by decide +kernel
  rw [h1, h2]
  norm_num

theorem kFree : Stmt_kFree := by
  refine ⟨fun k => ⟨soloGame_valid k, ⟨k, fun _ => rfl⟩, fun S hS => ?_⟩, link_valid (by decide),
    link_kUniform 2, link2_sumExceeds (by norm_num), g2_valid, ⟨2, fun _ => rfl⟩,
    g2_sumExceeds, fun h => ?_⟩
  · exact (Finset.mem_powersetCard.1 hS).2
  · have h1 := h.1
    have h2 := le_lowerBaseline
    push_cast at h1
    linarith

/-! #### Misreading 5 -/

theorem affineLatencies : Stmt_affineLatencies :=
  ⟨link_valid (by decide), link_kUniform 2, link2_sumExceeds (by norm_num), by simp, by simp,
    by simp⟩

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
  refine ⟨link_valid (by decide), link_kUniform 2, link2_sumExceeds (by norm_num), ?_⟩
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

theorem worstEquilibrium : Stmt_worstEquilibrium := by
  refine ⟨link_kUniform 2, link2_sumExceeds (by norm_num),
    isPureNash_of_natCost (link_slope 2) (link_intercept 2) linkBoth_profile linkBoth_natNash,
    ?_, isPureNash_of_natCost (link_slope 2) (link_intercept 2) linkSplit_profile
      linkSplit_natNash, fun Q hQ => ?_, ?_⟩
  · rw [sumCost_eq_natCost (link_slope 2) (link_intercept 2), linkBoth_sum]
    norm_num
  · rw [sumCost_eq_natCost (link_slope 2) (link_intercept 2) linkSplit, linkSplit_sum]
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

/-! #### Misreading 8 -/

theorem zeroGame_valid : zeroGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  slope_nonneg _ := le_rfl
  intercept_nonneg _ := le_rfl

theorem kZeroGame_valid : kZeroGame.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨∅, Finset.mem_powersetCard.2 ⟨Finset.empty_subset _, rfl⟩⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- Every profile of `kZeroGame` costs `0`: every strategy is empty. -/
theorem kZeroGame_sumCost {X : kZeroGame.Profile} (hX : kZeroGame.IsProfile X) :
    kZeroGame.sumCost X = 0 := by
  have h : ∀ i, X i = ∅ := fun i =>
    Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 (hX i)).2
  simp [Game.sumCost, Game.cost, h]

theorem strictRatio : Stmt_strictRatio := by
  refine ⟨link2_sumExceeds_iff, zeroGame_valid, ⟨1, fun _ => rfl⟩, ?_, kZeroGame_valid,
    ⟨0, fun _ => rfl⟩, ?_⟩
  · rintro r ⟨A, -, P, -, h⟩
    simp [Game.sumCost, Game.cost, Game.latency] at h
  · rintro r ⟨A, hA, P, hP, h⟩
    rw [kZeroGame_sumCost hA.1, kZeroGame_sumCost hP] at h
    simp at h

end LoopGT.AffineCongestion.Challenges.KUniformSymmetric.Calibration
