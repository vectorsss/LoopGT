module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostStrategySize.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# Calibration of the challenge `max_cost_strategy_size`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

The games of the calibration but `gameSlowLink` have the latencies `f_e(k) = k`, so a player's
cost is the natural number `∑_{e ∈ A_i} n_e(A)` (`cost_eq_natCost`), and the equilibria and the
costs of the concrete games are decided on natural numbers. Three general facts carry the rest:

* `maxExceeds_of_bounds`: an equilibrium `A` and a profile `P` with `a ≤ Max(A)`,
  `Max(P) ≤ b` and `t * b < a`, `a > 0`, show `maxExceeds G t`;
* `lt_one_of_maxExceeds`: in a valid game with one player, `maxExceeds G t` gives `t < 1`, since
  the equilibrium's cost is at most the cost of every other strategy;
* `privateLinks_maxExceeds`: `privateLinks N` exceeds every `t < 1`, through its only profile, of
  cost `1`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostStrategySize.Calibration

open LoopGT.AffineCongestion

/-! ### General facts -/

/-- `scaledMaxExceeds g G r` gets weaker as `r` decreases on valid games. -/
theorem scaledMaxExceeds_anti (g : ℕ → ℝ) {G : Game} (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : scaledMaxExceeds g G r) : scaledMaxExceeds g G r' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  refine ⟨A, hA, P, hP, lt_of_le_of_lt ?_ hlt⟩
  have hn : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have h1 : (G.numPlayers : ℝ) ^ r' ≤ (G.numPlayers : ℝ) ^ r :=
    Real.rpow_le_rpow_of_exponent_le hn hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    (G.maxCost_nonneg hG P)

/-- An equilibrium `A` and a profile `P` with `a ≤ Max(A)`, `Max(P) ≤ b`, `0 < a` and `t * b < a`
show `maxExceeds G t`. -/
theorem maxExceeds_of_bounds {G : Game} (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) {a b t : ℝ} (ha0 : 0 < a) (ha : a ≤ G.maxCost A)
    (hb : G.maxCost P ≤ b) (h : t * b < a) : maxExceeds G t := by
  refine ⟨A, hA, P, hP, ?_⟩
  have h0 := G.maxCost_nonneg hG P
  rcases le_or_gt 0 t with ht | ht
  · nlinarith [mul_le_mul_of_nonneg_left hb ht]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.le h0]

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

/-- A player's cost as a natural number, for latencies `f_e(k) = k`. -/
def natCost (G : Game) (A : G.Profile) (i : Fin G.numPlayers) : ℕ :=
  ∑ e ∈ A i, G.load A e

/-- With the latencies `f_e(k) = k`, a player's cost is `natCost`. -/
theorem cost_eq_natCost {G : Game} (h1 : ∀ e, G.slope e = 1) (h0 : ∀ e, G.intercept e = 0)
    (A : G.Profile) (i : Fin G.numPlayers) : G.cost A i = natCost G A i := by
  simp [Game.cost, Game.latency, natCost, h1, h0]

/-- With the latencies `f_e(k) = k`, a profile at which no player lowers its `natCost` is a pure
Nash equilibrium. -/
theorem isPureNash_of_natCost {G : Game} (h1 : ∀ e, G.slope e = 1)
    (h0 : ∀ e, G.intercept e = 0) {A : G.Profile} (hA : G.IsProfile A)
    (h : ∀ i, ∀ S ∈ G.strategies i, natCost G A i ≤ natCost G (G.deviate A i S) i) :
    G.IsPureNash A := by
  refine ⟨hA, fun i S hS => ?_⟩
  rw [cost_eq_natCost h1 h0, cost_eq_natCost h1 h0]
  exact_mod_cast h i S hS

/-- With the latencies `f_e(k) = k`, a pure Nash equilibrium lowers no player's `natCost`. -/
theorem natCost_le_of_isPureNash {G : Game} (h1 : ∀ e, G.slope e = 1)
    (h0 : ∀ e, G.intercept e = 0) {A : G.Profile} (hA : G.IsPureNash A) :
    ∀ i, ∀ S ∈ G.strategies i, natCost G A i ≤ natCost G (G.deviate A i S) i := by
  intro i S hS
  have := hA.2 i S hS
  rw [cost_eq_natCost h1 h0, cost_eq_natCost h1 h0] at this
  exact_mod_cast this

/-- With the latencies `f_e(k) = k`, a common bound on `natCost` bounds `Max`. -/
theorem maxCost_le_of_natCost {G : Game} (hG : G.Valid) (h1 : ∀ e, G.slope e = 1)
    (h0 : ∀ e, G.intercept e = 0) {A : G.Profile} {b : ℕ} (h : ∀ i, natCost G A i ≤ b) :
    G.maxCost A ≤ b :=
  G.maxCost_le hG fun i => by rw [cost_eq_natCost h1 h0]; exact_mod_cast h i

/-- With the latencies `f_e(k) = k`, `Max` is at least each `natCost`. -/
theorem natCost_le_maxCost {G : Game} (h1 : ∀ e, G.slope e = 1)
    (h0 : ∀ e, G.intercept e = 0) (A : G.Profile) (i : Fin G.numPlayers) :
    (natCost G A i : ℝ) ≤ G.maxCost A := by
  rw [← cost_eq_natCost h1 h0]
  exact G.cost_le_maxCost A i

/-! ### `privateLinks N` -/

theorem privateLinks_valid {N : ℕ} (hN : 1 ≤ N) : (privateLinks N).Valid where
  numPlayers_pos := hN
  strategies_nonempty i := ⟨{i}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem privateLinks_size (N : ℕ) : StrategySizeAtMost 1 (privateLinks N) := by
  intro i S hS
  rw [Finset.mem_singleton] at hS
  simp [hS]

/-- `privateLinks N`, `N ≥ 1`, exceeds every `t < 1`. -/
theorem privateLinks_maxExceeds {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t < 1) :
    maxExceeds (privateLinks N) t := by
  have hA : (privateLinks N).IsProfile fun i => {i} := fun i => Finset.mem_singleton_self _
  have hnat : ∀ i, natCost (privateLinks N) (fun i => {i}) i = 1 := by
    intro i
    simp [natCost, Game.load, Finset.filter_eq]
  have hNash : (privateLinks N).IsPureNash fun i => {i} := by
    refine isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) hA fun i S hS => ?_
    rw [Finset.mem_singleton] at hS
    subst hS
    simp [Game.deviate]
  refine maxExceeds_of_bounds (privateLinks_valid hN) hNash hA (a := 1) (b := 1) one_pos ?_ ?_
    (by linarith)
  · have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := privateLinks N)
      (fun i => {i}) ⟨0, hN⟩
    rw [hnat] at this
    exact_mod_cast this
  · exact_mod_cast maxCost_le_of_natCost (privateLinks_valid hN) (fun _ => rfl) (fun _ => rfl)
      fun i => (hnat i).le

/-! ### `gameG3` -/

theorem gameG3_valid : gameG3.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> exact ⟨{1}, by decide⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem gameG3_size : StrategySizeAtMost 1 gameG3 := by
  unfold StrategySizeAtMost
  decide

/-- `gameG3` exceeds every `t < 2`, through `A = ({0}, {0}, {1})` and `P = ({0}, {1}, {2})`. -/
theorem gameG3_maxExceeds {t : ℝ} (ht : t < 2) : maxExceeds gameG3 t := by
  have hA : gameG3.IsProfile ![{0}, {0}, {1}] := by unfold Game.IsProfile; decide
  have hP : gameG3.IsProfile ![{0}, {1}, {2}] := by unfold Game.IsProfile; decide
  have hNash : gameG3.IsPureNash ![{0}, {0}, {1}] :=
    isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) hA (by decide)
  refine maxExceeds_of_bounds gameG3_valid hNash hP (a := 2) (b := 1) two_pos ?_ ?_
    (by linarith)
  · have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := gameG3) ![{0}, {0}, {1}] 0
    have h2 : natCost gameG3 ![{0}, {0}, {1}] 0 = 2 := by decide
    rw [h2] at this
    exact_mod_cast this
  · exact_mod_cast maxCost_le_of_natCost gameG3_valid (fun _ => rfl) (fun _ => rfl)
      (A := ![{0}, {1}, {2}]) (b := 1) (by decide)

/-- `gameG3` does not exceed `9/5` for the sum: its pure Nash equilibria cost at most `5` and its
profiles at least `3`, which the eight profiles decide. -/
theorem gameG3_not_sumExceeds : ¬ sumExceeds gameG3 (9 / 5) := by
  rintro ⟨A, hA, P, hP, h⟩
  have key : ∀ a ∈ gameG3.strategies 0, ∀ b ∈ gameG3.strategies 1, ∀ c ∈ gameG3.strategies 2,
      (∀ i, ∀ S ∈ gameG3.strategies i, natCost gameG3 ![a, b, c] i ≤
        natCost gameG3 (gameG3.deviate ![a, b, c] i S) i) →
      ∑ i, natCost gameG3 ![a, b, c] i ≤ 5 := by
    decide
  have low : ∀ a ∈ gameG3.strategies 0, ∀ b ∈ gameG3.strategies 1, ∀ c ∈ gameG3.strategies 2,
      3 ≤ ∑ i, natCost gameG3 ![a, b, c] i := by
    decide
  have eta : ∀ X : gameG3.Profile, ![X 0, X 1, X 2] = X := fun X => by
    funext i
    fin_cases i <;> rfl
  have hsum : ∀ X : gameG3.Profile,
      gameG3.sumCost X = ((∑ i, natCost gameG3 X i : ℕ) : ℝ) := by
    intro X
    simp only [Game.sumCost, cost_eq_natCost (G := gameG3) (fun _ => rfl) (fun _ => rfl),
      Nat.cast_sum]
  have hA5 := key _ (hA.1 0) _ (hA.1 1) _ (hA.1 2)
  rw [eta] at hA5
  have hP3 := low _ (hP 0) _ (hP 1) _ (hP 2)
  rw [eta] at hP3
  have h5 := hA5 (natCost_le_of_isPureNash (fun _ => rfl) (fun _ => rfl) hA)
  rw [hsum, hsum] at h
  have h1 : ((∑ i, natCost gameG3 A i : ℕ) : ℝ) ≤ 5 := by exact_mod_cast h5
  have h2 : (3 : ℝ) ≤ ((∑ i, natCost gameG3 P i : ℕ) : ℝ) := by exact_mod_cast hP3
  linarith

/-! ### The other games -/

theorem gameG1_valid : gameG1.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem gamePair_valid : gamePair.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0, 1}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem gameTwoLinks_valid : gameTwoLinks.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_insert_self _ _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem gameSlowLink_valid : gameSlowLink.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_insert_self _ _⟩
  slope_nonneg e := by fin_cases e <;> norm_num
  intercept_nonneg _ := le_rfl

theorem gameIntercept_valid : gameIntercept.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := zero_le_one

theorem gameConstant_valid : gameConstant.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := le_rfl
  intercept_nonneg _ := zero_le_one

theorem emptyStrategy_valid : emptyStrategy.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨∅, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem ck05K2_valid : ck05K2.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> decide
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- `gameG1` exceeds every `t < 1`, through its only profile `({0})`, of cost `1`. -/
theorem gameG1_maxExceeds {t : ℝ} (ht : t < 1) : maxExceeds gameG1 t := by
  have hA : gameG1.IsProfile fun _ => {0} := fun _ => Finset.mem_singleton_self _
  have hNash : gameG1.IsPureNash fun _ => {0} :=
    isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) hA (by decide)
  refine maxExceeds_of_bounds gameG1_valid hNash hA (a := 1) (b := 1) one_pos ?_ ?_
    (by linarith)
  · have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := gameG1) (fun _ => {0}) 0
    have h1 : natCost gameG1 (fun _ => {0}) 0 = 1 := by decide
    rw [h1] at this
    exact_mod_cast this
  · exact_mod_cast maxCost_le_of_natCost gameG1_valid (fun _ => rfl) (fun _ => rfl)
      (A := fun _ => {0}) (b := 1) (by decide)

/-- `ck05K2` exceeds every `t < 2`, through `A = (P_1, A_2, A_3)`, of costs `(4, 2, 2)`, and
`P = (P_1, P_2, P_3)`, of costs `(2, 2, 2)`. -/
theorem ck05K2_maxExceeds {t : ℝ} (ht : t < 2) : maxExceeds ck05K2 t := by
  have hA : ck05K2.IsProfile ![{0, 1}, {0}, {1}] := by unfold Game.IsProfile; decide
  have hP : ck05K2.IsProfile ![{0, 1}, {2, 3}, {4, 5}] := by unfold Game.IsProfile; decide
  have hNash : ck05K2.IsPureNash ![{0, 1}, {0}, {1}] :=
    isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) hA (by decide)
  refine maxExceeds_of_bounds ck05K2_valid hNash hP (a := 4) (b := 2) (by norm_num) ?_ ?_
    (by linarith)
  · have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := ck05K2) ![{0, 1}, {0}, {1}] 0
    have h4 : natCost ck05K2 ![{0, 1}, {0}, {1}] 0 = 4 := by decide
    rw [h4] at this
    exact_mod_cast this
  · exact_mod_cast maxCost_le_of_natCost ck05K2_valid (fun _ => rfl) (fun _ => rfl)
      (A := ![{0, 1}, {2, 3}, {4, 5}]) (b := 2) (by decide)

/-! ### The targets -/

theorem lowerMonotone : Stmt_lowerMonotone := fun g _ hG _ _ hr h =>
  scaledMaxExceeds_anti g hG hr h

theorem upperMonotone : Stmt_upperMonotone := fun g _ hG _ _ hr h =>
  scaledMaxExceeds_anti g hG hr h

theorem upperFloor : Stmt_upperFloor := by
  intro c hc hup
  obtain ⟨g, hg, -, hnever⟩ := hup 1
  have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
  have hev : ∀ᶠ N : ℕ in Filter.atTop, g N / Real.log N < -(c : ℝ) / 2 :=
    hg (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN, hN2⟩ := (hev.and (Filter.eventually_ge_atTop 2)).exists
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have hgN : g N < -(c : ℝ) / 2 * Real.log N := (div_lt_iff₀ hlog).1 hN
  have hlt : (N : ℝ) ^ (c : ℝ) * Real.exp (g N) < 1 := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith [mul_neg_of_neg_of_pos hc' hlog]
  exact hnever (privateLinks N) (privateLinks_valid (by omega)) (privateLinks_size N)
    (privateLinks_maxExceeds (by omega) hlt)

theorem lowerBaselineHolds : Stmt_lowerBaselineHolds := by
  refine ⟨?_, fun N hN b hb => ?_⟩
  · show Filter.Tendsto (fun N : ℕ => (-1 : ℝ) / Real.log N) Filter.atTop (nhds 0)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨privateLinks N, privateLinks_valid hN, ⟨privateLinks_size N, rfl⟩,
    privateLinks_maxExceeds hN ?_⟩
  show (N : ℝ) ^ b * Real.exp (-1) < 1
  have hb0 : b ≤ 0 := by unfold lowerBaseline at hb; linarith
  have h1 : (N : ℝ) ^ b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) hb0
  have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h3 : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [Real.exp_pos (-1)]

theorem knownSqrtInstance : Stmt_knownSqrtInstance := by
  have hs : StrategySizeAtMost 2 ck05K2 := by
    unfold StrategySizeAtMost
    decide
  exact ⟨ck05K2_valid, hs, ⟨hs, rfl⟩, fun r hr => ck05K2_maxExceeds hr⟩

theorem playersFixed : Stmt_playersFixed := by
  refine ⟨fun s g r hg => ?_, ⟨gameG3, gameG3_valid, gameG3_size, ?_⟩⟩
  · rintro ⟨G, hG, ⟨-, hN⟩, h⟩
    have ht := lt_one_of_maxExceeds hG hN h
    simp only [hN, Nat.cast_one, Real.one_rpow, one_mul, Real.exp_lt_one_iff] at ht
    linarith
  · show maxExceeds gameG3 (((3 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp 0)
    exact gameG3_maxExceeds (by norm_num)

theorem sizeAtMost : Stmt_sizeAtMost := by
  refine ⟨fun s s' G hss h i S hS => (h i S hS).trans hss, gameG3_size, ?_, gamePair_valid, ?_⟩
  · unfold StrategySizeAtMost
    decide
  · unfold StrategySizeAtMost
    decide

theorem sizeOfStrategy : Stmt_sizeOfStrategy := by
  refine ⟨gameG3_size, gameG3_maxExceeds (by norm_num), by decide, by decide, by decide,
    gameTwoLinks_valid, ⟨?_, rfl⟩, rfl⟩
  unfold StrategySizeAtMost
  decide

theorem affineLatencies : Stmt_affineLatencies := by
  refine ⟨gameIntercept_valid, ?_, ⟨?_, rfl⟩, by norm_num, gameConstant_valid, ?_, ⟨?_, rfl⟩,
    by norm_num, rfl⟩ <;>
  · unfold StrategySizeAtMost
    decide

theorem maxNotSum : Stmt_maxNotSum := by
  refine ⟨?_, gameG3_not_sumExceeds⟩
  show maxExceeds gameG3 (((3 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp (Real.log (9 / 5)))
  rw [Real.exp_log (by norm_num)]
  exact gameG3_maxExceeds (by norm_num)

theorem asymmetric : Stmt_asymmetric :=
  ⟨gameG3_valid, gameG3_size, ⟨gameG3_size, rfl⟩, fun h => absurd (h 0 2) (by decide),
    gameG3_maxExceeds (by norm_num)⟩

theorem exceedsRelation : Stmt_exceedsRelation := by
  refine ⟨fun g r => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have ht := lt_one_of_maxExceeds gameG1_valid rfl h
    simp only [Nat.cast_one, Real.one_rpow, one_mul, Real.exp_lt_one_iff] at ht
    exact ht
  · show maxExceeds gameG1 (((1 : ℕ) : ℝ) ^ r * Real.exp (g 1))
    apply gameG1_maxExceeds
    simpa using h
  · have ht := lt_one_of_maxExceeds gameSlowLink_valid rfl h
    norm_num at ht

theorem parameters : Stmt_parameters := by
  refine ⟨?_, fun s N hs hN => ⟨privateLinks N, privateLinks_valid hN,
    ⟨fun i S hS => (privateLinks_size N i S hS).trans hs, rfl⟩⟩,
    fun s => ⟨emptyStrategy, emptyStrategy_valid, ?_⟩, ?_⟩
  · rintro ⟨G, hG, h0⟩
    have := (show Game.Valid G from hG).numPlayers_pos
    omega
  · intro i S hS
    rw [Finset.mem_singleton] at hS
    simp [hS]
  · intro g c h
    obtain ⟨G, hG, ⟨hs, -⟩, A, hA, P, hP, hlt⟩ := h 1 le_rfl (c - 1) (by linarith)
    have hG' : Game.Valid G := hG
    have hzero : ∀ X : G.Profile, G.IsProfile X → G.maxCost X ≤ 0 := fun X hX =>
      G.maxCost_le hG' fun i => by
        have : X i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hs i _ (hX i)))
        simp [Game.cost, this]
    have h1 := hzero A hA.1
    have hP0 : G.maxCost P = 0 := le_antisymm (hzero P hP) (G.maxCost_nonneg hG' P)
    rw [hP0, mul_zero] at hlt
    linarith

end LoopGT.AffineCongestion.Challenges.MaxCostStrategySize.Calibration
