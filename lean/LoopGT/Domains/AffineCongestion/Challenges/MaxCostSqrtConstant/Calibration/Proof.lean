module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration
public import LoopGT.Domains.AffineCongestion.Proofs

/-!
# Calibration of the challenge `max_cost_sqrt_constant`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

General facts carry most of the targets:

* `scaledMaxExceeds_anti`: the relation gets weaker as `r` decreases, since `Max(P) ≥ 0`;
* `not_maxExceeds_of_ge`: no valid game exceeds `1 + √(5N/2)` ([CK05], Theorem 5, the domain's
  `Game.maxCost_le_of_isPureNash`);
* `tendsto_one_div_sqrt`: `1 / √N → 0`, so a bounded error term is `o(√N)`;
* the games `gameG2` and `gameG3` have the latencies `f_e(k) = k`, so a player's cost is the
  natural number `natCost`, and their equilibria and costs are decided on natural numbers;
* `PadModel`: a model with `m` more players, each alone on a facility of its own with
  latency `0`. Padded this way, the construction of [CK05], Theorem 6, with `k = ⌊√N⌋` gives
  for every `N ≥ 1` a valid game with `N` players and ratio `k`, with `|k - √N| ≤ 1`
  (`lowerBaselineHolds`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration

open LoopGT.AffineCongestion

/-! ### General facts -/

/-- `scaledMaxExceeds g G r` gets weaker as `r` decreases on valid games. -/
theorem scaledMaxExceeds_anti (g : ℕ → ℝ) {G : Game} (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : scaledMaxExceeds g G r) : scaledMaxExceeds g G r' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  refine ⟨A, hA, P, hP, lt_of_le_of_lt ?_ hlt⟩
  have h1 : r' * Real.sqrt G.numPlayers ≤ r * Real.sqrt G.numPlayers :=
    mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) (G.maxCost_nonneg hG P)

/-- [CK05], Theorem 5: no valid game exceeds a threshold `t ≥ 1 + √(5N/2)`. -/
theorem not_maxExceeds_of_ge {G : Game} (hG : G.Valid) {t : ℝ}
    (ht : 1 + Real.sqrt (5 * G.numPlayers / 2) ≤ t) : ¬ maxExceeds G t := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have h := G.maxCost_le_of_isPureNash hG hA hP
  have h0 := G.maxCost_nonneg hG P
  nlinarith [mul_le_mul_of_nonneg_right ht h0]

/-- `√(5n/2) = √(5/2) * √n`. -/
theorem sqrt_five_mul_div_two (n : ℝ) :
    Real.sqrt (5 * n / 2) = Real.sqrt (5 / 2) * Real.sqrt n := by
  rw [← Real.sqrt_mul (by norm_num)]
  ring_nf

/-- `1 / √N → 0`. -/
theorem tendsto_one_div_sqrt :
    Filter.Tendsto (fun N : ℕ => 1 / Real.sqrt N) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun N : ℕ => Real.sqrt N) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun N => ?_
  simp [one_div]

/-- An error term bounded by `1` is `o(√N)`. -/
theorem isLittleOSqrt_of_abs_le {g : ℕ → ℝ} (hg : ∀ N, |g N| ≤ 1) : IsLittleOSqrt g := by
  refine squeeze_zero_norm (fun N => ?_) tendsto_one_div_sqrt
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (hg N) (Real.sqrt_nonneg _)

/-- An error term equal to an `o(√N)` one from some `N₀` on is `o(√N)`. -/
theorem isLittleOSqrt_of_eventually {g g' : ℕ → ℝ} (hg : IsLittleOSqrt g) (N₀ : ℕ)
    (h : ∀ N, N₀ ≤ N → g' N = g N) : IsLittleOSqrt g' := by
  refine hg.congr' (Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
  simp only [h N hN]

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

/-! ### Latencies `f_e(k) = k` -/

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

/-! ### `gameG2` -/

theorem gameG2_valid : gameG2.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> decide
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem gameG2_numPlayers : (gameG2.numPlayers : ℝ) = 3 := by norm_num

/-- Every profile of `gameG2` has costs at most `4`, and player `0` pays at least `2`. -/
theorem gameG2_natCost_bounds {X : gameG2.Profile} (hX : gameG2.IsProfile X) :
    (∀ i, natCost gameG2 X i ≤ 4) ∧ 2 ≤ natCost gameG2 X 0 := by
  have key : ∀ a ∈ gameG2.strategies 0, ∀ b ∈ gameG2.strategies 1, ∀ c ∈ gameG2.strategies 2,
      (∀ i, natCost gameG2 ![a, b, c] i ≤ 4) ∧ 2 ≤ natCost gameG2 ![a, b, c] 0 := by
    decide
  have eta : ![X 0, X 1, X 2] = X := by
    funext i
    fin_cases i <;> rfl
  have h := key _ (hX 0) _ (hX 1) _ (hX 2)
  rwa [eta] at h

/-- In `gameG2`, `Max(A) ≤ 2 * Max(P)` for all profiles `A` and `P`. -/
theorem gameG2_maxCost_le {A P : gameG2.Profile} (hA : gameG2.IsProfile A)
    (hP : gameG2.IsProfile P) : gameG2.maxCost A ≤ 2 * gameG2.maxCost P := by
  have h4 : gameG2.maxCost A ≤ (4 : ℕ) :=
    maxCost_le_of_natCost gameG2_valid (fun _ => rfl) (fun _ => rfl)
      (gameG2_natCost_bounds hA).1
  have h2 : ((natCost gameG2 P 0 : ℕ) : ℝ) ≤ gameG2.maxCost P :=
    natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) P 0
  have h2' : (2 : ℝ) ≤ natCost gameG2 P 0 := by exact_mod_cast (gameG2_natCost_bounds hP).2
  push_cast at h4
  linarith

/-- `gameG2` exceeds no `t ≥ 2`. -/
theorem gameG2_not_maxExceeds {t : ℝ} (ht : 2 ≤ t) : ¬ maxExceeds gameG2 t := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have h := gameG2_maxCost_le hA.1 hP
  have h0 := gameG2.maxCost_nonneg gameG2_valid P
  nlinarith [mul_le_mul_of_nonneg_right ht h0]

/-- The worst equilibrium of `gameG2`. -/
abbrev g2Eq : gameG2.Profile := ![{0, 1}, {0}, {1}]

/-- The optimum of `gameG2`. -/
abbrev g2Opt : gameG2.Profile := ![{0, 1}, {2, 3}, {4, 5}]

theorem g2Eq_isPureNash : gameG2.IsPureNash g2Eq :=
  isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) (by unfold Game.IsProfile; decide)
    (by decide)

theorem g2Opt_isPureNash : gameG2.IsPureNash g2Opt :=
  isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) (by unfold Game.IsProfile; decide)
    (by decide)

theorem g2Opt_maxCost_le : gameG2.maxCost g2Opt ≤ 2 := by
  exact_mod_cast maxCost_le_of_natCost gameG2_valid (fun _ => rfl) (fun _ => rfl)
    (A := g2Opt) (b := 2) (by decide)

theorem four_le_g2Eq_maxCost : 4 ≤ gameG2.maxCost g2Eq := by
  have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := gameG2) g2Eq 0
  have h4 : natCost gameG2 g2Eq 0 = 4 := by decide
  rw [h4] at this
  exact_mod_cast this

/-- `gameG2` exceeds every `t < 2`. -/
theorem gameG2_maxExceeds {t : ℝ} (ht : t < 2) : maxExceeds gameG2 t :=
  maxExceeds_of_bounds gameG2_valid g2Eq_isPureNash g2Opt_isPureNash.1 (a := 4) (b := 2)
    (by norm_num) four_le_g2Eq_maxCost g2Opt_maxCost_le (by linarith)

/-! ### `gameG3` -/

theorem gameG3_valid : gameG3.Valid where
  numPlayers_pos := by decide
  strategies_nonempty i := by fin_cases i <;> decide
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- The equilibrium of `gameG3`: two players on each facility of player `0`. -/
abbrev g3Eq : gameG3.Profile := ![{0, 1, 2}, {0}, {0}, {1}, {1}, {2}, {2}]

/-- The optimum of `gameG3`: every player on its own facilities. -/
abbrev g3Opt : gameG3.Profile :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}]

theorem g3Eq_isPureNash : gameG3.IsPureNash g3Eq := by
  refine isPureNash_of_natCost (fun _ => rfl) (fun _ => rfl) (by unfold Game.IsProfile; decide)
    fun i S hS => ?_
  fin_cases i <;> simp [gameG3] at hS <;> rcases hS with rfl | rfl <;> decide

theorem g3Opt_isProfile : gameG3.IsProfile g3Opt := by
  unfold Game.IsProfile
  decide

/-- `gameG3` exceeds every `t < 3`. -/
theorem gameG3_maxExceeds {t : ℝ} (ht : t < 3) : maxExceeds gameG3 t := by
  refine maxExceeds_of_bounds gameG3_valid g3Eq_isPureNash g3Opt_isProfile (a := 9) (b := 3)
    (by norm_num) ?_ ?_ (by linarith)
  · have := natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) (G := gameG3) g3Eq 0
    have h9 : natCost gameG3 g3Eq 0 = 9 := by decide
    rw [h9] at this
    exact_mod_cast this
  · exact_mod_cast maxCost_le_of_natCost gameG3_valid (fun _ => rfl) (fun _ => rfl)
      (A := g3Opt) (b := 3) (by decide)

theorem gameG3_scaled : scaledMaxExceeds (fun _ => 5 / 2) gameG3 0 :=
  gameG3_maxExceeds (by norm_num)

/-! ### `gameConstant` -/

theorem gameConstant_valid : gameConstant.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨_, Finset.mem_singleton_self _⟩
  slope_nonneg _ := le_rfl
  intercept_nonneg _ := zero_le_one

/-! ### Padding -/

namespace PadModel

variable {ι φ : Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [DecidableEq φ]

/-- The model `M` with `m` more players, each alone on a facility of its own with latency `0`. -/
def model (M : Model ι φ) (m : ℕ) : Model (ι ⊕ Fin m) (φ ⊕ Fin m) where
  strategies
    | .inl x => (M.strategies x).image fun S => S.map Function.Embedding.inl
    | .inr j => {{Sum.inr j}}
  slope := Sum.elim M.slope fun _ => 0
  intercept := Sum.elim M.intercept fun _ => 0

/-- A profile of `M`, with every added player on its own facility. -/
def profile (m : ℕ) (X : ι → Finset φ) : ι ⊕ Fin m → Finset (φ ⊕ Fin m)
  | .inl x => (X x).map Function.Embedding.inl
  | .inr j => {Sum.inr j}

omit [DecidableEq ι] [Fintype φ] in
theorem load_inl (m : ℕ) (X : ι → Finset φ) (f : φ) :
    (Model.load (profile m X) (Sum.inl f) : ℝ) = Model.load X f := by
  rw [Model.load_eq_sum, Model.load_eq_sum, Fintype.sum_sum_type]
  simp [profile]

omit [DecidableEq ι] [Fintype φ] in
theorem cost_inl (M : Model ι φ) (m : ℕ) (X : ι → Finset φ) (x : ι) :
    (model M m).cost (profile m X) (Sum.inl x) = M.cost X x := by
  unfold Model.cost
  rw [show profile m X (Sum.inl x) = (X x).map Function.Embedding.inl from rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold Model.latency
  rw [Function.Embedding.inl_apply, load_inl]
  rfl

omit [DecidableEq ι] [Fintype φ] in
theorem cost_inr (M : Model ι φ) (m : ℕ) (X : ι → Finset φ) (j : Fin m) :
    (model M m).cost (profile m X) (Sum.inr j) = 0 := by
  simp [Model.cost, profile, model, Model.latency]

omit [Fintype ι] [Fintype φ] [DecidableEq φ] in
theorem update_inl (m : ℕ) (X : ι → Finset φ) (x : ι) (T : Finset φ) :
    Function.update (profile m X) (Sum.inl x) (T.map Function.Embedding.inl) =
      profile m (Function.update X x T) := by
  funext z
  rcases z with y | j
  · by_cases hy : y = x
    · subst hy
      simp [profile]
    · rw [Function.update_of_ne (by simpa using hy)]
      simp [profile, Function.update_of_ne hy]
  · rw [Function.update_of_ne (by simp)]
    rfl

omit [Fintype φ] in
theorem isNash (M : Model ι φ) (m : ℕ) {X : ι → Finset φ}
    (hN : ∀ x, ∀ T ∈ M.strategies x, M.cost X x ≤ M.cost (Function.update X x T) x) :
    ∀ z, ∀ T ∈ (model M m).strategies z,
      (model M m).cost (profile m X) z ≤
        (model M m).cost (Function.update (profile m X) z T) z := by
  intro z T hT
  rcases z with x | j
  · simp only [model, Finset.mem_image] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    rw [update_inl, cost_inl, cost_inl]
    exact hN x S hS
  · simp only [model, Finset.mem_singleton] at hT
    subst hT
    rw [show ({Sum.inr j} : Finset (φ ⊕ Fin m)) = profile m X (Sum.inr j) from rfl,
      Function.update_eq_self]

omit [Fintype ι] [DecidableEq ι] [Fintype φ] in
theorem mem_strategies (M : Model ι φ) (m : ℕ) {X : ι → Finset φ}
    (hX : ∀ x, X x ∈ M.strategies x) : ∀ z, profile m X z ∈ (model M m).strategies z := by
  intro z
  rcases z with x | j
  · exact Finset.mem_image_of_mem _ (hX x)
  · exact Finset.mem_singleton_self _

end PadModel

/-! ### The padded construction of [CK05], Theorem 6 -/

namespace PaddedCK05

open MaxLowerBound

/-- [CK05]'s game with parameter `k`, with `m` more players that pay nothing. -/
abbrev model (k m : ℕ) : Model (Player k ⊕ Fin m) (Fac k ⊕ Fin m) :=
  PadModel.model (MaxLowerBound.model k) m

theorem valid {k m n : ℕ} (e : Player k ⊕ Fin m ≃ Fin n) : ((model k m).toGame e).Valid :=
  haveI : Nonempty (Player k ⊕ Fin m) := ⟨Sum.inl none⟩
  (model k m).valid_toGame e
    (fun z => by
      rcases z with x | j
      · obtain ⟨S, hS⟩ : ((MaxLowerBound.model k).strategies x).Nonempty := by
          rcases x with _ | p <;> simp [MaxLowerBound.model]
        exact ⟨_, Finset.mem_image_of_mem _ hS⟩
      · exact ⟨_, Finset.mem_singleton_self _⟩)
    (fun f => by
      rcases f with (l | p) | j <;> simp [PadModel.model, MaxLowerBound.model])
    (fun f => by rcases f with f | j <;> simp [PadModel.model, MaxLowerBound.model])

/-- The padded game exceeds every `t < k`. -/
theorem maxExceeds_of_lt {k m n : ℕ} (hk : 1 ≤ k) (e : Player k ⊕ Fin m ≃ Fin n) {t : ℝ}
    (ht : t < k) : maxExceeds ((model k m).toGame e) t := by
  have hXA : ∀ x, eqProfile k x ∈ (MaxLowerBound.model k).strategies x := fun x => by
    rcases x with _ | p <;> simp [MaxLowerBound.model, eqProfile]
  have hXP : ∀ x, optProfile k x ∈ (MaxLowerBound.model k).strategies x := fun x => by
    rcases x with _ | p <;> simp [MaxLowerBound.model, optProfile]
  refine ⟨(model k m).lift e (PadModel.profile m (eqProfile k)),
    (model k m).isPureNash_lift e (PadModel.mem_strategies _ m hXA)
      (PadModel.isNash _ m (isNash hk)),
    (model k m).lift e (PadModel.profile m (optProfile k)),
    (model k m).isProfile_lift e (PadModel.mem_strategies _ m hXP), ?_⟩
  rw [Model.maxCost_lift, Model.maxCost_lift]
  have : Nonempty (Player k ⊕ Fin m) := ⟨Sum.inl none⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hP : (⨆ z, (model k m).cost (PadModel.profile m (optProfile k)) z) = k := by
    refine le_antisymm (ciSup_le fun z => ?_) ?_
    · rcases z with x | j
      · rw [PadModel.cost_inl, cost_optProfile]
      · rw [PadModel.cost_inr]
        exact hk0.le
    · rw [← cost_optProfile (k := k) none, ← PadModel.cost_inl _ m]
      exact le_ciSup (Set.finite_range _).bddAbove (Sum.inl none)
  have hA : (k : ℝ) * k ≤ ⨆ z, (model k m).cost (PadModel.profile m (eqProfile k)) z := by
    rw [← cost_eqProfile_none hk, ← PadModel.cost_inl _ m]
    exact le_ciSup (Set.finite_range _).bddAbove (Sum.inl none)
  rw [hP]
  nlinarith

/-- For every `N ≥ 1` and `k = ⌊√N⌋`, a valid game with `N` players exceeds every `t < k`. -/
theorem exists_game {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t < Nat.sqrt N) :
    ∃ G : Game, G.Valid ∧ G.numPlayers = N ∧ maxExceeds G t := by
  set k := Nat.sqrt N with hk
  have hk1 : 1 ≤ k := Nat.sqrt_pos.2 hN
  have hk2 : k ^ 2 ≤ N := Nat.sqrt_le' N
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hcard : Fintype.card (Player k ⊕ Fin (N - (k ^ 2 - k + 1))) = N := by
    rw [Fintype.card_sum, card_players, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨_, valid e, rfl, maxExceeds_of_lt hk1 e ht⟩

end PaddedCK05

/-! ### Monotonicity -/

theorem lowerMonotone : Stmt_lowerMonotone := fun g _ hG _ _ hr h =>
  scaledMaxExceeds_anti g hG hr h

theorem upperMonotone : Stmt_upperMonotone := fun g _ hG _ _ hr h =>
  scaledMaxExceeds_anti g hG hr h

/-! ### The sides as a whole -/

theorem upperFloor : Stmt_upperFloor := by
  rintro c hc ⟨g, hg, -, hnever⟩
  have hc' : (c : ℝ) < 1 := hc
  have hδ : 0 < 1 - (c : ℝ) := by linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hg.eventually (Metric.ball_mem_nhds 0 hδ))
  obtain ⟨k, hk⟩ : ∃ k, k = M + 2 := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = k ^ 2 - k + 1 := ⟨_, rfl⟩
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  obtain ⟨hNk, hMN, hN1⟩ : N ≤ k ^ 2 ∧ M ≤ N ∧ 1 ≤ N := by
    have h2k : 2 * k ≤ k ^ 2 := by nlinarith
    rw [hNdef]
    generalize k ^ 2 = q at hkk h2k ⊢
    omega
  by_cases ht : (c : ℝ) * Real.sqrt N + g N < k
  · obtain ⟨G, hG, hGN, hex⟩ := maxLowerBound k (by omega) _ ht
    refine hnever G hG trivial ?_
    unfold scaledMaxExceeds
    rw [hGN, ← hNdef]
    exact hex
  · rw [not_lt] at ht
    have hsqrt : Real.sqrt N ≤ k := by
      rw [show (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) from (Real.sqrt_sq (Nat.cast_nonneg k)).symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hNk)
    have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN1)
    have h1 := hM N hMN
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    have h2 : 1 - (c : ℝ) ≤ g N / Real.sqrt N := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith [h1.2]

theorem lowerCeiling : Stmt_lowerCeiling := by
  rintro c hc ⟨g, hg, hall⟩
  set s := Real.sqrt (5 / 2) with hs
  have hc' : s < (c : ℝ) := hc
  set δ := ((c : ℝ) - s) / 2 with hδdef
  have hδ : 0 < δ := by linarith
  have hε : 0 < δ / 2 := by linarith
  have h1 := hg.eventually (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  have h2 := tendsto_one_div_sqrt.eventually (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  obtain ⟨N, hN1, hgN, hoN⟩ := ((Filter.eventually_ge_atTop 1).and (h1.and h2)).exists
  obtain ⟨-, hlim⟩ := hall N hN1
  obtain ⟨G, hG, hGN, hex⟩ := hlim (s + δ) (by linarith)
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN1)
  have hlt : (s + δ) * Real.sqrt N + g N < 1 + s * Real.sqrt N := by
    by_contra h
    rw [not_lt] at h
    refine not_maxExceeds_of_ge hG ?_ hex
    rw [hGN, sqrt_five_mul_div_two]
    exact h
  have hgN' : -(δ / 2) * Real.sqrt N < g N := by
    have := hgN.1
    rwa [lt_div_iff₀ hpos] at this
  have hoN' : 1 < δ / 2 * Real.sqrt N := by
    have := hoN.2
    rwa [div_lt_iff₀ hpos] at this
  nlinarith

theorem lowerBaselineHolds : Stmt_lowerBaselineHolds := by
  refine ⟨fun N => (Nat.sqrt N : ℝ) - Real.sqrt N, isLittleOSqrt_of_abs_le fun N => ?_,
    fun N hN b hb => ?_⟩
  · have h1 := Real.nat_sqrt_le_real_sqrt (a := N)
    have h2 := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
    rw [abs_le]
    constructor <;> linarith
  · have hb' : b < 1 := hb
    have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    obtain ⟨G, hG, hGN, hex⟩ :=
      PaddedCK05.exists_game hN (t := b * Real.sqrt N + ((Nat.sqrt N : ℝ) - Real.sqrt N))
        (by nlinarith)
    refine ⟨G, hG, hGN, ?_⟩
    unfold scaledMaxExceeds
    rw [hGN]
    exact hex

/-! ### `known` -/

theorem knownCK05K2 : Stmt_knownCK05K2 :=
  ⟨gameG2_valid, rfl, fun _ hr => gameG2_maxExceeds hr, gameG2_not_maxExceeds le_rfl⟩

/-! ### `distinguish` -/

theorem singleInstance : Stmt_singleInstance := by
  refine ⟨?_, fun N₀ hN₀ c => ⟨?_, ?_⟩⟩
  · refine gameG2_maxExceeds ?_
    rw [gameG2_numPlayers]
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 := Real.sqrt_nonneg 3
    nlinarith
  · rintro ⟨g, hg, hall⟩
    refine ⟨(hall 1 le_rfl).1, g, hg, fun N hN b hb => ?_⟩
    obtain ⟨G, hG, hGN, hex⟩ := (hall N (le_trans hN₀ hN)).2 b hb
    exact ⟨G, hG, hGN, hex⟩
  · rintro ⟨hc, g, hg, hall⟩
    refine ⟨fun N => if N < N₀ then -((c : ℝ) * Real.sqrt N) else g N,
      isLittleOSqrt_of_eventually hg N₀ fun N hN => ite_eq_right (not_lt.2 hN),
      fun N hN => ⟨hc, fun b hb => ?_⟩⟩
    by_cases hlt : N < N₀
    · have hpos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
      obtain ⟨G, hG, hGN, hex⟩ :=
        PaddedCK05.exists_game hN (t := b * Real.sqrt N + -((c : ℝ) * Real.sqrt N)) (by
          have : (1 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 hN
          nlinarith)
      refine ⟨G, hG, hGN, ?_⟩
      unfold scaledMaxExceeds
      rw [hGN]
      dsimp only
      rw [ite_eq_left hlt]
      exact hex
    · obtain ⟨G, hG, hGN, hex⟩ := hall N (not_lt.1 hlt) b hb
      refine ⟨G, hG, hGN, ?_⟩
      unfold scaledMaxExceeds at hex ⊢
      rw [hGN] at hex ⊢
      dsimp only
      rw [ite_eq_right hlt]
      exact hex

theorem errorTerm : Stmt_errorTerm := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  refine ⟨?_, ?_, isLittleOSqrt_of_abs_le fun _ => by norm_num, ?_⟩
  · refine gameG2_maxExceeds ?_
    rw [gameG2_numPlayers]
    nlinarith
  · refine gameG2_not_maxExceeds ?_
    rw [gameG2_numPlayers]
    nlinarith
  refine ⟨⟨gameConstant, gameConstant_valid, trivial⟩, fun G hG _ => ?_⟩
  refine not_maxExceeds_of_ge hG ?_
  rw [sqrt_five_mul_div_two]
  unfold upperBaseline
  linarith

theorem fixedN : Stmt_fixedN := by
  refine ⟨⟨gameConstant, gameConstant_valid, trivial⟩, fun N₀ c => ?_⟩
  constructor
  · rintro ⟨g, hg, hc, hnever⟩
    exact ⟨hc, g, hg, fun G hG _ => hnever G hG trivial⟩
  · rintro ⟨hc, g, hg, hnever⟩
    refine ⟨fun N => if N < N₀ then 1 + Real.sqrt (5 * N / 2) - c * Real.sqrt N else g N,
      isLittleOSqrt_of_eventually hg N₀ fun N hN => ite_eq_right (not_lt.2 hN), hc,
      fun G hG _ => ?_⟩
    unfold scaledMaxExceeds
    dsimp only
    by_cases hlt : G.numPlayers < N₀
    · rw [ite_eq_left hlt]
      exact not_maxExceeds_of_ge hG (by linarith)
    · rw [ite_eq_right hlt]
      exact hnever G hG (not_lt.1 hlt)

theorem realSqrt : Stmt_realSqrt := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  refine ⟨?_, ?_⟩
  · refine gameG2_not_maxExceeds ?_
    rw [gameG2_numPlayers]
    nlinarith
  · refine gameG2_maxExceeds ?_
    rw [gameG2_numPlayers]
    nlinarith

theorem maxNotSum : Stmt_maxNotSum :=
  ⟨gameG3_scaled, fun G hG => sumUpperBound.2 G hG trivial⟩

theorem allGames : Stmt_allGames := by
  refine ⟨gameG3_valid, rfl, ?_, gameG3_scaled, fun G hG hS => symmetricMaxUpperBound.2 G hG hS,
    gameConstant_valid, rfl, rfl, ?_⟩
  · intro h
    have := h 0 1
    revert this
    decide
  · rintro c ⟨g, hg, -, hnever⟩
    exact ⟨g, hg, fun G hG => hnever G hG trivial, hnever _ gameG3_valid trivial,
      hnever _ gameConstant_valid trivial⟩

theorem someEquilibrium : Stmt_someEquilibrium := by
  refine ⟨gameG2_maxExceeds (by norm_num), g2Opt, g2Opt_isPureNash, fun P hP => ?_⟩
  have h2 : ((natCost gameG2 P 0 : ℕ) : ℝ) ≤ gameG2.maxCost P :=
    natCost_le_maxCost (fun _ => rfl) (fun _ => rfl) P 0
  have h2' : (2 : ℝ) ≤ natCost gameG2 P 0 := by exact_mod_cast (gameG2_natCost_bounds hP).2
  linarith [g2Opt_maxCost_le]

theorem everyN : Stmt_everyN := by
  rintro c ⟨g, hg, hall⟩
  exact ⟨g, hg, fun N hN b hb => (hall N hN).2 b hb⟩

end LoopGT.AffineCongestion.Challenges.MaxCostSqrtConstant.Calibration
