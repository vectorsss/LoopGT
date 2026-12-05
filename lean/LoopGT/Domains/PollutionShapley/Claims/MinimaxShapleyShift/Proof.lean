module

public import LoopGT.Domains.PollutionShapley.Claims.MinimaxShapleyShift
public import LoopGT.Domains.PollutionShapley.Claims.MinimaxShapleyShift.Weights
public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-!
# Claim `minimax_shapley_shift`: proof

Agent-editable. `minimaxShapleyShift` proves `Stmt_minimaxShapleyShift`. Helper lemmas go here or in other files of
this folder, in the claim's namespace. The domain's module does not depend on this file:
`python -m loopgt audit pollution_shapley` builds it on its own.

The proof. The cost of a coalition `K` increases with every outsider's emission, so the worst
case for `K` is that every outsider emits `ē_j` at all times, and the characteristic function of
von Neumann and Morgenstern is the value of `K` when the outsiders emit `ē`:
`flowCost K x̂ / ρ + a_k S` with `x̂ = bestEmissions K ē`. It differs from the characteristic
function at the Nash equilibrium only in the outsiders' emissions, by
`a_k / ρ · Σ_{j ∉ K} m_j`. The Shapley value of that difference is computed in `Weights.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.MinimaxShapleyShift

open MeasureTheory Set Real Finset
open LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction

variable {G : Game}

/-- The members of `K` follow `e`, the others emit `ē_j` at all times. -/
def worstProfile (G : Game) (K : Finset (Fin G.numPlayers)) (e : G.Emissions) : G.Emissions :=
  fun j τ => if j ∈ K then e j τ else G.maxEmission j

theorem admissible_worstProfile (hG : G.Valid) (K : Finset (Fin G.numPlayers)) {e : G.Emissions}
    (he : G.Admissible e) : G.Admissible (worstProfile G K e) := by
  intro j
  by_cases hj : j ∈ K
  · have h : worstProfile G K e j = e j := funext fun τ => by simp [worstProfile, hj]
    rw [h]
    exact he j
  · have h : worstProfile G K e j = fun _ => G.maxEmission j :=
      funext fun τ => by simp [worstProfile, hj]
    rw [h]
    exact ⟨measurable_const, fun _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩⟩

/-- The worst case for `K` is that every outsider emits `ē_j`. -/
theorem worstCost_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers)) {e : G.Emissions}
    (he : G.Admissible e) (S t : ℝ) :
    worstCost G K e S t = G.coalitionCost K (worstProfile G K e) S t := by
  have hw := admissible_worstProfile hG K he
  apply IsGreatest.csSup_eq
  refine ⟨⟨worstProfile G K e, hw, fun i hi => funext fun τ => by simp [worstProfile, hi], rfl⟩,
    ?_⟩
  rintro c ⟨e', he', hK, rfl⟩
  obtain ⟨hint', heq'⟩ :=
    coalitionCost_eq hG (fun i => (he' i).1) (abs_le_of_admissible hG he') K S t
  obtain ⟨hintw, heqw⟩ :=
    coalitionCost_eq hG (fun i => (hw i).1) (abs_le_of_admissible hG hw) K S t
  rw [heq', heqw]
  gcongr ?_ + _
  refine setIntegral_mono_on hint' hintw measurableSet_Ioi
    (fun τ _ => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  unfold flowCost
  have hmem : ∑ i ∈ K, G.emissionCost i (e' i τ) =
      ∑ i ∈ K, G.emissionCost i (worstProfile G K e i τ) :=
    sum_congr rfl (fun i hi => by simp [worstProfile, hi, hK i hi])
  rw [hmem]
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (margDamage_nonneg hG _))
  show e' j τ ≤ worstProfile G K e j τ
  by_cases hj : j ∈ K
  · simp [worstProfile, hj, hK j hj]
  · simp only [worstProfile, hj, ite_false]
    exact ((he' j).2 τ).2

/-- The characteristic function of von Neumann and Morgenstern is the value of `K` when the
outsiders emit `ē`. -/
theorem minimaxCharFun_eq_cost (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    minimaxCharFun G K S t =
      G.flowCost K (G.bestEmissions K G.maxEmission) / G.discountRate +
        G.margDamage K.card * S := by
  have hb : ∀ j ∉ K, 0 ≤ G.maxEmission j ∧ G.maxEmission j ≤ G.maxEmission j :=
    fun j _ => ⟨hG.maxEmission_nonneg j, le_rfl⟩
  have hfix := fixesOutside_best hG K hb
  rw [← coalitionCost_const hG]
  apply IsLeast.csInf_eq
  refine ⟨⟨_, hfix.1, ?_⟩, ?_⟩
  · rw [worstCost_eq hG K hfix.1]
    congr 1
    funext j τ
    by_cases hj : j ∈ K
    · simp [worstProfile, hj]
    · simp [worstProfile, constEmissions, bestEmissions, hj]
  · rintro c ⟨e, he, rfl⟩
    rw [worstCost_eq hG K he]
    exact coalitionCost_best_le hG
      ⟨admissible_worstProfile hG K he, fun j hj τ => by simp [worstProfile, hj]⟩ S t

theorem margDamage_one_div : G.margDamage 1 / G.costCoeff = nashThreshold G := by
  unfold margDamage nashThreshold
  rw [div_div]; ring

/-- `m_j = ē_j - e_j^N`. -/
theorem nashAbatement_eq (j : Fin G.numPlayers) :
    nashAbatement G j = G.maxEmission j - G.nashEmissions j := by
  unfold nashAbatement nashEmissions optEmission
  rw [margDamage_one_div, max_def, min_def]
  split_ifs <;> linarith

/-- The characteristic function of von Neumann and Morgenstern exceeds that at the Nash
equilibrium by `a_k / ρ · Σ_{j ∉ K} m_j`. -/
theorem minimaxCharFun_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    minimaxCharFun G K S t = G.charFun G.nashEmissions K S t +
      G.margDamage K.card / G.discountRate *
        ((∑ j, nashAbatement G j) - ∑ j ∈ K, nashAbatement G j) := by
  rw [minimaxCharFun_eq_cost hG, charFun_eq hG, valueConst]
  have hmem : ∑ i ∈ K, G.emissionCost i (G.bestEmissions K G.maxEmission i) =
      ∑ i ∈ K, G.emissionCost i (G.bestEmissions K G.nashEmissions i) :=
    sum_congr rfl (fun i hi => by simp [bestEmissions, hi])
  have hsum : ∑ j, G.bestEmissions K G.maxEmission j =
      ∑ j, G.bestEmissions K G.nashEmissions j +
        ((∑ j, nashAbatement G j) - ∑ j ∈ K, nashAbatement G j) := by
    have hpt : ∀ j, G.bestEmissions K G.maxEmission j =
        G.bestEmissions K G.nashEmissions j +
          (nashAbatement G j - if j ∈ K then nashAbatement G j else 0) := by
      intro j
      by_cases hj : j ∈ K
      · simp [bestEmissions, hj]
      · simp [bestEmissions, hj, nashAbatement_eq]
    rw [sum_congr rfl (fun j _ => hpt j), sum_add_distrib, sum_sub_distrib, sum_ite_mem,
      Finset.univ_inter]
  unfold flowCost
  rw [hmem, hsum]
  have hρ := hG.discountRate_pos
  field_simp
  ring

/-- The Shapley values differ by the shift. -/
theorem minimaxShapley_eq (hG : G.Valid) (i : Fin G.numPlayers) (S t : ℝ) :
    minimaxShapley G i S t = G.shapley G.nashEmissions i S t + shapleyShift G i := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  set c := G.damageCoeff / (G.discountRate * (G.discountRate + G.absorptionRate)) with hc_def
  have hshift : shapleyShift G i =
      c * (((∑ j, nashAbatement G j) - (G.numPlayers : ℝ) * nashAbatement G i) / 2) := by
    unfold shapleyShift; rw [hc_def]; field_simp
  unfold minimaxShapley shapley
  rw [hshift, ← sum_weight_shift i (nashAbatement G), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun K hK => ?_)
  have hiK : i ∈ K := (mem_filter.mp hK).2
  have hk1 : 1 ≤ K.card := card_pos.mpr ⟨i, hiK⟩
  rw [minimaxCharFun_eq hG, minimaxCharFun_eq hG, card_erase_of_mem hiK,
    ← add_sum_erase K _ hiK]
  unfold weight margDamage
  rw [Nat.cast_sub hk1, hc_def]
  field_simp
  ring

/-- The IDPs differ by `ρ` times the shift. -/
theorem minimaxIdp_eq (hG : G.Valid) (eI : G.Emissions) (i : Fin G.numPlayers) (t : ℝ) :
    minimaxIdp G eI i t = G.idp G.nashEmissions eI i t + G.discountRate * shapleyShift G i := by
  unfold minimaxIdp idp
  have hf : (fun τ => minimaxShapley G i (G.coopStock eI τ) τ) =
      fun τ => G.shapley G.nashEmissions i (G.coopStock eI τ) τ + shapleyShift G i :=
    funext fun τ => minimaxShapley_eq hG i _ τ
  rw [hf, derivWithin_add_const, minimaxShapley_eq hG]
  ring

/-- The shifts all vanish if and only if all Nash abatements are equal. -/
theorem shapleyShift_eq_zero_iff (hG : G.Valid) :
    (∀ i, shapleyShift G i = 0) ↔ ∀ i j, nashAbatement G i = nashAbatement G j := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have hπ := hG.damageCoeff_pos
  have hcoef : 0 < G.damageCoeff /
      (2 * G.discountRate * (G.discountRate + G.absorptionRate)) := by positivity
  have hn : (0 : ℝ) < G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  constructor
  · intro h i j
    have hi := h i
    have hj := h j
    unfold shapleyShift at hi hj
    rcases mul_eq_zero.mp hi with h0 | hi'
    · exact absurd h0 hcoef.ne'
    rcases mul_eq_zero.mp hj with h0 | hj'
    · exact absurd h0 hcoef.ne'
    exact mul_left_cancel₀ hn.ne' (by linarith)
  · intro h i
    unfold shapleyShift
    have hsum : ∑ j, nashAbatement G j = (G.numPlayers : ℝ) * nashAbatement G i := by
      rw [sum_congr rfl (fun j _ => h j i)]
      simp
    rw [hsum, sub_self, mul_zero]

/-- All Nash abatements are equal if and only if every `ē_i` is at least the threshold, or all
`ē_i` are equal. -/
theorem nashAbatement_const_iff :
    (∀ i j, nashAbatement G i = nashAbatement G j) ↔
      ((∀ i, nashThreshold G ≤ G.maxEmission i) ∨
        ∀ i j, G.maxEmission i = G.maxEmission j) := by
  constructor
  · intro h
    by_cases hall : ∀ i, nashThreshold G ≤ G.maxEmission i
    · exact Or.inl hall
    · right
      simp only [not_forall, not_le] at hall
      obtain ⟨k, hk⟩ := hall
      have hmk : nashAbatement G k = G.maxEmission k := min_eq_left hk.le
      have he : ∀ i, G.maxEmission i = G.maxEmission k := fun i => by
        have := h i k
        rw [hmk] at this
        unfold nashAbatement at this
        rcases min_choice (G.maxEmission i) (nashThreshold G) with hc | hc <;> rw [hc] at this
        · exact this
        · linarith
      intro i j
      rw [he i, he j]
  · rintro (h | h) i j
    · unfold nashAbatement
      rw [min_eq_right (h i), min_eq_right (h j)]
    · unfold nashAbatement
      rw [h i j]

/-- A valid game with two players, `ē = (0, 1)`, in which player `0` has a nonzero shift. -/
def witnessGame : Game where
  numPlayers := 2
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := ![0, 1]
  initialStock := 0

theorem witnessGame_valid : witnessGame.Valid where
  numPlayers_pos := by norm_num [witnessGame]
  discountRate_pos := by norm_num [witnessGame]
  absorptionRate_pos := by norm_num [witnessGame]
  costCoeff_pos := by norm_num [witnessGame]
  damageCoeff_pos := by norm_num [witnessGame]
  maxEmission_nonneg := fun i => by fin_cases i <;> simp [witnessGame]
  initialStock_nonneg := by norm_num [witnessGame]

/-- Player `0` of `witnessGame`. -/
def witnessPlayer : Fin witnessGame.numPlayers := ⟨0, by show 0 < 2; norm_num⟩

theorem witnessGame_shift : shapleyShift witnessGame witnessPlayer ≠ 0 := by
  unfold shapleyShift nashAbatement nashThreshold
  change (1 : ℝ) / (2 * 1 * (1 + 1)) *
      ((∑ j : Fin 2, min (![0, 1] j) (1 / (1 * (1 + 1)))) -
        ((2 : ℕ) : ℝ) * min (![(0 : ℝ), 1] 0) (1 / (1 * (1 + 1)))) ≠ 0
  simp [Fin.sum_univ_two]
  norm_num

theorem minimaxShapleyShift : Stmt_minimaxShapleyShift := by
  refine ⟨⟨witnessGame, witnessGame_valid, witnessPlayer, witnessGame_shift⟩,
    ⟨witnessGame, witnessGame_valid, trivial⟩, ?_⟩
  rintro (G : Game) (hG : G.Valid) -
  refine ⟨exists_isConstantFNE hG, fun eN heN => ?_⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  refine ⟨minimaxShapley_eq hG, minimaxIdp_eq hG, ?_⟩
  rw [← nashAbatement_const_iff, ← shapleyShift_eq_zero_iff hG]
  constructor
  · intro h i
    have := minimaxShapley_eq hG i 0 0
    rw [h i 0 0] at this
    linarith
  · intro h i S t
    rw [minimaxShapley_eq hG, h, add_zero]

end LoopGT.PollutionShapley.MinimaxShapleyShift
