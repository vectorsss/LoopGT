module

public import LoopGT.Domains.PollutionShapley.Challenges.IrrationalBehaviorProof.Calibration
public import LoopGT.Domains.PollutionShapley.Lemmas.Cooperative
public import LoopGT.Domains.PollutionShapley.Lemmas.Interior

/-!
# Calibration of the challenge `irrational_behavior_proof`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

The proofs compute the four games of the calibration with the domain's lemmas. Every constant
feedback Nash equilibrium is `Game.nashEmissions` (`Game.isConstantFNE_iff`), and every optimal
cooperative profile from `S^0` at time `0` gives the stock path under `Game.coopEmissions`
(`Game.coopStock_eq`). In `game1` and `game2`, whose emissions are interior, the Nash cost-to-go
and the Shapley value are affine in the stock (`Game.charFun_interior`), so the IDP (4) and the
time consistency of [PZ03], Proposition 1, come from `idp_affine` (`idp_of_affine` below):

* `game1`: `F_0(S, t) = φ_0(S, t) = 3/8 + S/2`, `S^I(t) = (1 - e^{-t})/2` and
  `β_0(t) = 5/8 - e^{-t}/2`;
* `game2`: `F_0(S, t) = 5/8 + S/2`, `φ_0(S, t) = 1/2 + S/2`, `S^I(t) = 0` and `β_0(t) = 1/2`.

`game1_condition` and `game2_condition` collect `ConditionAt` and the value of `deviationCost` in
each game; `game3` and `game4` only enter `witness` and `wholeFamily`, through their validity
and a bound `ē_0 = 0` that is not interior. The strict inequalities at `t = 1` use
`1/3 < e^{-1} < 1` (`exp_neg_one_bounds`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof.Calibration

open MeasureTheory Set Real
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game

/-! ### General facts -/

/-- `1/3 < e^{-1} < 1`. -/
theorem exp_neg_one_bounds : 1 / 3 < exp (-1) ∧ exp (-1) < 1 := by
  have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have hx : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-1)
  refine ⟨?_, exp_lt_one_iff.mpr (by norm_num)⟩
  nlinarith [mul_lt_mul_of_pos_left he hpos]

/-- The IDP (4) along the cooperative stock, for a player whose Shapley value at the Nash
equilibrium is `A + B S`: its value, its integrability, (2) and the time consistency (3), from
`idp_affine`. -/
theorem idp_of_affine {G : Game} (hG : G.Valid) {eI : G.Emissions}
    (heI : G.IsCooperativeOptimal eI G.initialStock 0) (i : Fin G.numPlayers) {A B : ℝ}
    (hAB : ∀ S t, G.shapley G.nashEmissions i S t = A + B * S) :
    (∀ t, 0 ≤ t → G.idp G.nashEmissions eI i t =
        G.discountRate *
            (A + B * stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) t) -
          B * ((∑ j, G.coopEmissions j) - G.absorptionRate *
            stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) t)) ∧
      IntegrableOn (fun t => exp (-(G.discountRate * t)) * G.idp G.nashEmissions eI i t)
        (Ioi 0) ∧
      G.shapley G.nashEmissions i G.initialStock 0 =
        ∫ t in Ioi 0, exp (-(G.discountRate * t)) * G.idp G.nashEmissions eI i t ∧
      ∀ t, 0 ≤ t →
        IntervalIntegrable (fun τ => exp (-(G.discountRate * τ)) * G.idp G.nashEmissions eI i τ)
            volume 0 t ∧
          G.shapley G.nashEmissions i G.initialStock 0 =
            (∫ τ in (0 : ℝ)..t, exp (-(G.discountRate * τ)) * G.idp G.nashEmissions eI i τ) +
              exp (-(G.discountRate * t)) * G.shapley G.nashEmissions i (G.coopStock eI t) t := by
  have hψ : ∀ τ, 0 ≤ τ → (fun τ => G.shapley G.nashEmissions i (G.coopStock eI τ) τ) τ =
      A + B * stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) τ :=
    fun τ hτ => by simp only; rw [hAB, coopStock_eq hG heI hτ]
  have h := idp_affine hG.discountRate_pos hG.absorptionRate_pos hψ
  have h0 : G.shapley G.nashEmissions i G.initialStock 0 =
      G.shapley G.nashEmissions i (G.coopStock eI 0) 0 := by rw [coopStock_zero]
  exact ⟨h.1, h.2.1, h0.trans h.2.2.1, fun t ht => ⟨(h.2.2.2 t ht).1, h0.trans (h.2.2.2 t ht).2⟩⟩

/-! ### The four games -/

theorem game1_valid : game1.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun _ => zero_le_one
  initialStock_nonneg := le_rfl

theorem game2_valid : game2.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun _ => zero_le_one
  initialStock_nonneg := le_rfl

theorem game3_valid : game3.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun _ => le_rfl
  initialStock_nonneg := le_rfl

theorem game4_valid : game4.Valid where
  numPlayers_pos := by norm_num
  discountRate_pos := by norm_num
  absorptionRate_pos := by norm_num
  costCoeff_pos := by norm_num
  damageCoeff_pos := by norm_num
  maxEmission_nonneg := fun i => by fin_cases i <;> simp
  initialStock_nonneg := le_rfl

theorem game1_interior : game1.InteriorEmissions := fun _ => by norm_num

theorem game2_interior : game2.InteriorEmissions := fun _ => by norm_num

theorem not_game3_interior : ¬ game3.InteriorEmissions := fun h => by
  have := h 0
  norm_num at this

theorem not_game4_interior : ¬ game4.InteriorEmissions := fun h => by
  have := h 0
  norm_num at this

/-! ### `game1` -/

theorem game1_nash : game1.nashEmissions = fun _ => 1 / 2 := by
  funext j
  simp [nashEmissions, optEmission, margDamage]
  norm_num

theorem game1_sum_coop : ∑ j, game1.coopEmissions j = 1 / 2 := by
  simp [coopEmissions, bestEmissions, optEmission, margDamage]
  norm_num

theorem game1_nashCost (S t : ℝ) : game1.nashCost game1.nashEmissions 0 S t = 3 / 8 + S / 2 := by
  unfold nashCost playerCost
  rw [coalitionCost_const game1_valid, game1_nash]
  simp [flowCost, emissionCost, margDamage]
  ring

theorem game1_filter :
    (Finset.univ : Finset (Finset (Fin game1.numPlayers))).filter (fun K => 0 ∈ K) =
      {Finset.univ} := by
  decide

theorem game1_shapley (S t : ℝ) : game1.shapley game1.nashEmissions 0 S t = 3 / 8 + 1 / 2 * S := by
  unfold shapley
  rw [game1_filter, Finset.sum_singleton, charFun_interior game1_valid game1_interior,
    charFun_interior game1_valid game1_interior]
  simp
  ring

theorem game1_idp {eI : game1.Emissions}
    (heI : game1.IsCooperativeOptimal eI game1.initialStock 0) :
    (∀ t, 0 ≤ t → game1.idp game1.nashEmissions eI 0 t = 5 / 8 - exp (-t) / 2) ∧
      game1.coopStock eI 1 = (1 - exp (-1)) / 2 := by
  have h := idp_of_affine game1_valid heI 0 game1_shapley
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [h.1 t ht, game1_sum_coop]
    simp [stockPath]
    ring
  · rw [coopStock_eq game1_valid heI zero_le_one, game1_sum_coop]
    simp [stockPath]
    ring

/-! ### `game2` -/

theorem game2_nash : game2.nashEmissions = fun _ => 1 / 2 := by
  funext j
  simp [nashEmissions, optEmission, margDamage]
  norm_num

theorem game2_sum_coop : ∑ j, game2.coopEmissions j = 0 := by
  simp [coopEmissions, bestEmissions, optEmission, margDamage]
  norm_num

theorem game2_nashCost (S t : ℝ) : game2.nashCost game2.nashEmissions 0 S t = 5 / 8 + S / 2 := by
  unfold nashCost playerCost
  rw [coalitionCost_const game2_valid, game2_nash]
  simp [flowCost, emissionCost, margDamage]
  ring

theorem game2_filter :
    (Finset.univ : Finset (Finset (Fin game2.numPlayers))).filter (fun K => 0 ∈ K) =
      {{0}, Finset.univ} := by
  decide

theorem game2_shapley (S t : ℝ) : game2.shapley game2.nashEmissions 0 S t = 1 / 2 + 1 / 2 * S := by
  unfold shapley
  rw [game2_filter, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [charFun_interior game2_valid game2_interior]
  simp
  ring

theorem game2_coopStock {eI : game2.Emissions}
    (heI : game2.IsCooperativeOptimal eI game2.initialStock 0) {t : ℝ} (ht : 0 ≤ t) :
    game2.coopStock eI t = 0 := by
  rw [coopStock_eq game2_valid heI ht, game2_sum_coop]
  simp [stockPath]

/-- In `game2`, `∫_0^1 e^{-τ} β_0(τ) dτ = (1 - e^{-1})/2`, from the time consistency. -/
theorem game2_integral {eI : game2.Emissions}
    (heI : game2.IsCooperativeOptimal eI game2.initialStock 0) :
    IntervalIntegrable
        (fun τ => exp (-(game2.discountRate * τ)) * game2.idp game2.nashEmissions eI 0 τ)
        volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, exp (-(game2.discountRate * τ)) * game2.idp game2.nashEmissions eI 0 τ =
        (1 - exp (-1)) / 2 := by
  obtain ⟨-, -, -, h⟩ := idp_of_affine game2_valid heI 0 game2_shapley
  obtain ⟨hint, heq⟩ := h 1 zero_le_one
  refine ⟨hint, ?_⟩
  rw [game2_shapley, game2_shapley, game2_coopStock heI zero_le_one] at heq
  have : exp (-(game2.discountRate * 1)) = exp (-1) := by norm_num
  rw [this] at heq
  linarith

/-- In `game2` at `t = 1`: `ConditionAt` holds, `deviationCost = 1/2 + e^{-1}/8` and
`F_0(S^0, 0) = 5/8`. -/
theorem game2_condition {eI : game2.Emissions}
    (heI : game2.IsCooperativeOptimal eI game2.initialStock 0) :
    ConditionAt game2 game2.nashEmissions eI 0 1 ∧
      deviationCost game2 game2.nashEmissions eI 0 1 = 1 / 2 + exp (-1) / 8 ∧
      game2.nashCost game2.nashEmissions 0 game2.initialStock 0 = 5 / 8 := by
  obtain ⟨hint, heq⟩ := game2_integral heI
  have hD : deviationCost game2 game2.nashEmissions eI 0 1 = 1 / 2 + exp (-1) / 8 := by
    unfold deviationCost
    rw [heq, game2_nashCost, game2_coopStock heI zero_le_one]
    have : exp (-(game2.discountRate * 1)) = exp (-1) := by norm_num
    rw [this]
    ring
  have hF : game2.nashCost game2.nashEmissions 0 game2.initialStock 0 = 5 / 8 := by
    rw [game2_nashCost]
    norm_num
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  exact ⟨⟨hint, by rw [hD, hF]; linarith⟩, hD, hF⟩

/-- In `game1`, for every `t ≥ 0`: `ConditionAt` holds, with `deviationCost = F_0(S^0, 0)`. -/
theorem game1_condition {eI : game1.Emissions}
    (heI : game1.IsCooperativeOptimal eI game1.initialStock 0) {t : ℝ} (ht : 0 ≤ t) :
    ConditionAt game1 game1.nashEmissions eI 0 t ∧
      deviationCost game1 game1.nashEmissions eI 0 t =
        game1.nashCost game1.nashEmissions 0 game1.initialStock 0 := by
  obtain ⟨-, -, -, h⟩ := idp_of_affine game1_valid heI 0 game1_shapley
  obtain ⟨hint, heq⟩ := h t ht
  rw [game1_shapley, game1_shapley] at heq
  have hD : deviationCost game1 game1.nashEmissions eI 0 t =
      game1.nashCost game1.nashEmissions 0 game1.initialStock 0 := by
    unfold deviationCost
    rw [game1_nashCost, game1_nashCost]
    linear_combination -1 * heq
  exact ⟨⟨hint, hD.le⟩, hD⟩

/-! ### The targets -/

theorem witness : Stmt_witness :=
  ⟨trivial, game1_valid, trivial, game2_valid, trivial, game3_valid, not_game3_interior, trivial,
    game4_valid, not_game4_interior, exists_isConstantFNE game1_valid,
    ⟨_, isCooperativeOptimal_coop game1_valid _ _⟩, exists_isConstantFNE game2_valid,
    ⟨_, isCooperativeOptimal_coop game2_valid _ _⟩⟩

theorem costDirection : Stmt_costDirection := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game2_valid] at heN
  subst heN
  obtain ⟨hC, hD, hF⟩ := game2_condition heI
  exact ⟨hC, by rw [hF, hD]; ring⟩

theorem cooperativeStock : Stmt_cooperativeStock := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game2_valid] at heN
  subst heN
  obtain ⟨hC, hD, hF⟩ := game2_condition heI
  obtain ⟨-, heq⟩ := game2_integral heI
  have hS : game2.stock (game2.constEmissions game2.nashEmissions) game2.initialStock 0 1 =
      1 - exp (-1) := by
    rw [stock_const game2_valid, game2_nash]
    simp
  refine ⟨hC, hD, game2_coopStock heI zero_le_one, hS, ?_⟩
  rw [hF, heq, hS, game2_nashCost]
  have : exp (-(game2.discountRate * 1)) = exp (-1) := by norm_num
  rw [this]
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  nlinarith

theorem discounting : Stmt_discounting := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game1_valid] at heN
  subst heN
  obtain ⟨hC, hD⟩ := game1_condition heI zero_le_one
  obtain ⟨hβ, hS⟩ := game1_idp heI
  obtain ⟨-, -, -, h⟩ := idp_of_affine game1_valid heI 0 game1_shapley
  obtain ⟨-, heq⟩ := h 1 zero_le_one
  rw [game1_shapley, game1_shapley, hS] at heq
  have h1 : exp (-(game1.discountRate * 1)) = exp (-1) := by norm_num
  rw [h1] at heq
  refine ⟨hC, hD, ?_⟩
  rw [game1_nashCost, game1_nashCost, hS, h1]
  -- the undiscounted integral of the IDP
  have hJ : ∫ τ in (0 : ℝ)..1, game1.idp game1.nashEmissions eI 0 τ = 1 / 8 + exp (-1) / 2 := by
    have hEq : EqOn (fun τ => game1.idp game1.nashEmissions eI 0 τ)
        (fun τ => 5 / 8 - exp (-τ) / 2) (uIcc 0 1) := fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      exact hβ τ hτ.1
    rw [intervalIntegral.integral_congr hEq]
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => 5 / 8 * τ + exp (-τ) / 2) (5 / 8 - exp (-τ) / 2) τ := by
      intro τ _
      exact (((hasDerivAt_id τ).const_mul (5 / 8 : ℝ)).add
        ((hasDerivAt_neg τ).exp.div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun τ : ℝ => 5 / 8 - exp (-τ) / 2).intervalIntegrable _ _)]
    simp
    ring
  rw [hJ]
  obtain ⟨hx1, hx2⟩ := exp_neg_one_bounds
  constructor <;> nlinarith

theorem weakInequality : Stmt_weakInequality := by
  refine ⟨fun G eN eI i => ?_, fun eN heN eI heI t ht => ?_⟩
  · have hD : deviationCost G eN eI i 0 = G.nashCost eN i G.initialStock 0 := by
      simp [deviationCost, coopStock_zero]
    exact ⟨⟨IntervalIntegrable.refl, hD.le⟩, hD⟩
  · rw [isConstantFNE_iff game1_valid] at heN
    subst heN
    exact game1_condition heI ht

theorem wholeFamily : Stmt_wholeFamily :=
  ⟨trivial, trivial, trivial, trivial, rfl, rfl, game3_valid, not_game3_interior, game4_valid,
    not_game4_interior, by simp⟩

theorem nashNotShapley : Stmt_nashNotShapley := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game2_valid] at heN
  subst heN
  obtain ⟨hC, hD, hF⟩ := game2_condition heI
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  refine ⟨hC, by rw [hF, hD]; ring, ?_, ?_, ?_⟩
  · rw [game2_nashCost, game2_coopStock heI zero_le_one]
    norm_num
  · rw [game2_shapley, game2_coopStock heI zero_le_one]
    norm_num
  · rw [game2_shapley, hD]
    norm_num
    linarith

theorem theIDP : Stmt_theIDP := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game1_valid] at heN
  subst heN
  obtain ⟨hC, hD⟩ := game1_condition heI zero_le_one
  obtain ⟨hβ, hS⟩ := game1_idp heI
  obtain ⟨-, hint, hIoi, -⟩ := idp_of_affine game1_valid heI 0 game1_shapley
  have hρ : game1.discountRate = 1 := rfl
  refine ⟨hC, hD, fun i => ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hpt : (fun t => exp (-(game1.discountRate * t)) *
        perturbedIDP game1.nashEmissions eI 0 t) = fun t =>
          exp (-(game1.discountRate * t)) * game1.idp game1.nashEmissions eI 0 t +
            (2 * exp (-(2 * (t - 0))) - exp (-(1 * (t - 0)))) := by
      funext t
      have e2 : exp (-(2 * (t - 0))) = exp (-t) * exp (-t) := by rw [← exp_add]; ring_nf
      rw [e2, hρ]
      simp only [perturbedIDP, sub_zero, one_mul]
      ring
    have i1 := integrableOn_exp_decay (c := 1) one_pos 0
    have i2 := integrableOn_exp_decay (c := 2) two_pos 0
    have i3 : IntegrableOn (fun t => 2 * exp (-(2 * (t - 0))) - exp (-(1 * (t - 0)))) (Ioi 0) :=
      (i2.const_mul 2).sub i1
    rw [hpt]
    refine ⟨hint.add i3, ?_⟩
    rw [integral_add hint i3, integral_sub (i2.const_mul 2) i1,
      integral_const_mul, integral_exp_decay two_pos, integral_exp_decay one_pos, ← hIoi]
    norm_num
  · -- the discounted perturbed IDP on `[0, 1]`
    have hEq : EqOn (fun τ => exp (-(game1.discountRate * τ)) *
        perturbedIDP game1.nashEmissions eI 0 τ)
        (fun τ => -(3 / 8) * exp (-τ) + 3 / 2 * (exp (-τ) * exp (-τ))) (uIcc 0 1) :=
      fun τ hτ => by
        rw [uIcc_of_le zero_le_one] at hτ
        simp only [perturbedIDP, hβ τ hτ.1, one_mul]
        ring
    rw [intervalIntegral.integral_congr hEq]
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => 3 / 8 * exp (-τ) - 3 / 4 * (exp (-τ) * exp (-τ)))
          (-(3 / 8) * exp (-τ) + 3 / 2 * (exp (-τ) * exp (-τ))) τ := by
      intro τ _
      have he := (hasDerivAt_neg τ).exp
      have := (he.const_mul (3 / 8 : ℝ)).sub ((he.mul he).const_mul (3 / 4 : ℝ))
      convert this using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun τ : ℝ =>
        -(3 / 8) * exp (-τ) + 3 / 2 * (exp (-τ) * exp (-τ))).intervalIntegrable _ _)]
    rw [game1_nashCost, game1_nashCost, hS, hρ]
    have e2 : exp (-2) = exp (-1) * exp (-1) := by rw [← exp_add]; norm_num
    rw [e2]
    norm_num
    ring

theorem nashNotGuaranteed : Stmt_nashNotGuaranteed := by
  intro eN heN eI heI
  rw [isConstantFNE_iff game2_valid] at heN
  subst heN
  obtain ⟨hC, hD, hF⟩ := game2_condition heI
  have hbest : game2.bestEmissions {0} game2.maxEmission = ![1 / 2, 1] := by
    funext j
    fin_cases j
    · simp [bestEmissions, optEmission, margDamage]
      norm_num
    · simp [bestEmissions]
  have hcost : game2.playerCost 0 (game2.constEmissions ![1 / 2, 1]) game2.initialStock 0 =
      7 / 8 := by
    unfold playerCost
    rw [coalitionCost_const game2_valid]
    simp [flowCost, emissionCost, margDamage, Fin.sum_univ_two]
    norm_num
  have hfix : game2.FixesOutside {0} game2.maxEmission (game2.constEmissions ![1 / 2, 1]) := by
    rw [← hbest]
    exact fixesOutside_best game2_valid {0} (fun j _ => ⟨game2_valid.maxEmission_nonneg j, le_rfl⟩)
  refine ⟨hC, by rw [hF, hD]; ring, hF, hfix, hcost, fun e he => ?_⟩
  have := coalitionCost_best_le game2_valid he game2.initialStock 0
  rw [hbest] at this
  unfold playerCost at hcost ⊢
  linarith

end LoopGT.PollutionShapley.Challenges.IrrationalBehaviorProof.Calibration
