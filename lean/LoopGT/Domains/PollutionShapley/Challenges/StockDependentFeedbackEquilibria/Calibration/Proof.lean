module

public import LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration
public import LoopGT.Domains.PollutionShapley.Lemmas.Stock

/-!
# Calibration of the challenge `stock_dependent_feedback_equilibria`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

General facts first:

* `intervalIntegrable_sum`: the total emission of an admissible profile is integrable on every
  interval;
* `stock_eq_of_hasDerivAt`: a differentiable path `X` with `Ẋ = Σ_j e_j - δ X` on `[t, τ]` is the
  stock `Game.stock e (X t) t τ` (the derivative of `e^{-δ(τ-s)} X(s)` is
  `e^{-δ(τ-s)} Σ_j e_j(s)`);
* `isStationaryFNE_const`: a profile constant in the stock at a constant feedback Nash
  equilibrium is an equilibrium of the challenge, since every deviation fixes the others at the
  constants;
* `false_of_signed_primitive`: no integrable `g` has a primitive `Z(τ) = ∫_0^τ g` such that
  `g(s) < 0` where `Z(s) ≥ 0` and `g(s) > 0` where `Z(s) < 0`, for `s ≥ 0`: such a `Z` would stay
  at `0`, where `g < 0` makes it fall. This is the stock path of `Stmt_pathExists`, with
  `Z(τ) = e^τ (X(τ) - 1/2)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

open MeasureTheory Set Real
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria

/-! ### General facts -/

/-- The total emission of an admissible profile is integrable on every interval. -/
theorem intervalIntegrable_sum {G : Game} {e : G.Emissions} (he : G.Admissible e) (a b : ℝ) :
    IntervalIntegrable (fun s => ∑ j, e j s) volume a b := by
  refine (intervalIntegrable_const (c := ∑ j, G.maxEmission j)).mono_fun' ?_ ?_
  · exact (Finset.measurable_sum _ (fun j _ => (he j).1)).aestronglyMeasurable
  · refine ae_of_all _ (fun s => ?_)
    have h0 : 0 ≤ ∑ j, e j s := Finset.sum_nonneg (fun j _ => ((he j).2 s).1)
    show ‖∑ j, e j s‖ ≤ ∑ j, G.maxEmission j
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact Finset.sum_le_sum (fun j _ => ((he j).2 s).2)

/-- A path `X` with `Ẋ = Σ_j e_j - δ X` on `[t, τ]` is the stock under `e` from `X t` at `t`. -/
theorem stock_eq_of_hasDerivAt {G : Game} {e : G.Emissions} {X : ℝ → ℝ} {S t τ : ℝ}
    (htτ : t ≤ τ) (hXt : X t = S)
    (hX : ∀ s ∈ Icc t τ, HasDerivAt X (∑ j, e j s - G.absorptionRate * X s) s)
    (hint : IntervalIntegrable (fun s => ∑ j, e j s) volume t τ) :
    G.stock e S t τ = X τ := by
  set δ := G.absorptionRate
  have hderiv : ∀ s ∈ uIcc t τ, HasDerivAt (fun s => exp (-(δ * (τ - s))) * X s)
      (exp (-(δ * (τ - s))) * ∑ j, e j s) s := by
    intro s hs
    rw [uIcc_of_le htτ] at hs
    have h0 : HasDerivAt (fun s => -(δ * (τ - s))) δ s :=
      (((hasDerivAt_id s).const_sub τ).const_mul δ).neg.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s => exp (-(δ * (τ - s)))) (exp (-(δ * (τ - s))) * δ) s := h0.exp
    convert h1.mul (hX s hs) using 1
    ring
  have hint' : IntervalIntegrable (fun s => exp (-(δ * (τ - s))) * ∑ j, e j s) volume t τ :=
    hint.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  unfold stock
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint', hXt]
  simp only [δ, sub_self, mul_zero, neg_zero, exp_zero, one_mul]
  ring

/-- A profile constant in the stock at a constant feedback Nash equilibrium `c` is an
equilibrium of the challenge. -/
theorem isStationaryFNE_const {G : Game} {φ : Strategies G} {c : Fin G.numPlayers → ℝ}
    (hφ : ∀ j S, φ j S = c j) (hc : G.IsConstantFNE c) : IsStationaryFNE G φ := by
  have hreal : ∀ X, realised G φ X = G.constEmissions c := fun X => by
    funext j τ; simp [realised, constEmissions, hφ]
  refine ⟨fun i => ⟨?_, fun S => ?_⟩, fun S t _ _ => ?_, fun i S t hS ht X _ d Y hY => ?_⟩
  · have : φ i = fun _ => c i := funext (hφ i)
    rw [this]
    exact LocallyLipschitz.const _
  · rw [hφ]; exact (hc.1 i).2 0
  · refine ⟨fun τ => G.stock (G.constEmissions c) S t τ, ?_⟩
    rw [hreal]
    exact ⟨hc.1, fun _ _ => rfl⟩
  · rw [hreal]
    refine hc.2 i S t hS ht _ ⟨hY.1, fun j hj τ => ?_⟩
    have hji : j ≠ i := by simpa using hj
    simp [deviation, hji, hφ]

/-- No integrable `g` has a primitive `Z(τ) = ∫_0^τ g` with `g(s) > 0` where `Z(s) < 0` and
`g(s) < 0` where `Z(s) ≥ 0`, at every `s ≥ 0`. -/
theorem false_of_signed_primitive {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hpos : ∀ s, 0 ≤ s → (∫ x in (0 : ℝ)..s, g x) < 0 → 0 < g s)
    (hneg : ∀ s, 0 ≤ s → 0 ≤ (∫ x in (0 : ℝ)..s, g x) → g s < 0) : False := by
  set Z : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..τ, g x with hZ
  have hZc : Continuous Z := intervalIntegral.continuous_primitive hg 0
  have hZ0 : Z 0 = 0 := intervalIntegral.integral_same
  have hdiff : ∀ a b, Z b - Z a = ∫ x in a..b, g x := fun a b =>
    intervalIntegral.integral_interval_sub_left (hg 0 b) (hg 0 a)
  have hle : ∀ τ, 0 ≤ τ → Z τ ≤ 0 := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    set A := {s | s ∈ Icc 0 τ ∧ Z s ≤ 0}
    have hcl : IsClosed A := isClosed_Icc.inter (isClosed_le hZc continuous_const)
    have hne : A.Nonempty := ⟨0, ⟨le_rfl, hτ⟩, hZ0.le⟩
    have hbdd : BddAbove A := ⟨τ, fun s hs => hs.1.2⟩
    have hσ := hcl.csSup_mem hne hbdd
    set σ := sSup A
    have hστ : σ < τ := lt_of_le_of_ne hσ.1.2 (fun h => by
      rw [h] at hσ; linarith [hσ.2])
    have hI : (∫ x in σ..τ, g x) ≤ ∫ x in σ..τ, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hστ.le (hg _ _)
        intervalIntegrable_const (fun x hx => ?_)
      have hxA : x ∉ A := fun h => absurd (le_csSup hbdd h) (not_le.mpr hx.1)
      have hx0 : 0 ≤ x := hσ.1.1.trans hx.1.le
      have hZx : 0 < Z x := by
        by_contra h
        exact hxA ⟨⟨hx0, hx.2.le⟩, not_lt.mp h⟩
      exact (hneg x hx0 hZx.le).le
    rw [intervalIntegral.integral_zero, ← hdiff] at hI
    linarith [hσ.2]
  have hge : ∀ τ, 0 ≤ τ → 0 ≤ Z τ := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    set A := {s | s ∈ Icc 0 τ ∧ 0 ≤ Z s}
    have hcl : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hZc)
    have hne : A.Nonempty := ⟨0, ⟨le_rfl, hτ⟩, hZ0.ge⟩
    have hbdd : BddAbove A := ⟨τ, fun s hs => hs.1.2⟩
    have hσ := hcl.csSup_mem hne hbdd
    set σ := sSup A
    have hστ : σ < τ := lt_of_le_of_ne hσ.1.2 (fun h => by
      rw [h] at hσ; linarith [hσ.2])
    have hI : (∫ x in σ..τ, (0 : ℝ)) ≤ ∫ x in σ..τ, g x := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hστ.le intervalIntegrable_const
        (hg _ _) (fun x hx => ?_)
      have hxA : x ∉ A := fun h => absurd (le_csSup hbdd h) (not_le.mpr hx.1)
      have hx0 : 0 ≤ x := hσ.1.1.trans hx.1.le
      have hZx : Z x < 0 := by
        by_contra h
        exact hxA ⟨⟨hx0, hx.2.le⟩, not_lt.mp h⟩
      exact (hpos x hx0 hZx).le
    rw [intervalIntegral.integral_zero, ← hdiff] at hI
    linarith [hσ.2]
  have hpos' : 0 < ∫ x in (0 : ℝ)..1, -g x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hg 0 1).neg
      (fun x hx => neg_pos.mpr (hneg x hx.1.le (hge x hx.1.le))) one_pos
  rw [intervalIntegral.integral_neg] at hpos'
  have : Z 1 = 0 := le_antisymm (hle 1 zero_le_one) (hge 1 zero_le_one)
  have h1 : (∫ x in (0 : ℝ)..1, g x) = Z 1 := rfl
  linarith

/-- `1/2` as `max 0 (1 - 1/2)`: the constant Nash emission of an unconstrained player of the
calibration's games. -/
theorem nash_game1 : game1.nashEmissions = fun _ => 1 / 2 := by
  funext j
  simp only [nashEmissions, optEmission, margDamage]
  norm_num

theorem nash_game2 : game2.nashEmissions = fun _ => 1 / 2 := by
  funext j
  simp only [nashEmissions, optEmission, margDamage]
  norm_num

theorem nash_game4 : game4.nashEmissions = ![0, 1 / 2] := by
  funext j
  fin_cases j <;> norm_num [nashEmissions, optEmission, margDamage]

theorem valid_game1 : family.valid game1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, le_rfl⟩

theorem valid_game2 : family.valid game2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, le_rfl⟩

theorem valid_game3 : family.valid game3 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => le_rfl, le_rfl⟩

theorem valid_game4 : family.valid game4 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i => by fin_cases i <;> simp, le_rfl⟩

/-- Along a continuous stock path, a profile of the class realises an admissible profile. -/
theorem admissible_realised {G : Game} {φ : Strategies G} (hφ : IsStrategyProfile G φ)
    {X : ℝ → ℝ} (hX : Continuous X) : G.Admissible (realised G φ X) :=
  fun j => ⟨((hφ j).1.continuous.comp hX).measurable, fun τ => (hφ j).2 (X τ)⟩

/-- Along a continuous stock path, a measurable deviation within the bounds, the others playing a
profile of the class, is an admissible profile. -/
theorem admissible_deviation {G : Game} {φ : Strategies G} (hφ : IsStrategyProfile G φ)
    {i : Fin G.numPlayers} {d : ℝ → ℝ} (hd : Measurable d)
    (hdb : ∀ τ, 0 ≤ d τ ∧ d τ ≤ G.maxEmission i) {Y : ℝ → ℝ} (hY : Continuous Y) :
    G.Admissible (deviation G φ i d Y) := fun j => by
  refine ⟨?_, fun τ => ?_⟩
  · by_cases h : j = i
    · subst h
      have : deviation G φ j d Y j = d := by funext τ; simp [deviation]
      rw [this]
      exact hd
    · have : deviation G φ i d Y j = fun τ => φ j (Y τ) := by funext τ; simp [deviation, h]
      rw [this]
      exact ((hφ j).1.continuous.comp hY).measurable
  · by_cases h : j = i
    · subst h
      simpa [deviation] using hdb τ
    · simpa [deviation, h] using (hφ j).2 (Y τ)

/-! ### The targets -/

theorem witness : Stmt_witness := by
  refine ⟨valid_game1, ?_, valid_game2, ?_, valid_game4, ?_, ?_⟩
  · refine isStationaryFNE_const (c := fun _ => 1 / 2) (fun _ _ => rfl) ?_
    rw [isConstantFNE_iff valid_game1, nash_game1]
  · refine isStationaryFNE_const (c := fun _ => 1 / 2) (fun _ _ => rfl) ?_
    rw [isConstantFNE_iff valid_game2, nash_game2]
  · intro h
    have := h 0
    norm_num at this
  · refine isStationaryFNE_const (c := ![0, 1 / 2]) (fun j S => by fin_cases j <;> rfl) ?_
    rw [isConstantFNE_iff valid_game4, nash_game4]

theorem feedbackDeviation : Stmt_feedbackDeviation := by
  have hφ0 : ∀ S, feedbackProfile 0 S = 0 := fun _ => rfl
  have hφ1 : ∀ s, 0 ≤ s → feedbackProfile 1 (exp (-(s / 2))) = exp (-(s / 2)) / 2 := by
    intro s hs
    have h1 : exp (-(s / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h2 := exp_pos (-(s / 2))
    show max 0 (min (exp (-(s / 2)) / 2) 1) = exp (-(s / 2)) / 2
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hLip : LocallyLipschitz (fun S : ℝ => max 0 (min (S / 2) 1)) :=
    ((by fun_prop : ContDiff ℝ 1 (fun S : ℝ => S / 2)).locallyLipschitz.min_const 1).const_max 0
  have hprof : IsStrategyProfile game2 feedbackProfile := by
    intro i
    fin_cases i
    · exact ⟨LocallyLipschitz.const _, fun S => ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨hLip, fun S => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  have hdX : ∀ s : ℝ, HasDerivAt (fun τ => exp (-(τ / 2))) (exp (-(s / 2)) * -(1 / 2)) s :=
    fun s => (((hasDerivAt_id s).div_const 2).neg).exp
  have hdev : game2.Admissible
      (deviation game2 feedbackProfile 0 (fun _ => 1 / 2) fun τ => exp (-(τ / 2))) :=
    admissible_deviation hprof measurable_const (fun _ => by norm_num) (by fun_prop)
  refine ⟨hprof, ⟨admissible_realised hprof (by fun_prop), fun τ hτ => ?_⟩,
    ⟨admissible_deviation hprof measurable_const (fun _ => by norm_num) continuous_const,
      fun τ hτ => ?_⟩, ?_⟩
  · refine (stock_eq_of_hasDerivAt (X := fun τ => exp (-(τ / 2))) hτ (by simp) (fun s hs => ?_)
      (intervalIntegrable_sum (admissible_realised hprof (by fun_prop)) _ _)).symm
    refine (hdX s).congr_deriv ?_
    simp only [realised, Fin.sum_univ_two, hφ0, hφ1 s hs.1]
    norm_num
    ring
  · refine (stock_eq_of_hasDerivAt (X := fun _ => 1) hτ rfl
      (fun s _ => (hasDerivAt_const s (1 : ℝ)).congr_deriv ?_)
      (intervalIntegrable_sum
        (admissible_deviation hprof measurable_const (fun _ => by norm_num) continuous_const)
        _ _)).symm
    simp only [deviation, Fin.sum_univ_two]
    norm_num [feedbackProfile]
  · have hZ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun τ => 1 / 2 + exp (-(τ / 2)) - exp (-τ) / 2)
        (∑ j, (fun j τ => if j = 0 then 1 / 2 else feedbackProfile j (exp (-(τ / 2))) :
            game2.Emissions) j s -
          game2.absorptionRate * (1 / 2 + exp (-(s / 2)) - exp (-s) / 2)) s := by
      intro s hs
      have h := (((hdX s).const_add (1 / 2)).sub ((hasDerivAt_neg s).exp.div_const 2))
      refine h.congr_deriv ?_
      simp only [Fin.sum_univ_two]
      norm_num [hφ1 s hs.1]
      ring
    rw [stock_eq_of_hasDerivAt zero_le_one (by norm_num) hZ (intervalIntegrable_sum hdev 0 1)]
    show (1 / 2 : ℝ) + exp (-(1 / 2)) - exp (-1) / 2 ≠ 1
    have hu : exp (-(1 / 2 : ℝ)) < 1 := exp_lt_one_iff.mpr (by norm_num)
    have hsq : exp (-1 : ℝ) = exp (-(1 / 2)) * exp (-(1 / 2)) := by
      rw [← exp_add]; norm_num
    rw [hsq]
    intro h
    nlinarith

theorem dependsOnStock : Stmt_dependsOnStock := by
  refine ⟨fun i => ⟨?_, fun S => ⟨le_max_left _ _, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact ((by fun_prop : ContDiff ℝ 1 (fun S : ℝ => 1 / 2 + S)).locallyLipschitz.const_min
      (1 / 2)).const_max 0
  · show max 0 (min (1 / 2) (1 / 2 + S)) ≤ (1 : ℝ)
    exact max_le zero_le_one ((min_le_left _ _).trans (by norm_num))
  · rintro ⟨i, S, S', hS, hS', hne⟩
    apply hne
    show max 0 (min (1 / 2 : ℝ) (1 / 2 + S)) = max 0 (min (1 / 2) (1 / 2 + S'))
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · norm_num
  · exact ⟨0, 0, 1, le_rfl, zero_le_one, by norm_num⟩
  · intro h
    have hc := (h 0).1.continuous.continuousAt (x := 0)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 4) (by norm_num)
    have := hδ' (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have hne : δ / 2 ≠ 0 := by positivity
    simp only [hne, ↓reduceIte, Real.dist_eq] at this
    norm_num at this

theorem somePlayer : Stmt_somePlayer := by
  refine ⟨fun i => ?_, ⟨1, 0, 1, le_rfl, zero_le_one, by norm_num⟩⟩
  fin_cases i
  · exact ⟨LocallyLipschitz.const _, fun S => by norm_num⟩
  · exact ⟨(LocallyLipschitz.id.min_const 1).const_max 0,
      fun S => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩

theorem allSubgames : Stmt_allSubgames := by
  set φ : Strategies game1 := fun _ S => max (1 / 2) (min S 1) with hφdef
  have hprof : IsStrategyProfile game1 φ := fun _ =>
    ⟨(LocallyLipschitz.id.min_const 1).const_max (1 / 2),
      fun S => ⟨le_trans (by norm_num) (le_max_left _ _),
        max_le (by norm_num) (min_le_right _ _)⟩⟩
  have hreal : realised game1 φ (fun τ => (1 - exp (-τ)) / 2) =
      game1.constEmissions (fun _ => 1 / 2) := by
    funext j τ
    have := exp_pos (-τ)
    simp only [realised, constEmissions, hφdef]
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  refine ⟨hprof, hreal, ?_, ?_⟩
  · rw [hreal]
    refine ⟨admissible_const (fun _ => by norm_num), fun τ _ => ?_⟩
    rw [stock_const valid_game1]
    simp
    ring
  · rintro ⟨-, -, hfne⟩
    have hreal1 : realised game1 φ (fun _ => 1) = game1.constEmissions (fun _ => 1) := by
      funext j τ
      simp only [realised, constEmissions, hφdef]
      norm_num
    have hdc : ∀ Y, deviation game1 φ 0 (fun _ => 1 / 2) Y =
        game1.constEmissions (fun _ => 1 / 2) := by
      intro Y
      funext j τ
      fin_cases j
      simp [deviation, constEmissions]
    have hX : IsStockPath game1 (realised game1 φ fun _ => 1) (fun _ => 1) 1 0 := by
      rw [hreal1]
      refine ⟨admissible_const (fun _ => by norm_num), fun τ _ => ?_⟩
      rw [stock_const valid_game1]
      simp
    set Y := fun τ => game1.stock (game1.constEmissions fun _ => 1 / 2) 1 0 τ
    have hY : IsStockPath game1 (deviation game1 φ 0 (fun _ => 1 / 2) Y) Y 1 0 := by
      rw [hdc]
      exact ⟨admissible_const (fun _ => by norm_num), fun _ _ => rfl⟩
    have h := hfne 0 1 0 zero_le_one le_rfl _ hX _ _ hY
    rw [hreal1, hdc] at h
    unfold playerCost at h
    rw [coalitionCost_const valid_game1, coalitionCost_const valid_game1] at h
    norm_num [flowCost, emissionCost, margDamage] at h

/-- The strategy of `Stmt_pathExists` has no stock path from `(1/2, 0)`. -/
theorem no_path : ¬ ∃ X, IsStockPath game1
    (realised game1 (fun _ S => if S < 1 / 2 then 1 else 0) X) X (1 / 2) 0 := by
  rintro ⟨X, hadm, hX⟩
  set e : ℝ → ℝ := fun s => if X s < 1 / 2 then 1 else 0 with he
  have hem : Measurable e := (hadm 0).1
  have heb : ∀ s, 0 ≤ e s ∧ e s ≤ 1 := (hadm 0).2
  have heint : ∀ a b, IntervalIntegrable e volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hem.aestronglyMeasurable
      (ae_of_all _ fun s => by
        show ‖e s‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (heb s).1]
        exact (heb s).2)
  set g : ℝ → ℝ := fun s => exp s * (e s - 1 / 2) with hg
  have hgint : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
    ((heint a b).sub intervalIntegrable_const).continuousOn_mul continuous_exp.continuousOn
  have hexpe : ∀ a b, IntervalIntegrable (fun s => exp s * e s) volume a b := fun a b =>
    (heint a b).continuousOn_mul continuous_exp.continuousOn
  have hZ : ∀ τ, 0 ≤ τ → (∫ x in (0 : ℝ)..τ, g x) = exp τ * (X τ - 1 / 2) := by
    intro τ hτ
    have hstock := hX τ hτ
    have hsum : ∀ s, exp (-(game1.absorptionRate * (τ - s))) *
        ∑ j, realised game1 (fun _ S => if S < 1 / 2 then 1 else 0) X j s =
          exp (-τ) * (exp s * e s) := by
      intro s
      have : exp (-(game1.absorptionRate * (τ - s))) = exp (-τ) * exp s := by
        rw [← exp_add]; congr 1; show -(1 * (τ - s)) = -τ + s; ring
      rw [this]
      simp [realised, he]
    unfold stock at hstock
    simp_rw [hsum] at hstock
    rw [intervalIntegral.integral_const_mul] at hstock
    have hg' : (∫ x in (0 : ℝ)..τ, g x) =
        (∫ x in (0 : ℝ)..τ, exp x * e x) - (∫ x in (0 : ℝ)..τ, exp x) * (1 / 2) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (hexpe 0 τ)
        (continuous_exp.intervalIntegrable 0 τ |>.mul_const _)]
      congr 1
      funext x
      simp only [hg]
      ring
    have hE : exp (-(1 * (τ - 0))) = exp (-τ) := by congr 1; ring
    have hinv : exp τ * exp (-τ) = 1 := by rw [← exp_add]; simp
    rw [hg', integral_exp, hstock, hE, exp_zero]
    set A := ∫ x in (0 : ℝ)..τ, exp x * e x
    linear_combination (-(1 / 2 + A)) * hinv
  refine false_of_signed_primitive hgint (fun s hs hneg => ?_) (fun s hs hnn => ?_)
  · rw [hZ s hs] at hneg
    have hlt : X s < 1 / 2 := by
      by_contra h
      exact absurd hneg (not_lt.mpr (mul_nonneg (exp_pos s).le (by linarith)))
    have : e s = 1 := by simp only [he, hlt, ↓reduceIte]
    simp only [hg, this]
    have := exp_pos s
    linarith
  · rw [hZ s hs] at hnn
    have hge : ¬ X s < 1 / 2 := fun h =>
      absurd hnn (not_le.mpr (mul_neg_of_pos_of_neg (exp_pos s) (by linarith)))
    have : e s = 0 := by simp only [he, hge, ↓reduceIte]
    simp only [hg, this]
    have := exp_pos s
    linarith

theorem pathExists : Stmt_pathExists :=
  ⟨no_path, fun h => no_path (h.2.1 (1 / 2) 0 (by norm_num) le_rfl)⟩

theorem admissibleStrategies : Stmt_admissibleStrategies := by
  refine ⟨fun φ hφ S => le_antisymm ((hφ 0).2 S).2 ((hφ 0).2 S).1, fun h => ?_⟩
  have : min (2 : ℝ) (max 0 (6 - 4)) ≤ 1 := ((h 0).2 6).2
  norm_num at this

theorem notEveryGame : Stmt_notEveryGame := by
  refine ⟨valid_game3, ?_⟩
  rintro ⟨φ, hφ, i, S, S', -, -, hne⟩
  have h0 := admissibleStrategies.1 φ hφ.1
  fin_cases i
  exact hne ((h0 S).trans (h0 S').symm)

end LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration
