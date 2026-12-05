module

public import LoopGT.Domains.PollutionShapley.Claims.StockDependentFeedbackEquilibriaProof
public import LoopGT.Domains.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration.Proof

/-!
# Solution `stock_dependent_feedback_equilibria_proof`: the equilibrium and its value

The game is `game2` of the challenge's calibration: two players, `ρ = δ = γ = π = 1`,
`ē = (1, 1)`. Both players play `strat S = max 0 (min S (1/2))`, which emits the stock itself
below `1/2` and the constant Nash emission `1/2` above it.

The value of a player in the subgame `Γ(S, t)` is `value S`: `1/2 + S - S^2/2` for `S ≤ 1/2`
and `5/8 + S/2` above, a `C^1` function with derivative `slope S`: `1 - S`, then `1/2`. The
algebraic heart of the proof is `hjb`, the Hamilton-Jacobi-Bellman equation of a player whose
opponent plays `strat`, with its defect: for every stock `S ≥ 0` and emission `d`,
`(d - 1)^2/2 + S + slope S · (d + strat S - S) = value S + (d - strat S)^2/2`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof

open MeasureTheory Set Real Filter Topology
open LoopGT.PollutionShapley LoopGT.PollutionShapley.Game
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria
open LoopGT.PollutionShapley.Challenges.StockDependentFeedbackEquilibria.Calibration

/-- The strategy of both players: the stock, clipped to `[0, 1/2]`. -/
def strat (S : ℝ) : ℝ := max 0 (min S (1 / 2))

/-- The profile in which both players of `game2` play `strat`. -/
def profile : Strategies game2 := fun _ => strat

/-- The value of a player in `Γ(S, t)` under `profile`. -/
def value (S : ℝ) : ℝ := if S ≤ 1 / 2 then 1 / 2 + S - S ^ 2 / 2 else 5 / 8 + S / 2

/-- The derivative of `value`. -/
def slope (S : ℝ) : ℝ := if S ≤ 1 / 2 then 1 - S else 1 / 2

theorem strat_nonneg (S : ℝ) : 0 ≤ strat S := le_max_left _ _

theorem strat_le (S : ℝ) : strat S ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_right _ _)

theorem strat_of_le {S : ℝ} (h0 : 0 ≤ S) (h : S ≤ 1 / 2) : strat S = S := by
  unfold strat; rw [min_eq_left h, max_eq_right h0]

theorem strat_of_ge {S : ℝ} (h : 1 / 2 ≤ S) : strat S = 1 / 2 := by
  unfold strat; rw [min_eq_right h, max_eq_right (by norm_num)]

theorem strat_locallyLipschitz : LocallyLipschitz strat :=
  (LocallyLipschitz.id.min_const (1 / 2)).const_max 0

theorem strat_continuous : Continuous strat := strat_locallyLipschitz.continuous

/-- Gluing two differentiable functions at `a` where their values and derivatives agree. -/
theorem hasDerivAt_ite {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hg : ∀ y, HasDerivAt g (g' y) y)
    (ha : f a = g a) (ha' : f' a = g' a) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with h | h | h
  · rw [ite_eq_left h.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [ite_eq_left (le_of_lt hy)]
  · subst h
    rw [ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Iic x) x :=
      (hf x).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have h2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Ici x) x := by
      rw [ha']
      refine (hg x).hasDerivWithinAt.congr (fun y hy => ?_) (by rw [ite_eq_left le_rfl, ha])
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with h | h
      · subst h; rw [ite_eq_left le_rfl, ha]
      · rw [ite_eq_right (not_le.mpr h)]
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · rw [ite_eq_right (not_le.mpr h)]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [ite_eq_right (not_le.mpr hy)]

theorem hasDerivAt_value (x : ℝ) : HasDerivAt value (slope x) x := by
  have hf : ∀ y : ℝ, HasDerivAt (fun S : ℝ => 1 / 2 + S - S ^ 2 / 2) (1 - y) y := fun y =>
    (((hasDerivAt_id y).const_add (1 / 2)).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv
      (by simp)
  have hg : ∀ y : ℝ, HasDerivAt (fun S : ℝ => 5 / 8 + S / 2) (1 / 2) y := fun y =>
    (((hasDerivAt_id y).div_const 2).const_add (5 / 8)).congr_deriv (by simp)
  exact hasDerivAt_ite (f' := fun y => 1 - y) (g' := fun _ => 1 / 2) hf hg (by norm_num)
    (by norm_num) x

theorem slope_mem {S : ℝ} (h : 0 ≤ S) : 1 / 2 ≤ slope S ∧ slope S ≤ 1 := by
  unfold slope; split_ifs <;> constructor <;> linarith

theorem value_bounds {S : ℝ} (h : 0 ≤ S) : 0 ≤ value S ∧ value S ≤ 1 + S := by
  unfold value; split_ifs <;> constructor <;> nlinarith

/-- The Hamilton-Jacobi-Bellman equation of a player against `strat`, with its defect. -/
theorem hjb {S : ℝ} (hS : 0 ≤ S) (d : ℝ) :
    (d - 1) ^ 2 / 2 + S + slope S * (d + strat S - S) = value S + (d - strat S) ^ 2 / 2 := by
  by_cases h : S ≤ 1 / 2
  · rw [strat_of_le hS h]; simp only [slope, value, ite_eq_left h]; ring
  · rw [strat_of_ge (le_of_not_ge h)]; simp only [slope, value, ite_eq_right h]; ring

/-- `value` is `1`-Lipschitz on `[0, ∞)`. -/
theorem value_lipschitzOn : LipschitzOnWith 1 value (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := value) (f' := slope) (C := 1) (fun z _ => (hasDerivAt_value z).hasDerivWithinAt)
    (fun z hz => by
      have := slope_mem (mem_Ici.mp hz)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; exact this.2) hy hx
  simpa [Real.dist_eq] using this

end LoopGT.PollutionShapley.StockDependentFeedbackEquilibriaProof
