module

public import Mathlib

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: step functions

The argument writes costs as integrals over the cost level `t` (layer cake): a facility whose
latency is `c ≥ 0` contributes `∫ 1[0 ≤ t < c] dt = c`. This file gives the step function
`ind a b v = v · 1[a ≤ t < b]`, its integral `v · max (b - a) 0`, and its integrability.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

open MeasureTheory

/-- The step function `v · 1[a ≤ t < b]`. -/
noncomputable def ind (a b v : ℝ) : ℝ → ℝ := (Set.Ico a b).indicator (fun _ => v)

theorem ind_apply (a b v t : ℝ) : ind a b v t = if a ≤ t ∧ t < b then v else 0 := by
  unfold ind Set.indicator
  simp [Set.mem_Ico]

theorem ind_of_mem {a b v t : ℝ} (h1 : a ≤ t) (h2 : t < b) : ind a b v t = v := by
  rw [ind_apply, ite_eq_left ⟨h1, h2⟩]

theorem ind_of_lt {a b v t : ℝ} (h : t < a) : ind a b v t = 0 := by
  rw [ind_apply, ite_eq_right (by intro h'; linarith [h'.1])]

theorem ind_of_ge {a b v t : ℝ} (h : b ≤ t) : ind a b v t = 0 := by
  rw [ind_apply, ite_eq_right (by intro h'; linarith [h'.2])]

theorem ind_nonneg {a b v : ℝ} (hv : 0 ≤ v) (t : ℝ) : 0 ≤ ind a b v t := by
  rw [ind_apply]; split_ifs <;> linarith

/-- A step function whose value is nonnegative whenever its interval is nonempty. -/
theorem ind_nonneg' {a b v : ℝ} (hv : a < b → 0 ≤ v) (t : ℝ) : 0 ≤ ind a b v t := by
  rw [ind_apply]
  split_ifs with h
  · exact hv (lt_of_le_of_lt h.1 h.2)
  · exact le_refl 0

theorem integrable_ind (a b v : ℝ) : Integrable (ind a b v) := by
  unfold ind
  exact (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

theorem integral_ind (a b v : ℝ) : ∫ t, ind a b v t = v * max (b - a) 0 := by
  unfold ind
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, measureReal_def,
    Real.volume_Ico, ENNReal.toReal_ofReal', mul_comm]

theorem integral_ind_of_le {a b v : ℝ} (h : a ≤ b) : ∫ t, ind a b v t = v * (b - a) := by
  rw [integral_ind, max_eq_left (by linarith)]

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
