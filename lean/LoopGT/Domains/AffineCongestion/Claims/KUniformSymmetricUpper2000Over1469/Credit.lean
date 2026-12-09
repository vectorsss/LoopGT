module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Basic
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Layer
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper2000Over1469.Pieces

/-!
# Solution `k_uniform_symmetric_upper_2000_over_1469`: the gap as an integral and the credits

Let `A` be a pure Nash equilibrium and `P` a profile, `x_f = n_f(A)`, `y_f = n_f(P)`, `c̄_f` and
`c⁺_f` the latencies of `f` at `x_f` and `x_f + 1`. Facility by facility,

`x c̄ - y f(y) = [x > y] (x - y) c̄ - [y > x] (y - x) c⁺ + ext - R`,

with `ext = [x > y] a y (x - y) ≥ 0` and `R = [y > x] (y - x) a (y - 1) ≥ 0`. The first two terms
are `∫ e(t) dt` for the step function `e` (`eFun`), the layer cake of the overloaded and the
underloaded facilities. Each facility has a credit `κ_f = μ x c̄ - ext + R` with `μ = 531/2000`,
and a density (`dens`) whose integral is at most `κ_f`. If `e ≤ ∑_f dens_f` pointwise
(`Level.lean`), then `Sum(A) - Sum(P) ≤ μ Sum(A)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469

open Finset MeasureTheory

variable {G : Game}

/-- The weight of an overloaded facility in the layer cake: `x - y` if `x > y`, else `0`. -/
noncomputable def wO (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load P f < G.load A f then (G.load A f : ℝ) - G.load P f else 0

/-- The weight of an underloaded facility in the layer cake: `y - x` if `y > x`, else `0`. -/
noncomputable def wU (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load A f < G.load P f then (G.load P f : ℝ) - G.load A f else 0

/-- `ext_f = a y (x - y)` on an overloaded facility. -/
noncomputable def ext (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load P f < G.load A f then
    G.slope f * G.load P f * ((G.load A f : ℝ) - G.load P f) else 0

/-- `R_f = (y - x) a (y - 1)` on an underloaded facility. -/
noncomputable def rem (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load A f < G.load P f then
    ((G.load P f : ℝ) - G.load A f) * G.slope f * ((G.load P f : ℝ) - 1) else 0

/-- The credit `κ_f = μ x c̄ - ext + R`. -/
noncomputable def kap (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  531 / 2000 * G.load A f * cb G A f - ext A P f + rem A P f

/-- The layer cake of the gap, `e(t)`. -/
noncomputable def eFun (A P : G.Profile) (t : ℝ) : ℝ :=
  ∑ f, (ind 0 (cb G A f) (wO A P f) t - ind 0 (cp G A f) (wU A P f) t)

/-- The split weight of an overloaded facility, from its load and its gap. -/
noncomputable def wt (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  HH (G.load A f) ((G.load A f : ℝ) - G.load P f) /
    qq (G.load A f) ((G.load A f : ℝ) - G.load P f)

theorem wt_bounds (A P : G.Profile) {f : Fin G.numFacilities} (h : G.load P f < G.load A f) :
    0 ≤ wt A P f ∧ wt A P f ≤ 1 ∧
      wt A P f * qq (G.load A f) ((G.load A f : ℝ) - G.load P f) =
        HH (G.load A f) ((G.load A f : ℝ) - G.load P f) := by
  have hle := HH_le_qq (G.load A f) (G.load A f - G.load P f) (by omega) (by omega)
  rw [Nat.cast_sub h.le] at hle
  have hx : (0 : ℝ) < G.load A f := by exact_mod_cast (by omega : 0 < G.load A f)
  have hq : 0 < qq (G.load A f) ((G.load A f : ℝ) - G.load P f) := by
    unfold qq
    nlinarith [sq_nonneg ((G.load A f : ℝ) / 2 - ((G.load A f : ℝ) - G.load P f)),
      mul_pos hx hx]
  unfold wt
  exact ⟨div_nonneg (HH_nonneg _ _) hq.le, (div_le_one hq).2 hle, div_mul_cancel₀ _ hq.ne'⟩

/-- The density of facility `f` over the levels `t`, given the largest threshold `M`. -/
noncomputable def dens (A P : G.Profile) (M : ℝ) (f : Fin G.numFacilities) : ℝ → ℝ :=
  if G.load P f < G.load A f then
    ind (cb G A f) (cp G A f) (wt A P f * kap A P f / G.slope f) +
      ind (M / 2) (cb G A f) ((1 - wt A P f) * kap A P f / (cb G A f - M / 2))
  else if G.load A f < G.load P f then
    ind (cb G A f) (cp G A f) (531 / 2000 * G.load A f) +
      ind (cp G A f) M (531 / 2000 * G.load A f * cp G A f / (M - cp G A f))
  else ind (cb G A f) (cp G A f) (531 / 2000 * G.load A f)

/-- The total density `D(t)`. -/
noncomputable def DFun (A P : G.Profile) (M : ℝ) (t : ℝ) : ℝ :=
  ∑ f, dens A P M f t

theorem integrable_dens (A P : G.Profile) (M : ℝ) (f : Fin G.numFacilities) :
    Integrable (dens A P M f) := by
  unfold dens
  split_ifs
  · exact (integrable_ind _ _ _).add (integrable_ind _ _ _)
  · exact (integrable_ind _ _ _).add (integrable_ind _ _ _)
  · exact integrable_ind _ _ _

theorem integrable_DFun (A P : G.Profile) (M : ℝ) : Integrable (DFun A P M) := by
  exact integrable_finsetSum _ fun f _ => integrable_dens A P M f

theorem integrable_eFun (A P : G.Profile) : Integrable (eFun A P) := by
  exact integrable_finsetSum _ fun f _ => (integrable_ind _ _ _).sub (integrable_ind _ _ _)

theorem integral_eFun (hG : G.Valid) (A P : G.Profile) :
    ∫ t, eFun A P t = ∑ f, (wO A P f * cb G A f - wU A P f * cp G A f) := by
  unfold eFun
  rw [integral_finsetSum _ fun f _ =>
    ((integrable_ind 0 (cb G A f) (wO A P f)).sub (integrable_ind 0 (cp G A f) (wU A P f)) :
      Integrable (fun t => ind 0 (cb G A f) (wO A P f) t - ind 0 (cp G A f) (wU A P f) t))]
  refine sum_congr rfl fun f _ => ?_
  rw [integral_sub (integrable_ind _ _ _) (integrable_ind _ _ _),
    integral_ind_of_le (cb_nonneg hG A f), integral_ind_of_le (cp_nonneg hG A f)]
  ring

theorem ext_nonneg (hG : G.Valid) (A P : G.Profile) (f : Fin G.numFacilities) :
    0 ≤ ext A P f := by
  unfold ext
  split_ifs with h
  · have := hG.slope_nonneg f
    have : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
    have : (0 : ℝ) ≤ G.load P f := Nat.cast_nonneg _
    have : 0 ≤ (G.load A f : ℝ) - G.load P f := by linarith
    positivity
  · exact le_refl 0

/-- `κ_f · x ≥ c̄ (μ x² - x d + d²)` on an overloaded facility, `d = x - y`. -/
theorem kap_mul_ge (hG : G.Valid) (A P : G.Profile) {f : Fin G.numFacilities}
    (h : G.load P f < G.load A f) :
    cb G A f * (531 / 2000 * (G.load A f : ℝ) ^ 2 - G.load A f * ((G.load A f : ℝ) - G.load P f) +
      ((G.load A f : ℝ) - G.load P f) ^ 2) ≤ kap A P f * G.load A f := by
  have hlt : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
  have hy : (0 : ℝ) ≤ G.load P f := Nat.cast_nonneg _
  have hun : ¬ G.load A f < G.load P f := by omega
  have hax := slope_mul_le_cb hG A f
  have ha := hG.slope_nonneg f
  unfold kap ext rem
  rw [ite_eq_left h, ite_eq_right hun]
  -- a x y d ≤ c̄ y d
  have hyd : 0 ≤ (G.load P f : ℝ) * ((G.load A f : ℝ) - G.load P f) := by
    have : 0 ≤ (G.load A f : ℝ) - G.load P f := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hax hyd]

theorem kap_nonneg_of_ov (hG : G.Valid) (A P : G.Profile) {f : Fin G.numFacilities}
    (h : G.load P f < G.load A f) : 0 ≤ kap A P f := by
  have hk := kap_mul_ge hG A P h
  have hx : (0 : ℝ) < G.load A f := by
    have : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
    have : (0 : ℝ) ≤ G.load P f := Nat.cast_nonneg _
    linarith
  have hq : 0 ≤ cb G A f * (531 / 2000 * (G.load A f : ℝ) ^ 2 -
      G.load A f * ((G.load A f : ℝ) - G.load P f) + ((G.load A f : ℝ) - G.load P f) ^ 2) := by
    have := cb_nonneg hG A f
    have : 0 ≤ 531 / 2000 * (G.load A f : ℝ) ^ 2 - G.load A f * ((G.load A f : ℝ) - G.load P f) +
        ((G.load A f : ℝ) - G.load P f) ^ 2 := by
      nlinarith [sq_nonneg ((G.load A f : ℝ) / 2 - ((G.load A f : ℝ) - G.load P f))]
    positivity
  by_contra hneg
  push Not at hneg
  nlinarith

theorem integral_dens_le (hG : G.Valid) (A P : G.Profile) (M : ℝ) (f : Fin G.numFacilities) :
    ∫ t, dens A P M f t ≤ kap A P f := by
  have ha := hG.slope_nonneg f
  have hcp := cp_eq A f
  unfold dens
  split_ifs with h1 h2
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_ind _ _ _) (integrable_ind _ _ _), integral_ind, integral_ind]
    have hk := kap_nonneg_of_ov hG A P h1
    obtain ⟨w0, w1, -⟩ := wt_bounds A P h1
    have w2 : 0 ≤ 1 - wt A P f := by linarith
    have e1 : wt A P f * kap A P f / G.slope f * max (cp G A f - cb G A f) 0 ≤
        wt A P f * kap A P f := by
      rw [hcp, add_sub_cancel_left, max_eq_left ha]
      rcases ha.lt_or_eq with hpos | hzero
      · rw [div_mul_cancel₀ _ hpos.ne']
      · rw [← hzero]; simp; positivity
    have e2 : (1 - wt A P f) * kap A P f / (cb G A f - M / 2) * max (cb G A f - M / 2) 0 ≤
        (1 - wt A P f) * kap A P f := by
      rcases lt_or_ge 0 (cb G A f - M / 2) with hpos | hneg
      · rw [max_eq_left hpos.le, div_mul_cancel₀ _ hpos.ne']
      · rw [max_eq_right hneg]; simp; positivity
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_ind _ _ _) (integrable_ind _ _ _), integral_ind, integral_ind]
    have hlt : (G.load A f : ℝ) < G.load P f := by exact_mod_cast h2
    have hx : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
    have hgap : (G.load A f : ℝ) + 1 ≤ G.load P f := by exact_mod_cast h2
    have e1 : 531 / 2000 * (G.load A f : ℝ) * max (cp G A f - cb G A f) 0 =
        531 / 2000 * G.load A f * G.slope f := by
      rw [hcp, add_sub_cancel_left, max_eq_left ha]
    have e2 : 531 / 2000 * (G.load A f : ℝ) * cp G A f / (M - cp G A f) * max (M - cp G A f) 0 ≤
        531 / 2000 * G.load A f * cp G A f := by
      have : 0 ≤ 531 / 2000 * (G.load A f : ℝ) * cp G A f := by
        have := cp_nonneg hG A f; positivity
      rcases lt_or_ge 0 (M - cp G A f) with hpos | hneg
      · rw [max_eq_left hpos.le, div_mul_cancel₀ _ hpos.ne']
      · rw [max_eq_right hneg]; simp; positivity
    rw [e1]
    unfold kap ext rem
    rw [ite_eq_right (by omega), ite_eq_left h2]
    have : 2 * (531 / 2000) * (G.load A f : ℝ) * G.slope f ≤
        ((G.load P f : ℝ) - G.load A f) * G.slope f * ((G.load P f : ℝ) - 1) := by
      have h3 : (G.load A f : ℝ) ≤ ((G.load P f : ℝ) - G.load A f) * ((G.load P f : ℝ) - 1) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h3 ha]
    rw [hcp] at e2 ⊢
    linarith
  · rw [integral_ind]
    have hnot1 : ¬ G.load P f < G.load A f := h1
    have hnot2 : ¬ G.load A f < G.load P f := h2
    unfold kap ext rem
    rw [ite_eq_right hnot1, ite_eq_right hnot2, hcp, add_sub_cancel_left, max_eq_left ha]
    have hx : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos (G.load A f) with h0 | hpos
    · rw [h0]; simp
    · have : G.slope f ≤ cb G A f := by
        have := slope_mul_le_cb hG A f
        have : (1 : ℝ) ≤ G.load A f := by exact_mod_cast hpos
        nlinarith
      nlinarith

theorem integral_DFun_le (hG : G.Valid) (A P : G.Profile) (M : ℝ) :
    ∫ t, DFun A P M t ≤ ∑ f, kap A P f := by
  unfold DFun
  rw [integral_finsetSum _ fun f _ => integrable_dens A P M f]
  exact sum_le_sum fun f _ => integral_dens_le hG A P M f

/-- Facility by facility: `x c̄ - y f(y) = wO c̄ - wU c⁺ + ext - R`. -/
theorem gap_facility (A P : G.Profile) (f : Fin G.numFacilities) :
    (G.load A f : ℝ) * cb G A f - (G.load P f : ℝ) * G.latency f (G.load P f) =
      wO A P f * cb G A f - wU A P f * cp G A f + ext A P f - rem A P f := by
  unfold wO wU ext rem
  rw [cp_eq]
  simp only [cb, Game.latency]
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), h]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
    ring

/-- If the layer cake of the gap is below the total density, then `Sum(A) ≤ (2000/1469) Sum(P)`. -/
theorem sumCost_le_of_pointwise (hG : G.Valid) {A P : G.Profile} (M : ℝ)
    (hpt : ∀ t, eFun A P t ≤ DFun A P M t) :
    G.sumCost A ≤ 2000 / 1469 * G.sumCost P := by
  have hI := integral_eFun hG A P
  have hgap : G.sumCost A - G.sumCost P =
      ∑ f, (wO A P f * cb G A f - wU A P f * cp G A f) + ∑ f, (ext A P f - rem A P f) := by
    rw [G.sumCost_eq, G.sumCost_eq, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    have := gap_facility A P f
    simp only [cb] at this ⊢
    linarith
  have hmono : ∫ t, eFun A P t ≤ ∫ t, DFun A P M t :=
    integral_mono (integrable_eFun A P) (integrable_DFun A P M) hpt
  have hD := integral_DFun_le hG A P M
  have hkap : ∑ f, kap A P f + ∑ f, (ext A P f - rem A P f) =
      531 / 2000 * ∑ f, (G.load A f : ℝ) * cb G A f := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    unfold kap; ring
  have hA : G.sumCost A = ∑ f, (G.load A f : ℝ) * cb G A f := G.sumCost_eq A
  have hP := G.sumCost_nonneg hG P
  linarith

end LoopGT.AffineCongestion.KUniformSymmetricUpper2000Over1469
