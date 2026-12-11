module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Corner

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: the weight of a level

`r t` stands for the number of players with a threshold at most `t` over the number of the others,
a monotone function. The count at the level `t` gets the weight `c t = min(μ, K / r t)`, written
`wt r t`. It is antitone, and `c r = min(μ r, K)` is monotone, so both are integrable.

`over_core` is the inequality of an overloaded facility, in real numbers: `z = c̄`, `w = c⁺`, `M` is
the largest threshold, and `Λ` is either `M / 2` or the value at some level `v` of
`v - M / 2 + ∫_v^M c + μ v / r(v)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open intervalIntegral

/-- The weight `min(μ, K / r)` of a level. -/
noncomputable def wt (r : ℝ → ℝ) (t : ℝ) : ℝ := kK / max (r t) (kK / mu)

/-- The weight times `r`, `min(μ r, K)`. -/
noncomputable def wr (r : ℝ → ℝ) (t : ℝ) : ℝ := wt r t * r t

theorem cap_pos : 0 < kK / mu := div_pos kK_pos mu_pos

theorem max_cap_pos (r : ℝ → ℝ) (t : ℝ) : 0 < max (r t) (kK / mu) :=
  lt_max_of_lt_right cap_pos

theorem wt_nonneg (r : ℝ → ℝ) (t : ℝ) : 0 ≤ wt r t :=
  (div_pos kK_pos (max_cap_pos r t)).le

theorem wt_of_le {r : ℝ → ℝ} {t : ℝ} (h : r t ≤ kK / mu) : wt r t = mu := by
  unfold wt
  rw [max_eq_right h]
  have := kK_pos.ne'
  have := mu_pos.ne'
  field_simp

theorem wt_of_ge {r : ℝ → ℝ} {t : ℝ} (h : kK / mu ≤ r t) : wt r t = kK / r t := by
  unfold wt
  rw [max_eq_left h]

theorem wt_le_mu (r : ℝ → ℝ) (t : ℝ) : wt r t ≤ mu := by
  unfold wt
  rw [div_le_iff₀ (max_cap_pos r t)]
  have := mul_le_mul_of_nonneg_left (le_max_right (r t) (kK / mu)) mu_pos.le
  rwa [mul_div_cancel₀ _ mu_pos.ne'] at this

theorem wt_le {r : ℝ → ℝ} {t R ρ : ℝ} (hR : 0 < R) (hρ : R * ρ = 1) (h : R ≤ r t) :
    wt r t ≤ kK * ρ := by
  unfold wt
  rw [div_le_iff₀ (max_cap_pos r t)]
  have hρ0 : 0 < ρ := by
    by_contra hn
    nlinarith [mul_nonneg hR.le (sub_nonneg.2 (not_lt.1 hn))]
  have h1 : 1 ≤ ρ * max (r t) (kK / mu) := by
    rw [← hρ, mul_comm]
    exact mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) hρ0.le
  nlinarith [mul_le_mul_of_nonneg_left h1 kK_pos.le]

theorem wr_of_le {r : ℝ → ℝ} {t : ℝ} (h : r t ≤ kK / mu) : wr r t = mu * r t := by
  rw [wr, wt_of_le h]

theorem wr_of_ge {r : ℝ → ℝ} {t : ℝ} (h : kK / mu ≤ r t) : wr r t = kK := by
  rw [wr, wt_of_ge h, div_mul_cancel₀]
  exact (cap_pos.trans_le h).ne'

theorem mu_mul_le {x : ℝ} (h : x ≤ kK / mu) : mu * x ≤ kK := by
  rw [le_div_iff₀ mu_pos] at h
  linarith

/-- `D c + c r ≥ min(μ (D + R), K)` where `r ≥ R`. -/
theorem cap_le {r : ℝ → ℝ} {t D R S : ℝ} (hD : 0 ≤ D) (h : R ≤ r t)
    (h1 : S ≤ mu * (D + R)) (h2 : S ≤ kK) : S ≤ D * wt r t + wr r t := by
  rcases le_total (r t) (kK / mu) with hc | hc
  · rw [wt_of_le hc, wr_of_le hc]
    nlinarith [mul_le_mul_of_nonneg_left h mu_pos.le]
  · rw [wr_of_ge hc]
    nlinarith [mul_nonneg hD (wt_nonneg r t)]

section Integrals

variable {r : ℝ → ℝ} (hr : Monotone r)
include hr

theorem wt_antitone : Antitone (wt r) := by
  intro a b hab
  unfold wt
  exact div_le_div_of_nonneg_left kK_pos.le (max_cap_pos r a) (max_le_max_right _ (hr hab))

theorem wr_monotone : Monotone (wr r) := by
  intro a b hab
  rcases le_total (r b) (kK / mu) with hb | hb
  · rw [wr_of_le hb, wr_of_le ((hr hab).trans hb)]
    exact mul_le_mul_of_nonneg_left (hr hab) mu_pos.le
  · rw [wr_of_ge hb]
    rcases le_total (r a) (kK / mu) with ha | ha
    · rw [wr_of_le ha]
      exact mu_mul_le ha
    · rw [wr_of_ge ha]

theorem wt_int (a b : ℝ) : IntervalIntegrable (wt r) MeasureTheory.volume a b :=
  (wt_antitone hr).intervalIntegrable

theorem wr_int (a b : ℝ) : IntervalIntegrable (wr r) MeasureTheory.volume a b :=
  (wr_monotone hr).intervalIntegrable

omit hr in
theorem wt_integral_nonneg {a b : ℝ} (h : a ≤ b) : 0 ≤ ∫ t in a..b, wt r t :=
  integral_nonneg h fun t _ => wt_nonneg r t

theorem wt_integral_le {a b q : ℝ} (h : a ≤ b) (hq : ∀ t, a ≤ t → wt r t ≤ q) :
    ∫ t in a..b, wt r t ≤ q * (b - a) := by
  have := integral_mono_on h (wt_int hr a b) (intervalIntegrable_const (c := q))
    fun t ht => hq t ht.1
  rwa [integral_const, smul_eq_mul, mul_comm] at this

theorem wt_integral_le_mu {a b : ℝ} (h : a ≤ b) : ∫ t in a..b, wt r t ≤ mu * (b - a) :=
  wt_integral_le hr h fun t _ => wt_le_mu r t

theorem cap_integral_le {a b D S : ℝ} (h : a ≤ b) (hS : ∀ t, a ≤ t → S ≤ D * wt r t + wr r t) :
    S * (b - a) ≤ D * (∫ t in a..b, wt r t) + ∫ t in a..b, wr r t := by
  have := integral_mono_on h (intervalIntegrable_const (c := S))
    (((wt_int hr a b).const_mul D).add (wr_int hr a b)) fun t ht => hS t ht.1
  rw [integral_const, smul_eq_mul, mul_comm] at this
  refine this.trans (le_of_eq ?_)
  rw [← integral_const_mul, ← integral_add ((wt_int hr a b).const_mul D) (wr_int hr a b)]

end Integrals

/-- The level `z` clamped to `[M / 2, M]`. -/
noncomputable def clp (M z : ℝ) : ℝ := max (min z M) (M / 2)

theorem clp_mono (M : ℝ) {z w : ℝ} (h : z ≤ w) : clp M z ≤ clp M w :=
  max_le_max_right _ (min_le_min_right _ h)

theorem half_le_clp (M z : ℝ) : M / 2 ≤ clp M z := le_max_right _ _

theorem clp_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : clp M z ≤ M :=
  max_le (min_le_right _ _) (by linarith)

theorem le_clp {M z : ℝ} (h : z ≤ M) : z ≤ clp M z := by
  unfold clp
  rw [min_eq_left h]
  exact le_max_left _ _

theorem clp_of_mem {M z : ℝ} (h1 : M / 2 ≤ z) (h2 : z ≤ M) : clp M z = z := by
  unfold clp
  rw [min_eq_left h2, max_eq_left h1]

theorem clp_sub_le {M z w : ℝ} (h : z ≤ w) : clp M w - clp M z ≤ w - z := by
  unfold clp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem clp_le_self {M z v : ℝ} (hv : M / 2 ≤ v) (h : v < clp M z) : clp M z ≤ z := by
  unfold clp at *
  rcases le_total (min z M) (M / 2) with hc | hc
  · rw [max_eq_right hc] at h
    linarith
  · rw [max_eq_left hc]
    exact min_le_left _ _

theorem quad_nonneg (D : ℝ) : 0 ≤ mu - D + D ^ 2 := by
  nlinarith [sq_nonneg (D - 1 / 2), mu_ge]

section Over

variable {r : ℝ → ℝ} (hr : Monotone r) (hr0 : ∀ t, 0 ≤ r t) {M z w D κ Λ : ℝ}
include hr hr0

omit hr in
theorem wr_integral_nonneg {a b : ℝ} (h : a ≤ b) : 0 ≤ ∫ t in a..b, wr r t := by
  refine integral_nonneg h fun t _ => mul_nonneg (wt_nonneg r t) (hr0 t)

/-- A facility that is below a level `v` with `Λ ≥ v - M / 2`. -/
theorem over_below (h : Kind D κ) (hz : 0 ≤ z) (hzM : z ≤ M) (hzw : z ≤ w)
    (hw : w ≤ z + κ * z) {v : ℝ} (hwv : clp M w ≤ v) (hΛ : v - M / 2 ≤ Λ) :
    D * (z - (M / 2 + Λ)) - (∫ t in (M / 2)..(clp M z), wr r t) +
      (∫ t in (clp M z)..(clp M w), wt r t) ≤ (mu - D + D ^ 2) * z := by
  obtain ⟨hD0, hD1, hκ0, hκ1⟩ := h.bounds
  have hE := wr_integral_nonneg hr0 (half_le_clp M z)
  have hC := wt_integral_le_mu hr (clp_mono M hzw)
  have hs := clp_sub_le (M := M) hzw
  have hs0 := clp_mono M hzw
  have hzc := le_clp hzM
  have k1 : D * (z - (M / 2 + Λ)) ≤ D * -(clp M w - clp M z) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0
  have hκz : κ * z ≤ z := by nlinarith
  rcases le_total mu D with hc | hc
  · nlinarith [mul_nonneg (quad_nonneg D) hz, mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hs0)]
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith : clp M w - clp M z ≤ z) (sub_nonneg.2 hc),
      mul_nonneg (sq_nonneg D) hz]

/-- A facility, when `Λ` is the value at the level `v`, from the three corners. -/
theorem over_step (h : Kind D κ) (hM : 0 ≤ M) (hz : 0 ≤ z) (hzM : z ≤ M) (hzw : z ≤ w)
    (hw : w ≤ z + κ * z) {v ρ q S : ℝ} (hv : M / 2 ≤ v) (hvM : v ≤ M) (hρ0 : 0 ≤ ρ)
    (hΛ : Λ = v - M / 2 + (∫ t in v..M, wt r t) + mu * v * ρ) (hq0 : 0 ≤ q)
    (hq : ∀ t, v ≤ t → wt r t ≤ q) (hS : ∀ t, v ≤ t → S ≤ D * wt r t + wr r t)
    (c1 : 0 ≤ mu - D + D ^ 2 + D * mu * ρ - (1 - D) * q * κ)
    (c3 : 0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ - (1 - D) * q * κ) +
      (S - D - D * mu * ρ) * (1 - κ))
    (c5 : 0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ) + (S - D - D * mu * ρ)) :
    D * (z - (M / 2 + Λ)) - (∫ t in (M / 2)..(clp M z), wr r t) +
      (∫ t in (clp M z)..(clp M w), wt r t) ≤ (mu - D + D ^ 2) * z := by
  obtain ⟨hD0, hD1, hκ0, hκ1⟩ := h.bounds
  have hDρ : 0 ≤ D * mu * ρ := mul_nonneg (mul_nonneg hD0 mu_pos.le) hρ0
  have hDq : 0 ≤ (1 - D) * q := mul_nonneg (by linarith) hq0
  have hint := fun a b => wt_int hr a b
  have hwM := clp_le hM w
  have hvM0 := wt_integral_nonneg (r := r) hvM
  have hρv : 0 ≤ mu * v * ρ := mul_nonneg (mul_nonneg mu_pos.le (by linarith)) hρ0
  rcases lt_or_ge v (clp M w) with hvw | hvw
  swap
  · exact over_below hr hr0 h hz hzM hzw hw hvw (by linarith)
  have hww := clp_le_self hv hvw
  have hM' := wt_integral_nonneg (r := r) hwM
  rcases lt_or_ge z v with hzv | hzv
  · -- `z < v < w`
    have hzv' : clp M z ≤ v := max_le ((min_le_left _ _).trans hzv.le) hv
    have hE := wr_integral_nonneg hr0 (half_le_clp M z)
    have e1 := integral_add_adjacent_intervals (hint (clp M z) v) (hint v (clp M w))
    have e2 := integral_add_adjacent_intervals (hint v (clp M w)) (hint (clp M w) M)
    have b1 := wt_integral_le_mu hr hzv'
    have b2 := wt_integral_le hr hvw.le hq
    have hzc := le_clp hzM
    rw [hΛ, ← e2, ← e1]
    have k1 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - D)
    have k2 := mul_le_mul_of_nonneg_left hM' hD0
    have k3 : mu * (v - clp M z) ≤ mu * (v - z) :=
      mul_le_mul_of_nonneg_left (by linarith) mu_pos.le
    have k4 := mul_le_mul_of_nonneg_left hzv.le hDρ
    have hv0 : 0 ≤ v - z := by linarith
    have hs0 : 0 ≤ clp M w - v := by linarith
    have hsum : (v - z) + (clp M w - v) ≤ κ * z := by linarith
    -- Both slopes are below the first corner.
    have key : (mu - D) * (v - z) + (1 - D) * q * (clp M w - v) ≤
        (mu - D + D ^ 2 + D * mu * ρ) * z := by
      obtain ⟨g, hg⟩ : ∃ g, g = max (max (mu - D) ((1 - D) * q)) 0 := ⟨_, rfl⟩
      have g1 : mu - D ≤ g := by rw [hg]; exact (le_max_left _ _).trans (le_max_left _ _)
      have g2 : (1 - D) * q ≤ g := by rw [hg]; exact (le_max_right _ _).trans (le_max_left _ _)
      have g0 : 0 ≤ g := by rw [hg]; exact le_max_right _ _
      have hgκ : g * κ ≤ mu - D + D ^ 2 + D * mu * ρ := by
        rcases le_total (max (mu - D) ((1 - D) * q)) 0 with hc | hc
        · rw [hg, max_eq_right hc]
          linarith [quad_nonneg D]
        · rw [hg, max_eq_left hc]
          rcases le_total (mu - D) ((1 - D) * q) with hc' | hc'
          · rw [max_eq_right hc']
            linarith
          · rw [max_eq_left hc'] at hc ⊢
            nlinarith [sq_nonneg D]
      have a1 := mul_le_mul_of_nonneg_right g1 hv0
      have a2 := mul_le_mul_of_nonneg_right g2 hs0
      have a3 := mul_le_mul_of_nonneg_left hsum g0
      have a4 := mul_le_mul_of_nonneg_right hgκ hz
      linarith
    linarith
  · -- `v ≤ z`
    have hz2 : M / 2 ≤ z := hv.trans hzv
    have hcz := clp_of_mem hz2 hzM
    rw [hcz]
    have hzw' : z ≤ clp M w := by rw [← hcz]; exact clp_mono M hzw
    have hww' : clp M w ≤ w := by
      rcases eq_or_lt_of_le hzw' with he | hl
      · rw [← he]; exact hzw
      · exact hww
    have e1 := integral_add_adjacent_intervals (wr_int hr (M / 2) v) (wr_int hr v z)
    have e2 := integral_add_adjacent_intervals (hint v (clp M w)) (hint (clp M w) M)
    have e3 := integral_add_adjacent_intervals (hint v z) (hint z (clp M w))
    have b0 := wr_integral_nonneg hr0 hv
    have b1 := cap_integral_le hr hzv hS
    have b2 := wt_integral_le hr hzw' fun t ht => hq t (hzv.trans ht)
    rw [hΛ, ← e1, ← e2, ← e3]
    have k1 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - D)
    have k2 := mul_le_mul_of_nonneg_left hM' hD0
    have key := combine hκ0 hDq c1 c3 c5 (M := M) (z := z) (u := z - v) (s := clp M w - z)
      (by linarith) (by linarith) hzM (by linarith) (by linarith)
    linarith

/-- An overloaded facility. -/
theorem over_core (h : Kind D κ) (hM : 0 ≤ M) (hz : 0 ≤ z) (hzM : z ≤ M) (hzw : z ≤ w)
    (hw : w ≤ z + κ * z)
    (hΛ : Λ = M / 2 ∨ ∃ v, M / 2 ≤ v ∧ v ≤ M ∧ 0 < r v ∧
      Λ = v - M / 2 + (∫ t in v..M, wt r t) + mu * v * (r v)⁻¹) :
    D * (z - (M / 2 + Λ)) - (∫ t in (M / 2)..(clp M z), wr r t) +
      (∫ t in (clp M z)..(clp M w), wt r t) ≤ (mu - D + D ^ 2) * z := by
  rcases hΛ with hΛ | ⟨v, hv, hvM, hR, hΛ⟩
  · exact over_below hr hr0 h hz hzM hzw hw (clp_le hM w) (by linarith)
  · obtain ⟨hD0, hD1, hκ0, hκ1⟩ := h.bounds
    have hRρ : r v * (r v)⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
    have hρ0 : 0 ≤ (r v)⁻¹ := inv_nonneg.2 hR.le
    rcases le_total mu (kK * (r v)⁻¹) with hm | hm
    · rcases le_total (mu * (D + r v)) kK with hs | hs
      · have hc := corner_a h hR hRρ hm
        have e : mu * (D + r v) - D - D * mu * (r v)⁻¹ =
            -(D * (1 - mu)) + mu * r v - D * mu * (r v)⁻¹ := by ring
        refine over_step hr hr0 h hM hz hzM hzw hw hv hvM hρ0 hΛ mu_pos.le
          (fun t _ => wt_le_mu r t) (fun t ht => cap_le hD0 (hr ht) le_rfl hs)
          (corner_one h hm) ?_ ?_
        · rw [e]; exact hc.1
        · rw [e]; exact hc.2
      · have hc := corner_b h hm
        exact over_step hr hr0 h hM hz hzM hzw hw hv hvM hρ0 hΛ mu_pos.le
          (fun t _ => wt_le_mu r t) (fun t ht => cap_le hD0 (hr ht) hs le_rfl) (corner_one h hm)
          hc.1 hc.2
    · have hc := corner_c h hρ0 hm
      have hs : kK ≤ mu * (D + r v) := by
        have := mul_le_mul_of_nonneg_right hm hR.le
        have e : kK * (r v)⁻¹ * r v = kK := by rw [mul_assoc, mul_comm (r v)⁻¹, hRρ, mul_one]
        rw [e] at this
        nlinarith [mul_nonneg hD0 mu_pos.le]
      exact over_step hr hr0 h hM hz hzM hzw hw hv hvM hρ0 hΛ (mul_nonneg kK_pos.le hρ0)
        (fun t ht => wt_le hR hRρ (hr ht)) (fun t ht => cap_le hD0 (hr ht) hs le_rfl)
        (corner_one' h hρ0 hm) hc.1 hc.2

end Over

/-- The integral of `g` below the level `z`. -/
theorem integral_below {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (z : ℝ)
    (hg : ∀ a b, IntervalIntegrable g MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => if t < z then g t else 0) MeasureTheory.volume (M / 2) M ∧
      ∫ t in (M / 2)..M, (if t < z then g t else 0) = ∫ t in (M / 2)..(clp M z), g t := by
  have hab : M / 2 ≤ M := by linarith
  have e : (fun t => if t < z then g t else 0) = (Set.Iio z).indicator g := by
    funext t
    simp [Set.indicator, Set.mem_Iio]
  have hi : ∀ a b, IntervalIntegrable (fun t => if t < z then g t else 0)
      MeasureTheory.volume a b := by
    intro a b
    rw [e]
    exact ⟨(hg a b).1.indicator measurableSet_Iio, (hg a b).2.indicator measurableSet_Iio⟩
  refine ⟨hi _ _, ?_⟩
  rw [← integral_add_adjacent_intervals (hi (M / 2) (clp M z)) (hi (clp M z) M)]
  have e1 : ∫ t in (M / 2)..(clp M z), (if t < z then g t else 0) =
      ∫ t in (M / 2)..(clp M z), g t := by
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ z := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with t ht hm
    rw [Set.uIoc_of_le (half_le_clp M z)] at hm
    have : t < z := by
      refine lt_of_le_of_ne ?_ ht
      exact hm.2.trans (clp_le_self (v := M / 2) le_rfl (hm.1.trans_le hm.2))
    rw [ite_eq_left this]
  have e2 : ∫ t in (clp M z)..M, (if t < z then g t else 0) = 0 := by
    have : ∫ t in (clp M z)..M, (if t < z then g t else 0) = ∫ t in (clp M z)..M, (0 : ℝ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t hm => ?_)
      rw [Set.uIoc_of_le (clp_le hM z)] at hm
      refine ite_eq_right fun ht => ?_
      have : min z M ≤ clp M z := le_max_left _ _
      rcases min_le_iff.1 this with h | h <;> linarith [hm.1, hm.2]
    rw [this, integral_zero]
  rw [e1, e2, add_zero]

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
