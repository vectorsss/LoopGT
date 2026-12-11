module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Basic
public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Weight

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: the credit of one facility

Let `A` be a pure Nash equilibrium and `P` a profile, `x_f = n_f(A)`, `y_f = n_f(P)`, `c̄_f` and
`c⁺_f` the latencies of `f` at `x_f` and `x_f + 1`. Facility by facility (`gap_facility`),

`x c̄ - y f(y) = [x > y] (x - y) c̄ - [y > x] (y - x) c⁺ + ext - R`,

with `ext = [x > y] a y (x - y) ≥ 0` and `R = [y > x] (y - x) a (y - 1) ≥ 0`. Each facility has a
credit `κ_f = μ x c̄ - ext + R`. With `cnt_f` the term of the facility in the count of `Count.lean`,
integrated over the levels with the weight of `Weight.lean`, and the number `Λ` of `Main.lean`,

`[x > y] (x - y) c̄ - [y > x] (y - x) c⁺ ≤ κ_f + cnt_f + (M / 2 + Λ) (x - y)` (`facility_le`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open Finset

variable {G : Game}

/-- The weight of an overloaded facility in the gap: `x - y` if `x > y`, else `0`. -/
noncomputable def wO (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load P f < G.load A f then (G.load A f : ℝ) - G.load P f else 0

/-- The weight of an underloaded facility in the gap: `y - x` if `y > x`, else `0`. -/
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
  mu * G.load A f * cb G A f - ext A P f + rem A P f

/-- `N - x` on an underloaded facility. -/
noncomputable def uN (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load A f < G.load P f then (G.numPlayers : ℝ) - G.load A f else 0

/-- `x` on an overloaded facility. -/
noncomputable def oX (A P : G.Profile) (f : Fin G.numFacilities) : ℝ :=
  if G.load P f < G.load A f then (G.load A f : ℝ) else 0

/-- The term of a facility in the integrated count. -/
noncomputable def cnt (A P : G.Profile) (r : ℝ → ℝ) (M : ℝ) (f : Fin G.numFacilities) : ℝ :=
  uN A P f * (∫ t in (clp M (cp G A f))..M, wt r t) +
    oX A P f * (∫ t in (M / 2)..(clp M (cb G A f)), wr r t) -
    G.load A f * (∫ t in (clp M (cb G A f))..(clp M (cp G A f)), wt r t)

theorem wO_sub_wU (A P : G.Profile) (f : Fin G.numFacilities) :
    wO A P f - wU A P f = (G.load A f : ℝ) - G.load P f := by
  unfold wO wU
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), h]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left h]
    ring

theorem cb_le_cp (hG : G.Valid) (A : G.Profile) (f : Fin G.numFacilities) :
    cb G A f ≤ cp G A f := by
  rw [cp_eq]
  linarith [hG.slope_nonneg f]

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

/-- `κ_f ≥ x (μ - D + D²) c̄` on an overloaded facility, `x D = x - y`. -/
theorem le_kap (hG : G.Valid) (A P : G.Profile) {f : Fin G.numFacilities} {D : ℝ}
    (h : G.load P f < G.load A f) (hD : G.load A f * D = (G.load A f : ℝ) - G.load P f) :
    G.load A f * ((mu - D + D ^ 2) * cb G A f) ≤ kap A P f := by
  have hlt : (G.load P f : ℝ) < G.load A f := by exact_mod_cast h
  have hy : (0 : ℝ) ≤ G.load P f := Nat.cast_nonneg _
  have hx : (0 : ℝ) < G.load A f := by linarith
  have hax := slope_mul_le_cb hG A f
  have hy' : (G.load P f : ℝ) = G.load A f * (1 - D) := by linarith
  have hD0 : 0 ≤ D := by
    by_contra hn
    nlinarith [mul_pos hx (neg_pos.2 (not_le.1 hn))]
  have hyD : 0 ≤ (G.load P f : ℝ) * D := mul_nonneg hy hD0
  unfold kap ext rem
  rw [ite_eq_left h, ite_eq_right (by omega), ← hD]
  have k := mul_le_mul_of_nonneg_right hax hyD
  have e : (G.load A f : ℝ) * ((mu - D + D ^ 2) * cb G A f) =
      mu * G.load A f * cb G A f - cb G A f * ((G.load A f * (1 - D)) * D) := by ring
  rw [e, ← hy']
  linarith

/-- An overloaded facility is of one of the three kinds. -/
theorem exists_kind (hG : G.Valid) (A P : G.Profile) {f : Fin G.numFacilities}
    (h : G.load P f < G.load A f) : ∃ D κ : ℝ, Kind D κ ∧
      G.load A f * D = (G.load A f : ℝ) - G.load P f ∧ cp G A f ≤ cb G A f + κ * cb G A f := by
  have hax := slope_mul_le_cb hG A f
  have ha := hG.slope_nonneg f
  rw [cp_eq]
  generalize G.load A f = x at *
  generalize G.load P f = y at *
  have hxp : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  rcases Nat.eq_zero_or_pos y with hy | hy
  · refine ⟨1, 1, Or.inl ⟨rfl, rfl⟩, by rw [hy]; push_cast; ring, ?_⟩
    have : (1 : ℝ) ≤ x := by exact_mod_cast hxp
    nlinarith
  rcases eq_or_ne x 2 with hx | hx
  · obtain rfl : y = 1 := by omega
    refine ⟨1 / 2, 1 / 2, Or.inr (Or.inl ⟨rfl, rfl⟩), by rw [hx]; norm_num, ?_⟩
    rw [hx] at hax
    push_cast at hax
    linarith
  · have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
    have hyx : (y : ℝ) ≤ x := by exact_mod_cast h.le
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    refine ⟨((x : ℝ) - y) / x, 1 / 3, Or.inr (Or.inr ⟨?_, ?_, rfl⟩), ?_, ?_⟩
    · exact div_nonneg (by linarith) hxp.le
    · rw [div_le_one hxp]
      linarith
    · field_simp
    · nlinarith

/-- The inequality of one facility. -/
theorem facility_le (hG : G.Valid) (A P : G.Profile) {r : ℝ → ℝ} (hr : Monotone r)
    (hr0 : ∀ t, 0 ≤ r t) {M Λ : ℝ} (hM : 0 ≤ M) (f : Fin G.numFacilities)
    (hcb : 0 < G.load A f → cb G A f ≤ M)
    (hcp : G.load A f < G.numPlayers → M ≤ 2 * cp G A f)
    (hN : G.load A f < G.load P f → cp G A f < M →
      (G.numPlayers : ℝ) - G.load A f ≤ r (cp G A f) * G.load A f)
    (hΛ1 : Λ ≤ M / 2)
    (hΛ2 : G.load A f < G.load P f → cp G A f < M → Λ ≤ cp G A f - M / 2 +
      (∫ t in (cp G A f)..M, wt r t) + mu * cp G A f * (r (cp G A f))⁻¹)
    (hΛ3 : Λ = M / 2 ∨ ∃ v, M / 2 ≤ v ∧ v ≤ M ∧ 0 < r v ∧
      Λ = v - M / 2 + (∫ t in v..M, wt r t) + mu * v * (r v)⁻¹) :
    wO A P f * cb G A f - wU A P f * cp G A f ≤
      kap A P f + cnt A P r M f + (M / 2 + Λ) * (wO A P f - wU A P f) := by
  have hz := cb_nonneg hG A f
  have hzw := cb_le_cp hG A f
  have hax := slope_mul_le_cb hG A f
  have ha := hG.slope_nonneg f
  have hpe := cp_eq A f
  have hx0 : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
  rcases lt_trichotomy (G.load P f) (G.load A f) with h | h | h
  · obtain ⟨D, κ, hK, hD, hw⟩ := exists_kind hG A P h
    have key := mul_le_mul_of_nonneg_left
      (over_core hr hr0 hK hM hz (hcb (by omega)) hzw hw hΛ3) hx0
    have hkap := le_kap hG A P h hD
    unfold cnt wO wU uN oX
    simp only [ite_eq_left h, ite_eq_right (by omega : ¬ G.load A f < G.load P f)]
    rw [← hD]
    linarith
  · have hI := wt_integral_le_mu hr (clp_mono M hzw)
    have hs := clp_sub_le (M := M) hzw
    have k1 := mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hs mu_pos.le)) hx0
    have hn1 : ¬ G.load P f < G.load A f := by omega
    have hn2 : ¬ G.load A f < G.load P f := by omega
    unfold cnt wO wU uN oX kap ext rem
    simp only [ite_eq_right hn1, ite_eq_right hn2]
    have k2 : G.load A f * (mu * (cp G A f - cb G A f)) ≤ mu * G.load A f * cb G A f := by
      rcases Nat.eq_zero_or_pos (G.load A f) with h0 | hpos
      · rw [h0]; norm_num
      · have hx1 : (1 : ℝ) ≤ G.load A f := by exact_mod_cast hpos
        have : G.slope f ≤ cb G A f := by nlinarith
        have := mul_le_mul_of_nonneg_left this (mul_nonneg mu_pos.le hx0)
        rw [hpe]
        linarith
    linarith
  · have hI := wt_integral_le_mu hr (clp_mono M hzw)
    have hs := clp_sub_le (M := M) hzw
    have k1 := mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hs mu_pos.le)) hx0
    have hyN : (G.load P f : ℝ) ≤ G.numPlayers := by exact_mod_cast load_le P f
    have hgap : (G.load A f : ℝ) + 1 ≤ G.load P f := by exact_mod_cast h
    have hw2 := hcp (lt_of_lt_of_le h (load_le P f))
    have hmu2 : mu ≤ 1 / 2 := by linarith [mu_le]
    have hwM := clp_le hM (cp G A f)
    have hI0 := wt_integral_nonneg (r := r) hwM
    -- The term of `Λ`.
    have key : (G.load P f - G.load A f : ℝ) * (M / 2 + Λ - cp G A f) ≤
        (G.numPlayers - G.load A f : ℝ) * (∫ t in (clp M (cp G A f))..M, wt r t) +
          mu * cp G A f * G.load A f := by
      have hw0 := cp_nonneg hG A f
      have hR : 0 ≤ mu * cp G A f * G.load A f :=
        mul_nonneg (mul_nonneg mu_pos.le hw0) hx0
      rcases lt_or_ge (cp G A f) M with hc | hc
      · rw [clp_of_mem (by linarith) hc.le] at hI0 ⊢
        have b1 := hΛ2 h hc
        have b2 := hN h hc
        have hr1 := hr0 (cp G A f)
        have b3 : ((G.numPlayers : ℝ) - G.load A f) * (r (cp G A f))⁻¹ ≤ G.load A f := by
          rw [← div_eq_mul_inv]
          exact div_le_of_le_mul₀ hr1 hx0 (by linarith)
        have b4 := mul_le_mul_of_nonneg_left b3 (mul_nonneg mu_pos.le hw0)
        have b5 : 0 ≤ mu * cp G A f * (r (cp G A f))⁻¹ :=
          mul_nonneg (mul_nonneg mu_pos.le hw0) (inv_nonneg.2 hr1)
        calc _ ≤ ((G.load P f : ℝ) - G.load A f) * ((∫ t in (cp G A f)..M, wt r t) +
              mu * cp G A f * (r (cp G A f))⁻¹) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ ((G.numPlayers : ℝ) - G.load A f) * ((∫ t in (cp G A f)..M, wt r t) +
              mu * cp G A f * (r (cp G A f))⁻¹) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ ≤ _ := by linarith
      · have b1 : (G.load P f - G.load A f : ℝ) * (M / 2 + Λ - cp G A f) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have b2 : 0 ≤ ((G.numPlayers : ℝ) - G.load A f) *
            (∫ t in (clp M (cp G A f))..M, wt r t) := mul_nonneg (by linarith) hI0
        linarith
    have hn : ¬ G.load P f < G.load A f := by omega
    unfold cnt wO wU uN oX kap ext rem
    simp only [ite_eq_right hn, ite_eq_left h]
    have hrem : G.load A f * G.slope f ≤
        ((G.load P f : ℝ) - G.load A f) * G.slope f * ((G.load P f : ℝ) - 1) := by
      have h3 : (G.load A f : ℝ) ≤ ((G.load P f : ℝ) - G.load A f) * ((G.load P f : ℝ) - 1) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h3 ha]
    have hxs : 0 ≤ (G.load A f : ℝ) * G.slope f := mul_nonneg hx0 ha
    have k3 := mul_le_mul_of_nonneg_right hmu2 hxs
    rw [hpe] at k1 key ⊢
    linarith

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
