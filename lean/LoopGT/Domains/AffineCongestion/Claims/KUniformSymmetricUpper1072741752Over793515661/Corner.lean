module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661.Value

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: the corner inequalities

The bound is `lowerBaseline = 1 / (1 - μ)` (`Value.lean`), and `K = 121/200` is the second constant
of the proof. Of `μ` the lemmas here use `108/415 ≤ μ` and `quartic_nonneg` alone.

The credit of an overloaded facility with `D = (x - y) / x` is bounded below by `a z + β u - γ s`,
which is linear in the lengths `z`, `u`, `s`; `combine` reduces its sign to three inequalities
between the coefficients, one for each corner of the range of the lengths. The lemmas `corner_*`
prove these three inequalities for the coefficients that occur. The tight one is `quartic_nonneg`,
at `D = δ²` with `δ ≈ 0.775`.

`κ` bounds the relative step `(c⁺ - c̄) / c̄` of a facility: `Kind D κ` lists the three cases,
`D = 1`, a load of two with `D = 1/2`, and a load of at least three.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

/-- The second constant of the proof, a cap on `c r`. -/
noncomputable def kK : ℝ := 121 / 200

theorem kK_pos : 0 < kK := by unfold kK; norm_num

/-- The three kinds of overloaded facilities. -/
def Kind (D κ : ℝ) : Prop :=
  (D = 1 ∧ κ = 1) ∨ (D = 1 / 2 ∧ κ = 1 / 2) ∨ (0 ≤ D ∧ D ≤ 1 ∧ κ = 1 / 3)

theorem mu_sq_ge : (108 / 415) ^ 2 ≤ mu ^ 2 := pow_le_pow_left₀ (by norm_num) mu_ge 2

/-- A linear form in the lengths is nonnegative if it is at the corners: `κ` bounds `s / z`, and
`u` runs up to `z - M / 2`. -/
theorem combine {a β γ κ M z u s : ℝ} (hκ : 0 < κ) (hγ : 0 ≤ γ)
    (h1 : 0 ≤ a - γ * κ) (h3 : 0 ≤ 2 * (a - γ * κ) + β * (1 - κ)) (h5 : 0 ≤ 2 * a + β)
    (hu0 : 0 ≤ u) (hu : u ≤ z - M / 2) (hzM : z ≤ M) (hs1 : s ≤ κ * z) (hs2 : s ≤ M - z) :
    0 ≤ a * z + β * u - γ * s := by
  have hz : 0 ≤ z := by linarith
  have hγκ := mul_le_mul_of_nonneg_left hs1 hγ
  have hγM := mul_le_mul_of_nonneg_left hs2 hγ
  rcases le_or_gt 0 β with hβ | hβ
  · nlinarith [mul_nonneg h1 hz, mul_nonneg hβ hu0]
  · have hβu := mul_le_mul_of_nonpos_left hu hβ.le
    rcases le_total (z * (1 + κ)) M with h | h
    · -- `u ≤ z (1 - κ) / 2`
      have : β * (z * (1 - κ) / 2) ≤ β * (z - M / 2) :=
        mul_le_mul_of_nonpos_left (by linarith) hβ.le
      nlinarith [mul_nonneg h3 hz]
    · have k1 := mul_nonneg (sub_nonneg.2 h) h5
      have k2 := mul_nonneg (sub_nonneg.2 hzM) h3
      have k3 : 0 ≤ κ * (a * z + β * (z - M / 2) - γ * (M - z)) := by nlinarith
      have := nonneg_of_mul_nonneg_right k3 hκ
      linarith

variable {D κ ρ : ℝ}

theorem Kind.bounds (h : Kind D κ) : 0 ≤ D ∧ D ≤ 1 ∧ 0 < κ ∧ κ ≤ 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, h1, rfl⟩
  · norm_num
  · norm_num
  · exact ⟨h0, h1, by norm_num, by norm_num⟩

/-- First corner, while the weight is `μ`. -/
theorem corner_one (h : Kind D κ) (hρ : mu ≤ kK * ρ) :
    0 ≤ mu - D + D ^ 2 + D * mu * ρ - (1 - D) * mu * κ := by
  have hρ' : mu / kK ≤ ρ := by rw [div_le_iff₀ kK_pos]; linarith
  have hb := h.bounds
  have : D * mu * (mu / kK) ≤ D * mu * ρ :=
    mul_le_mul_of_nonneg_left hρ' (mul_nonneg hb.1 mu_pos.le)
  refine le_trans ?_ (sub_le_sub_right (add_le_add_right this _) _)
  have hm := mu_ge
  have hs := mu_sq_ge
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, h1, rfl⟩
  · unfold kK
    nlinarith
  · unfold kK
    nlinarith
  · have k1 := mul_le_mul_of_nonneg_left hs h0
    have k2 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 2 / 3 + D / 3)
    unfold kK
    nlinarith [sq_nonneg (D - 401 / 1000)]

/-- First corner, while the weight is `K / r`. -/
theorem corner_one' (h : Kind D κ) (hρ0 : 0 ≤ ρ) (hρ : kK * ρ ≤ mu) :
    0 ≤ mu - D + D ^ 2 + D * mu * ρ - (1 - D) * (kK * ρ) * κ := by
  have hρ' : 0 ≤ mu / kK - ρ := by rw [sub_nonneg, le_div_iff₀ kK_pos]; linarith
  have e0 : 0 ≤ mu - D + D ^ 2 := by nlinarith [sq_nonneg (D - 1 / 2), mu_ge]
  have e1 := corner_one h (ρ := mu / kK) (by rw [mul_div_cancel₀ _ kK_pos.ne'])
  have hk : (0 : ℝ) < mu / kK := div_pos mu_pos kK_pos
  have k := add_nonneg (mul_nonneg hρ' e0) (mul_nonneg hρ0 e1)
  have e2 : (mu / kK - ρ) * (mu - D + D ^ 2) +
      ρ * (mu - D + D ^ 2 + D * mu * (mu / kK) - (1 - D) * mu * κ) =
      mu / kK * (mu - D + D ^ 2 + D * mu * ρ - (1 - D) * (kK * ρ) * κ) := by
    have := kK_pos.ne'
    field_simp
    ring
  rw [e2] at k
  exact nonneg_of_mul_nonneg_right k hk

/-- The other two corners, while the weight is `μ` and `μ (D + r) ≤ K`. -/
theorem corner_a (h : Kind D κ) {R : ℝ} (hR : 0 < R) (hRρ : R * ρ = 1) (hρ : mu ≤ kK * ρ) :
    0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ - (1 - D) * mu * κ) +
        (-(D * (1 - mu)) + mu * R - D * mu * ρ) * (1 - κ) ∧
      0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ) + (-(D * (1 - mu)) + mu * R - D * mu * ρ) := by
  have hb := h.bounds
  have hρ0 : 0 < ρ := by
    by_contra hn
    nlinarith [mul_nonneg hR.le (sub_nonneg.2 (not_lt.1 hn))]
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ D = δ ^ 2 :=
    ⟨Real.sqrt D, Real.sqrt_nonneg _, (Real.sq_sqrt hb.1).symm⟩
  have hm := mu_pos
  -- `D ρ + R ≥ 2 δ` and `2 D ρ + R ≥ 14/5 δ`
  have a1 : 2 * δ ≤ D * ρ + R := by
    have : 0 ≤ ρ * (δ - R) ^ 2 := by positivity
    have e : ρ * (δ - R) ^ 2 = D * ρ - 2 * δ * (R * ρ) + R * (R * ρ) := by rw [hδ]; ring
    rw [e, hRρ] at this
    linarith
  have a2 : 14 / 5 * δ ≤ 2 * (D * ρ) + R := by
    have : 0 ≤ ρ * (2 * δ ^ 2 - 14 / 5 * δ * R + R ^ 2) :=
      mul_nonneg hρ0.le (by nlinarith [sq_nonneg (R - 7 / 5 * δ), sq_nonneg δ])
    have e : ρ * (2 * δ ^ 2 - 14 / 5 * δ * R + R ^ 2) =
        2 * (D * ρ) - 14 / 5 * δ * (R * ρ) + R * (R * ρ) := by rw [hδ]; ring
    rw [e, hRρ] at this
    linarith
  have b1 := mul_le_mul_of_nonneg_left a1 hm.le
  have b2 := mul_le_mul_of_nonneg_left a2 hm.le
  have h5 : 0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ) +
      (-(D * (1 - mu)) + mu * R - D * mu * ρ) := by
    have q := quartic_nonneg hδ0
    have e : D ^ 2 = δ ^ 4 := by rw [hδ]; ring
    rw [e]
    have : (3 - mu) * δ ^ 2 = (3 - mu) * D := by rw [hδ]
    nlinarith
  refine ⟨?_, h5⟩
  have h1 := corner_one h hρ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, h1', rfl⟩
  · linarith
  · -- `D = 1/2`
    have : 6 / 5 ≤ 3 / 4 * ρ + 1 / 2 * R := by
      have : 0 ≤ ρ * ((R - 6 / 5) ^ 2) := by positivity
      have e : ρ * (R - 6 / 5) ^ 2 = R * (R * ρ) - 12 / 5 * (R * ρ) + 36 / 25 * ρ := by ring
      rw [e, hRρ] at this
      linarith
    have := mul_le_mul_of_nonneg_left this hm.le
    nlinarith [mu_ge]
  · have e : D ^ 2 = δ ^ 4 := by rw [hδ]; ring
    have q : 0 ≤ 2 * mu + 14 / 5 * mu * δ - (4 - 2 * mu) * δ ^ 2 + 3 * δ ^ 4 := by
      have k := mul_le_mul_of_nonneg_right mu_ge
        (by positivity : 0 ≤ 2 + 14 / 5 * δ + 2 * δ ^ 2)
      nlinarith [sq_nonneg (δ ^ 2 - 1 / 2), sq_nonneg (δ - 7 / 10)]
    rw [← e, ← hδ] at q
    nlinarith

/-- The other two corners, while the weight is `μ` and `μ (D + r) ≥ K`. -/
theorem corner_b (h : Kind D κ) (hρ : mu ≤ kK * ρ) :
    0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ - (1 - D) * mu * κ) +
        (kK - D - D * mu * ρ) * (1 - κ) ∧
      0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ) + (kK - D - D * mu * ρ) := by
  have hb := h.bounds
  have hρ' : mu / kK ≤ ρ := by rw [div_le_iff₀ kK_pos]; linarith
  have hk : D * (mu * (mu / kK)) ≤ D * (mu * ρ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ' mu_pos.le) hb.1
  have hk0 : 0 ≤ D * (mu * (mu / kK)) :=
    mul_nonneg hb.1 (mul_nonneg mu_pos.le (div_pos mu_pos kK_pos).le)
  have h5 : 0 ≤ 2 * (mu - D + D ^ 2) + (kK - D) := by
    unfold kK; nlinarith [sq_nonneg (D - 3 / 4), mu_ge]
  refine ⟨?_, by linarith⟩
  have h1 := corner_one h hρ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, h1', rfl⟩
  · linarith
  · have e : 0 ≤ 3 / 2 * mu - 3 / 4 + kK / 2 + 3 / 4 * (mu * (mu / kK)) := by
      have := mu_sq_ge
      unfold kK
      nlinarith [mu_ge]
    linarith
  · have : 0 ≤ 2 * (mu - D + D ^ 2) - 2 / 3 * (1 - D) * mu + 2 / 3 * (kK - D) +
        4 / 3 * (D * (mu * (mu / kK))) := by
      have k1 := mul_le_mul_of_nonneg_left mu_sq_ge h0
      have k2 := mul_le_mul_of_nonneg_left mu_ge (by linarith : 0 ≤ 4 / 3 + 2 / 3 * D)
      unfold kK
      nlinarith [sq_nonneg (D - 59 / 100)]
    linarith

/-- The other two corners, while the weight is `K / r`. -/
theorem corner_c (h : Kind D κ) (hρ0 : 0 ≤ ρ) (hρ : kK * ρ ≤ mu) :
    0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ - (1 - D) * (kK * ρ) * κ) +
        (kK - D - D * mu * ρ) * (1 - κ) ∧
      0 ≤ 2 * (mu - D + D ^ 2 + D * mu * ρ) + (kK - D - D * mu * ρ) := by
  have hb := h.bounds
  have hk0 : 0 ≤ D * (mu * ρ) := mul_nonneg hb.1 (mul_nonneg mu_pos.le hρ0)
  have h5 : 0 ≤ 2 * (mu - D + D ^ 2) + (kK - D) := by
    unfold kK; nlinarith [sq_nonneg (D - 3 / 4), mu_ge]
  refine ⟨?_, by linarith⟩
  have h1 := corner_one' h hρ0 hρ
  have hρ' : 0 ≤ mu / kK - ρ := by rw [sub_nonneg, le_div_iff₀ kK_pos]; linarith
  -- The form is linear in `ρ`, and nonnegative at both ends.
  have e1 := (corner_b h (ρ := mu / kK) (by rw [mul_div_cancel₀ _ kK_pos.ne'])).1
  have e0 : 0 ≤ 2 * (mu - D + D ^ 2) + (kK - D) * (1 - κ) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, h1', rfl⟩
    · unfold kK; linarith [mu_ge]
    · unfold kK; linarith [mu_ge]
    · unfold kK; nlinarith [sq_nonneg (D - 2 / 3), mu_ge]
  have hk : (0 : ℝ) < mu / kK := div_pos mu_pos kK_pos
  have k := add_nonneg (mul_nonneg hρ' e0) (mul_nonneg hρ0 e1)
  refine nonneg_of_mul_nonneg_right (le_of_le_of_eq k ?_) hk
  have := kK_pos.ne'
  field_simp
  ring

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
