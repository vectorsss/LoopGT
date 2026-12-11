module

public import LoopGT.Domains.AffineCongestion.Claims.KUniformSymmetricUpper1072741752Over793515661
public import Mathlib

/-!
# Solution `k_uniform_symmetric_upper_1072741752_over_793515661`: the value of the baseline

The challenge's `lowerBaseline` is the supremum of `lowerValue α β` over `α, β > 1`. With
`1 - 1/β = δ²` and `α - 1 = 1/δ`, the best `α` for this `β`,

`1 - 1 / lowerValue α β = (3 δ² - 2 δ⁴) / (δ² + 2 δ + 2)`,

so the number `μ = 1 - 1 / lowerBaseline` is the least one with
`2 δ⁴ - (3 - μ) δ² + 2 μ δ + 2 μ ≥ 0` for every `δ ≥ 0`. This file proves the inequality for this
`μ` (`quartic_nonneg`), and for the rational number just above it that gives `cc`, the value of the
solution, so that `lowerBaseline ≤ cc` (`lowerBaseline_le`).
-/

@[expose] public section

namespace LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661

open LoopGT.AffineCongestion.Challenges.KUniformSymmetric

/-- The value of the solution. -/
noncomputable def cc : ℝ := 1072741752 / 793515661

/-- The quartic at `1 - 1 / cc`: at its minimum, `δ ≈ 0.775`, it is about `6 * 10⁻¹⁹`. -/
theorem quartic_cc {δ : ℝ} (h : 0 ≤ δ) :
    0 ≤ 2 * δ ^ 4 - (3 - 279226091 / 1072741752) * δ ^ 2 +
      2 * (279226091 / 1072741752) * δ + 2 * (279226091 / 1072741752) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 279226091 / 1072741752 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 7752336055242978527212 / 10000000000000000000000 := ⟨_, rfl⟩
  rw [← hm]
  have key : 2 * δ ^ 4 - (3 - m) * δ ^ 2 + 2 * m * δ + 2 * m =
      2 * ((δ - p) ^ 2 * (δ ^ 2 + 2 * p * δ + (3 * p ^ 2 - (3 - m) / 2))) +
        ((8 * p ^ 3 - 2 * (3 - m) * p + 2 * m) * δ +
          (2 * m - 6 * p ^ 4 + (3 - m) * p ^ 2)) := by ring
  rw [key]
  have e1 : (0 : ℝ) ≤ 8 * p ^ 3 - 2 * (3 - m) * p + 2 * m := by rw [hp, hm]; norm_num
  have e0 : (0 : ℝ) ≤ 2 * m - 6 * p ^ 4 + (3 - m) * p ^ 2 := by rw [hp, hm]; norm_num
  have e2 : (0 : ℝ) ≤ 3 * p ^ 2 - (3 - m) / 2 := by rw [hp, hm]; norm_num
  have hp0 : 0 ≤ p := by rw [hp]; norm_num
  positivity

/-- Every ratio of the family of the baseline is at most `cc`. -/
theorem lowerValue_le {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) : lowerValue α β ≤ cc := by
  have hx : 0 < α - 1 := sub_pos.2 hα
  have hb : 0 < β := by linarith
  have hu1 : 1 / β < 1 := by rw [div_lt_one hb]; exact hβ
  have hu0 : 0 < 1 / β := by positivity
  have hy : (α - 1) * (1 / (α - 1)) = 1 := by field_simp
  have hy0 : 0 < 1 / (α - 1) := by positivity
  have hsq : 2 / β ^ 2 = 2 * (1 / β) ^ 2 := by ring
  unfold lowerValue
  rw [hsq]
  generalize 1 / β = u at *
  generalize 1 / (α - 1) = y at *
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ 1 - u = δ ^ 2 :=
    ⟨Real.sqrt (1 - u), Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  obtain rfl : u = 1 - δ ^ 2 := by linarith
  have hD : 0 < 2 * (1 - δ ^ 2) ^ 2 + 1 - (1 - δ ^ 2) + y + α * (1 - (1 - δ ^ 2)) := by
    have : 0 ≤ α * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - δ ^ 2), sq_nonneg δ]
  rw [div_le_iff₀ hD]
  -- `y + (α - 1) δ² ≥ 2 δ`
  have hs : 2 * δ ≤ y + (α - 1) * δ ^ 2 := by
    have h1 : 0 ≤ (α - 1) * (δ - y) ^ 2 := by positivity
    have e : (α - 1) * (δ - y) ^ 2 =
        (α - 1) * δ ^ 2 - 2 * δ * ((α - 1) * y) + y * ((α - 1) * y) := by ring
    rw [e, hy] at h1
    linarith
  have hq := quartic_cc hδ0
  unfold cc
  nlinarith

theorem lowerValue_bddAbove :
    BddAbove (Set.range fun p : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2} => lowerValue p.1.1 p.1.2) :=
  ⟨cc, by
    rintro _ ⟨p, rfl⟩
    exact lowerValue_le p.2.1 p.2.2⟩

theorem le_lowerBaseline {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    lowerValue α β ≤ lowerBaseline :=
  le_ciSup lowerValue_bddAbove (⟨(α, β), hα, hβ⟩ : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2})

theorem lowerBaseline_le : lowerBaseline ≤ cc := by
  have : Nonempty {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2} := ⟨⟨(2, 2), by norm_num⟩⟩
  exact ciSup_le fun p => lowerValue_le p.2.1 p.2.2

theorem lowerBaseline_ge : (415 / 307 : ℝ) ≤ lowerBaseline := by
  have h : lowerValue (7 / 3) (5 / 2) = 415 / 307 := by
    unfold lowerValue
    norm_num
  rw [← h]
  exact le_lowerBaseline (by norm_num) (by norm_num)

theorem lowerBaseline_pos : 0 < lowerBaseline :=
  lt_of_lt_of_le (by norm_num) lowerBaseline_ge

/-- The share `μ = 1 - 1 / lowerBaseline` of the cost of the equilibrium that the credits hand
out. -/
noncomputable def mu : ℝ := 1 - 1 / lowerBaseline

theorem mu_mul : (1 - mu) * lowerBaseline = 1 := by
  have := lowerBaseline_pos.ne'
  unfold mu
  field_simp
  ring

theorem mu_ge : 108 / 415 ≤ mu := by
  have h : 1 / lowerBaseline ≤ 307 / 415 := by
    rw [div_le_iff₀ lowerBaseline_pos]
    linarith [lowerBaseline_ge]
  unfold mu
  linarith

theorem mu_le : mu ≤ 2 / 7 := by
  have h : 5 / 7 ≤ 1 / lowerBaseline := by
    rw [le_div_iff₀ lowerBaseline_pos]
    have := lowerBaseline_le
    unfold cc at this
    linarith
  unfold mu
  linarith

theorem mu_pos : 0 < mu := lt_of_lt_of_le (by norm_num) mu_ge

/-- The tight inequality, at the exact value of `μ`: for `0 < δ < 1` it says that the ratio of the
published family at `α = 1 + 1/δ`, `β = 1/(1 - δ²)` is at most `lowerBaseline`. -/
theorem quartic_nonneg {δ : ℝ} (h : 0 ≤ δ) :
    0 ≤ 2 * δ ^ 4 - (3 - mu) * δ ^ 2 + 2 * mu * δ + 2 * mu := by
  have hm := mu_ge
  rcases eq_or_lt_of_le h with rfl | h0
  · norm_num
    linarith
  rcases lt_or_ge δ 1 with h1 | h1
  · have hv : 0 < 1 - δ ^ 2 := by nlinarith
    have hα : 1 < 1 + 1 / δ := by
      have : 0 < 1 / δ := by positivity
      linarith
    have hβ : 1 < 1 / (1 - δ ^ 2) := by
      rw [lt_div_iff₀ hv]
      nlinarith
    have hD : 0 < 2 + 2 * δ - 2 * δ ^ 2 + 2 * δ ^ 4 := by nlinarith [sq_nonneg (δ ^ 2)]
    have e : lowerValue (1 + 1 / δ) (1 / (1 - δ ^ 2)) =
        (δ ^ 2 + 2 * δ + 2) / (2 + 2 * δ - 2 * δ ^ 2 + 2 * δ ^ 4) := by
      have hδ := h0.ne'
      have hv' := hv.ne'
      unfold lowerValue
      congr 1
      · field_simp
        ring
      · field_simp
        ring
    have hL := le_lowerBaseline hα hβ
    rw [e, div_le_iff₀ hD] at hL
    have hm1 : 0 ≤ 1 - mu := by linarith [mu_le]
    have k := mul_le_mul_of_nonneg_left hL hm1
    rw [← mul_assoc, mu_mul] at k
    linarith
  · have k1 : 0 ≤ (2 * δ ^ 2 - 1) * (δ ^ 2 - 1) := mul_nonneg (by nlinarith) (by nlinarith)
    have k2 : 108 / 415 * 5 ≤ mu * (δ ^ 2 + 2 * δ + 2) :=
      mul_le_mul hm (by nlinarith) (by norm_num) mu_pos.le
    nlinarith

end LoopGT.AffineCongestion.KUniformSymmetricUpper1072741752Over793515661
