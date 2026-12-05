module

public import LoopGT.Domains.PollutionShapley.Setup
public import LoopGT.Domains.PollutionShapley.Lemmas.Integral

/-!
# Domain `pollution_shapley`: the cost of a coalition

The cost of a coalition `K` of `k` players separates into one pointwise problem per instant:
`∫_t^∞ e^{-ρ(τ-t)} π S(τ) dτ = π S / (ρ + δ) + π / (ρ + δ) ∫_t^∞ e^{-ρ(τ-t)} Σ_j e_j(τ) dτ`
(Fubini), so that the cost of `K` is
`∫_t^∞ e^{-ρ(τ-t)} [Σ_{i ∈ K} C_i(e_i(τ)) + a_k Σ_j e_j(τ)] dτ + a_k S`, `a_k = k π / (ρ + δ)`.
Each member's flow `C_i(x) + a_k x` is least on `[0, ē_i]` at `max 0 (ē_i - a_k / γ)`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

namespace Game

variable (G : Game)

/-- The marginal damage `a_k = k π / (ρ + δ)` that a coalition of `k` players weighs against
each unit of emission. -/
noncomputable def margDamage (k : ℕ) : ℝ :=
  (k : ℝ) * G.damageCoeff / (G.discountRate + G.absorptionRate)

/-- The flow cost of the coalition `K` at emissions `x`, after the exchange of integrals:
`Σ_{i ∈ K} C_i(x_i) + a_k Σ_j x_j`. -/
noncomputable def flowCost (K : Finset (Fin G.numPlayers)) (x : Fin G.numPlayers → ℝ) : ℝ :=
  ∑ i ∈ K, G.emissionCost i (x i) + G.margDamage K.card * ∑ j, x j

/-- The least emission of player `i` in a coalition of `k` players:
`max 0 (ē_i - a_k / γ)`, the projection of the first-order condition onto `[0, ē_i]`. -/
noncomputable def optEmission (k : ℕ) (i : Fin G.numPlayers) : ℝ :=
  max 0 (G.maxEmission i - G.margDamage k / G.costCoeff)

/-- The members of `K` emit `optEmission`, the others emit `eN`. -/
noncomputable def bestEmissions (K : Finset (Fin G.numPlayers)) (eN : Fin G.numPlayers → ℝ) :
    Fin G.numPlayers → ℝ :=
  fun j => if j ∈ K then G.optEmission K.card j else eN j

variable {G}

theorem margDamage_nonneg (hG : G.Valid) (k : ℕ) : 0 ≤ G.margDamage k := by
  have := hG.damageCoeff_pos; have := hG.discountRate_pos; have := hG.absorptionRate_pos
  unfold margDamage; positivity

theorem optEmission_nonneg (k : ℕ) (i : Fin G.numPlayers) : 0 ≤ G.optEmission k i :=
  le_max_left _ _

theorem optEmission_le (hG : G.Valid) (k : ℕ) (i : Fin G.numPlayers) :
    G.optEmission k i ≤ G.maxEmission i := by
  have := margDamage_nonneg hG k; have := hG.costCoeff_pos
  have := hG.maxEmission_nonneg i
  unfold optEmission
  exact max_le this (by have : 0 ≤ G.margDamage k / G.costCoeff := by positivity
                        linarith)

/-- Every emission path of an admissible profile is bounded by `Σ_j ē_j`. -/
theorem abs_le_of_admissible (hG : G.Valid) {e : G.Emissions} (he : G.Admissible e)
    (i : Fin G.numPlayers) (τ : ℝ) : |e i τ| ≤ ∑ j, G.maxEmission j := by
  rw [abs_of_nonneg ((he i).2 τ).1]
  exact ((he i).2 τ).2.trans
    (Finset.single_le_sum (fun j _ => hG.maxEmission_nonneg j) (Finset.mem_univ i))

/-- The cost formula: for a profile of measurable bounded paths, the discounted flow cost is
integrable on `(t, ∞)`, and the cost of `K` in `Γ(S, t)` is
`∫_t^∞ e^{-ρ(τ-t)} flowCost K e(τ) dτ + a_k S`. -/
theorem coalitionCost_eq (hG : G.Valid) {e : G.Emissions} (hm : ∀ i, Measurable (e i)) {B : ℝ}
    (hB : ∀ i τ, |e i τ| ≤ B) (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    IntegrableOn (fun τ => exp (-(G.discountRate * (τ - t))) * G.flowCost K (fun j => e j τ))
        (Ioi t) ∧
      G.coalitionCost K e S t =
        (∫ τ in Ioi t, exp (-(G.discountRate * (τ - t))) * G.flowCost K (fun j => e j τ)) +
          G.margDamage K.card * S := by
  unfold coalitionCost
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  set ρ := G.discountRate
  set δ := G.absorptionRate
  set E : ℝ → ℝ := fun s => ∑ j, e j s with hE
  have hEm : Measurable E := Finset.measurable_sum _ (fun j _ => hm j)
  have hEb : ∀ s, |E s| ≤ G.numPlayers * B := fun s => by
    calc |E s| ≤ ∑ j, |e j s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin G.numPlayers, B := Finset.sum_le_sum (fun j _ => hB j s)
      _ = G.numPlayers * B := by simp
  set Cf : ℝ → ℝ := fun τ => ∑ i ∈ K, G.emissionCost i (e i τ) with hCf
  have hCm : Measurable Cf := Finset.measurable_sum _ (fun i _ => by
    unfold emissionCost
    exact (((hm i).sub_const _).pow_const 2).const_mul _)
  have hCb : ∀ τ, |Cf τ| ≤ ∑ i ∈ K, G.costCoeff / 2 * (B + |G.maxEmission i|) ^ 2 := fun τ => by
    calc |Cf τ| ≤ ∑ i ∈ K, |G.emissionCost i (e i τ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        have hγ := hG.costCoeff_pos
        unfold emissionCost
        rw [abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sq_le_sq.mpr
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i τ)
        rw [abs_of_nonneg (by positivity : 0 ≤ B + |G.maxEmission i|)]
        exact (abs_sub _ _).trans (by linarith [hB i τ]))
  obtain ⟨hconv_int, hconv_eq⟩ := integral_exp_mul_convolution hρ hδ hEm hEb t
  have hexpE := integrableOn_exp_decay_mul hρ t hEm.aestronglyMeasurable hEb
  have hexpC := integrableOn_exp_decay_mul hρ t hCm.aestronglyMeasurable hCb
  have hexpS := integrableOn_exp_decay (add_pos hρ hδ) t
  have hflow : ∀ τ, exp (-(ρ * (τ - t))) * G.flowCost K (fun j => e j τ) =
      exp (-(ρ * (τ - t))) * Cf τ + G.margDamage K.card * (exp (-(ρ * (τ - t))) * E τ) := by
    intro τ; simp only [flowCost, hCf, hE]; ring
  have hint : (fun τ => exp (-(ρ * (τ - t))) * G.flowCost K (fun j => e j τ)) =
      fun τ => exp (-(ρ * (τ - t))) * Cf τ +
        G.margDamage K.card * (exp (-(ρ * (τ - t))) * E τ) := funext hflow
  refine ⟨?_, ?_⟩
  · rw [hint]; exact hexpC.add (hexpE.const_mul _)
  have hcost : ∀ τ, exp (-(ρ * (τ - t))) *
      ∑ i ∈ K, (G.emissionCost i (e i τ) + G.damageCost (G.stock e S t τ)) =
      exp (-(ρ * (τ - t))) * Cf τ +
        ((K.card : ℝ) * G.damageCoeff * S) * exp (-((ρ + δ) * (τ - t))) +
        ((K.card : ℝ) * G.damageCoeff) *
          (exp (-(ρ * (τ - t))) * ∫ s in t..τ, exp (-(δ * (τ - s))) * E s) := by
    intro τ
    have hexp : exp (-((ρ + δ) * (τ - t))) = exp (-(ρ * (τ - t))) * exp (-(δ * (τ - t))) := by
      rw [← exp_add]; ring_nf
    simp only [stock, damageCost, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hCf,
      hE, hexp]
    ring
  simp_rw [hcost, hflow]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_add,
    integral_const_mul, integral_exp_decay (by linarith), hconv_eq]
  · rw [show G.margDamage K.card = K.card * G.damageCoeff / (ρ + δ) from rfl]
    generalize (∫ τ in Ioi t, exp (-(ρ * (τ - t))) * Cf τ) = I1
    generalize (∫ s in Ioi t, exp (-(ρ * (s - t))) * E s) = I2
    have : ρ + δ ≠ 0 := by linarith
    field_simp
    ring
  all_goals first
    | exact hexpC
    | exact hexpS.const_mul _
    | exact hexpE.const_mul _
    | exact hconv_int.const_mul _
    | exact hexpC.add (hexpS.const_mul _)

/-- The cost of `K` under constant emissions `c`: `flowCost K c / ρ + a_k S`. -/
theorem coalitionCost_const (hG : G.Valid) (c : Fin G.numPlayers → ℝ)
    (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    G.coalitionCost K (G.constEmissions c) S t = G.flowCost K c / G.discountRate +
      G.margDamage K.card * S := by
  have hb : ∀ i τ, |G.constEmissions c i τ| ≤ ∑ j, |c j| := fun i _ =>
    Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h := (coalitionCost_eq hG (e := G.constEmissions c) (fun i => measurable_const) hb K S t).2
  rw [h]
  congr 1
  simp only [constEmissions]
  rw [integral_mul_const, integral_exp_decay hG.discountRate_pos]
  ring

/-- The pointwise problem: for `a ≥ 0` and `x ≥ 0`, with `x̂ = max 0 (ē_i - a / γ)`,
`C_i(x) + a x ≥ C_i(x̂) + a x̂ + γ/2 (x - x̂)^2`. -/
theorem emissionCost_add_ge (hG : G.Valid) {a : ℝ} (i : Fin G.numPlayers) {x : ℝ}
    (hx : 0 ≤ x) :
    G.emissionCost i (max 0 (G.maxEmission i - a / G.costCoeff)) +
        a * max 0 (G.maxEmission i - a / G.costCoeff) +
      G.costCoeff / 2 * (x - max 0 (G.maxEmission i - a / G.costCoeff)) ^ 2 ≤
        G.emissionCost i x + a * x := by
  have hγ := hG.costCoeff_pos
  unfold emissionCost
  rcases le_total 0 (G.maxEmission i - a / G.costCoeff) with h | h
  · rw [max_eq_right h]
    have ha' : a = G.costCoeff * (G.maxEmission i - (G.maxEmission i - a / G.costCoeff)) := by
      field_simp; ring
    set y := G.maxEmission i - a / G.costCoeff
    rw [ha']
    nlinarith [sq_nonneg (x - y)]
  · rw [max_eq_left h]
    have hlt : G.costCoeff * G.maxEmission i ≤ a := by
      have := (sub_nonpos.mp h)
      rwa [le_div_iff₀ hγ, mul_comm] at this
    nlinarith [mul_nonneg hx hx, mul_nonneg hx (sub_nonneg.mpr hlt)]

/-- The flow cost of `K` at emissions `x` that agree with `eN` outside `K` and are nonnegative
in `K` is at least that at `bestEmissions K eN`, plus `γ/2 Σ_{i ∈ K} (x_i - x̂_i)^2`. -/
theorem flowCost_ge (hG : G.Valid) (K : Finset (Fin G.numPlayers)) (eN : Fin G.numPlayers → ℝ)
    {x : Fin G.numPlayers → ℝ} (hx : ∀ i ∈ K, 0 ≤ x i) (hout : ∀ j ∉ K, x j = eN j) :
    G.flowCost K (G.bestEmissions K eN) +
        ∑ i ∈ K, G.costCoeff / 2 * (x i - G.optEmission K.card i) ^ 2 ≤
      G.flowCost K x := by
  have hsplit : ∀ y : Fin G.numPlayers → ℝ, G.flowCost K y =
      ∑ i ∈ K, (G.emissionCost i (y i) + G.margDamage K.card * y i) +
        G.margDamage K.card * ∑ j ∈ Kᶜ, y j := by
    intro y
    unfold flowCost
    rw [← Finset.sum_add_sum_compl K y, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, hsplit]
  have hcompl : ∑ j ∈ Kᶜ, G.bestEmissions K eN j = ∑ j ∈ Kᶜ, x j :=
    Finset.sum_congr rfl (fun j hj => by
      have hj' : j ∉ K := Finset.mem_compl.mp hj
      simp [bestEmissions, hj', hout j hj'])
  have hK : ∀ i ∈ K, G.emissionCost i (G.bestEmissions K eN i) +
      G.margDamage K.card * G.bestEmissions K eN i +
        G.costCoeff / 2 * (x i - G.optEmission K.card i) ^ 2 ≤
      G.emissionCost i (x i) + G.margDamage K.card * x i := by
    intro i hi
    simp only [bestEmissions, hi, ite_true, optEmission]
    exact emissionCost_add_ge hG i (hx i hi)
  rw [hcompl]
  have := Finset.sum_le_sum hK
  rw [Finset.sum_add_distrib] at this
  linarith

end Game

end LoopGT.PollutionShapley
