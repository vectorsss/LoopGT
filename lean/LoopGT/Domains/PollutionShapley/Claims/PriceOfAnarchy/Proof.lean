module

public import LoopGT.Domains.PollutionShapley.Claims.PriceOfAnarchy
public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-!
# Claim `price_of_anarchy`: proof

Agent-editable. `priceOfAnarchy` proves `Stmt_priceOfAnarchy`. Helper lemmas go here or in other files of
this folder, in the claim's namespace. The domain's module does not depend on this file:
`python -m loopgt audit pollution_shapley` builds it on its own.

The proof. The constant feedback Nash equilibrium is unique, `e_i^N = max 0 (ē_i - a)` with
`a = π / (γ (ρ + δ))`, and the grand coalition emits `max 0 (ē_i - n a)`. By the cost formula
for constant emissions, both sides are a sum of one flow term per player, divided by `ρ`, plus
the same stock term `n π S / (ρ + δ) ≥ 0`: `Σ_i F_i(S, t) = Σ_i N_i / ρ + a_n S` and
`F(I, S, t) = Σ_i D_i / ρ + a_n S`, with
`N_i = γ/2 (e_i^N - ē_i)^2 + a_n e_i^N` and `D_i = γ/2 (e_i^I - ē_i)^2 + a_n e_i^I`. The bound
then follows from `(2n - 1) N_i ≤ n² D_i` for every player (`flow_le_aux`), proved in the three
cases `ē_i ≤ a`, `a ≤ ē_i ≤ n a` and `ē_i ≥ n a` by explicit sums of squares, and from
`n² / (2n - 1) ≥ 1` for the stock term. Under `InteriorEmissions` only the third case occurs,
and there `n² N_i ≤ (2n² - 2n + 1) D_i` (`flow_le_interior_aux`).

The bounds are attained in the games with `ρ = δ = γ = 1`, `π = 2` (so `a = 1`), `S^0 = 0` and
`ē_i = 2 - 1/n`, respectively `ē_i = n`, for every `i`, where every player's flow terms are
in the ratio of the bound. The same games show the strict gap for `n ≥ 2` and, since
`n² / (2n - 1) ≥ n / 2`, that the price of anarchy is unbounded.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.PriceOfAnarchy

open Finset
open LoopGT.PollutionShapley.Game

variable {G : Game}

/-- The flow term of player `i` in the total cost of the players at the Nash equilibrium:
`γ/2 (e_i^N - ē_i)^2 + a_n e_i^N`. -/
def nashFlow (G : Game) (i : Fin G.numPlayers) : ℝ :=
  G.emissionCost i (G.optEmission 1 i) + G.margDamage G.numPlayers * G.optEmission 1 i

/-- The flow term of player `i` in the cost of the grand coalition:
`γ/2 (e_i^I - ē_i)^2 + a_n e_i^I`. -/
def coopFlow (G : Game) (i : Fin G.numPlayers) : ℝ :=
  G.emissionCost i (G.optEmission G.numPlayers i) +
    G.margDamage G.numPlayers * G.optEmission G.numPlayers i

theorem margDamage_eq_mul (k : ℕ) : G.margDamage k = k * G.margDamage 1 := by
  simp only [margDamage, Nat.cast_one]; ring

theorem nashTotalCost_eq (hG : G.Valid) (S t : ℝ) :
    nashTotalCost G G.nashEmissions S t =
      (∑ i, nashFlow G i) / G.discountRate + G.margDamage G.numPlayers * S := by
  unfold nashTotalCost nashCost playerCost
  simp only [coalitionCost_const hG, card_singleton]
  have h1 : ∀ i, G.flowCost {i} G.nashEmissions =
      G.emissionCost i (G.optEmission 1 i) + G.margDamage 1 * ∑ j, G.optEmission 1 j := by
    intro i
    simp [flowCost, nashEmissions]
  simp only [h1, nashFlow, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  rw [margDamage_eq_mul G.numPlayers]
  ring

theorem coalitionValue_univ (hG : G.Valid) (S t : ℝ) :
    G.coalitionValue univ G.nashEmissions S t =
      (∑ i, coopFlow G i) / G.discountRate + G.margDamage G.numPlayers * S := by
  rw [coalitionValue_eq hG univ (fun j _ => nashEmissions_bounds hG j)]
  simp [flowCost, bestEmissions, coopFlow, sum_add_distrib, mul_sum]

theorem total_le (hG : G.Valid) {k : ℝ} (hk : 1 ≤ k) (h : ∀ i, nashFlow G i ≤ k * coopFlow G i)
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) :
    nashTotalCost G G.nashEmissions S t ≤ k * G.coalitionValue univ G.nashEmissions S t := by
  rw [nashTotalCost_eq hG, coalitionValue_univ hG]
  have hsum : ∑ i, nashFlow G i ≤ k * ∑ i, coopFlow G i := by
    rw [mul_sum]; exact sum_le_sum fun i _ => h i
  have hρ := hG.discountRate_pos
  have hm := margDamage_nonneg hG G.numPlayers
  have h1 : (∑ i, nashFlow G i) / G.discountRate ≤ k * ((∑ i, coopFlow G i) / G.discountRate) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum hρ.le
  nlinarith [mul_nonneg hm hS]

/-- The inequality per player, in the original units, with `c = π / (ρ + δ)`. -/
theorem flow_le_aux {γ c e n : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hn : 1 ≤ n) :
    (2 * n - 1) * (γ / 2 * (max 0 (e - c / γ) - e) ^ 2 + n * c * max 0 (e - c / γ)) ≤
      n ^ 2 * (γ / 2 * (max 0 (e - n * c / γ) - e) ^ 2 + n * c * max 0 (e - n * c / γ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, c = γ * a := ⟨c / γ, by field_simp⟩
  have ha : 0 ≤ a := (mul_nonneg_iff_of_pos_left hγ).mp hc
  have h1 : γ * a / γ = a := by field_simp
  have h2 : n * (γ * a) / γ = n * a := by field_simp
  rw [h1, h2]
  have hna : a ≤ n * a := by nlinarith
  rcases le_total e a with he1 | he1
  · rw [max_eq_left (by linarith : e - a ≤ 0), max_eq_left (by linarith : e - n * a ≤ 0)]
    nlinarith [mul_nonneg (mul_nonneg hγ.le (sq_nonneg e)) (sq_nonneg (n - 1))]
  rcases le_total e (n * a) with he2 | he2
  · rw [max_eq_right (by linarith : 0 ≤ e - a), max_eq_left (by linarith : e - n * a ≤ 0)]
    nlinarith [mul_nonneg hγ.le (sq_nonneg (n * e - (2 * n - 1) * a))]
  · rw [max_eq_right (by linarith : 0 ≤ e - a), max_eq_right (by linarith : 0 ≤ e - n * a)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hγ.le (by nlinarith : 0 ≤ n * a))
      (sq_nonneg (n - 1))) (by linarith : 0 ≤ e - n * a),
      mul_nonneg hγ.le (sq_nonneg (a * (n - 1) ^ 2))]

/-- The inequality per player when no emission bound binds, `ē_i ≥ n c / γ`. -/
theorem flow_le_interior_aux {γ c e n : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (he : n * c / γ ≤ e) :
    n ^ 2 * (γ / 2 * (max 0 (e - c / γ) - e) ^ 2 + n * c * max 0 (e - c / γ)) ≤
      (2 * n ^ 2 - 2 * n + 1) *
        (γ / 2 * (max 0 (e - n * c / γ) - e) ^ 2 + n * c * max 0 (e - n * c / γ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, c = γ * a := ⟨c / γ, by field_simp⟩
  have ha : 0 ≤ a := (mul_nonneg_iff_of_pos_left hγ).mp hc
  have h1 : γ * a / γ = a := by field_simp
  have h2 : n * (γ * a) / γ = n * a := by field_simp
  rw [h2] at he
  rw [h1, h2]
  have hna : a ≤ n * a := by nlinarith
  rw [max_eq_right (by linarith : 0 ≤ e - a), max_eq_right (by linarith : 0 ≤ e - n * a)]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hγ.le (by nlinarith : 0 ≤ n * a))
    (sq_nonneg (n - 1))) (by linarith : 0 ≤ e - n * a)]

theorem one_le_numPlayers (hG : G.Valid) : (1 : ℝ) ≤ G.numPlayers :=
  Nat.one_le_cast.mpr hG.numPlayers_pos

theorem nashFlow_le (hG : G.Valid) (i : Fin G.numPlayers) :
    (2 * (G.numPlayers : ℝ) - 1) * nashFlow G i ≤ (G.numPlayers : ℝ) ^ 2 * coopFlow G i := by
  unfold nashFlow coopFlow emissionCost optEmission
  rw [margDamage_eq_mul G.numPlayers]
  have := flow_le_aux (e := G.maxEmission i) hG.costCoeff_pos (margDamage_nonneg hG 1)
    (one_le_numPlayers hG)
  convert this using 3

theorem nashFlow_le_interior (hG : G.Valid) (hI : G.InteriorEmissions) (i : Fin G.numPlayers) :
    (G.numPlayers : ℝ) ^ 2 * nashFlow G i ≤
      (2 * (G.numPlayers : ℝ) ^ 2 - 2 * G.numPlayers + 1) * coopFlow G i := by
  unfold nashFlow coopFlow emissionCost optEmission
  rw [margDamage_eq_mul G.numPlayers]
  have he : (G.numPlayers : ℝ) * G.margDamage 1 / G.costCoeff ≤ G.maxEmission i := by
    have h := hI i
    have hγ := hG.costCoeff_pos
    have hs : 0 < G.discountRate + G.absorptionRate :=
      add_pos hG.discountRate_pos hG.absorptionRate_pos
    convert h using 1
    unfold margDamage
    field_simp
    ring
  have := flow_le_interior_aux hG.costCoeff_pos (margDamage_nonneg hG 1)
    (one_le_numPlayers hG) he
  convert this using 3

theorem anarchyBound_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ anarchyBound n := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  unfold anarchyBound
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem interiorAnarchyBound_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ interiorAnarchyBound n := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  unfold interiorAnarchyBound
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

theorem bound_holds (hG : G.Valid) {eN : Fin G.numPlayers → ℝ} (heN : G.IsConstantFNE eN)
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) :
    nashTotalCost G eN S t ≤ anarchyBound G.numPlayers * G.coalitionValue univ eN S t := by
  rw [(isConstantFNE_iff hG eN).mp heN]
  refine total_le hG (anarchyBound_ge_one hG.numPlayers_pos) (fun i => ?_) hS t
  have hn := one_le_numPlayers hG
  have := nashFlow_le hG i
  unfold anarchyBound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

theorem interior_bound_holds (hG : G.Valid) (hI : G.InteriorEmissions)
    {eN : Fin G.numPlayers → ℝ} (heN : G.IsConstantFNE eN) {S : ℝ} (hS : 0 ≤ S) (t : ℝ) :
    nashTotalCost G eN S t ≤
      interiorAnarchyBound G.numPlayers * G.coalitionValue univ eN S t := by
  rw [(isConstantFNE_iff hG eN).mp heN]
  refine total_le hG (interiorAnarchyBound_ge_one hG.numPlayers_pos) (fun i => ?_) hS t
  have hn := one_le_numPlayers hG
  have := nashFlow_le_interior hG hI i
  unfold interiorAnarchyBound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- A game attains the ratio `r` if `S^0 = 0` and every player's flow terms are `r d` and
`d > 0`. -/
theorem attains_of (hG : G.Valid) (h0 : G.initialStock = 0) {r d : ℝ} (hd : 0 < d)
    (hD : ∀ i, coopFlow G i = d) (hN : ∀ i, nashFlow G i = r * d) : AttainsAnarchy G r := by
  have hρ := hG.discountRate_pos
  have hn : (0 : ℝ) < G.numPlayers := Nat.cast_pos.mpr hG.numPlayers_pos
  refine ⟨G.nashEmissions, (isConstantFNE_iff hG _).mpr rfl, ?_, ?_⟩
  · rw [coalitionValue_univ hG, h0]
    simp only [hD, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    positivity
  · rw [nashTotalCost_eq hG, coalitionValue_univ hG, h0]
    simp only [hD, hN, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    ring

theorem anarchyAbove_of {r b : ℝ} (h : AttainsAnarchy G r) (hb : b < r) : AnarchyAbove G b := by
  obtain ⟨eN, heN, hpos, heq⟩ := h
  exact ⟨eN, heN, by rw [heq]; exact mul_lt_mul_of_pos_right hb hpos⟩

/-- The games of the examples: `n` players, `ρ = δ = γ = 1`, `π = 2`, `ē_i = e`, `S^0 = 0`. -/
def exGame (n : ℕ) (e : ℝ) : Game where
  numPlayers := n
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 2
  maxEmission := fun _ => e
  initialStock := 0

theorem exGame_valid {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) : (exGame n e).Valid where
  numPlayers_pos := hn
  discountRate_pos := one_pos
  absorptionRate_pos := one_pos
  costCoeff_pos := one_pos
  damageCoeff_pos := two_pos
  maxEmission_nonneg := fun _ => he
  initialStock_nonneg := le_rfl

theorem exGame_nashFlow (n : ℕ) (e : ℝ) (i : Fin (exGame n e).numPlayers) :
    nashFlow (exGame n e) i = 1 / 2 * (max 0 (e - 1) - e) ^ 2 + n * max 0 (e - 1) := by
  simp only [nashFlow, emissionCost, optEmission, margDamage, exGame]
  norm_num

theorem exGame_coopFlow (n : ℕ) (e : ℝ) (i : Fin (exGame n e).numPlayers) :
    coopFlow (exGame n e) i = 1 / 2 * (max 0 (e - n) - e) ^ 2 + n * max 0 (e - n) := by
  simp only [coopFlow, emissionCost, optEmission, margDamage, exGame]
  norm_num

/-- For every `n ≥ 1` the game with `ē_i = 2 - 1/n` attains `n² / (2n - 1)`. -/
theorem witness_attains {n : ℕ} (hn : 0 < n) :
    LoopGT.Witness family (fun G => G.numPlayers = n ∧ AttainsAnarchy G (anarchyBound n)) := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set e : ℝ := 2 - 1 / n with he_def
  have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  have he : 0 ≤ e := by linarith
  have he' : 1 ≤ e := by linarith
  refine ⟨exGame n e, exGame_valid hn he, rfl, ?_⟩
  have hx : max 0 (e - 1) = e - 1 := max_eq_right (by linarith)
  have hy : max 0 (e - n) = 0 := max_eq_left (by
    have : (2 : ℝ) - 1 / n ≤ n := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
      nlinarith
    linarith)
  refine attains_of (exGame_valid hn he) rfl (d := 1 / 2 * e ^ 2) (by nlinarith) ?_ ?_
  · intro i
    rw [exGame_coopFlow, hy]
    ring
  · intro i
    rw [exGame_nashFlow, hx]
    unfold anarchyBound
    rw [he_def]
    field_simp
    ring

/-- For every `n ≥ 1` the game with `ē_i = n` attains `(2n² - 2n + 1) / n²` under
`InteriorEmissions`. -/
theorem witness_interior_attains {n : ℕ} (hn : 0 < n) :
    LoopGT.Witness family (fun G => G.numPlayers = n ∧ G.InteriorEmissions ∧
      AttainsAnarchy G (interiorAnarchyBound n)) := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have he : (0 : ℝ) ≤ n := by linarith
  refine ⟨exGame n n, exGame_valid hn he, rfl, ?_, ?_⟩
  · intro i
    simp only [exGame]
    norm_num
  have hx : max 0 ((n : ℝ) - 1) = n - 1 := max_eq_right (by linarith)
  have hy : max 0 ((n : ℝ) - n) = 0 := by simp
  refine attains_of (exGame_valid hn he) rfl (d := 1 / 2 * (n : ℝ) ^ 2) (by positivity) ?_ ?_
  · intro i
    rw [exGame_coopFlow, hy]
    ring
  · intro i
    rw [exGame_nashFlow, hx]
    unfold interiorAnarchyBound
    field_simp
    ring

theorem interiorAnarchyBound_lt {n : ℕ} (hn : 2 ≤ n) : interiorAnarchyBound n < anarchyBound n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold interiorAnarchyBound anarchyBound
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  have : 0 < ((n : ℝ) - 1) ^ 4 := by
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  nlinarith

theorem half_le_anarchyBound {n : ℕ} (hn : 0 < n) : (n : ℝ) / 2 ≤ anarchyBound n := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  unfold anarchyBound
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem priceOfAnarchy : Stmt_priceOfAnarchy := by
  refine ⟨?_, ?_, fun n hn => witness_attains hn, ?_, ?_, fun n hn => witness_interior_attains hn,
    ?_, ?_⟩
  · obtain ⟨G, hG, -⟩ := witness_attains (n := 1) one_pos
    exact ⟨G, hG, trivial⟩
  · intro G hG _
    exact ⟨exists_isConstantFNE hG, fun eN heN S t hS _ => bound_holds hG heN hS t⟩
  · obtain ⟨G, hG, -, hI, -⟩ := witness_interior_attains (n := 1) one_pos
    exact ⟨G, hG, hI⟩
  · intro G hG hI
    exact ⟨exists_isConstantFNE hG, fun eN heN S t hS _ => interior_bound_holds hG hI heN hS t⟩
  · intro n hn
    refine ⟨interiorAnarchyBound_lt hn, ?_⟩
    obtain ⟨G, hG, hGn, hA⟩ := witness_attains (n := n) (by omega)
    exact ⟨G, hG, hGn, anarchyAbove_of hA (interiorAnarchyBound_lt hn)⟩
  · intro b
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * b)
    obtain ⟨G, hG, -, hA⟩ := witness_attains (n := m + 1) (Nat.succ_pos m)
    refine ⟨G, hG, trivial, anarchyAbove_of hA ?_⟩
    have := half_le_anarchyBound (Nat.succ_pos m)
    push_cast at this
    linarith

end LoopGT.PollutionShapley.PriceOfAnarchy
