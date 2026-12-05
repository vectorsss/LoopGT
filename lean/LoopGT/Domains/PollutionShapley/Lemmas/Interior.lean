module

public import LoopGT.Domains.PollutionShapley.Lemmas.Value

/-!
# Domain `pollution_shapley`: closed forms under interior emissions

Under `InteriorEmissions` (`ē_i ≥ n π / (γ (ρ + δ))`), the projection onto `[0, ē_i]` does
nothing for a coalition of `k ≤ n` players: `x̂_i^k = ē_i - a_k / γ`. The value of every
coalition at the Nash equilibrium is then
`flowCost K x̂^K = k a_k^2 / (2 γ) + a_k (Σ ē - k a_k / γ - (n - k) a_1 / γ)`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory Set Real

namespace Game

variable {G : Game}

theorem margDamage_div (k : ℕ) :
    G.margDamage k / G.costCoeff =
      (k : ℝ) * G.damageCoeff / (G.costCoeff * (G.discountRate + G.absorptionRate)) := by
  unfold margDamage; rw [div_div, mul_comm (G.discountRate + G.absorptionRate)]

theorem optEmission_interior (hG : G.Valid) (hI : G.InteriorEmissions) {k : ℕ}
    (hk : k ≤ G.numPlayers) (i : Fin G.numPlayers) :
    G.optEmission k i = G.maxEmission i - G.margDamage k / G.costCoeff := by
  unfold optEmission
  apply max_eq_right
  rw [margDamage_div, sub_nonneg]
  refine le_trans ?_ (hI i)
  have := hG.damageCoeff_pos; have := hG.costCoeff_pos
  have := hG.discountRate_pos; have := hG.absorptionRate_pos
  gcongr

theorem card_le_numPlayers (K : Finset (Fin G.numPlayers)) : K.card ≤ G.numPlayers := by
  simpa using K.card_le_univ

theorem sum_ite_mem (K : Finset (Fin G.numPlayers)) (x y : ℝ) :
    ∑ j, (if j ∈ K then x else y) = K.card * x + ((G.numPlayers : ℝ) - K.card) * y := by
  rw [← Finset.sum_add_sum_compl K]
  rw [Finset.sum_congr rfl (fun j hj => ite_eq_left_of_eq_true _ _ (eq_true hj)),
    Finset.sum_congr rfl (fun j hj =>
      ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_compl.mp hj)))]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
  rw [Nat.cast_sub (card_le_numPlayers K)]

/-- The constant part of `v(K)` at the Nash equilibrium under interior emissions. -/
theorem valueConst_interior (hG : G.Valid) (hI : G.InteriorEmissions)
    (K : Finset (Fin G.numPlayers)) :
    G.valueConst K = ((K.card : ℝ) * G.margDamage K.card ^ 2 / (2 * G.costCoeff) +
      G.margDamage K.card * ((∑ j, G.maxEmission j) -
        K.card * G.margDamage K.card / G.costCoeff -
        ((G.numPlayers : ℝ) - K.card) * G.margDamage 1 / G.costCoeff)) / G.discountRate := by
  have hγ := hG.costCoeff_pos
  have hn : 1 ≤ G.numPlayers := hG.numPlayers_pos
  have hbest : G.bestEmissions K G.nashEmissions = fun j => G.maxEmission j -
      (if j ∈ K then G.margDamage K.card / G.costCoeff else G.margDamage 1 / G.costCoeff) := by
    funext j
    unfold bestEmissions nashEmissions
    split_ifs
    · exact optEmission_interior hG hI (card_le_numPlayers K) j
    · exact optEmission_interior hG hI hn j
  unfold valueConst flowCost
  rw [hbest]
  congr 1
  rw [Finset.sum_sub_distrib, sum_ite_mem]
  rw [Finset.sum_congr rfl (fun i hi => by
    show G.emissionCost i (G.maxEmission i - _) = G.costCoeff / 2 * (G.margDamage K.card /
      G.costCoeff) ^ 2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    unfold emissionCost; ring)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- At the Nash equilibrium under interior emissions, `v(K, S, t)` is (13) of [PZ03]. -/
theorem charFun_interior (hG : G.Valid) (hI : G.InteriorEmissions)
    (K : Finset (Fin G.numPlayers)) (S t : ℝ) :
    G.charFun G.nashEmissions K S t =
      (K.card : ℝ) * G.damageCoeff / (G.discountRate * (G.discountRate + G.absorptionRate)) *
        ((∑ i, G.maxEmission i) -
          (K.card : ℝ) ^ 2 * G.damageCoeff /
            (2 * G.costCoeff * (G.discountRate + G.absorptionRate)) -
          ((G.numPlayers : ℝ) - K.card) * G.damageCoeff /
            (G.costCoeff * (G.discountRate + G.absorptionRate)) +
          G.discountRate * S) := by
  rw [charFun_eq hG, valueConst_interior hG hI]
  have := hG.costCoeff_pos; have := hG.discountRate_pos; have := hG.absorptionRate_pos
  have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
  unfold margDamage
  field_simp
  ring

end Game

end LoopGT.PollutionShapley
