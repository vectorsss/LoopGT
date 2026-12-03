module

public import LoopGT.Domains.PollutionShapley.Lemmas.Interior

/-!
# Domain `pollution_shapley`: the Shapley value

At the Nash equilibrium the characteristic function depends on a coalition only through its
size, so the Shapley value is a sum over the sizes of the coalitions that contain the player.
With three players, the coalitions that contain a given player are one of size `1`, two of size
`2` and one of size `3`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open Finset

/-- With three players, the coalitions that contain player `i` are one of size `1`, two of size
`2` and one of size `3`. -/
theorem sum_filter_mem_card_three {n : ℕ} (hn : n = 3) (i : Fin n) (g : ℕ → ℝ) :
    ∑ K ∈ (univ : Finset (Finset (Fin n))).filter (fun K => i ∈ K), g K.card =
      g 1 + 2 * g 2 + g 3 := by
  subst hn
  set s := (univ : Finset (Finset (Fin 3))).filter (fun K => i ∈ K)
  have hmaps : ∀ K ∈ s, K.card ∈ range 4 := fun K _ => by
    have := K.card_le_univ; simp only [Fintype.card_fin] at this; simp; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ range 4, ∑ K ∈ s with K.card = k, g K.card =
      (s.filter (fun K => K.card = k)).card * g k := fun k _ => by
    rw [sum_congr rfl (fun K hK => by rw [(mem_filter.mp hK).2]), sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hfib]
  have h0 : (s.filter (fun K => K.card = 0)).card = 0 := by fin_cases i <;> decide
  have h1 : (s.filter (fun K => K.card = 1)).card = 1 := by fin_cases i <;> decide
  have h2 : (s.filter (fun K => K.card = 2)).card = 2 := by fin_cases i <;> decide
  have h3 : (s.filter (fun K => K.card = 3)).card = 1 := by fin_cases i <;> decide
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3]
  push_cast
  ring

namespace Game

variable {G : Game}

/-- (13) of [PZ03] as a function of the size `k` of the coalition. -/
noncomputable def sizeValue (G : Game) (S : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * G.damageCoeff / (G.discountRate * (G.discountRate + G.absorptionRate)) *
    ((∑ i, G.maxEmission i) -
      (k : ℝ) ^ 2 * G.damageCoeff / (2 * G.costCoeff * (G.discountRate + G.absorptionRate)) -
      ((G.numPlayers : ℝ) - k) * G.damageCoeff /
        (G.costCoeff * (G.discountRate + G.absorptionRate)) +
      G.discountRate * S)

/-- Under interior emissions, the Shapley value at the Nash equilibrium is a sum over the sizes
of the coalitions that contain the player. -/
theorem shapley_eq_sum_card (hG : G.Valid) (hI : G.InteriorEmissions) (i : Fin G.numPlayers)
    (S t : ℝ) :
    G.shapley G.nashEmissions i S t =
      ∑ K ∈ (univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
        ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
            (G.numPlayers.factorial : ℝ) *
          (G.sizeValue S K.card - G.sizeValue S (K.card - 1)) := by
  unfold shapley
  refine sum_congr rfl (fun K hK => ?_)
  have hi : i ∈ K := (mem_filter.mp hK).2
  rw [charFun_interior hG hI, charFun_interior hG hI, card_erase_of_mem hi]
  rfl

end Game

end LoopGT.PollutionShapley
