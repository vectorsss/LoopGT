module

public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Solution `max_cost_strategy_size_upper_0`: counting the expensive players

Fix a valid game whose strategies have at most `s ≥ 1` facilities, a pure Nash equilibrium `A`,
a profile `P` and `M = Max(P)`. Write `ℓ_f = f_f(n_f(A))` for the latency of facility `f` at
`A`, and `Y(t)` for the set of players whose cost at `A` is at least `t` (`above`).

A player `j ∈ Y(t)` deviates to `P_j` and pays at most `∑_{f ∈ P_j} (ℓ_f + a_f)`, with
`a_f ≤ M`. If `t ≥ s (u + M)`, some facility `f ∈ P_j` has `ℓ_f ≥ u`. Such a facility is used at
`A` by players of cost at least `u`, and since `a_f n_f(P) ≤ M` and `b_f ≤ M`, it carries at most
`M n_f(A) / (u - M)` players at `P`. Counting both ways gives (`step`)

  `(u - M) |Y(t)| ≤ s M |Y(u)|`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.MaxCostStrategySizeUpper0

open Finset

variable (G : Game)

/-- The players whose cost at `A` is at least `t`. -/
def above (A : G.Profile) (t : ℝ) : Finset (Fin G.numPlayers) :=
  univ.filter fun j => t ≤ G.cost A j

variable {G}

theorem cost_le_maxCost (X : G.Profile) (j : Fin G.numPlayers) :
    G.cost X j ≤ G.maxCost X :=
  le_ciSup (Set.finite_range _).bddAbove j

theorem latency_nonneg (hG : G.Valid) (f : Fin G.numFacilities) (k : ℕ) :
    0 ≤ G.latency f k := by
  unfold Game.latency
  have := hG.slope_nonneg f
  have := hG.intercept_nonneg f
  positivity

theorem latency_le_cost (hG : G.Valid) (X : G.Profile) {j : Fin G.numPlayers}
    {f : Fin G.numFacilities} (hf : f ∈ X j) :
    G.latency f (G.load X f) ≤ G.cost X j := by
  unfold Game.cost
  exact Finset.single_le_sum (f := fun e => G.latency e (G.load X e))
    (fun e _ => latency_nonneg hG e _) hf

theorem maxCost_nonneg (hG : G.Valid) (X : G.Profile) : 0 ≤ G.maxCost X := by
  have j : Fin G.numPlayers := ⟨0, hG.numPlayers_pos⟩
  exact (G.cost_nonneg hG X j).trans (cost_le_maxCost X j)

/-- A facility of `P_j` satisfies `a_f n_f(P) + b_f ≤ Max(P)`. -/
theorem coeff_le (hG : G.Valid) (P : G.Profile) {j : Fin G.numPlayers}
    {f : Fin G.numFacilities} (hf : f ∈ P j) :
    G.slope f * G.load P f + G.intercept f ≤ G.maxCost P :=
  (latency_le_cost hG P hf).trans (cost_le_maxCost P j)

theorem one_le_load (X : G.Profile) {j : Fin G.numPlayers} {f : Fin G.numFacilities}
    (hf : f ∈ X j) : (1 : ℝ) ≤ G.load X f := by
  have : 1 ≤ G.load X f := by
    unfold Game.load
    exact Finset.card_pos.2 ⟨j, by simp [hf]⟩
  exact_mod_cast this

/-- The deviation of `j` to `P_j`: `c_j(A) ≤ ∑_{f ∈ P_j} (ℓ_f + Max(P))`. -/
theorem cost_le_dev (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A)
    (hP : G.IsProfile P) (j : Fin G.numPlayers) :
    G.cost A j ≤ ∑ f ∈ P j, (G.latency f (G.load A f) + G.maxCost P) := by
  refine (hA.2 j (P j) (hP j)).trans ((G.cost_deviate_le hG A j (P j)).trans ?_)
  refine Finset.sum_le_sum fun f hf => ?_
  have h1 := coeff_le hG P hf
  have h2 := one_le_load P hf
  have ha := hG.slope_nonneg f
  have hb := hG.intercept_nonneg f
  have : G.slope f ≤ G.maxCost P := by nlinarith
  unfold Game.latency
  push_cast
  linarith

/-- The counting step: `(u - M) |Y(t)| ≤ s M |Y(u)|` when `M ≤ u`, `0 < u` and
`s (u + M) ≤ t`. -/
theorem step (hG : G.Valid) {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P)
    {s : ℕ} (hs : ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s) (hs1 : 1 ≤ s) {u t : ℝ}
    (hMu : G.maxCost P ≤ u) (hu : 0 < u) (ht : s * (u + G.maxCost P) ≤ t) :
    (u - G.maxCost P) * (above G A t).card ≤ s * G.maxCost P * (above G A u).card := by
  set M := G.maxCost P with hMdef
  have hM0 : 0 ≤ M := maxCost_nonneg hG P
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  set ℓ : Fin G.numFacilities → ℝ := fun f => G.latency f (G.load A f) with hℓ
  -- (a) an expensive player has an expensive facility in its strategy at `P`
  have ha : ∀ j ∈ above G A t, ∃ f ∈ P j, u ≤ ℓ f := by
    intro j hj
    have hj' : t ≤ G.cost A j := (Finset.mem_filter.1 hj).2
    by_contra h
    push Not at h
    have hdev := cost_le_dev hG hA hP j
    rcases (P j).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty] at hdev
      nlinarith
    · have hlt : ∑ f ∈ P j, (ℓ f + M) < ∑ f ∈ P j, (u + M) :=
        Finset.sum_lt_sum_of_nonempty hne fun f hf => by linarith [h f hf]
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hc : ((P j).card : ℝ) ≤ s := by exact_mod_cast hs j (P j) (hP j)
      have : ((P j).card : ℝ) * (u + M) ≤ s * (u + M) :=
        mul_le_mul_of_nonneg_right hc (by linarith)
      have : G.cost A j ≤ ∑ f ∈ P j, (ℓ f + M) := hdev
      linarith
  -- (b) `|Y(t)| ≤ ∑_f [u ≤ ℓ_f] n_f(P)`
  set ind : Fin G.numFacilities → ℝ := fun f => if u ≤ ℓ f then 1 else 0 with hind
  have hind0 : ∀ f, 0 ≤ ind f := fun f => by
    simp only [hind]
    split_ifs <;> norm_num
  have hb : ((above G A t).card : ℝ) ≤ ∑ f, (G.load P f : ℝ) * ind f := by
    rw [← G.sum_sum_mem_eq P ind, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    calc ∑ j ∈ above G A t, (1 : ℝ) ≤ ∑ j ∈ above G A t, ∑ f ∈ P j, ind f := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨f, hf, hfu⟩ := ha j hj
          have : ind f = 1 := by simp [hind, hfu]
          rw [← this]
          exact Finset.single_le_sum (fun e _ => hind0 e) hf
      _ ≤ ∑ j, ∑ f ∈ P j, ind f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => Finset.sum_nonneg fun f _ => hind0 f
  -- (c) `∑_f [u ≤ ℓ_f] n_f(A) ≤ s |Y(u)|`
  have hc : ∑ f, (G.load A f : ℝ) * ind f ≤ s * (above G A u).card := by
    rw [← G.sum_sum_mem_eq A ind]
    calc ∑ j, ∑ f ∈ A j, ind f ≤ ∑ j, (if u ≤ G.cost A j then (s : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hju
          · calc ∑ f ∈ A j, ind f ≤ ∑ f ∈ A j, (1 : ℝ) :=
                  Finset.sum_le_sum fun f _ => by
                    simp only [hind]
                    split_ifs <;> norm_num
              _ = (A j).card := by simp
              _ ≤ s := by exact_mod_cast hs j (A j) (hA.1 j)
          · refine le_of_eq (Finset.sum_eq_zero fun f hf => ?_)
            simp only [hind]
            split_ifs with hfu
            · exact absurd (hfu.trans (latency_le_cost hG A hf)) hju
            · rfl
      _ = s * (above G A u).card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          unfold above
          ring
  -- (d) facility by facility, `(u - M) [u ≤ ℓ_f] n_f(P) ≤ M [u ≤ ℓ_f] n_f(A)`
  have hd : ∀ f, (u - M) * ((G.load P f : ℝ) * ind f) ≤ M * ((G.load A f : ℝ) * ind f) := by
    intro f
    simp only [hind]
    split_ifs with hfu
    · simp only [mul_one]
      have hnA : (0 : ℝ) ≤ G.load A f := Nat.cast_nonneg _
      have hnP : (0 : ℝ) ≤ G.load P f := Nat.cast_nonneg _
      by_cases h0 : G.load P f = 0
      · rw [h0, Nat.cast_zero, mul_zero]
        positivity
      · obtain ⟨j, hj⟩ : ∃ j, f ∈ P j := by
          unfold Game.load at h0
          obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h0
          exact ⟨j, (Finset.mem_filter.1 hj).2⟩
        have h1 := coeff_le hG P hj
        have hsl := hG.slope_nonneg f
        have hic := hG.intercept_nonneg f
        have hfu' : u ≤ G.slope f * G.load A f + G.intercept f := hfu
        have e1 : u - M ≤ G.slope f * G.load A f := by nlinarith
        have e2 : (u - M) * G.load P f ≤ G.slope f * G.load A f * G.load P f :=
          mul_le_mul_of_nonneg_right e1 hnP
        have e3 : G.slope f * G.load P f ≤ M := by linarith
        have e4 : G.load A f * (G.slope f * G.load P f) ≤ G.load A f * M :=
          mul_le_mul_of_nonneg_left e3 hnA
        nlinarith
    · simp
  calc (u - M) * (above G A t).card ≤ (u - M) * ∑ f, (G.load P f : ℝ) * ind f :=
        mul_le_mul_of_nonneg_left hb (by linarith)
    _ = ∑ f, (u - M) * ((G.load P f : ℝ) * ind f) := by rw [Finset.mul_sum]
    _ ≤ ∑ f, M * ((G.load A f : ℝ) * ind f) := Finset.sum_le_sum fun f _ => hd f
    _ = M * ∑ f, (G.load A f : ℝ) * ind f := by rw [Finset.mul_sum]
    _ ≤ M * (s * (above G A u).card) := mul_le_mul_of_nonneg_left hc hM0
    _ = s * M * (above G A u).card := by ring

end LoopGT.AffineCongestion.MaxCostStrategySizeUpper0
