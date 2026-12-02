module

public import LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact
public import LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact.UpperBound
public import LoopGT.Domains.AffineCongestion.Claims.SymmetricMaxCostExact.Examples
public import LoopGT.Domains.AffineCongestion.Proofs

/-!
# Claim `symmetric_max_cost_exact`: proof

`symmetricMaxCostExact` proves `Stmt_symmetricMaxCostExact`. Its lemmas are in the other files
of this folder, in the claim's namespace. The domain's module does not depend on this file:
`python -m loopgt audit affine_congestion` builds it on its own.

* The upper bounds are `two_mul_cost_le`, `three_mul_cost_le` and `cost_le_of_one`
  (`UpperBound.lean`).
* The lower bound for `N ≥ 3` is the calibration theorem `symmetricMaxLowerBound`; those for
  `N = 2` and `N = 1` are the games of `Examples.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.SymmetricMaxCostExact

/-- No valid symmetric game exceeds `(5n + 1)/(2n + 2)` for the maximum social cost. -/
theorem not_symMaxExceeds (G : Game) (hG : G.Valid) (hS : G.IsSymmetric) :
    ¬ symMaxExceeds G 1 := by
  rintro ⟨A, hA, P, hP, hlt⟩
  have hN : (0 : ℝ) ≤ G.numPlayers := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < 2 * (G.numPlayers : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hlt
  have hmax : G.maxCost A * (2 * (G.numPlayers : ℝ) + 2) ≤
      (5 * (G.numPlayers : ℝ) + 1) * G.maxCost P := by
    have : G.maxCost A ≤ (5 * (G.numPlayers : ℝ) + 1) * G.maxCost P /
        (2 * (G.numPlayers : ℝ) + 2) :=
      G.maxCost_le hG fun i => by
        rw [le_div_iff₀ hpos]
        have := two_mul_cost_le G hG hS hA hP i
        linarith
    rwa [le_div_iff₀ hpos] at this
  linarith

theorem symmetricMaxCostExact : Stmt_symmetricMaxCostExact := by
  refine ⟨⟨trivialGame 1, trivialGame_valid le_rfl, trivialGame_isSymmetric 1⟩,
    ⟨by norm_num, fun G hG hS => not_symMaxExceeds G hG hS⟩,
    fun N hN => symmetricMaxLowerBound N hN, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact ⟨trivialGame 2, trivialGame_valid (by norm_num), trivialGame_isSymmetric 2, rfl⟩
  · refine ⟨by norm_num, ?_⟩
    rintro G hG ⟨hS, h2⟩ ⟨A, hA, P, hP, hlt⟩
    have : G.maxCost A ≤ 5 / 3 * G.maxCost P :=
      G.maxCost_le hG fun i => by
        have := three_mul_cost_le G hG hS h2 hA hP i
        linarith
    linarith
  · intro b hb
    refine ⟨natGame 2 5 strats2 slopes2, natGame_valid (by norm_num) strats2_nonempty _,
      ⟨natGame_isSymmetric _ _ _ _, rfl⟩, eq2, game2_isPureNash, opt2, game2_isProfile, ?_⟩
    rw [game2_maxCost_opt]
    have := game2_maxCost_eq
    linarith
  · exact ⟨trivialGame 1, trivialGame_valid le_rfl, trivialGame_isSymmetric 1, rfl⟩
  · refine ⟨by norm_num, ?_⟩
    rintro G hG ⟨-, h1⟩ ⟨A, hA, P, hP, hlt⟩
    have : G.maxCost A ≤ G.maxCost P :=
      G.maxCost_le hG fun i => cost_le_of_one G h1 hA hP i
    linarith
  · intro b hb
    refine ⟨natGame 1 1 {{0}} fun _ => 1,
      natGame_valid le_rfl (Finset.singleton_nonempty ({0} : Finset (Fin 1))) _,
      ⟨natGame_isSymmetric _ _ _ _, rfl⟩, prof1, game1_isPureNash, prof1, game1_isProfile, ?_⟩
    rw [game1_maxCost]
    linarith

end LoopGT.AffineCongestion.SymmetricMaxCostExact
