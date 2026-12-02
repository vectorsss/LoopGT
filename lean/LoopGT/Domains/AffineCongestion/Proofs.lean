module

public import LoopGT.Domains.AffineCongestion.Statements
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds
public import LoopGT.Domains.AffineCongestion.Lemmas.SumLowerBound
public import LoopGT.Domains.AffineCongestion.Lemmas.SymSumLowerBound
public import LoopGT.Domains.AffineCongestion.Lemmas.MaxLowerBound
public import LoopGT.Domains.AffineCongestion.Lemmas.SymMaxLowerBound

/-!
# Domain `affine_congestion`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

/-- A game with `n` players and no facilities, where every player has the one strategy `∅`. It
is symmetric, and valid when `n ≥ 1`. -/
def trivialGame (n : ℕ) : Game where
  numPlayers := n
  numFacilities := 0
  strategies := fun _ => {∅}
  slope := fun _ => 0
  intercept := fun _ => 0

theorem trivialGame_valid {n : ℕ} (hn : 1 ≤ n) : (trivialGame n).Valid where
  numPlayers_pos := hn
  strategies_nonempty := fun _ => Finset.singleton_nonempty _
  slope_nonneg := fun e => e.elim0
  intercept_nonneg := fun e => e.elim0

theorem trivialGame_isSymmetric (n : ℕ) : (trivialGame n).IsSymmetric := fun _ _ => rfl

theorem familyNonempty : Stmt_nonempty :=
  ⟨trivialGame 1, trivialGame_valid le_rfl, trivial⟩

theorem sumUpperBound : Stmt_sumUpperBound := by
  refine ⟨⟨trivialGame 1, trivialGame_valid le_rfl, trivial⟩, ?_⟩
  rintro G hG - ⟨A, hA, P, hP, hlt⟩
  have := G.two_mul_sumCost_le hG hA hP
  linarith

theorem sumLowerBound : Stmt_sumLowerBound := by
  intro N hN b hb
  let e := Fintype.equivFinOfCardEq (SumLowerBound.card_players hN)
  exact ⟨(SumLowerBound.model N).toGame e, SumLowerBound.valid e, rfl,
    SumLowerBound.sumExceeds_of_lt e hb⟩

theorem symmetricSumUpperBound : Stmt_symmetricSumUpperBound := by
  intro N hN
  refine ⟨⟨trivialGame N, trivialGame_valid hN, trivialGame_isSymmetric N, rfl⟩, ?_⟩
  rintro G hG ⟨hS, hGN⟩ ⟨A, hA, P, hP, hlt⟩
  have h := G.sumCost_le_of_isSymmetric hG hS hA hP
  rw [hGN] at h
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hlt
  linarith

theorem symmetricSumLowerBound : Stmt_symmetricSumLowerBound := fun _ hN _ hb =>
  ⟨_, SymSumLowerBound.valid hN, ⟨SymSumLowerBound.isSymmetric _, rfl⟩,
    SymSumLowerBound.sumExceeds_of_lt hN hb⟩

theorem maxUpperBound : Stmt_maxUpperBound := by
  refine ⟨1 + Real.sqrt (5 / 2), fun N hN => ⟨⟨trivialGame N, trivialGame_valid hN, rfl⟩, ?_⟩⟩
  rintro G hG hGN ⟨A, hA, P, hP, hlt⟩
  have h := G.maxCost_le_of_isPureNash hG hA hP
  have hM0 := G.maxCost_nonneg hG P
  rw [hGN] at h
  have hsq : Real.sqrt (5 * (N : ℝ) / 2) = Real.sqrt (5 / 2) * Real.sqrt N := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have h1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have h2 : (1 + Real.sqrt (5 * (N : ℝ) / 2)) * G.maxCost P ≤
      (1 + Real.sqrt (5 / 2)) * Real.sqrt N * G.maxCost P := by
    refine mul_le_mul_of_nonneg_right ?_ hM0
    rw [hsq]
    nlinarith [Real.sqrt_nonneg (5 / 2)]
  linarith

theorem maxLowerBound : Stmt_maxLowerBound := by
  intro k hk b hb
  let e := Fintype.equivFinOfCardEq (MaxLowerBound.card_players (k := k))
  exact ⟨(MaxLowerBound.model k).toGame e, MaxLowerBound.valid e, rfl,
    MaxLowerBound.maxExceeds_of_lt (by omega) e hb⟩

theorem symmetricMaxUpperBound : Stmt_symmetricMaxUpperBound := by
  refine ⟨⟨trivialGame 1, trivialGame_valid le_rfl, trivialGame_isSymmetric 1⟩, ?_⟩
  rintro G hG hS ⟨A, hA, P, hP, hlt⟩
  have := G.maxCost_le_of_isSymmetric hG hS hA hP
  linarith

theorem symmetricMaxLowerBound : Stmt_symmetricMaxLowerBound := by
  intro N hN b hb
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let e : SymMaxLowerBound.Player n ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp)
  push_cast at hb
  exact ⟨_, SymMaxLowerBound.valid (by omega) e, ⟨SymMaxLowerBound.isSymmetric e, rfl⟩,
    SymMaxLowerBound.maxExceeds_of_lt (by omega) e hb⟩

end LoopGT.AffineCongestion
