module

public import LoopGT.Domains.PollutionShapley.Statements
public import LoopGT.Domains.PollutionShapley.Lemmas.Interior
public import LoopGT.Domains.PollutionShapley.Lemmas.Stock
public import LoopGT.Domains.PollutionShapley.Lemmas.Shapley
public import LoopGT.Domains.PollutionShapley.Lemmas.Cooperative

/-!
# Domain `pollution_shapley`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open Game

/-- A game with three players, `ρ = δ = γ = π = 1`, `ē_i = 10` and `S^0 = 0`. It is valid,
and its emissions are interior: `n π / (γ (ρ + δ)) = 3 / 2 ≤ 10`. -/
noncomputable def exampleGame : Game where
  numPlayers := 3
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 1
  maxEmission := fun _ => 10
  initialStock := 0

theorem exampleGame_valid : exampleGame.Valid where
  numPlayers_pos := by norm_num [exampleGame]
  discountRate_pos := by norm_num [exampleGame]
  absorptionRate_pos := by norm_num [exampleGame]
  costCoeff_pos := by norm_num [exampleGame]
  damageCoeff_pos := by norm_num [exampleGame]
  maxEmission_nonneg := fun _ => show (0 : ℝ) ≤ 10 by norm_num
  initialStock_nonneg := by norm_num [exampleGame]

theorem exampleGame_numPlayers : exampleGame.numPlayers = 3 := rfl

theorem exampleGame_interior : exampleGame.InteriorEmissions := fun _ =>
  show (3 : ℝ) * 1 / (1 * (1 + 1)) ≤ 10 by norm_num

theorem familyNonempty : Stmt_nonempty :=
  ⟨exampleGame, exampleGame_valid, trivial⟩

theorem grandCoalition : Stmt_grandCoalition := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_interior⟩,
    fun (G : Game) hG hI S t _ _ => ?_⟩
  have hbest : ∀ eN : Fin G.numPlayers → ℝ, G.bestEmissions Finset.univ eN =
      fun i => G.maxEmission i - (G.numPlayers : ℝ) * G.damageCoeff /
        (G.costCoeff * (G.discountRate + G.absorptionRate)) := by
    intro eN
    funext i
    simp only [bestEmissions, Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin]
    rw [optEmission_interior hG hI le_rfl, margDamage_div]
  refine ⟨?_, fun eN => ?_⟩
  · rw [← hbest 0]
    obtain ⟨hfix, hopt⟩ := isCoalitionOptimal_best hG Finset.univ (eN := 0)
      (fun j hj => absurd (Finset.mem_univ j) hj) S t
    exact ⟨hfix.1, fun e' he' => hopt e' ⟨he', fun j hj => absurd (Finset.mem_univ j) hj⟩⟩
  · rw [coalitionValue_eq hG Finset.univ (fun j hj => absurd (Finset.mem_univ j) hj), hbest]
    simp only [flowCost, emissionCost, sub_sub_cancel_left, Finset.card_univ, Fintype.card_fin,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, margDamage]
    have := hG.costCoeff_pos; have := hG.discountRate_pos; have := hG.absorptionRate_pos
    have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
    field_simp
    ring

theorem cooperativeStock : Stmt_cooperativeStock :=
  ⟨⟨exampleGame, exampleGame_valid, exampleGame_interior⟩,
    fun (G : Game) hG _ t _ => stock_const hG _ _ 0 t |>.trans (by simp only [sub_zero])⟩

/-- Under interior emissions, the Nash emissions are (11) of [PZ03]. -/
theorem nashEmissions_interior {G : Game} (hG : G.Valid) (hI : G.InteriorEmissions) :
    G.nashEmissions = fun i => G.maxEmission i - G.damageCoeff /
      (G.costCoeff * (G.discountRate + G.absorptionRate)) := by
  funext i
  rw [nashEmissions, optEmission_interior hG hI hG.numPlayers_pos, margDamage_div]
  simp

theorem nashEquilibrium : Stmt_nashEquilibrium := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_interior⟩,
    fun (G : Game) hG hI => ⟨?_, fun i S t _ _ => ?_⟩⟩
  · rw [← nashEmissions_interior hG hI]
    exact (isConstantFNE_iff hG _).mpr rfl
  · rw [← nashEmissions_interior hG hI, nashCost, playerCost, coalitionCost_const hG,
      nashEmissions_interior hG hI]
    simp only [flowCost, emissionCost, Finset.card_singleton,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      margDamage, sub_sub_cancel_left]
    have := hG.costCoeff_pos; have := hG.discountRate_pos; have := hG.absorptionRate_pos
    have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
    field_simp
    ring

theorem coalitionValue : Stmt_coalitionValue := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_interior⟩,
    fun (G : Game) hG hI => ⟨exists_isConstantFNE hG, fun eN heN K S t _ _ => ?_⟩⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  have hbest : (fun i _ => if i ∈ K then
      G.maxEmission i - (K.card : ℝ) * G.damageCoeff /
        (G.costCoeff * (G.discountRate + G.absorptionRate))
      else G.nashEmissions i : G.Emissions) =
      G.constEmissions (G.bestEmissions K G.nashEmissions) := by
    funext i τ
    simp only [constEmissions, bestEmissions]
    split_ifs
    · rw [optEmission_interior hG hI (card_le_numPlayers K), margDamage_div]
    · rfl
  rw [hbest]
  refine ⟨isCoalitionOptimal_best hG K (fun j _ => nashEmissions_bounds hG j) S t, ?_⟩
  rw [coalitionValue_eq hG K (fun j _ => nashEmissions_bounds hG j),
    show G.flowCost K (G.bestEmissions K G.nashEmissions) / G.discountRate = G.valueConst K
      from rfl, ← charFun_eq hG K S t, charFun_interior hG hI]

theorem shapleyThreePlayers : Stmt_shapleyThreePlayers := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_numPlayers, exampleGame_interior⟩,
    fun (G : Game) hG ⟨hn, hI⟩ => ⟨exists_isConstantFNE hG, fun eN heN i S t _ _ => ?_⟩⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  rw [shapley_eq_sum_card hG hI, sum_filter_mem_card_three hn i (fun k =>
    ((G.numPlayers - k).factorial * (k - 1).factorial : ℝ) / (G.numPlayers.factorial : ℝ) *
      (G.sizeValue S k - G.sizeValue S (k - 1)))]
  have hn' : (G.numPlayers : ℝ) = 3 := by exact_mod_cast hn
  have f3 : G.numPlayers.factorial = 6 := by rw [hn]; rfl
  have f2 : (G.numPlayers - 1).factorial = 2 := by rw [hn]; rfl
  have f1 : (G.numPlayers - 2).factorial = 1 := by rw [hn]; rfl
  have f0 : (G.numPlayers - 3).factorial = 1 := by rw [hn]; rfl
  simp only [sizeValue, f0, f1, f2, f3, hn', Nat.factorial, Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero, Nat.cast_ofNat]
  have := hG.costCoeff_pos; have := hG.discountRate_pos; have := hG.absorptionRate_pos
  have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
  field_simp
  push_cast
  ring

/-- Under interior emissions, the grand coalition emits `Σ ē - n · n π / (γ (ρ + δ))` in
total. -/
theorem sum_coopEmissions_interior {G : Game} (hG : G.Valid) (hI : G.InteriorEmissions) :
    ∑ j, G.coopEmissions j = (∑ j, G.maxEmission j) -
      (G.numPlayers : ℝ) * ((G.numPlayers : ℝ) * G.damageCoeff /
        (G.costCoeff * (G.discountRate + G.absorptionRate))) := by
  have h : ∀ j, G.coopEmissions j = G.maxEmission j - (G.numPlayers : ℝ) * G.damageCoeff /
      (G.costCoeff * (G.discountRate + G.absorptionRate)) := fun j => by
    simp only [coopEmissions, bestEmissions, Finset.mem_univ, ite_true, Finset.card_univ,
      Fintype.card_fin]
    rw [optEmission_interior hG hI le_rfl, margDamage_div]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem idpThreePlayers : Stmt_idpThreePlayers := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_numPlayers, exampleGame_interior⟩,
    fun (G : Game) hG ⟨hn, hI⟩ => ⟨exists_isConstantFNE hG,
      ⟨_, isCooperativeOptimal_coop hG _ _⟩, fun eN heN eI heI i t ht => ?_⟩⟩
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have hγ := hG.costCoeff_pos
  have hπ := hG.damageCoeff_pos
  have hsh := (shapleyThreePlayers.2 G hG ⟨hn, hI⟩).2 eN heN i
  set C := ∑ j, G.coopEmissions j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ =>
    (bestEmissions_bounds hG _ (fun j hj => absurd (Finset.mem_univ j) hj) j).1)
  set k := 1 / (2 * G.discountRate * (G.discountRate + G.absorptionRate))
  have hψ : ∀ τ, 0 ≤ τ → G.shapley eN i (G.coopStock eI τ) τ =
      k * (2 * G.damageCoeff * (∑ j, G.maxEmission j) -
        9 * G.damageCoeff ^ 2 / (G.costCoeff * (G.discountRate + G.absorptionRate))) +
      k * (2 * G.damageCoeff * G.discountRate) *
        stockPath G.absorptionRate G.initialStock C τ := by
    intro τ hτ
    rw [coopStock_eq hG heI hτ, hsh _ τ
      (stockPath_nonneg hδ hG.initialStock_nonneg hC hτ) hτ]
    ring
  unfold idp
  rw [(idp_affine hρ hδ hψ).1 t ht, coopStock_eq hG heI ht]
  have hn' : (G.numPlayers : ℝ) = 3 := by exact_mod_cast hn
  simp only [C, k, sum_coopEmissions_interior hG hI, hn']
  have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
  field_simp
  ring

theorem timeConsistentIDP : Stmt_timeConsistentIDP := by
  refine ⟨⟨exampleGame, exampleGame_valid, trivial⟩,
    fun (G : Game) hG _ => ⟨exists_isConstantFNE hG,
      ⟨_, isCooperativeOptimal_coop hG _ _⟩, fun eN heN eI heI => ?_⟩⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have key : ∀ i, ∃ A B : ℝ, ∀ τ, 0 ≤ τ →
      G.shapley G.nashEmissions i (G.coopStock eI τ) τ =
        A + B * stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) τ := by
    intro i
    obtain ⟨A, B, hAB⟩ := shapley_affine hG i
    exact ⟨A, B, fun τ hτ => by rw [hAB, coopStock_eq hG heI hτ]⟩
  have h0 : ∀ i, G.shapley G.nashEmissions i G.initialStock 0 =
      G.shapley G.nashEmissions i (G.coopStock eI 0) 0 := fun i => by rw [coopStock_zero]
  refine ⟨fun i => ?_, fun i t ht => ?_⟩
  · obtain ⟨A, B, hψ⟩ := key i
    obtain ⟨-, hint, hIoi, -⟩ := idp_affine hρ hδ hψ
    exact ⟨hint, (h0 i).trans hIoi⟩
  · obtain ⟨A, B, hψ⟩ := key i
    obtain ⟨-, -, -, hfin⟩ := idp_affine hρ hδ hψ
    obtain ⟨hii, heq⟩ := hfin t ht
    exact ⟨hii, (h0 i).trans heq⟩

/-- The sizes of four coalitions that meet as `K ∪ M`, `K ∩ M`, `K`, `M`: with `a = |K ∩ M|`,
`|K| = a + p`, `|M| = a + q` and `|K ∪ M| = a + p + q`,
`f(a + p + q) + f(a) - f(a + p) - f(a + q) = π² / (ρ γ (ρ + δ)²) · p q (2 - 3a - 3(p + q)/2)`
for (13) as a function `f` of the size. -/
theorem sizeValue_convex {G : Game} (hG : G.Valid) (S : ℝ) (a p q : ℕ) :
    G.sizeValue S (a + p + q) + G.sizeValue S a ≤
      G.sizeValue S (a + p) + G.sizeValue S (a + q) := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have hγ := hG.costCoeff_pos
  have hπ := hG.damageCoeff_pos
  have key : G.sizeValue S (a + p + q) + G.sizeValue S a -
      (G.sizeValue S (a + p) + G.sizeValue S (a + q)) =
      G.damageCoeff ^ 2 / (G.discountRate * G.costCoeff *
        (G.discountRate + G.absorptionRate) ^ 2) *
        ((p : ℝ) * q * (2 - 3 * a - 3 * (p + q) / 2)) := by
    unfold sizeValue
    push_cast
    have : G.discountRate + G.absorptionRate ≠ 0 := by linarith
    field_simp
    ring
  have hc0 : 0 ≤ G.damageCoeff ^ 2 / (G.discountRate * G.costCoeff *
      (G.discountRate + G.absorptionRate) ^ 2) := by positivity
  have hpq : (p : ℝ) * q * (2 - 3 * a - 3 * (p + q) / 2) ≤ 0 := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    rcases Nat.eq_zero_or_pos q with hq | hq
    · simp [hq]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have : 2 - 3 * (a : ℝ) - 3 * (p + q) / 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  have := mul_nonpos_of_nonneg_of_nonpos hc0 hpq
  linarith

theorem convexGame : Stmt_convexGame := by
  refine ⟨⟨exampleGame, exampleGame_valid, exampleGame_interior⟩,
    fun (G : Game) hG hI => ⟨exists_isConstantFNE hG, fun eN heN S t _ _ K M => ?_⟩⟩
  rw [isConstantFNE_iff hG] at heN
  subst heN
  have hv : ∀ L : Finset (Fin G.numPlayers),
      G.charFun G.nashEmissions L S t = G.sizeValue S L.card := fun L => by
    rw [charFun_interior hG hI]; rfl
  rw [hv, hv, hv, hv]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card (Finset.inter_subset_left
    (s₁ := K) (s₂ := M)))
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card (Finset.inter_subset_right
    (s₁ := K) (s₂ := M)))
  have hu := Finset.card_union_add_card_inter K M
  have hd : (K ∪ M).card = (K ∩ M).card + p + q := by omega
  rw [hd, hp, hq]
  exact sizeValue_convex hG S _ p q

end LoopGT.PollutionShapley
