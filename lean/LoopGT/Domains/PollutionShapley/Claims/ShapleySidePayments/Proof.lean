module

public import LoopGT.Domains.PollutionShapley.Claims.ShapleySidePayments
public import LoopGT.Domains.PollutionShapley.Claims.ShapleySidePayments.Index
public import LoopGT.Domains.PollutionShapley.Claims.ShapleySidePayments.Formula
public import LoopGT.Domains.PollutionShapley.Claims.MinimaxShapleyShift.Weights
public import LoopGT.Domains.PollutionShapley.Lemmas.Cooperative

/-!
# Claim `shapley_side_payments`: proof

Agent-editable. `shapleySidePayments` proves `Stmt_shapleySidePayments`. Helper lemmas go here or
in other files of this folder, in the claim's namespace. The domain's module does not depend on
this file: `python -m loopgt audit pollution_shapley` builds it on its own.

The proof. At the Nash equilibrium `v(K, S, t) = valueConst K + a_{|K|} S` (`Game.charFun_eq`),
and `valueConst K = γ a² / ρ · w(K)` with the scaled game `w` of `Formula.lean`, at
`x_l = ē_l / a`. So `φ_i(S, t) = γ a² / ρ · φ_i(w) + π S / (ρ + δ)`, and `scaledShapley_eq` gives
`φ_i(w)` as player `i`'s own cooperative flow cost `min(x_i, n)² / 2 + Σ_l max(x_l - n, 0)` plus
`D_n(x_i) - (1/n) Σ_l D_n(x_l)`. Every optimal profile of the grand coalition equals the constant
optimum almost everywhere, so `W_i(e; S, t)` is the cost at the constant optimum. The IDP follows
from `idp_affine`. The order, the case of equality and the sign of the IDP follow from the
properties of `D_n` in `Index.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.ShapleySidePayments

open LoopGT.PollutionShapley
open LoopGT.PollutionShapley.MinimaxShapleyShift
open MeasureTheory Set Finset
open LoopGT.PollutionShapley.Game

variable {G : Game}

/-! ### The threshold and the scaled emissions -/

theorem nashThreshold_pos (hG : G.Valid) : 0 < nashThreshold G := by
  have := hG.damageCoeff_pos; have := hG.costCoeff_pos
  have := hG.discountRate_pos; have := hG.absorptionRate_pos
  unfold nashThreshold; positivity

theorem damageCoeff_eq (hG : G.Valid) :
    G.damageCoeff = G.costCoeff * nashThreshold G * (G.discountRate + G.absorptionRate) := by
  have := hG.costCoeff_pos
  have := hG.discountRate_pos; have := hG.absorptionRate_pos
  unfold nashThreshold; field_simp

theorem margDamage_eq (hG : G.Valid) (k : ℕ) :
    G.margDamage k = k * G.costCoeff * nashThreshold G := by
  have := hG.discountRate_pos; have := hG.absorptionRate_pos
  unfold margDamage; rw [damageCoeff_eq hG]; field_simp

theorem maxEmission_eq (hG : G.Valid) (i : Fin G.numPlayers) :
    G.maxEmission i = nashThreshold G * scaledEmission G i := by
  unfold scaledEmission; field_simp [(nashThreshold_pos hG).ne']

theorem scaledEmission_nonneg (hG : G.Valid) (i : Fin G.numPlayers) :
    0 ≤ scaledEmission G i :=
  div_nonneg (hG.maxEmission_nonneg i) (nashThreshold_pos hG).le

theorem max_zero_mul_sub {a x k : ℝ} (ha : 0 < a) : max 0 (a * x - k * a) = a * max (x - k) 0 := by
  rcases le_total x k with h | h
  · rw [max_eq_left (by nlinarith), max_eq_right (by linarith), mul_zero]
  · rw [max_eq_right (by nlinarith), max_eq_left (by linarith)]; ring

theorem optEmission_eq (hG : G.Valid) (k : ℕ) (i : Fin G.numPlayers) :
    G.optEmission k i = nashThreshold G * max (scaledEmission G i - k) 0 := by
  have hγ := hG.costCoeff_pos
  unfold optEmission
  rw [margDamage_eq hG, maxEmission_eq hG,
    show (k : ℝ) * G.costCoeff * nashThreshold G / G.costCoeff = k * nashThreshold G by
      field_simp]
  exact max_zero_mul_sub (nashThreshold_pos hG)

theorem coopEmissions_eq (hG : G.Valid) (j : Fin G.numPlayers) :
    G.coopEmissions j = nashThreshold G * max (scaledEmission G j - G.numPlayers) 0 := by
  simp only [coopEmissions, bestEmissions, Finset.mem_univ, ite_true, Finset.card_univ,
    Fintype.card_fin]
  exact optEmission_eq hG _ j

theorem coopEmission_eq (hG : G.Valid) (j : Fin G.numPlayers) :
    coopEmission G j = nashThreshold G * max (scaledEmission G j - G.numPlayers) 0 := by
  unfold coopEmission
  rw [maxEmission_eq hG]
  exact max_zero_mul_sub (nashThreshold_pos hG)

theorem kink_eq_sq_add (x k : ℝ) : kink x k = (max (x - k) 0 - x) ^ 2 / 2 + k * max (x - k) 0 := by
  unfold kink
  rcases le_total x k with h | h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

theorem sq_max_sub_self (x k : ℝ) : (max (x - k) 0 - x) ^ 2 = (min x k) ^ 2 := by
  rcases le_total x k with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-! ### The Shapley value -/

/-- The flow of a member of a coalition of `k` players, in units of `γ a²`. -/
theorem memberFlow_eq (hG : G.Valid) (k : ℕ) (i : Fin G.numPlayers) :
    G.emissionCost i (G.optEmission k i) + G.margDamage k * G.optEmission k i =
      G.costCoeff * nashThreshold G ^ 2 * kink (scaledEmission G i) k := by
  rw [optEmission_eq hG, margDamage_eq hG, kink_eq_sq_add]
  unfold emissionCost
  rw [maxEmission_eq hG]
  ring

/-- `valueConst K = γ a² / ρ · w(K)`. -/
theorem valueConst_eq (hG : G.Valid) (K : Finset (Fin G.numPlayers)) :
    G.valueConst K = G.costCoeff * nashThreshold G ^ 2 / G.discountRate *
      scaledValue (scaledEmission G) K := by
  have hρ := hG.discountRate_pos
  unfold valueConst flowCost scaledValue
  have hmem : ∑ i ∈ K, G.emissionCost i (G.bestEmissions K G.nashEmissions i) =
      ∑ i ∈ K, G.emissionCost i (G.optEmission K.card i) :=
    sum_congr rfl (fun i hi => by simp [bestEmissions, hi])
  have hsum : ∑ j, G.bestEmissions K G.nashEmissions j =
      ∑ j ∈ K, G.optEmission K.card j + ∑ j ∈ Kᶜ, G.optEmission 1 j := by
    rw [← sum_add_sum_compl K]
    congr 1
    · exact sum_congr rfl (fun i hi => by simp [bestEmissions, hi])
    · exact sum_congr rfl (fun i hi => by
        simp [bestEmissions, (Finset.mem_compl.mp hi), nashEmissions])
  rw [hmem, hsum, mul_add, mul_sum, ← add_assoc, ← sum_add_distrib]
  have h1 : ∑ i ∈ K, (G.emissionCost i (G.optEmission K.card i) +
      G.margDamage K.card * G.optEmission K.card i) =
      G.costCoeff * nashThreshold G ^ 2 * ∑ l ∈ K, kink (scaledEmission G l) K.card := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => memberFlow_eq hG _ i)
  have h2 : G.margDamage K.card * ∑ j ∈ Kᶜ, G.optEmission 1 j =
      G.costCoeff * nashThreshold G ^ 2 *
        ((K.card : ℝ) * ∑ l ∈ Kᶜ, max (scaledEmission G l - 1) 0) := by
    rw [margDamage_eq hG, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [optEmission_eq hG]; push_cast; ring
  rw [h1, h2]
  field_simp

/-- At the Nash equilibrium, `φ_i(S, t) = γ a² / ρ · φ_i(w) + π S / (ρ + δ)`. -/
theorem shapley_eq (hG : G.Valid) (i : Fin G.numPlayers) (S t : ℝ) :
    G.shapley G.nashEmissions i S t =
      G.costCoeff * nashThreshold G ^ 2 / G.discountRate * scaledShapley (scaledEmission G) i +
        G.damageCoeff / (G.discountRate + G.absorptionRate) * S := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have hw := sum_weight i
  unfold weight at hw
  unfold shapley scaledShapley
  rw [mul_sum, show G.damageCoeff / (G.discountRate + G.absorptionRate) * S =
    (∑ K ∈ (univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
      ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
        (G.numPlayers.factorial : ℝ)) * (G.damageCoeff / (G.discountRate + G.absorptionRate) * S)
    by rw [hw, one_mul], sum_mul, ← sum_add_distrib]
  refine sum_congr rfl (fun K hK => ?_)
  have hiK : i ∈ K := (mem_filter.mp hK).2
  have hk1 : 1 ≤ K.card := card_pos.mpr ⟨i, hiK⟩
  rw [charFun_eq hG, charFun_eq hG, valueConst_eq hG, valueConst_eq hG, card_erase_of_mem hiK]
  unfold margDamage
  rw [Nat.cast_sub hk1]
  field_simp
  ring

/-! ### The cost of a player under the cooperative optimum -/

theorem sum_coopEmissions (hG : G.Valid) :
    ∑ j, G.coopEmissions j =
      nashThreshold G * ∑ l, max (scaledEmission G l - G.numPlayers) 0 := by
  rw [mul_sum]; exact sum_congr rfl (fun j _ => coopEmissions_eq hG j)

/-- The cost of a player is the same under every optimal profile of the grand coalition. -/
theorem playerCost_eq_const (hG : G.Valid) {e : G.Emissions} {S t : ℝ}
    (h : G.IsCooperativeOptimal e S t) (i : Fin G.numPlayers) :
    G.playerCost i e S t = G.playerCost i (G.constEmissions G.coopEmissions) S t := by
  have hc := (isCooperativeOptimal_coop hG S t).1
  unfold playerCost
  rw [(coalitionCost_eq hG (fun i => (h.1 i).1) (abs_le_of_admissible hG h.1) {i} S t).2,
    (coalitionCost_eq hG (fun i => (hc i).1) (abs_le_of_admissible hG hc) {i} S t).2]
  congr 1
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp (ae_eq_coop_of_isCooperativeOptimal hG h)
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [hae] with τ hτ hτt
  have : (fun j => e j τ) = fun j => G.constEmissions G.coopEmissions j τ :=
    funext fun j => by rw [hτ hτt j]; rfl
  rw [this]

/-- `W_i(e; S, t) = γ a² / ρ · (min(x_i, n)² / 2 + Σ_l max(x_l - n, 0)) + π S / (ρ + δ)`. -/
theorem playerCost_coop (hG : G.Valid) {e : G.Emissions} {S t : ℝ}
    (h : G.IsCooperativeOptimal e S t) (i : Fin G.numPlayers) :
    G.playerCost i e S t =
      G.costCoeff * nashThreshold G ^ 2 / G.discountRate *
        ((min (scaledEmission G i) G.numPlayers) ^ 2 / 2 +
          ∑ l, max (scaledEmission G l - G.numPlayers) 0) +
        G.damageCoeff / (G.discountRate + G.absorptionRate) * S := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  rw [playerCost_eq_const hG h, playerCost, coalitionCost_const hG]
  unfold flowCost
  simp only [sum_singleton, Finset.card_singleton, margDamage_eq hG]
  rw [sum_coopEmissions hG, coopEmissions_eq hG]
  unfold emissionCost
  rw [maxEmission_eq hG, ← sq_max_sub_self, damageCoeff_eq hG]
  field_simp
  ring

/-- `φ_i(S, t) = W_i(e; S, t) + τ_i`. -/
theorem shapley_eq_playerCost (hG : G.Valid) {e : G.Emissions} {S t : ℝ}
    (h : G.IsCooperativeOptimal e S t) (i : Fin G.numPlayers) :
    G.shapley G.nashEmissions i S t = G.playerCost i e S t + transfer G i := by
  rw [shapley_eq hG, playerCost_coop hG h,
    scaledShapley_eq _ (scaledEmission_nonneg hG) i]
  unfold transfer
  ring

theorem sum_transfer (hG : G.Valid) : ∑ i, transfer G i = 0 := by
  have hn : (G.numPlayers : ℝ) ≠ 0 := by exact_mod_cast hG.numPlayers_pos.ne'
  unfold transfer
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-! ### The IDP -/

theorem idp_eq (hG : G.Valid) {eI : G.Emissions}
    (heI : G.IsCooperativeOptimal eI G.initialStock 0) (i : Fin G.numPlayers) {t : ℝ}
    (ht : 0 ≤ t) :
    G.idp G.nashEmissions eI i t = G.emissionCost i (coopEmission G i) +
      G.damageCost (G.coopStock eI t) + G.discountRate * transfer G i := by
  have hρ := hG.discountRate_pos
  have hδ := hG.absorptionRate_pos
  have hψ : ∀ τ, 0 ≤ τ → G.shapley G.nashEmissions i (G.coopStock eI τ) τ =
      G.costCoeff * nashThreshold G ^ 2 / G.discountRate * scaledShapley (scaledEmission G) i +
        G.damageCoeff / (G.discountRate + G.absorptionRate) *
          stockPath G.absorptionRate G.initialStock (∑ j, G.coopEmissions j) τ := by
    intro τ hτ
    rw [shapley_eq hG, coopStock_eq hG heI hτ]
  unfold idp
  rw [(idp_affine hρ hδ hψ).1 t ht, ← coopStock_eq hG heI ht]
  generalize G.coopStock eI t = Sp
  rw [scaledShapley_eq _ (scaledEmission_nonneg hG) i, sum_coopEmissions hG, coopEmission_eq hG]
  unfold emissionCost damageCost transfer
  rw [maxEmission_eq hG, ← sq_max_sub_self, damageCoeff_eq hG]
  field_simp
  ring

/-! ### Order and equality of the side payments -/

theorem transferCoeff_pos (hG : G.Valid) :
    0 < G.costCoeff * nashThreshold G ^ 2 / G.discountRate := by
  have := hG.costCoeff_pos; have := hG.discountRate_pos; have := nashThreshold_pos hG
  positivity

theorem transfer_sub (i j : Fin G.numPlayers) :
    transfer G j - transfer G i = G.costCoeff * nashThreshold G ^ 2 / G.discountRate *
      (transferIndex G.numPlayers (scaledEmission G j) -
        transferIndex G.numPlayers (scaledEmission G i)) := by
  unfold transfer; ring

theorem eq_of_numPlayers_eq_one (hn : G.numPlayers = 1) (i j : Fin G.numPlayers) : i = j :=
  Fin.ext (by have := i.isLt; have := j.isLt; omega)

theorem two_le_numPlayers (hG : G.Valid) (hn : G.numPlayers ≠ 1) : 2 ≤ G.numPlayers := by
  have := hG.numPlayers_pos; omega

theorem transfer_anti (hG : G.Valid) (i j : Fin G.numPlayers)
    (h : G.maxEmission i ≤ G.maxEmission j) : transfer G j ≤ transfer G i := by
  by_cases hn : G.numPlayers = 1
  · rw [eq_of_numPlayers_eq_one hn i j]
  have hxy : scaledEmission G i ≤ scaledEmission G j :=
    div_le_div_of_nonneg_right h (nashThreshold_pos hG).le
  have hD := transferIndex_antitone (two_le_numPlayers hG hn) (scaledEmission_nonneg hG i) hxy
  have := mul_nonpos_of_nonneg_of_nonpos (transferCoeff_pos hG).le (sub_nonpos.mpr hD)
  linarith [transfer_sub i j]

theorem transfer_strict (hG : G.Valid) (i j : Fin G.numPlayers)
    (h : G.maxEmission i < G.maxEmission j)
    (hi : G.maxEmission i < (G.numPlayers : ℝ) * nashThreshold G)
    (hj : nashThreshold G < G.maxEmission j) : transfer G j < transfer G i := by
  have ha := nashThreshold_pos hG
  by_cases hn : G.numPlayers = 1
  · rw [eq_of_numPlayers_eq_one hn i j] at h; exact absurd h (lt_irrefl _)
  have hxy : scaledEmission G i < scaledEmission G j := div_lt_div_of_pos_right h ha
  have hxn : scaledEmission G i < G.numPlayers := (div_lt_iff₀ ha).mpr hi
  have hy1 : 1 < scaledEmission G j := (one_lt_div ha).mpr hj
  have hD := transferIndex_strict (two_le_numPlayers hG hn) (scaledEmission_nonneg hG i) hxy
    hxn hy1
  have := mul_neg_of_pos_of_neg (transferCoeff_pos hG) (sub_neg.mpr hD)
  linarith [transfer_sub i j]

theorem transfer_zero_iff (hG : G.Valid) :
    (∀ i, transfer G i = 0) ↔
      ∀ i j, transferIndex G.numPlayers (scaledEmission G i) =
        transferIndex G.numPlayers (scaledEmission G j) := by
  have hc := transferCoeff_pos hG
  constructor
  · intro h i j
    have := transfer_sub j i
    rw [h i, h j, sub_zero, eq_comm, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hc.ne'
    · linarith
  · intro h i
    have hn : (G.numPlayers : ℝ) ≠ 0 := by exact_mod_cast hG.numPlayers_pos.ne'
    unfold transfer
    rw [sum_congr rfl (fun j _ => h j i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem index_const_iff {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∀ i j, transferIndex n (x i) = transferIndex n (x j)) ↔
      (∀ i, x i ≤ 1) ∨ (∀ i, (n : ℝ) ≤ x i) ∨ ∀ i j, x i = x j := by
  constructor
  · intro h
    obtain ⟨i0, hi0⟩ := Finite.exists_min x
    obtain ⟨j0, hj0⟩ := Finite.exists_max x
    rcases (transferIndex_eq_iff hn (hx i0) (hx j0)).mp (h i0 j0) with ⟨-, h1⟩ | ⟨h1, -⟩ | h1
    · exact Or.inl fun i => (hj0 i).trans h1
    · exact Or.inr (Or.inl fun i => h1.trans (hi0 i))
    · refine Or.inr (Or.inr fun i j => ?_)
      have := hi0 i; have := hj0 i; have := hi0 j; have := hj0 j
      linarith
  · rintro (h | h | h) i j <;> refine (transferIndex_eq_iff hn (hx i) (hx j)).mpr ?_
    · exact Or.inl ⟨h i, h j⟩
    · exact Or.inr (Or.inl ⟨h i, h j⟩)
    · exact Or.inr (Or.inr (h i j))

theorem transfer_zero_iff' (hG : G.Valid) :
    (∀ i, transfer G i = 0) ↔
      ((∀ i, G.maxEmission i ≤ nashThreshold G) ∨ G.InteriorEmissions ∨
        ∀ i j, G.maxEmission i = G.maxEmission j) := by
  have ha := nashThreshold_pos hG
  by_cases hn : G.numPlayers = 1
  · constructor
    · intro _
      exact Or.inr (Or.inr fun i j => by rw [eq_of_numPlayers_eq_one hn i j])
    · intro _
      exact (transfer_zero_iff hG).mpr fun i j => by rw [eq_of_numPlayers_eq_one hn i j]
  have : Nonempty (Fin G.numPlayers) := ⟨⟨0, hG.numPlayers_pos⟩⟩
  rw [transfer_zero_iff hG, index_const_iff (two_le_numPlayers hG hn) _
    (scaledEmission_nonneg hG)]
  have h1 : ∀ i, scaledEmission G i ≤ 1 ↔ G.maxEmission i ≤ nashThreshold G :=
    fun i => div_le_one ha
  have h2 : ∀ i, (G.numPlayers : ℝ) ≤ scaledEmission G i ↔
      (G.numPlayers : ℝ) * G.damageCoeff / (G.costCoeff * (G.discountRate + G.absorptionRate))
        ≤ G.maxEmission i := by
    intro i
    rw [mul_div_assoc, ← nashThreshold]
    exact le_div_iff₀ ha
  have h3 : ∀ i j, scaledEmission G i = scaledEmission G j ↔
      G.maxEmission i = G.maxEmission j := fun i j => div_left_inj₀ ha.ne'
  simp only [h1, h2, h3, InteriorEmissions]

/-! ### The sign of the IDP -/

/-- In units of `γ a²`, the IDP without the stock term. -/
theorem idp_eq_bracket (hG : G.Valid) (i : Fin G.numPlayers) :
    G.emissionCost i (coopEmission G i) + G.discountRate * transfer G i =
      G.costCoeff * nashThreshold G ^ 2 *
        ((min (scaledEmission G i) G.numPlayers) ^ 2 / 2 +
          transferIndex G.numPlayers (scaledEmission G i) -
          (∑ j, transferIndex G.numPlayers (scaledEmission G j)) / (G.numPlayers : ℝ)) := by
  have hρ := hG.discountRate_pos
  unfold emissionCost transfer
  rw [coopEmission_eq hG, maxEmission_eq hG, ← sq_max_sub_self]
  field_simp
  ring

theorem bracket_nonneg (hG : G.Valid) (hn4 : G.numPlayers ≤ 4) (i : Fin G.numPlayers) :
    0 ≤ (min (scaledEmission G i) G.numPlayers) ^ 2 / 2 +
      transferIndex G.numPlayers (scaledEmission G i) -
      (∑ j, transferIndex G.numPlayers (scaledEmission G j)) / (G.numPlayers : ℝ) := by
  by_cases hn : G.numPlayers = 1
  · rw [sum_eq_single i (fun j _ hj => absurd (eq_of_numPlayers_eq_one hn j i) hj)
      (fun h => absurd (Finset.mem_univ i) h), hn]
    simp only [Nat.cast_one, div_one]
    nlinarith [sq_nonneg (min (scaledEmission G i) 1)]
  have hn2 := two_le_numPlayers hG hn
  have hnpos : (0 : ℝ) < G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have hsum : ∑ j, transferIndex G.numPlayers (scaledEmission G j) ≤
      transferIndex G.numPlayers (scaledEmission G i) := by
    rw [← add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ univ.erase i, transferIndex G.numPlayers (scaledEmission G j) ≤ 0 :=
      sum_nonpos fun j _ => transferIndex_nonpos hn2 (scaledEmission_nonneg hG j)
    linarith
  have hmean := div_le_div_of_nonneg_right hsum hnpos.le
  have hfloor := idp_floor_nonneg hn2 hn4 (scaledEmission_nonneg hG i)
  have : (1 - 1 / (G.numPlayers : ℝ)) * transferIndex G.numPlayers (scaledEmission G i) =
      transferIndex G.numPlayers (scaledEmission G i) -
        transferIndex G.numPlayers (scaledEmission G i) / G.numPlayers := by
    field_simp
  linarith

theorem idp_nonneg (hG : G.Valid) (hn4 : G.numPlayers ≤ 4) {eI : G.Emissions}
    (heI : G.IsCooperativeOptimal eI G.initialStock 0) (i : Fin G.numPlayers) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ G.idp G.nashEmissions eI i t := by
  rw [idp_eq hG heI i ht, add_right_comm, idp_eq_bracket hG i]
  have hC : 0 ≤ ∑ j, G.coopEmissions j := sum_nonneg fun j _ =>
    (bestEmissions_bounds hG _ (fun j hj => absurd (Finset.mem_univ j) hj) j).1
  have hS : 0 ≤ G.coopStock eI t := by
    rw [coopStock_eq hG heI ht]
    exact stockPath_nonneg hG.absorptionRate_pos hG.initialStock_nonneg hC ht
  have := hG.costCoeff_pos
  have := hG.damageCoeff_pos
  have := nashThreshold_pos hG
  have := bracket_nonneg hG hn4 i
  unfold damageCost
  positivity

/-! ### Witnesses -/

/-- The games of the witnesses: `n` players, `ρ = δ = γ = 1`, `π = 2` (so `a = 1`), `ē = e`,
`S^0 = 0`. -/
def exGame (n : ℕ) (e : Fin n → ℝ) : Game where
  numPlayers := n
  discountRate := 1
  absorptionRate := 1
  costCoeff := 1
  damageCoeff := 2
  maxEmission := e
  initialStock := 0

theorem exGame_valid {n : ℕ} (hn : 0 < n) {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i) :
    (exGame n e).Valid where
  numPlayers_pos := hn
  discountRate_pos := one_pos
  absorptionRate_pos := one_pos
  costCoeff_pos := one_pos
  damageCoeff_pos := two_pos
  maxEmission_nonneg := he
  initialStock_nonneg := le_rfl

theorem exGame_threshold (n : ℕ) (e : Fin n → ℝ) : nashThreshold (exGame n e) = 1 := by
  unfold nashThreshold exGame; norm_num

theorem exGame_scaled (n : ℕ) (e : Fin n → ℝ) (i : Fin n) :
    scaledEmission (exGame n e) i = e i := by
  unfold scaledEmission; rw [exGame_threshold, div_one]; rfl

theorem exGame_scaled' (n : ℕ) (e : Fin n → ℝ) : scaledEmission (exGame n e) = e :=
  funext (exGame_scaled n e)

theorem exGame_transfer (n : ℕ) (e : Fin n → ℝ) (i : Fin n) :
    transfer (exGame n e) i = transferIndex n (e i) - (∑ j, transferIndex n (e j)) / n := by
  unfold transfer
  rw [exGame_threshold, exGame_scaled']
  change 1 * 1 ^ 2 / 1 * (transferIndex n (e i) - (∑ j : Fin n, transferIndex n (e j)) / (n : ℝ)) = _
  ring

/-- The two-player game `ē = (0, 2)`: player `0` pays `3/4`. -/
theorem witness_two :
    ∃ G : Game, G.Valid ∧ G.numPlayers = 2 ∧ ∃ i, transfer G i ≠ 0 := by
  have he : ∀ i, 0 ≤ (![0, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  refine ⟨exGame 2 ![0, 2], exGame_valid two_pos he, rfl, (0 : Fin 2), ?_⟩
  rw [exGame_transfer, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [transferIndex_of_le_one le_rfl zero_le_one, transferIndex_of_ge le_rfl (by norm_num)]
  norm_num

theorem neg_example {n : ℕ} (hn : 5 ≤ n) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ n ∧
      x ^ 2 / 2 + transferIndex n x - transferIndex n x / n < 0 := by
  rcases Nat.eq_or_lt_of_le hn with h5 | h6
  · subst h5
    refine ⟨7 / 3, by norm_num, by norm_num, ?_⟩
    rw [transferIndex_five]
    norm_num
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast h6
  have hn2 : 2 ≤ n := by omega
  set x : ℝ := ((n : ℝ) - 1) / 2 with hx
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hxn : x ≤ n := by rw [hx]; linarith
  refine ⟨x, by linarith, hxn, ?_⟩
  have hD := transferIndex_le_of_mem hn2 hx1 hxn
  have hpos : (0 : ℝ) < n := by linarith
  have h1 : transferIndex n x - transferIndex n x / n = (1 - 1 / (n : ℝ)) * transferIndex n x := by
    field_simp
  have hc : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hpos]; linarith
  have h2 := mul_le_mul_of_nonneg_left hD hc
  have h3 : (1 - 1 / (n : ℝ)) * (-((n : ℝ) / 2) * (x - 1)) = -(((n : ℝ) - 1) / 2) * (x - 1) := by
    field_simp
  rw [add_sub_assoc, h1]
  rw [h3] at h2
  have : x ^ 2 / 2 - (((n : ℝ) - 1) / 2) * (x - 1) = ((n : ℝ) - 1) * (5 - n) / 8 := by
    rw [hx]; ring
  nlinarith

/-- For every `n ≥ 5`, the game `ē = (x, 0, ..., 0)` of `neg_example`. -/
theorem witness_neg {n : ℕ} (hn : 5 ≤ n) :
    LoopGT.Witness family (fun G => G.numPlayers = n ∧
      ∃ eN, G.IsConstantFNE eN ∧ ∃ eI : G.Emissions,
        G.IsCooperativeOptimal eI G.initialStock 0 ∧ ∃ i, G.idp eN eI i 0 < 0) := by
  obtain ⟨x, hx0, hxn, hneg⟩ := neg_example hn
  have hn0 : 0 < n := by omega
  set i0 : Fin n := ⟨0, hn0⟩
  set e : Fin n → ℝ := fun l => if l = i0 then x else 0 with he
  have he0 : ∀ l, 0 ≤ e l := fun l => by simp only [he]; split_ifs <;> simp [hx0]
  have hG := exGame_valid hn0 he0
  refine ⟨exGame n e, hG, rfl, _, (isConstantFNE_iff hG _).mpr rfl,
    _, isCooperativeOptimal_coop hG _ _, i0, ?_⟩
  rw [idp_eq hG (isCooperativeOptimal_coop hG _ _) i0 le_rfl, add_right_comm,
    idp_eq_bracket hG i0, coopStock_zero]
  have hsum : ∑ j, transferIndex n (scaledEmission (exGame n e) j) = transferIndex n x := by
    rw [exGame_scaled']
    change ∑ j : Fin n, transferIndex n (e j) = _
    rw [sum_eq_single i0]
    · simp [he]
    · intro j _ hj
      simp only [he, hj, ite_false]
      exact transferIndex_of_le_one (by omega) zero_le_one
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hs0 : scaledEmission (exGame n e) i0 = x := by rw [exGame_scaled]; simp [he]
  have hmin : min x (n : ℝ) = x := min_eq_left hxn
  change 1 * nashThreshold (exGame n e) ^ 2 *
      ((min (scaledEmission (exGame n e) i0) (n : ℝ)) ^ 2 / 2 +
        transferIndex n (scaledEmission (exGame n e) i0) -
        (∑ j, transferIndex n (scaledEmission (exGame n e) j)) / (n : ℝ)) + 2 * 0 < 0
  rw [hsum, hs0, hmin, exGame_threshold]
  linarith

/-! ### The claim -/

theorem shapleySidePayments : Stmt_shapleySidePayments := by
  obtain ⟨G2, hG2, hn2, hτ2⟩ := witness_two
  refine ⟨⟨G2, hG2, hτ2⟩, ⟨G2, hG2, trivial⟩, ?_, ⟨G2, hG2, show G2.numPlayers ≤ 4 by omega⟩, ?_,
    fun n hn => witness_neg hn⟩
  · rintro (G : Game) (hG : G.Valid) -
    refine ⟨exists_isConstantFNE hG, sum_transfer hG, fun eN heN => ?_, transfer_anti hG,
      transfer_strict hG, transfer_zero_iff' hG⟩
    rw [isConstantFNE_iff hG] at heN
    subst heN
    exact ⟨fun S t e he i => shapley_eq_playerCost hG he i,
      fun eI heI i t ht => idp_eq hG heI i ht⟩
  · rintro (G : Game) (hG : G.Valid) (hn4 : G.numPlayers ≤ 4) eN heN eI heI i t ht
    rw [isConstantFNE_iff hG] at heN
    subst heN
    exact idp_nonneg hG hn4 heI i ht

end LoopGT.PollutionShapley.ShapleySidePayments
