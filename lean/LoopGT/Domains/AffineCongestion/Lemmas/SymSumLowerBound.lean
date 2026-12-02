module

public import LoopGT.Domains.AffineCongestion.Lemmas.Model

/-!
# Domain `affine_congestion`: the construction of [CK05], Theorem 4

A symmetric game with `N ≥ 1` players. The facilities are the triples `(j, a, b)` of players:
`(j, i, i)` is the facility `s_{j,i}` of [CK05] with slope `α_1 = N + 2`, and `(j, a, b)` with
`a ≠ b` is one of the two copies of the facility of `j` and the pair `{a, b}`, with slope `1`
(so that each pair carries the paper's `α_2 = 2`). The common strategies are

* `P_j = {(j, a, b)}`: every facility of index `j`;
* `A_i = {(j, a, b) : a = i or b = i}`.

At `A` the diagonal facilities carry one player and the others two, so every player pays
`N (5N - 2)`; at `P` every facility carries one player, so every player pays `N (2N + 1)`. A
switch from `A_i` to `P_j` costs exactly `N (5N - 2)`, and a switch to `A_k` costs at least
`c_k(A) = N (5N - 2)`, so `A` is a pure Nash equilibrium.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace SymSumLowerBound

variable (N : ℕ)

/-- The facilities `(j, a, b)`. -/
abbrev Fac : Type := Fin N × Fin N × Fin N

/-- The pairs `(a, b)` with `a = i` or `b = i`. -/
def cross (i : Fin N) : Finset (Fin N × Fin N) := univ.filter fun p => p.1 = i ∨ p.2 = i

/-- The strategy `P_j`: every facility of index `j`. -/
def optStrat (j : Fin N) : Finset (Fac N) := {j} ×ˢ univ

/-- The strategy `A_i`: the facilities `(j, a, b)` with `a = i` or `b = i`. -/
def eqStrat (i : Fin N) : Finset (Fac N) := univ ×ˢ cross N i

/-- The slope: `N + 2` on the diagonal `a = b`, `1` elsewhere. -/
def slope (f : Fac N) : ℝ := if f.2.1 = f.2.2 then (N : ℝ) + 2 else 1

/-- The symmetric game: every player may choose any `P_j` or any `A_i`. -/
def model : Model (Fin N) (Fac N) where
  strategies _ := univ.image (optStrat N) ∪ univ.image (eqStrat N)
  slope := slope N
  intercept _ := 0

/-- At `A`, a diagonal facility carries one player and every other facility two. -/
theorem load_eqStrat (f : Fac N) :
    (Model.load (eqStrat N) f : ℝ) = if f.2.1 = f.2.2 then 1 else 2 := by
  rw [Model.load_eq_sum]
  simp only [eqStrat, cross, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨j, a, b⟩ := f
  by_cases hab : a = b
  · subst hab
    simp
  · have h : ∀ x : Fin N, (if a = x ∨ b = x then (1 : ℝ) else 0) =
        (if a = x then 1 else 0) + (if b = x then 1 else 0) := fun x => by
      by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hab]
    norm_num

/-- At `P`, every facility carries one player. -/
theorem load_optStrat (f : Fac N) : (Model.load (optStrat N) f : ℝ) = 1 := by
  rw [Model.load_eq_sum]
  obtain ⟨j, p⟩ := f
  simp only [optStrat, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
  simp

/-- The latency of a facility at the equilibrium: `N + 2` on the diagonal, `2` elsewhere. -/
def eqLat (p : Fin N × Fin N) : ℝ := if p.1 = p.2 then (N : ℝ) + 2 else 2

/-- `a_f n_f(A) + b_f` for every facility. -/
theorem latency_eqStrat (f : Fac N) :
    (model N).latency f (Model.load (eqStrat N) f) = eqLat N f.2 := by
  unfold Model.latency eqLat
  rw [load_eqStrat]
  simp only [model, slope]
  split_ifs <;> ring

theorem cost_eqStrat (i : Fin N) : (model N).cost (eqStrat N) i = N * (5 * N - 2) := by
  unfold Model.cost
  simp_rw [latency_eqStrat]
  rw [eqStrat, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, cross, Finset.sum_filter, Fintype.sum_prod_type, sum_cross]
  simp only [eqLat, sum_ite_eq_row, sum_ite_eq_col, ite_true]
  ring

theorem cost_optStrat (j : Fin N) : (model N).cost (optStrat N) j = N * (2 * N + 1) := by
  unfold Model.cost Model.latency
  simp_rw [load_optStrat]
  rw [optStrat, Finset.sum_product, Finset.sum_singleton, ← Finset.univ_product_univ,
    Finset.sum_product]
  simp only [model, slope, mul_one, add_zero, sum_ite_eq_row]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cost_deviate_optStrat (i j : Fin N) :
    (model N).cost (Function.update (eqStrat N) i (optStrat N j)) i = N * (5 * N - 2) := by
  rw [Model.cost_update]
  simp_rw [latency_eqStrat]
  rw [optStrat, Finset.sum_product, Finset.sum_singleton, ← Finset.univ_product_univ,
    Finset.sum_product]
  dsimp only
  have h : ∀ a b : Fin N, (eqLat N (a, b) +
      if (j, a, b) ∈ eqStrat N i then 0 else (model N).slope (j, a, b)) =
      (if a = b then (N : ℝ) + 2 else 2) + (if a = b then (N : ℝ) + 2 else 1) -
        (if a = i ∨ b = i then (if a = b then (N : ℝ) + 2 else 1) else 0) := fun a b => by
    simp only [eqStrat, cross, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      model, slope, eqLat]
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_cross, sum_ite_eq_row,
    sum_ite_eq_col, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem slope_nonneg (f : Fac N) : 0 ≤ (model N).slope f := by
  simp only [model, slope]
  split_ifs <;> positivity

theorem isNash : ∀ x, ∀ T ∈ (model N).strategies x,
    (model N).cost (eqStrat N) x ≤ (model N).cost (Function.update (eqStrat N) x T) x := by
  intro x T hT
  simp only [model, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hT
  rcases hT with ⟨j, rfl⟩ | ⟨i', rfl⟩
  · rw [cost_deviate_optStrat, cost_eqStrat]
  · rw [Model.cost_update, cost_eqStrat, ← cost_eqStrat N i']
    unfold Model.cost
    refine Finset.sum_le_sum fun f _ => ?_
    have := slope_nonneg N f
    split_ifs <;> linarith

theorem valid {N : ℕ} (hN : 1 ≤ N) : ((model N).toGame (Equiv.refl (Fin N))).Valid :=
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  (model N).valid_toGame _
    (fun _ => ⟨optStrat N ⟨0, hN⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))⟩)
    (slope_nonneg N) (fun _ => le_rfl)

theorem isSymmetric : ((model N).toGame (Equiv.refl (Fin N))).IsSymmetric :=
  (model N).isSymmetric_toGame _ fun _ _ => rfl

/-- [CK05], Theorem 4: for `N ≥ 1`, a valid symmetric game with `N` players and a pure Nash
equilibrium whose sum social cost is `(5N - 2)/(2N + 1)` times that of another profile. -/
theorem sumExceeds_of_lt {N : ℕ} (hN : 1 ≤ N) {b : ℝ}
    (hb : b < (5 * (N : ℝ) - 2) / (2 * (N : ℝ) + 1)) :
    sumExceeds ((model N).toGame (Equiv.refl (Fin N))) b := by
  refine ⟨(model N).lift _ (eqStrat N),
    (model N).isPureNash_lift _ (fun _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))) (isNash N),
    (model N).lift _ (optStrat N), (model N).isProfile_lift _ (fun _ => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
  rw [Model.sumCost_lift, Model.sumCost_lift]
  simp only [cost_eqStrat, cost_optStrat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [lt_div_iff₀ (by positivity)] at hb
  have hNN : (0 : ℝ) < N * N := by positivity
  nlinarith [mul_lt_mul_of_pos_left hb hNN]

end SymSumLowerBound
end LoopGT.AffineCongestion
