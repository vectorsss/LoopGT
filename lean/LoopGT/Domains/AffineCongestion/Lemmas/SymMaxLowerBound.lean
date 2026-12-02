module

public import LoopGT.Domains.AffineCongestion.Lemmas.Model

/-!
# Domain `affine_congestion`: the construction of [CK05], Theorem 8

A symmetric game with `N = n + 1 ≥ 3` players, after the construction of [CK05]: player `1`
(here `none`) and `n` more players (here `some i`). The facilities `(j, a, b)`, for a player `j`
and two of the other players `a` and `b`, carry the construction of Theorem 4 among the other
players, with slopes `α = (n - 1)(n + 6)` on the diagonal `a = b` and `γ = n - 2` elsewhere (the
paper's `α_1 = (N - 2)(N + 5)` and `α_2 = 2(N - 3)`, written with weights instead of copies). A
private facility with slope `β = n (n - 1)(5n + 6)` forms the strategy `B`. The common strategies
are the `P_j = {(j, a, b)}`, the `A_i = {(j, a, b) : a = i or b = i}` and `B`.

At the equilibrium `A` player `1` uses `B` and pays `β`; player `some i` uses `A_i` and pays
`(n + 1)(α + 4(n - 1)γ)`. At the optimum `P` every player pays `n (α + (n - 1)γ)`, so
`Max(A) / Max(P) = (5n + 6)/(2n + 4) = (5N + 1)/(2N + 2)`. Every unilateral switch costs at least
as much as the current strategy; the switches to `P_j` cost exactly as much.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace SymMaxLowerBound

variable (n : ℕ)

/-- The players: `none` is the paper's player `1`, `some i` one of the other `n` players. -/
abbrev Player : Type := Option (Fin n)

/-- The facilities: `inl (j, a, b)` for a player `j` and two of the other players `a`, `b`, and
`inr ()`, the private facility of the strategy `B`. -/
abbrev Fac : Type := (Option (Fin n) × (Fin n × Fin n)) ⊕ Unit

/-- The slope `α = (n - 1)(n + 6)` of the diagonal facilities `(j, a, a)`, the paper's
`α_1 = (N - 2)(N + 5)` for `N = n + 1`. -/
def α : ℝ := ((n : ℝ) - 1) * (n + 6)

/-- The slope `γ = n - 2` of the facilities `(j, a, b)` with `a ≠ b`; the two of a pair `{a, b}`
carry the paper's `α_2 = 2(N - 3)`. -/
def γ : ℝ := (n : ℝ) - 2

/-- The slope `β = n (n - 1)(5n + 6)` of the private facility: what player `1` would pay at the
equilibrium for a switch to `P_j`. -/
def β : ℝ := (n : ℝ) * (n - 1) * (5 * n + 6)

/-- The pairs `(a, b)` with `a = i` or `b = i`. -/
def cross (i : Fin n) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 = i ∨ p.2 = i

/-- The strategy `P_j`: the facilities `(j, a, b)`. -/
def optStrat (j : Player n) : Finset (Fac n) := ({j} ×ˢ univ).map Function.Embedding.inl

/-- The strategy `A_i`: the facilities `(j, a, b)` with `a = i` or `b = i`. -/
def eqStrat (i : Fin n) : Finset (Fac n) := (univ ×ˢ cross n i).map Function.Embedding.inl

/-- The strategy `B`: the private facility. -/
def privStrat : Finset (Fac n) := {Sum.inr ()}

/-- The slope of `(j, a, b)`. -/
def pairSlope (p : Fin n × Fin n) : ℝ := if p.1 = p.2 then α n else γ n

/-- The symmetric game: every player may choose any `P_j`, any `A_i` or `B`. -/
def model : Model (Player n) (Fac n) where
  strategies _ := univ.image (optStrat n) ∪ univ.image (eqStrat n) ∪ {privStrat n}
  slope := Sum.elim (fun f => pairSlope n f.2) (fun _ => β n)
  intercept _ := 0

/-- The pure Nash equilibrium: player `1` on `B`, player `some i` on `A_i`. -/
def eqProfile : Player n → Finset (Fac n)
  | none => privStrat n
  | some i => eqStrat n i

theorem load_eqProfile_inl (j : Player n) (a b : Fin n) :
    (Model.load (eqProfile n) (Sum.inl (j, a, b)) : ℝ) = if a = b then 1 else 2 := by
  rw [Model.load_eq_sum, Fintype.sum_option]
  simp only [eqProfile, privStrat, eqStrat, cross, Finset.mem_map, Finset.mem_singleton,
    Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, reduceCtorEq, ite_false,
    zero_add]
  exact sum_ite_or_eq a b

theorem load_eqProfile_inr :
    (Model.load (eqProfile n) (Sum.inr ()) : ℝ) = 1 := by
  rw [Model.load_eq_sum, Fintype.sum_option]
  simp [eqProfile, privStrat, eqStrat]

theorem load_optStrat_inl (j : Player n) (p : Fin n × Fin n) :
    (Model.load (optStrat n) (Sum.inl (j, p)) : ℝ) = 1 := by
  rw [Model.load_eq_sum]
  simp [optStrat]

theorem load_optStrat_inr : (Model.load (optStrat n) (Sum.inr ()) : ℝ) = 0 := by
  rw [Model.load_eq_sum]
  simp [optStrat]

/-- The latency of `(j, a, b)` at the equilibrium. -/
def eqLat (p : Fin n × Fin n) : ℝ := if p.1 = p.2 then α n else 2 * γ n

theorem latency_inl (j : Player n) (p : Fin n × Fin n) :
    (model n).latency (Sum.inl (j, p)) (Model.load (eqProfile n) (Sum.inl (j, p))) = eqLat n p := by
  obtain ⟨a, b⟩ := p
  unfold Model.latency
  rw [load_eqProfile_inl]
  simp only [model, Sum.elim_inl, pairSlope, eqLat]
  split_ifs <;> ring

theorem latency_inr :
    (model n).latency (Sum.inr ()) (Model.load (eqProfile n) (Sum.inr ())) = β n := by
  unfold Model.latency
  rw [load_eqProfile_inr]
  simp [model]

theorem sum_cross_pair (i : Fin n) (c d : ℝ) :
    ∑ p ∈ cross n i, (if p.1 = p.2 then c else d) = c + 2 * ((n : ℝ) - 1) * d := by
  rw [cross, Finset.sum_filter, Fintype.sum_prod_type, sum_cross]
  simp only [sum_ite_eq_row, sum_ite_eq_col, ite_true]
  ring

theorem sum_pair (c d : ℝ) :
    ∑ p : Fin n × Fin n, (if p.1 = p.2 then c else d) = n * (c + ((n : ℝ) - 1) * d) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cost_eqProfile_some (i : Fin n) :
    (model n).cost (eqProfile n) (some i) = (n + 1) * (α n + 4 * ((n : ℝ) - 1) * γ n) := by
  unfold Model.cost
  simp only [eqProfile, eqStrat, Finset.sum_map, Function.Embedding.inl_apply]
  rw [Finset.sum_product]
  simp only [latency_inl, eqLat]
  rw [sum_cross_pair, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem cost_eqProfile_none : (model n).cost (eqProfile n) none = β n := by
  unfold Model.cost
  simp [eqProfile, privStrat, latency_inr]

theorem cost_optStrat (x : Player n) :
    (model n).cost (optStrat n) x = n * (α n + ((n : ℝ) - 1) * γ n) := by
  unfold Model.cost Model.latency
  simp only [optStrat, Finset.sum_map, Function.Embedding.inl_apply]
  rw [Finset.sum_product, Finset.sum_singleton]
  simp only [load_optStrat_inl, model, Sum.elim_inl, pairSlope, mul_one, add_zero]
  rw [sum_pair]

theorem cost_deviate_none_optStrat (j : Player n) :
    (model n).cost (Function.update (eqProfile n) none (optStrat n j)) none =
      n * (2 * α n + ((n : ℝ) - 1) * (3 * γ n)) := by
  rw [Model.cost_update]
  simp only [optStrat, Finset.sum_map, Function.Embedding.inl_apply]
  rw [Finset.sum_product, Finset.sum_singleton]
  have h : ∀ p : Fin n × Fin n, ((model n).latency (Sum.inl (j, p))
      (Model.load (eqProfile n) (Sum.inl (j, p))) +
      if Sum.inl (j, p) ∈ eqProfile n none then 0 else (model n).slope (Sum.inl (j, p))) =
      if p.1 = p.2 then 2 * α n else 3 * γ n := fun p => by
    rw [latency_inl]
    simp only [eqProfile, privStrat, Finset.mem_singleton, reduceCtorEq, ite_false, model,
      Sum.elim_inl, pairSlope, eqLat]
    split_ifs <;> ring
  simp only [h, sum_pair]

theorem cost_deviate_none_eqStrat (i : Fin n) :
    (model n).cost (Function.update (eqProfile n) none (eqStrat n i)) none =
      (n + 1) * (2 * α n + 2 * ((n : ℝ) - 1) * (3 * γ n)) := by
  rw [Model.cost_update]
  simp only [eqStrat, Finset.sum_map, Function.Embedding.inl_apply]
  rw [Finset.sum_product]
  have h : ∀ (j : Player n) (p : Fin n × Fin n), ((model n).latency (Sum.inl (j, p))
      (Model.load (eqProfile n) (Sum.inl (j, p))) +
      if Sum.inl (j, p) ∈ eqProfile n none then 0 else (model n).slope (Sum.inl (j, p))) =
      if p.1 = p.2 then 2 * α n else 3 * γ n := fun j p => by
    rw [latency_inl]
    simp only [eqProfile, privStrat, Finset.mem_singleton, reduceCtorEq, ite_false, model,
      Sum.elim_inl, pairSlope, eqLat]
    split_ifs <;> ring
  simp only [h, sum_cross_pair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem cost_deviate_some_optStrat (i : Fin n) (j : Player n) :
    (model n).cost (Function.update (eqProfile n) (some i) (optStrat n j)) (some i) =
      2 * n * α n + 3 * n * ((n : ℝ) - 1) * γ n - (α n + 2 * ((n : ℝ) - 1) * γ n) := by
  rw [Model.cost_update]
  simp only [optStrat, Finset.sum_map, Function.Embedding.inl_apply]
  rw [Finset.sum_product, Finset.sum_singleton]
  have h : ∀ p : Fin n × Fin n, ((model n).latency (Sum.inl (j, p))
      (Model.load (eqProfile n) (Sum.inl (j, p))) +
      if Sum.inl (j, p) ∈ eqProfile n (some i) then 0 else (model n).slope (Sum.inl (j, p))) =
      (if p.1 = p.2 then 2 * α n else 3 * γ n) -
        if p.1 = i ∨ p.2 = i then (if p.1 = p.2 then α n else γ n) else 0 := fun p => by
    rw [latency_inl]
    simp only [eqProfile, eqStrat, cross, Finset.mem_map, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
      model, Sum.elim_inl, pairSlope, eqLat]
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, sum_pair]
  rw [Fintype.sum_prod_type, sum_cross]
  simp only [sum_ite_eq_row, sum_ite_eq_col, ite_true]
  ring

theorem cost_deviate_some_privStrat (i : Fin n) :
    (model n).cost (Function.update (eqProfile n) (some i) (privStrat n)) (some i) =
      2 * β n := by
  rw [Model.cost_update]
  simp only [privStrat, Finset.sum_singleton, latency_inr]
  simp [eqProfile, eqStrat, model]
  ring

theorem slope_nonneg (hn : 2 ≤ n) (f : Fac n) : 0 ≤ (model n).slope f := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases f with ⟨j, a, b⟩ | u
  · simp only [model, Sum.elim_inl, pairSlope, α, γ]
    split_ifs <;> nlinarith
  · simp only [model, Sum.elim_inr, β]
    have : (0 : ℝ) ≤ n - 1 := by linarith
    positivity

theorem isNash (hn : 2 ≤ n) : ∀ x, ∀ T ∈ (model n).strategies x,
    (model n).cost (eqProfile n) x ≤ (model n).cost (Function.update (eqProfile n) x T) x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) ≤ n - 1 := by linarith
  intro x T hT
  simp only [model, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hT
  rcases x with _ | i
  · rcases hT with (⟨j, rfl⟩ | ⟨i', rfl⟩) | rfl
    · rw [cost_deviate_none_optStrat, cost_eqProfile_none]
      unfold α γ β
      nlinarith
    · rw [cost_deviate_none_eqStrat, cost_eqProfile_none]
      unfold α γ β
      have : (0 : ℝ) ≤ n * (n - 1) * (3 * n + 2) := by positivity
      nlinarith
    · rw [show privStrat n = eqProfile n none from rfl, Function.update_eq_self]
  · rcases hT with (⟨j, rfl⟩ | ⟨i', rfl⟩) | rfl
    · rw [cost_deviate_some_optStrat, cost_eqProfile_some]
      unfold α γ
      nlinarith
    · rw [Model.cost_update, cost_eqProfile_some, ← cost_eqProfile_some n i']
      unfold Model.cost
      refine Finset.sum_le_sum fun f _ => ?_
      have := slope_nonneg n hn f
      split_ifs <;> linarith
    · rw [cost_deviate_some_privStrat, cost_eqProfile_some]
      unfold α γ β
      have : (0 : ℝ) ≤ (n - 1) * (5 * n ^ 2 + 9 * n + 2) := by positivity
      nlinarith

variable {n}

theorem valid (hn : 2 ≤ n) {N : ℕ} (e : Player n ≃ Fin N) : ((model n).toGame e).Valid :=
  (model n).valid_toGame e
    (fun _ => ⟨privStrat n, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)
    (slope_nonneg n hn) (fun _ => le_rfl)

theorem isSymmetric {N : ℕ} (e : Player n ≃ Fin N) : ((model n).toGame e).IsSymmetric :=
  (model n).isSymmetric_toGame e fun _ _ => rfl

/-- [CK05], Theorem 8: for `n ≥ 2`, a valid symmetric game with `n + 1` players and a pure Nash
equilibrium whose maximum social cost is `(5(n+1) + 1)/(2(n+1) + 2)` times that of another
profile. -/
theorem maxExceeds_of_lt (hn : 2 ≤ n) {N : ℕ} (e : Player n ≃ Fin N) {b : ℝ}
    (hb : b < (5 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1) + 2)) :
    maxExceeds ((model n).toGame e) b := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(model n).lift e (eqProfile n), (model n).isPureNash_lift e (fun x => ?_) (isNash n hn),
    (model n).lift e (optStrat n), (model n).isProfile_lift e (fun x => ?_), ?_⟩
  · rcases x with _ | i
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  rw [Model.maxCost_lift, Model.maxCost_lift]
  have hP : (⨆ x, (model n).cost (optStrat n) x) = n * (α n + ((n : ℝ) - 1) * γ n) := by
    simp_rw [cost_optStrat]
    exact ciSup_const
  have hA : β n ≤ ⨆ x, (model n).cost (eqProfile n) x := by
    rw [← cost_eqProfile_none n]
    exact le_ciSup (Set.finite_range _).bddAbove none
  rw [hP]
  refine lt_of_lt_of_le ?_ hA
  rw [lt_div_iff₀ (by positivity)] at hb
  have hpos : (0 : ℝ) < n * (n - 1) := by nlinarith
  unfold α γ β
  nlinarith [mul_lt_mul_of_pos_left hb hpos]

end SymMaxLowerBound
end LoopGT.AffineCongestion
