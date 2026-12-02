module

public import LoopGT.Domains.AffineCongestion.Lemmas.Model

/-!
# Domain `affine_congestion`: the construction of [CK05], Theorem 2

Three players and six facilities `h_0, h_1, h_2, g_0, g_1, g_2` (here `0, ..., 5`) with latency
`f(k) = k`. Player `i` has the two strategies `P_i = {h_i, g_i}` and
`A_i = {g_{i+1}, h_{i-1}, h_{i+1}}` (indices modulo `3`). At `A` every player pays `5`, at `P`
every player pays `2`, and `A` is a pure Nash equilibrium: so `Sum(A) = 15 = 5/2 * Sum(P)`.

For `N ≥ 3` players, `N - 3` more players are added whose only strategy is `∅`; they use no
facility and pay nothing, so the ratio stays `5/2`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace SumLowerBound

/-- The optimal strategies `P_i = {h_i, g_i}`, with `h_i = i` and `g_i = 3 + i`. -/
def optStrat : Fin 3 → Finset (Fin 6) := ![{0, 3}, {1, 4}, {2, 5}]

/-- The equilibrium strategies `A_i = {g_{i+1}, h_{i-1}, h_{i+1}}`. -/
def eqStrat : Fin 3 → Finset (Fin 6) := ![{1, 2, 4}, {0, 2, 5}, {0, 1, 3}]

/-- The game: the three players of the construction and `N - 3` players with the strategy `∅`;
every latency is `f(k) = k`. -/
def model (N : ℕ) : Model (Fin 3 ⊕ Fin (N - 3)) (Fin 6) where
  strategies := Sum.elim (fun i => {optStrat i, eqStrat i}) fun _ => {∅}
  slope _ := 1
  intercept _ := 0

/-- The pure Nash equilibrium `A`. -/
def eqProfile (N : ℕ) : Fin 3 ⊕ Fin (N - 3) → Finset (Fin 6) :=
  Sum.elim eqStrat fun _ => ∅

/-- The optimal profile `P`. -/
def optProfile (N : ℕ) : Fin 3 ⊕ Fin (N - 3) → Finset (Fin 6) :=
  Sum.elim optStrat fun _ => ∅

theorem load_eqProfile (N : ℕ) (f : Fin 6) :
    (Model.load (eqProfile N) f : ℝ) = if f.val < 3 then 2 else 1 := by
  rw [Model.load_eq_sum, Fintype.sum_sum_type]
  fin_cases f <;> simp [eqProfile, eqStrat, Fin.sum_univ_three] <;> norm_num

theorem load_optProfile (N : ℕ) (f : Fin 6) : (Model.load (optProfile N) f : ℝ) = 1 := by
  rw [Model.load_eq_sum, Fintype.sum_sum_type]
  fin_cases f <;> simp [optProfile, optStrat, Fin.sum_univ_three]

theorem cost_eqProfile (N : ℕ) (x : Fin 3 ⊕ Fin (N - 3)) :
    (model N).cost (eqProfile N) x = Sum.elim (fun _ => 5) (fun _ => 0) x := by
  rcases x with i | j
  · unfold Model.cost Model.latency
    simp only [load_eqProfile]
    fin_cases i <;> simp [eqProfile, eqStrat, model] <;> norm_num
  · simp [Model.cost, eqProfile]

theorem cost_optProfile (N : ℕ) (x : Fin 3 ⊕ Fin (N - 3)) :
    (model N).cost (optProfile N) x = Sum.elim (fun _ => 2) (fun _ => 0) x := by
  rcases x with i | j
  · unfold Model.cost Model.latency
    simp only [load_optProfile]
    fin_cases i <;> simp [optProfile, optStrat, model]
  · simp [Model.cost, optProfile]

theorem isNash (N : ℕ) : ∀ x, ∀ T ∈ (model N).strategies x,
    (model N).cost (eqProfile N) x ≤ (model N).cost (Function.update (eqProfile N) x T) x := by
  intro x T hT
  rw [Model.cost_update, cost_eqProfile]
  rcases x with i | j
  · simp only [model, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hT
    unfold Model.latency
    simp only [load_eqProfile]
    rcases hT with rfl | rfl <;>
      fin_cases i <;> simp [eqProfile, eqStrat, optStrat, model] <;> norm_num
  · simp only [model, Sum.elim_inr, Finset.mem_singleton] at hT
    subst hT
    simp

theorem card_players {N : ℕ} (hN : 3 ≤ N) : Fintype.card (Fin 3 ⊕ Fin (N - 3)) = N := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem valid {N : ℕ} (e : Fin 3 ⊕ Fin (N - 3) ≃ Fin N) : ((model N).toGame e).Valid :=
  (model N).valid_toGame e
    (fun x => by rcases x with i | j <;> simp [model])
    (fun _ => zero_le_one) (fun _ => le_rfl)

/-- [CK05], Theorem 2: for `N ≥ 3`, a valid game with `N` players and a pure Nash equilibrium
whose sum social cost is `5/2` times that of another profile. -/
theorem sumExceeds_of_lt {N : ℕ} (e : Fin 3 ⊕ Fin (N - 3) ≃ Fin N) {b : ℝ} (hb : b < 5 / 2) :
    sumExceeds ((model N).toGame e) b := by
  refine ⟨(model N).lift e (eqProfile N),
    (model N).isPureNash_lift e (fun x => ?_) (isNash N),
    (model N).lift e (optProfile N), (model N).isProfile_lift e (fun x => ?_), ?_⟩
  · rcases x with i | j <;> simp [model, eqProfile]
  · rcases x with i | j <;> simp [model, optProfile]
  · rw [Model.sumCost_lift, Model.sumCost_lift]
    simp only [cost_eqProfile, cost_optProfile, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith

end SumLowerBound

end LoopGT.AffineCongestion
