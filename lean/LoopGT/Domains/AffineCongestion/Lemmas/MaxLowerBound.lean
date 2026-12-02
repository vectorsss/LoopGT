module

public import LoopGT.Domains.AffineCongestion.Lemmas.Model

/-!
# Domain `affine_congestion`: the construction of [CK05], Theorem 6

For `k ≥ 1`, a game with `k^2 - k + 1` players. Player `1` (here `none`) has a single strategy:
`k` facilities with latency `f(n) = n`. Each of these facilities is shared at the equilibrium by
`k - 1` more players (here `some (l, j)`), each of which may instead use a private facility. In
[CK05] the private strategy is `k` facilities with `f(n) = n`; here it is one facility with
`f(n) = k n`, which costs the same, `k`, to its only user.

At the equilibrium `A` player `1` pays `k * k` and every other player `k`, which is what a switch
to its private facility would cost; at the optimum `P` every player pays `k`. So
`Max(A) = k * Max(P)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

namespace MaxLowerBound

variable (k : ℕ)

/-- The players: `none` is the paper's player `1`, `some (l, j)` the `j`-th of the `k - 1`
players that share the facility `l` of player `1` at the equilibrium. -/
abbrev Player : Type := Option (Fin k × Fin (k - 1))

/-- The facilities: `inl l` is the `l`-th facility of player `1`, with latency `f(n) = n`;
`inr p` is the private facility of player `some p`, with latency `f(n) = k n`. -/
abbrev Fac : Type := Fin k ⊕ (Fin k × Fin (k - 1))

/-- The only strategy of player `1`: its `k` facilities. -/
def rootStrat : Finset (Fac k) := univ.map Function.Embedding.inl

/-- The game: player `1` has one strategy; player `some (l, j)` chooses between the facility `l`
of player `1` and its private facility. -/
def model : Model (Player k) (Fac k) where
  strategies
    | none => {rootStrat k}
    | some p => {{Sum.inl p.1}, {Sum.inr p}}
  slope := Sum.elim (fun _ => 1) (fun _ => k)
  intercept _ := 0

/-- The pure Nash equilibrium: every other player sits on a facility of player `1`. -/
def eqProfile : Player k → Finset (Fac k)
  | none => rootStrat k
  | some p => {Sum.inl p.1}

/-- The optimum: every other player sits on its private facility. -/
def optProfile : Player k → Finset (Fac k)
  | none => rootStrat k
  | some p => {Sum.inr p}

variable {k}

/-- At the equilibrium a facility of player `1` carries `k` players, a private one none. -/
theorem load_eqProfile (hk : 1 ≤ k) (f : Fac k) :
    (Model.load (eqProfile k) f : ℝ) = Sum.elim (fun _ => (k : ℝ)) (fun _ => 0) f := by
  rw [Model.load_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  rcases f with l | p
  · simp [eqProfile, rootStrat, Finset.sum_ite_eq]
    rw [Nat.cast_sub hk]
    ring
  · simp [eqProfile, rootStrat]

/-- At the optimum every facility carries one player. -/
theorem load_optProfile (f : Fac k) : (Model.load (optProfile k) f : ℝ) = 1 := by
  rw [Model.load_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  rcases f with l | p
  · simp [optProfile, rootStrat]
  · obtain ⟨l, j⟩ := p
    simp [optProfile, rootStrat, Prod.ext_iff, ite_and, -Finset.sum_boole]

theorem cost_eqProfile_none (hk : 1 ≤ k) : (model k).cost (eqProfile k) none = k * k := by
  unfold Model.cost Model.latency
  simp only [load_eqProfile hk]
  simp [eqProfile, rootStrat, model]

theorem cost_eqProfile_some (hk : 1 ≤ k) (p : Fin k × Fin (k - 1)) :
    (model k).cost (eqProfile k) (some p) = k := by
  unfold Model.cost Model.latency
  simp only [load_eqProfile hk]
  simp [eqProfile, model]

theorem cost_optProfile (x : Player k) : (model k).cost (optProfile k) x = k := by
  unfold Model.cost Model.latency
  simp only [load_optProfile]
  rcases x with _ | p
  · simp [optProfile, rootStrat, model]
  · simp [optProfile, model]

theorem isNash (hk : 1 ≤ k) : ∀ x, ∀ T ∈ (model k).strategies x,
    (model k).cost (eqProfile k) x ≤ (model k).cost (Function.update (eqProfile k) x T) x := by
  intro x T hT
  rcases x with _ | p
  · simp only [model, Finset.mem_singleton] at hT
    subst hT
    rw [show rootStrat k = eqProfile k none from rfl, Function.update_eq_self]
  · simp only [model, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [show ({Sum.inl p.1} : Finset (Fac k)) = eqProfile k (some p) from rfl,
        Function.update_eq_self]
    · rw [Model.cost_update, cost_eqProfile_some hk]
      simp [load_eqProfile hk, eqProfile, model, Model.latency]

theorem card_players {k : ℕ} : Fintype.card (Player k) = k ^ 2 - k + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  rcases k with _ | m
  · simp
  · have : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

theorem valid {n : ℕ} (e : Player k ≃ Fin n) : ((model k).toGame e).Valid :=
  (model k).valid_toGame e
    (fun x => by rcases x with _ | p <;> simp [model])
    (fun f => by rcases f with l | p <;> simp [model])
    (fun _ => le_rfl)

/-- [CK05], Theorem 6: a valid game with `k^2 - k + 1` players and a pure Nash equilibrium whose
maximum social cost is `k` times that of another profile. -/
theorem maxExceeds_of_lt (hk : 1 ≤ k) {n : ℕ} (e : Player k ≃ Fin n) {b : ℝ} (hb : b < k) :
    maxExceeds ((model k).toGame e) b := by
  refine ⟨(model k).lift e (eqProfile k),
    (model k).isPureNash_lift e (fun x => ?_) (isNash hk),
    (model k).lift e (optProfile k), (model k).isProfile_lift e (fun x => ?_), ?_⟩
  · rcases x with _ | p <;> simp [model, eqProfile]
  · rcases x with _ | p <;> simp [model, optProfile]
  rw [Model.maxCost_lift, Model.maxCost_lift]
  have hP : (⨆ x, (model k).cost (optProfile k) x) = k := by
    simp_rw [cost_optProfile]
    exact ciSup_const
  have hA : (k : ℝ) * k ≤ ⨆ x, (model k).cost (eqProfile k) x := by
    rw [← cost_eqProfile_none hk]
    exact le_ciSup (Set.finite_range _).bddAbove none
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hP]
  nlinarith

end MaxLowerBound
end LoopGT.AffineCongestion
