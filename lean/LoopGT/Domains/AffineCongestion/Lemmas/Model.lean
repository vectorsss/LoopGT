module

public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Domain `affine_congestion`: games over arbitrary finite types

The lower-bound constructions of [CK05] index players and facilities by pairs, options and sums
of finite types. A `Model ι φ` is a congestion game with affine latencies whose players are the
finite type `ι` and whose facilities are the finite type `φ`. `Model.toGame` turns it into a
`Game` through an equivalence `ι ≃ Fin n` and the canonical equivalence `φ ≃ Fin (card φ)`, and
`Model.lift` carries strategy profiles across. Costs, pure Nash equilibria, both social costs,
validity and symmetry carry over.
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Finset

/-- A congestion game with affine latencies whose players are `ι` and whose facilities are `φ`. -/
structure Model (ι φ : Type) where
  /-- The pure strategies of each player. -/
  strategies : ι → Finset (Finset φ)
  /-- The slope `a_f` of the latency of facility `f`. -/
  slope : φ → ℝ
  /-- The constant term `b_f` of the latency of facility `f`. -/
  intercept : φ → ℝ

namespace Model

variable {ι φ : Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [DecidableEq φ] (M : Model ι φ)

/-- The number of players whose strategy contains `f`. -/
def load (X : ι → Finset φ) (f : φ) : ℕ :=
  (univ.filter fun x => f ∈ X x).card

/-- The latency of `f` when `k` players use it. -/
def latency (f : φ) (k : ℕ) : ℝ :=
  M.slope f * k + M.intercept f

/-- The cost of player `x` at `X`. -/
def cost (X : ι → Finset φ) (x : ι) : ℝ :=
  ∑ f ∈ X x, M.latency f (load X f)

omit [DecidableEq ι] [Fintype φ] in
/-- The load as a sum of indicators. -/
theorem load_eq_sum (X : ι → Finset φ) (f : φ) :
    (load X f : ℝ) = ∑ x, if f ∈ X x then (1 : ℝ) else 0 := by
  unfold load
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype φ] in
/-- The load of a facility `f ∈ T` after player `x` switches to `T`. -/
theorem load_update_of_mem (X : ι → Finset φ) (x : ι) (T : Finset φ) {f : φ} (hf : f ∈ T) :
    load (Function.update X x T) f = if f ∈ X x then load X f else load X f + 1 := by
  unfold load
  have hset : (univ.filter fun y => f ∈ Function.update X x T y) =
      insert x (univ.filter fun y => f ∈ X y) := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hf]
    · simp [hy]
  rw [hset]
  split_ifs with hx
  · rw [Finset.insert_eq_of_mem (by simpa using hx)]
  · rw [Finset.card_insert_of_notMem (by simpa using hx)]

omit [Fintype φ] in
/-- The cost of a deviation of `x` to `T`. -/
theorem cost_update (X : ι → Finset φ) (x : ι) (T : Finset φ) :
    M.cost (Function.update X x T) x =
      ∑ f ∈ T, (M.latency f (load X f) + if f ∈ X x then 0 else M.slope f) := by
  unfold cost
  rw [Function.update_self]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [load_update_of_mem X x T hf]
  unfold latency
  split_ifs <;> push_cast <;> ring

/-- The equivalence between the facilities and `Fin (card φ)`. -/
noncomputable abbrev facEquiv (φ : Type) [Fintype φ] : φ ≃ Fin (Fintype.card φ) :=
  Fintype.equivFin φ

/-- The `Game` of a model, with players numbered by `eι`. -/
noncomputable abbrev toGame {n : ℕ} (eι : ι ≃ Fin n) : Game where
  numPlayers := n
  numFacilities := Fintype.card φ
  strategies i :=
    (M.strategies (eι.symm i)).map (Finset.mapEmbedding (facEquiv φ).toEmbedding).toEmbedding
  slope e := M.slope ((facEquiv φ).symm e)
  intercept e := M.intercept ((facEquiv φ).symm e)

variable {n : ℕ} (eι : ι ≃ Fin n)

/-- A profile of the model as a profile of its `Game`. -/
noncomputable def lift (X : ι → Finset φ) : (M.toGame eι).Profile :=
  fun i => (X (eι.symm i)).map (facEquiv φ).toEmbedding

omit [Fintype ι] [DecidableEq ι] [DecidableEq φ] in
theorem toGame_numPlayers : (M.toGame eι).numPlayers = n := rfl

omit [DecidableEq ι] in
theorem load_lift (X : ι → Finset φ) (e : Fin (Fintype.card φ)) :
    (M.toGame eι).load (M.lift eι X) e = load X ((facEquiv φ).symm e) := by
  unfold Game.load load lift
  refine (Finset.card_equiv eι.symm fun i => ?_)
  simp [Finset.mem_map_equiv]

omit [DecidableEq ι] in
theorem cost_lift (X : ι → Finset φ) (i : Fin n) :
    (M.toGame eι).cost (M.lift eι X) i = M.cost X (eι.symm i) := by
  unfold Game.cost
  rw [show M.lift eι X i = (X (eι.symm i)).map (facEquiv φ).toEmbedding from rfl,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.toEmbedding_apply, load_lift, Equiv.symm_apply_apply]
  simp [Game.latency, latency]

omit [Fintype ι] [DecidableEq φ] in
theorem deviate_lift (X : ι → Finset φ) (i : Fin n) (T : Finset φ) :
    (M.toGame eι).deviate (M.lift eι X) i (T.map (facEquiv φ).toEmbedding) =
      M.lift eι (Function.update X (eι.symm i) T) := by
  funext j
  unfold Game.deviate lift
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (eι.symm.injective h))]

omit [Fintype ι] [DecidableEq ι] [DecidableEq φ] in
theorem isProfile_lift {X : ι → Finset φ} (hX : ∀ x, X x ∈ M.strategies x) :
    (M.toGame eι).IsProfile (M.lift eι X) := fun i =>
  Finset.mem_map_of_mem _ (hX (eι.symm i))

/-- A pure Nash equilibrium of the model is one of its `Game`. -/
theorem isPureNash_lift {X : ι → Finset φ} (hX : ∀ x, X x ∈ M.strategies x)
    (hN : ∀ x, ∀ T ∈ M.strategies x, M.cost X x ≤ M.cost (Function.update X x T) x) :
    (M.toGame eι).IsPureNash (M.lift eι X) := by
  refine ⟨M.isProfile_lift eι hX, fun i S hS => ?_⟩
  obtain ⟨T, hT, rfl⟩ := Finset.mem_map.1 hS
  change _ ≤ (M.toGame eι).cost
    ((M.toGame eι).deviate (M.lift eι X) i (T.map (facEquiv φ).toEmbedding)) i
  rw [M.deviate_lift, M.cost_lift, M.cost_lift]
  exact hN _ T hT

omit [DecidableEq ι] in
theorem sumCost_lift (X : ι → Finset φ) :
    (M.toGame eι).sumCost (M.lift eι X) = ∑ x, M.cost X x := by
  unfold Game.sumCost
  simp_rw [M.cost_lift]
  exact Equiv.sum_comp eι.symm (M.cost X)

omit [DecidableEq ι] in
theorem maxCost_lift (X : ι → Finset φ) :
    (M.toGame eι).maxCost (M.lift eι X) = ⨆ x, M.cost X x := by
  unfold Game.maxCost
  simp_rw [M.cost_lift]
  exact eι.symm.iSup_comp (g := M.cost X)

omit [Fintype ι] [DecidableEq ι] [DecidableEq φ] in
theorem valid_toGame [Nonempty ι] (hs : ∀ x, (M.strategies x).Nonempty)
    (ha : ∀ f, 0 ≤ M.slope f) (hb : ∀ f, 0 ≤ M.intercept f) : (M.toGame eι).Valid where
  numPlayers_pos := lt_of_le_of_lt (Nat.zero_le _) (eι (Classical.arbitrary ι)).isLt
  strategies_nonempty i := (hs (eι.symm i)).map
  slope_nonneg _ := ha _
  intercept_nonneg _ := hb _

omit [Fintype ι] [DecidableEq ι] [DecidableEq φ] in
theorem isSymmetric_toGame (h : ∀ x y, M.strategies x = M.strategies y) :
    (M.toGame eι).IsSymmetric := fun i j => by
  change Finset.map _ _ = Finset.map _ _
  rw [h (eι.symm i) (eι.symm j)]

end Model

/-! ### Sums over `Fin N` -/

/-- A row of a two-valued sum over `Fin N`. -/
theorem sum_ite_eq_row {N : ℕ} (i : Fin N) (c d : ℝ) :
    ∑ b : Fin N, (if i = b then c else d) = c + ((N : ℝ) - 1) * d := by
  have : ∀ b : Fin N, (if i = b then c else d) = d + if i = b then c - d else 0 := fun b => by
    split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp
  ring

/-- A column of a two-valued sum over `Fin N`. -/
theorem sum_ite_eq_col {N : ℕ} (i : Fin N) (c d : ℝ) :
    ∑ b : Fin N, (if b = i then c else d) = c + ((N : ℝ) - 1) * d := by
  simp_rw [@eq_comm _ _ i]
  exact sum_ite_eq_row i c d

/-- The sum of `w` over the cross of row `i` and column `i`. -/
theorem sum_cross {N : ℕ} (i : Fin N) (w : Fin N → Fin N → ℝ) :
    ∑ a, ∑ b, (if a = i ∨ b = i then w a b else 0) = ∑ b, w i b + ∑ a, w a i - w i i := by
  have : ∀ a b : Fin N, (if a = i ∨ b = i then w a b else 0) =
      (if a = i then w a b else 0) + (if b = i then w a b else 0) -
        (if a = i ∧ b = i then w a b else 0) := fun a b => by
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b = i then w a b else 0)]
  simp_rw [ite_and]
  simp

/-- The number of `x` equal to `a` or to `b`. -/
theorem sum_ite_or_eq {N : ℕ} (a b : Fin N) :
    ∑ x : Fin N, (if a = x ∨ b = x then (1 : ℝ) else 0) = if a = b then 1 else 2 := by
  by_cases hab : a = b
  · subst hab
    simp
  · have h : ∀ x : Fin N, (if a = x ∨ b = x then (1 : ℝ) else 0) =
        (if a = x then 1 else 0) + (if b = x then 1 else 0) := fun x => by
      by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hab]
    norm_num

end LoopGT.AffineCongestion
