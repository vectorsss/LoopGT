module

public import LoopGT.Domains.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric
public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Series-parallel networks with a routing of the players

A series-parallel network `Net` is built from single edges with affine latencies by series and
parallel composition. Its edges are numbered `0, ..., size - 1`, the edges of the first part
before those of the second, and its `(s, t)`-paths `paths`, each a set of edges, follow the
recursion of `IsSeriesParallelPaths` of the challenge.

A `Routing t n` assigns a path of `t` to each of `n` players, recursively: on a single edge all
`n` players use it; in a series composition every player is routed through both parts; in a
parallel composition the first `n₁` players are routed through the first part and the other `n₂`
through the second; and `relabel σ r` routes player `i` as `r` routes player `σ i`.

The main facts:

* `Net.isSeriesParallelPaths`: every `Net` is a series-parallel network of the challenge.
* `Routing.game_cost`: the cost of a player in the game of `t` is `Routing.cost`, a recursion on
  the routing.
* `Routing.isPureNash`: if every parallel composition of the routing satisfies the condition
  `Routing.Ok` (each player of one part pays at most what a newcomer pays to enter the other part,
  `Routing.entry`), the routing is a pure Nash equilibrium.

This file is a copy of the file of the same name of the solution
`max_cost_series_parallel_symmetric_lower_7179_over_5000`, itself a copy of the one of the
solution `affine_series_parallel_symmetric_lower_287_over_200`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000

open Finset

/-- A series-parallel network whose edges have the affine latencies `a * k + b`. -/
inductive Net : Type
  /-- A single edge with latency `a * k + b`. -/
  | edge (a b : ℚ) : Net
  /-- The series composition of two networks. -/
  | ser (t₁ t₂ : Net) : Net
  /-- The parallel composition of two networks. -/
  | par (t₁ t₂ : Net) : Net

namespace Net

/-- The number of edges. -/
@[reducible] def size : Net → ℕ
  | edge _ _ => 1
  | ser t₁ t₂ => t₁.size + t₂.size
  | par t₁ t₂ => t₁.size + t₂.size

/-- The slope of the latency of each edge. -/
def slope : (t : Net) → Fin t.size → ℚ
  | edge a _ => fun _ => a
  | ser t₁ t₂ => Fin.addCases (motive := fun _ => ℚ) t₁.slope t₂.slope
  | par t₁ t₂ => Fin.addCases (motive := fun _ => ℚ) t₁.slope t₂.slope

/-- The intercept of the latency of each edge. -/
def intercept : (t : Net) → Fin t.size → ℚ
  | edge _ b => fun _ => b
  | ser t₁ t₂ => Fin.addCases (motive := fun _ => ℚ) t₁.intercept t₂.intercept
  | par t₁ t₂ => Fin.addCases (motive := fun _ => ℚ) t₁.intercept t₂.intercept

/-- The `(s, t)`-paths, each as its set of edges. -/
def paths : (t : Net) → Finset (Finset (Fin t.size))
  | edge _ _ => ({{(0 : Fin 1)}} : Finset (Finset (Fin 1)))
  | ser t₁ t₂ =>
      Finset.image₂ (· ∪ ·) (t₁.paths.image (Finset.map (Fin.castAddEmb t₂.size)))
        (t₂.paths.image (Finset.map (Fin.natAddEmb t₁.size)))
  | par t₁ t₂ =>
      t₁.paths.image (Finset.map (Fin.castAddEmb t₂.size)) ∪
        t₂.paths.image (Finset.map (Fin.natAddEmb t₁.size))

/-- All slopes and intercepts are nonnegative. -/
def Nonneg : Net → Prop
  | edge a b => 0 ≤ a ∧ 0 ≤ b
  | ser t₁ t₂ => t₁.Nonneg ∧ t₂.Nonneg
  | par t₁ t₂ => t₁.Nonneg ∧ t₂.Nonneg

theorem Nonneg.slope {t : Net} (h : t.Nonneg) (e : Fin t.size) : 0 ≤ t.slope e := by
  induction t with
  | edge a b => exact h.1
  | ser t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [Net.slope] using ih₁ h.1 e
    · simpa [Net.slope] using ih₂ h.2 e
  | par t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [Net.slope] using ih₁ h.1 e
    · simpa [Net.slope] using ih₂ h.2 e

theorem Nonneg.intercept {t : Net} (h : t.Nonneg) (e : Fin t.size) : 0 ≤ t.intercept e := by
  induction t with
  | edge a b => exact h.2
  | ser t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [Net.intercept] using ih₁ h.1 e
    · simpa [Net.intercept] using ih₂ h.2 e
  | par t₁ t₂ ih₁ ih₂ =>
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [Net.intercept] using ih₁ h.1 e
    · simpa [Net.intercept] using ih₂ h.2 e

end Net

/-! ### Edges of the two parts -/

theorem castAdd_notMem_map_natAdd {m n : ℕ} (e : Fin m) (s : Finset (Fin n)) :
    Fin.castAdd n e ∉ s.map (Fin.natAddEmb m) := by
  simp only [Finset.mem_map, Fin.natAddEmb_apply, not_exists, not_and]
  intro x _ hx
  have := congrArg Fin.val hx
  simp at this
  omega

theorem natAdd_notMem_map_castAdd {m n : ℕ} (e : Fin n) (s : Finset (Fin m)) :
    Fin.natAdd m e ∉ s.map (Fin.castAddEmb n) := by
  simp only [Finset.mem_map, Fin.castAddEmb_apply, not_exists, not_and]
  intro x _ hx
  have := congrArg Fin.val hx
  simp at this
  omega

theorem castAdd_mem_map_castAdd {m n : ℕ} (e : Fin m) (s : Finset (Fin m)) :
    Fin.castAdd n e ∈ s.map (Fin.castAddEmb n) ↔ e ∈ s := by
  rw [show Fin.castAdd n e = Fin.castAddEmb n e from rfl, Finset.mem_map' (Fin.castAddEmb n)]

theorem natAdd_mem_map_natAdd {m n : ℕ} (e : Fin n) (s : Finset (Fin n)) :
    Fin.natAdd m e ∈ s.map (Fin.natAddEmb m) ↔ e ∈ s := by
  rw [show Fin.natAdd m e = Fin.natAddEmb m e from rfl, Finset.mem_map' (Fin.natAddEmb m)]

theorem disjoint_map_castAdd_natAdd {m n : ℕ} (s : Finset (Fin m)) (s' : Finset (Fin n)) :
    Disjoint (s.map (Fin.castAddEmb n)) (s'.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hx
  obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 hx
  exact castAdd_notMem_map_natAdd e s'

theorem sum_map_union {m n : ℕ} {M : Type} [AddCommMonoid M] (s : Finset (Fin m))
    (s' : Finset (Fin n)) (g : Fin (m + n) → M) :
    ∑ e ∈ s.map (Fin.castAddEmb n) ∪ s'.map (Fin.natAddEmb m), g e =
      ∑ e ∈ s, g (Fin.castAdd n e) + ∑ e ∈ s', g (Fin.natAdd m e) := by
  rw [Finset.sum_union (disjoint_map_castAdd_natAdd s s'), Finset.sum_map, Finset.sum_map]
  rfl

theorem univ_eq_map_union (m n : ℕ) :
    (univ : Finset (Fin (m + n))) =
      (univ : Finset (Fin m)).map (Fin.castAddEmb n) ∪
        (univ : Finset (Fin n)).map (Fin.natAddEmb m) := by
  ext x
  simp only [mem_univ, mem_union, true_iff]
  refine Fin.addCases (fun e => ?_) (fun e => ?_) x
  · exact Or.inl ((castAdd_mem_map_castAdd e univ).2 (mem_univ e))
  · exact Or.inr ((natAdd_mem_map_natAdd e univ).2 (mem_univ e))

/-! ### The networks are series-parallel -/

open Challenges.MaxCostSeriesParallelSymmetric in
theorem isSeriesParallelPaths_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {E : Finset α} {P : Finset (Finset α)} (h : IsSeriesParallelPaths E P) :
    IsSeriesParallelPaths (E.map f) (P.image (Finset.map f)) := by
  induction h with
  | edge e =>
    simpa using IsSeriesParallelPaths.edge (f e)
  | series h₁ h₂ hd ih₁ ih₂ =>
    rw [Finset.map_union,
      Finset.image_image₂_distrib (g₁ := Finset.map f) (g₂ := Finset.map f)
        (fun a b => Finset.map_union a b)]
    exact IsSeriesParallelPaths.series ih₁ ih₂ ((Finset.disjoint_map f).2 hd)
  | parallel h₁ h₂ hd ih₁ ih₂ =>
    rw [Finset.map_union, Finset.image_union]
    exact IsSeriesParallelPaths.parallel ih₁ ih₂ ((Finset.disjoint_map f).2 hd)

open Challenges.MaxCostSeriesParallelSymmetric in
/-- Every `Net` is a series-parallel network, with all its edges and its paths `paths`. -/
theorem Net.isSeriesParallelPaths (t : Net) :
    IsSeriesParallelPaths (univ : Finset (Fin t.size)) t.paths := by
  induction t with
  | edge a b =>
    show IsSeriesParallelPaths (univ : Finset (Fin 1)) {{(0 : Fin 1)}}
    have hu : (univ : Finset (Fin 1)) = {0} := by decide
    rw [hu]
    exact IsSeriesParallelPaths.edge 0
  | ser t₁ t₂ ih₁ ih₂ =>
    have h := IsSeriesParallelPaths.series (isSeriesParallelPaths_map (Fin.castAddEmb t₂.size) ih₁)
      (isSeriesParallelPaths_map (Fin.natAddEmb t₁.size) ih₂)
      (disjoint_map_castAdd_natAdd _ _)
    rw [← univ_eq_map_union] at h
    show IsSeriesParallelPaths (univ : Finset (Fin (t₁.size + t₂.size))) _
    exact h
  | par t₁ t₂ ih₁ ih₂ =>
    have h := IsSeriesParallelPaths.parallel
      (isSeriesParallelPaths_map (Fin.castAddEmb t₂.size) ih₁)
      (isSeriesParallelPaths_map (Fin.natAddEmb t₁.size) ih₂)
      (disjoint_map_castAdd_natAdd _ _)
    rw [← univ_eq_map_union] at h
    show IsSeriesParallelPaths (univ : Finset (Fin (t₁.size + t₂.size))) _
    exact h

/-! ### Routings -/

/-- A routing of `n` players through the network `t`. -/
inductive Routing : Net → ℕ → Type
  /-- All `n` players use the single edge. -/
  | edge (a b : ℚ) (n : ℕ) : Routing (.edge a b) n
  /-- Every player goes through both parts. -/
  | ser {t₁ t₂ : Net} {n : ℕ} (r₁ : Routing t₁ n) (r₂ : Routing t₂ n) : Routing (.ser t₁ t₂) n
  /-- The first `n₁` players go through the first part, the other `n₂` through the second. -/
  | par {t₁ t₂ : Net} {n₁ n₂ : ℕ} (r₁ : Routing t₁ n₁) (r₂ : Routing t₂ n₂) :
      Routing (.par t₁ t₂) (n₁ + n₂)
  /-- Player `i` is routed as `r` routes player `σ i`. -/
  | relabel {t : Net} {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Routing t n) : Routing t n

namespace Routing

/-- The path of each player. -/
def path : {t : Net} → {n : ℕ} → Routing t n → Fin n → Finset (Fin t.size)
  | _, _, edge _ _ _ => fun _ => ({(0 : Fin 1)} : Finset (Fin 1))
  | _, _, ser r₁ r₂ => fun i =>
      (r₁.path i).map (Fin.castAddEmb _) ∪ (r₂.path i).map (Fin.natAddEmb _)
  | _, _, par r₁ r₂ => Fin.addCases (motive := fun _ => Finset _)
      (fun i => (r₁.path i).map (Fin.castAddEmb _)) (fun i => (r₂.path i).map (Fin.natAddEmb _))
  | _, _, relabel σ r => fun i => r.path (σ i)

/-- The number of players on each edge. -/
def load : {t : Net} → {n : ℕ} → Routing t n → Fin t.size → ℕ
  | _, n, edge _ _ _ => fun _ => n
  | _, _, ser r₁ r₂ => Fin.addCases (motive := fun _ => ℕ) r₁.load r₂.load
  | _, _, par r₁ r₂ => Fin.addCases (motive := fun _ => ℕ) r₁.load r₂.load
  | _, _, relabel _ r => r.load

/-- The cost of each player. -/
def cost : {t : Net} → {n : ℕ} → Routing t n → Fin n → ℚ
  | _, n, edge a b _ => fun _ => a * n + b
  | _, _, ser r₁ r₂ => fun i => r₁.cost i + r₂.cost i
  | _, _, par r₁ r₂ => Fin.addCases (motive := fun _ => ℚ) r₁.cost r₂.cost
  | _, _, relabel σ r => fun i => r.cost (σ i)

/-- The least cost of a newcomer, a player not routed through the network, on a path of it. -/
def entry : {t : Net} → {n : ℕ} → Routing t n → ℚ
  | _, n, edge a b _ => a * (n + 1) + b
  | _, _, ser r₁ r₂ => r₁.entry + r₂.entry
  | _, _, par r₁ r₂ => min r₁.entry r₂.entry
  | _, _, relabel _ r => r.entry

/-- A lower bound on what each player pays on any path of the network after a switch. -/
def dev : {t : Net} → {n : ℕ} → Routing t n → Fin n → ℚ
  | _, n, edge a b _ => fun _ => a * n + b
  | _, _, ser r₁ r₂ => fun i => r₁.dev i + r₂.dev i
  | _, _, par r₁ r₂ => Fin.addCases (motive := fun _ => ℚ)
      (fun i => min (r₁.dev i) r₂.entry) (fun i => min (r₂.dev i) r₁.entry)
  | _, _, relabel σ r => fun i => r.dev (σ i)

/-- The equilibrium condition at each parallel composition: no player of one part gains by moving
to the other part. -/
def Ok : {t : Net} → {n : ℕ} → Routing t n → Prop
  | _, _, edge _ _ _ => True
  | _, _, ser r₁ r₂ => r₁.Ok ∧ r₂.Ok
  | _, _, par r₁ r₂ => r₁.Ok ∧ r₂.Ok ∧ (∀ i, r₁.cost i ≤ r₂.entry) ∧ (∀ i, r₂.cost i ≤ r₁.entry)
  | _, _, relabel _ r => r.Ok

/-- The sum of the costs of the players. -/
def total {t : Net} {n : ℕ} (r : Routing t n) : ℚ := ∑ i, r.cost i

theorem path_mem {t : Net} {n : ℕ} (r : Routing t n) (i : Fin n) : r.path i ∈ t.paths := by
  induction r with
  | edge a b n => exact Finset.mem_singleton_self _
  | ser r₁ r₂ ih₁ ih₂ =>
    simp only [path, Net.paths]
    exact Finset.mem_image₂_of_mem (Finset.mem_image_of_mem _ (ih₁ i))
      (Finset.mem_image_of_mem _ (ih₂ i))
  | par r₁ r₂ ih₁ ih₂ =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [path, Fin.addCases_left, Net.paths]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ih₁ i))
    · simp only [path, Fin.addCases_right, Net.paths]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih₂ i))
  | relabel σ r ih => exact ih (σ i)

theorem card_filter_path {t : Net} {n : ℕ} (r : Routing t n) (e : Fin t.size) :
    (univ.filter fun i => e ∈ r.path i).card = r.load e := by
  induction r with
  | edge a b n =>
    have h : ∀ i, e ∈ (edge a b n).path i := fun i => by
      show (e : Fin 1) ∈ ({0} : Finset (Fin 1))
      rw [Finset.mem_singleton]
      exact Subsingleton.elim _ _
    rw [Finset.filter_true_of_mem (fun i _ => h i)]
    simp [load]
  | ser r₁ r₂ ih₁ ih₂ =>
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simp only [path, load, Fin.addCases_left, Finset.mem_union, castAdd_mem_map_castAdd,
        castAdd_notMem_map_natAdd, or_false]
      exact ih₁ e
    · simp only [path, load, Fin.addCases_right, Finset.mem_union, natAdd_mem_map_natAdd,
        natAdd_notMem_map_castAdd, false_or]
      exact ih₂ e
  | par r₁ r₂ ih₁ ih₂ =>
    rw [Finset.card_filter, Fin.sum_univ_add]
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simp only [path, load, Fin.addCases_left, Fin.addCases_right, castAdd_mem_map_castAdd,
        castAdd_notMem_map_natAdd, ite_false, Finset.sum_const_zero, add_zero]
      rw [← Finset.card_filter]
      exact ih₁ e
    · simp only [path, load, Fin.addCases_left, Fin.addCases_right, natAdd_mem_map_natAdd,
        natAdd_notMem_map_castAdd, ite_false, Finset.sum_const_zero, zero_add]
      rw [← Finset.card_filter]
      exact ih₂ e
  | relabel σ r ih =>
    rw [Finset.card_filter, show (relabel σ r).load e = r.load e from rfl, ← ih e,
      Finset.card_filter]
    exact Equiv.sum_comp σ (fun j => if e ∈ r.path j then 1 else 0)

/-- The cost of a player is the sum of the latencies of the edges of its path. -/
theorem sum_latency {t : Net} {n : ℕ} (r : Routing t n) (i : Fin n) :
    ∑ e ∈ r.path i, ((t.slope e : ℝ) * (r.load e : ℝ) + (t.intercept e : ℝ)) =
      (r.cost i : ℝ) := by
  induction r with
  | edge a b n => simp [path, load, cost, Net.slope, Net.intercept]
  | ser r₁ r₂ ih₁ ih₂ =>
    simp only [path, cost]
    rw [sum_map_union]
    simp only [Net.slope, Net.intercept, load, Fin.addCases_left, Fin.addCases_right]
    rw [ih₁ i, ih₂ i]
    push_cast
    ring
  | par r₁ r₂ ih₁ ih₂ =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [path, cost, Fin.addCases_left]
      rw [Finset.sum_map]
      simpa [Net.slope, Net.intercept, load] using ih₁ i
    · simp only [path, cost, Fin.addCases_right]
      rw [Finset.sum_map]
      simpa [Net.slope, Net.intercept, load] using ih₂ i
  | relabel σ r ih => exact ih (σ i)

/-- A newcomer pays at least `entry` on every path. -/
theorem entry_le {t : Net} {n : ℕ} (r : Routing t n) {S : Finset (Fin t.size)}
    (hS : S ∈ t.paths) :
    (r.entry : ℝ) ≤ ∑ e ∈ S, ((t.slope e : ℝ) * (r.load e : ℝ) + (t.intercept e : ℝ) +
      (t.slope e : ℝ)) := by
  induction r with
  | edge a b n =>
    simp only [Net.paths, Finset.mem_singleton] at hS
    subst hS
    simp [entry, load, Net.slope, Net.intercept]
    ring_nf
    rfl
  | ser r₁ r₂ ih₁ ih₂ =>
    simp only [Net.paths, Finset.mem_image₂, Finset.mem_image] at hS
    obtain ⟨_, ⟨S₁, hS₁, rfl⟩, _, ⟨S₂, hS₂, rfl⟩, rfl⟩ := hS
    rw [sum_map_union]
    simp only [Net.slope, Net.intercept, load, Fin.addCases_left, Fin.addCases_right, entry]
    have h₁ := ih₁ hS₁
    have h₂ := ih₂ hS₂
    push_cast
    linarith
  | par r₁ r₂ ih₁ ih₂ =>
    simp only [Net.paths, Finset.mem_union, Finset.mem_image] at hS
    rcases hS with ⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩
    · rw [Finset.sum_map]
      simp only [Net.slope, Net.intercept, load, Fin.castAddEmb_apply, Fin.addCases_left, entry]
      have h₁ := ih₁ hS₁
      have : ((min r₁.entry r₂.entry : ℚ) : ℝ) ≤ (r₁.entry : ℝ) := by
        exact_mod_cast min_le_left _ _
      linarith
    · rw [Finset.sum_map]
      simp only [Net.slope, Net.intercept, load, Fin.natAddEmb_apply, Fin.addCases_right, entry]
      have h₂ := ih₂ hS₂
      have : ((min r₁.entry r₂.entry : ℚ) : ℝ) ≤ (r₂.entry : ℝ) := by
        exact_mod_cast min_le_right _ _
      linarith
  | relabel σ r ih => exact ih hS

/-- A routed player pays at least `dev` on every path after a switch. -/
theorem dev_le {t : Net} {n : ℕ} (r : Routing t n) (i : Fin n) {S : Finset (Fin t.size)}
    (hS : S ∈ t.paths) :
    (r.dev i : ℝ) ≤ ∑ e ∈ S, ((t.slope e : ℝ) * (r.load e : ℝ) + (t.intercept e : ℝ) +
      if e ∈ r.path i then 0 else (t.slope e : ℝ)) := by
  induction r with
  | edge a b n =>
    simp only [Net.paths, Finset.mem_singleton] at hS
    subst hS
    simp [dev, load, path, Net.slope, Net.intercept]
  | ser r₁ r₂ ih₁ ih₂ =>
    simp only [Net.paths, Finset.mem_image₂, Finset.mem_image] at hS
    obtain ⟨_, ⟨S₁, hS₁, rfl⟩, _, ⟨S₂, hS₂, rfl⟩, rfl⟩ := hS
    rw [sum_map_union]
    simp only [Net.slope, Net.intercept, load, Fin.addCases_left, Fin.addCases_right, dev, path,
      Finset.mem_union, castAdd_mem_map_castAdd, castAdd_notMem_map_natAdd, or_false,
      natAdd_mem_map_natAdd, natAdd_notMem_map_castAdd, false_or]
    have h₁ := ih₁ i hS₁
    have h₂ := ih₂ i hS₂
    push_cast
    linarith
  | par r₁ r₂ ih₁ ih₂ =>
    simp only [Net.paths, Finset.mem_union, Finset.mem_image] at hS
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rcases hS with ⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩
      · rw [Finset.sum_map]
        simp only [Net.slope, Net.intercept, load, Fin.castAddEmb_apply, Fin.addCases_left, dev,
          path, castAdd_mem_map_castAdd]
        have h₁ := ih₁ i hS₁
        have : ((min (r₁.dev i) r₂.entry : ℚ) : ℝ) ≤ (r₁.dev i : ℝ) := by
          exact_mod_cast min_le_left _ _
        linarith
      · rw [Finset.sum_map]
        simp only [Net.slope, Net.intercept, load, Fin.natAddEmb_apply, Fin.addCases_left,
          Fin.addCases_right, dev, path, natAdd_notMem_map_castAdd, ite_false]
        have h₂ := r₂.entry_le hS₂
        have : ((min (r₁.dev i) r₂.entry : ℚ) : ℝ) ≤ (r₂.entry : ℝ) := by
          exact_mod_cast min_le_right _ _
        linarith
    · rcases hS with ⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩
      · rw [Finset.sum_map]
        simp only [Net.slope, Net.intercept, load, Fin.castAddEmb_apply, Fin.addCases_left,
          Fin.addCases_right, dev, path, castAdd_notMem_map_natAdd, ite_false]
        have h₁ := r₁.entry_le hS₁
        have : ((min (r₂.dev i) r₁.entry : ℚ) : ℝ) ≤ (r₁.entry : ℝ) := by
          exact_mod_cast min_le_right _ _
        linarith
      · rw [Finset.sum_map]
        simp only [Net.slope, Net.intercept, load, Fin.natAddEmb_apply, Fin.addCases_right, dev,
          path, natAdd_mem_map_natAdd]
        have h₂ := ih₂ i hS₂
        have : ((min (r₂.dev i) r₁.entry : ℚ) : ℝ) ≤ (r₂.dev i : ℝ) := by
          exact_mod_cast min_le_left _ _
        linarith
  | relabel σ r ih => exact ih (σ i) hS

theorem cost_le_dev {t : Net} {n : ℕ} (r : Routing t n) (h : r.Ok) (i : Fin n) :
    r.cost i ≤ r.dev i := by
  induction r with
  | edge a b n => exact le_rfl
  | ser r₁ r₂ ih₁ ih₂ => exact add_le_add (ih₁ h.1 i) (ih₂ h.2 i)
  | par r₁ r₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, h₁₂, h₂₁⟩ := h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [cost, dev, Fin.addCases_left]
      exact le_min (ih₁ h₁ i) (h₁₂ i)
    · simp only [cost, dev, Fin.addCases_right]
      exact le_min (ih₂ h₂ i) (h₂₁ i)
  | relabel σ r ih => exact ih h (σ i)

theorem total_edge (a b : ℚ) (n : ℕ) : (edge a b n).total = n * (a * n + b) := by
  simp [total, cost]
  ring

theorem total_ser {t₁ t₂ : Net} {n : ℕ} (r₁ : Routing t₁ n) (r₂ : Routing t₂ n) :
    (ser r₁ r₂).total = r₁.total + r₂.total := by
  simp [total, cost, Finset.sum_add_distrib]

theorem total_par {t₁ t₂ : Net} {n₁ n₂ : ℕ} (r₁ : Routing t₁ n₁) (r₂ : Routing t₂ n₂) :
    (par r₁ r₂).total = r₁.total + r₂.total := by
  simp [total, cost, Fin.sum_univ_add]

theorem total_relabel {t : Net} {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Routing t n) :
    (relabel σ r).total = r.total := by
  simp only [total, cost]
  exact Equiv.sum_comp σ r.cost

end Routing

/-! ### The game of a network -/

/-- The symmetric network congestion game of `N` players on the network `t`: every player's
strategies are the `(s, t)`-paths of `t`. -/
def Net.game (t : Net) (N : ℕ) : Game where
  numPlayers := N
  numFacilities := t.size
  strategies := fun _ => t.paths
  slope := fun e => (t.slope e : ℝ)
  intercept := fun e => (t.intercept e : ℝ)

namespace Routing

variable {t : Net} {N : ℕ}

/-- The profile in which each player uses its path in `r`. -/
def profile (r : Routing t N) : (t.game N).Profile := fun i => r.path i

theorem game_load (r : Routing t N) (e : Fin t.size) :
    (t.game N).load r.profile e = r.load e :=
  r.card_filter_path e

theorem game_cost (r : Routing t N) (i : Fin N) :
    (t.game N).cost r.profile i = (r.cost i : ℝ) := by
  rw [← r.sum_latency i]
  unfold Game.cost Game.latency
  refine Finset.sum_congr rfl fun e _ => ?_
  change (t.slope e : ℝ) * (((t.game N).load r.profile e : ℕ) : ℝ) + (t.intercept e : ℝ) = _
  rw [r.game_load e]

theorem game_sumCost (r : Routing t N) :
    (t.game N).sumCost r.profile = (r.total : ℝ) := by
  unfold Game.sumCost total
  push_cast
  exact Finset.sum_congr rfl fun i _ => r.game_cost i

theorem isProfile (r : Routing t N) : (t.game N).IsProfile r.profile :=
  fun i => r.path_mem i

/-- A routing that satisfies `Ok` is a pure Nash equilibrium. -/
theorem isPureNash (r : Routing t N) (h : r.Ok) : (t.game N).IsPureNash r.profile := by
  refine ⟨r.isProfile, fun i S hS => ?_⟩
  rw [Game.cost_deviate, r.game_cost i]
  have h₁ : (r.cost i : ℝ) ≤ (r.dev i : ℝ) := by exact_mod_cast r.cost_le_dev h i
  refine h₁.trans ((r.dev_le i hS).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold Game.latency
  change _ = (t.slope e : ℝ) * (((t.game N).load r.profile e : ℕ) : ℝ) + (t.intercept e : ℝ) +
    (if e ∈ r.path i then 0 else (t.slope e : ℝ))
  rw [r.game_load e]

end Routing

theorem Net.isSeriesParallelNetworkGame (t : Net) (N : ℕ) :
    Challenges.MaxCostSeriesParallelSymmetric.IsSeriesParallelNetworkGame (t.game N) :=
  ⟨t.paths, t.isSeriesParallelPaths, fun _ => rfl⟩

theorem Net.valid (t : Net) (N : ℕ) (h : t.Nonneg) (r : Routing t N) (hN : 0 < N) :
    family.valid (t.game N) :=
  { numPlayers_pos := hN
    strategies_nonempty := fun _ => ⟨r.path ⟨0, hN⟩, r.path_mem _⟩
    slope_nonneg := fun e => by
      show (0 : ℝ) ≤ (t.slope e : ℝ)
      exact_mod_cast h.slope e
    intercept_nonneg := fun e => by
      show (0 : ℝ) ≤ (t.intercept e : ℝ)
      exact_mod_cast h.intercept e }

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000
