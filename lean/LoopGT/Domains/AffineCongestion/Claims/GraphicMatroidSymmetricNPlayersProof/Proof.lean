/-
Copyright (c) 2026 Han Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Han Wu
-/
module

public import LoopGT.Domains.AffineCongestion.Claims.GraphicMatroidSymmetricNPlayersProof
public import LoopGT.Domains.AffineCongestion.Lemmas.UpperBounds

/-!
# The price of anarchy of symmetric spanning-tree games

For each fixed N ≥ 5, finite networks approach the symmetric upper bound.
The proof compares two profiles on the same graph. A charge on each nonroot
vertex certifies best responses against every spanning tree. The last part
shows how to close a finite construction while making its boundary cost
negligible. The main theorem is `solution`.
-/

@[expose] public section

noncomputable section
open Finset LoopGT LoopGT.AffineCongestion
open LoopGT.AffineCongestion.Challenges.GraphicMatroidSymmetricNPlayers
namespace LoopGT.AffineCongestion.GraphicMatroidSymmetricNPlayersProof
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-! ## Rooted trees and the cost of any alternative tree -/

section

variable {N : ℕ} {V E : Type} [Fintype V] [Fintype E]

abbrev I (n : ℕ) := Fin n

abbrev Ends (V E : Type) := E → Option V × Option V

def vertex (V : Type) [Fintype V] := Fintype.equivFin (Option V)

def num (E : Type) [Fintype E] := Fintype.equivFin E

def graph (d : Ends V E) (e : Fin (Fintype.card E)) :=
  Prod.map (vertex V) (vertex V) (d ((num E).symm e))

def pick (A : E → Finset (I N)) (i : I N) : Finset (Fin (Fintype.card E)) :=
  univ.filter fun e => i ∈ A ((num E).symm e)

/-- A profile has one outgoing edge per nonroot vertex for each player.
Ranks decrease along these edges until the root is reached. -/
structure Oriented (d : Ends V E) (A : E → Finset (I N)) (c : E → V)
    (r : I N → V → ℕ) : Prop where
  one : ∀ i v, ∃! e, i ∈ A e ∧ c e = v
  down : ∀ i e, i ∈ A e → ∃ u : Option V,
    (d e = (some (c e), u) ∨ d e = (u, some (c e))) ∧
    (∀ w, u = some w → r i w < r i (c e))

variable {d : Ends V E} {A : E → Finset (I N)} {c : E → V} {r : I N → V → ℕ}

lemma mem_pick (A : E → Finset (I N)) (i : I N) (e : Fin (Fintype.card E)) :
    e ∈ pick A i ↔ i ∈ A ((num E).symm e) := by simp [pick]

lemma Oriented.bij (h : Oriented d A c r) (i : I N) :
    Set.BijOn (fun e => c ((num E).symm e)) ↑(pick A i) (↑(univ : Finset V)) := by
  refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
  · intro x hx y hy eq
    apply (num E).symm.injective
    exact (h.one i _).unique ⟨(mem_pick ..).mp hx, eq⟩ ⟨(mem_pick ..).mp hy, rfl⟩
  · intro v _
    obtain ⟨e, ⟨a, b⟩, _⟩ := h.one i v
    exact ⟨num E e, (mem_pick ..).mpr (by simpa), by simpa⟩

lemma Oriented.tree (h : Oriented d A c r) (i : I N) :
    IsSpanningTree (graph d) (pick A i) := by
  refine ⟨?_, ?_⟩
  · have b := h.bij i
    have eq : (pick A i).card = (univ : Finset V).card :=
      card_bij (fun e _ => c ((num E).symm e)) (fun _ a => b.1 a)
        (fun _ hx _ hy eq => b.2.1 hx hy eq) (fun _ a => by
          obtain ⟨x, hx, h⟩ := b.2.2 a; exact ⟨x, hx, h⟩)
    rw [eq, card_univ, Fintype.card_option]
  let adj := adjacent (graph d) (pick A i)
  have rev : ∀ {x y}, adj x y → adj y x := by
    rintro x y ⟨e, he, a⟩; exact ⟨e, he, a.symm⟩
  have conn (v : V) :
      Relation.ReflTransGen adj (vertex V none) (vertex V (some v)) := by
    induction v using (measure (r i)).wf.induction with
    | h v ih =>
      obtain ⟨e, ⟨a, hc⟩, _⟩ := h.one i v
      subst v
      obtain ⟨u, hu, lt⟩ := h.down i e a
      have step : adj (vertex V u) (vertex V (some (c e))) := by
        refine ⟨num E e, (mem_pick ..).mpr (by simpa), ?_⟩
        rcases hu with eq|eq
        · right; simp [graph, eq]
        · left; simp [graph, eq]
      apply Relation.ReflTransGen.tail _ step
      cases u with
      | none => exact .refl
      | some w => exact ih w (lt w rfl)
  have paths (x) : Relation.ReflTransGen adj (vertex V none) x := by
    obtain ⟨_|w, rfl⟩ := (vertex V).surjective x
    · exact .refl
    · exact conn w
  intro x y
  have sym {u v} (a : Relation.ReflTransGen adj u v) : Relation.ReflTransGen adj v u := by
    induction a with
    | refl => exact .refl
    | tail _ h ih => exact .head (rev h) ih
  exact (sym (paths x)).trans (paths y)

/-- Any spanning tree must cover every nonroot vertex. Charge a newly
reached vertex to its entering edge. -/
lemma cover {S : Finset (Fin (Fintype.card E))} (ht : IsSpanningTree (graph d) S)
    (f : Fin (Fintype.card E) → ℝ) (p : V → ℝ)
    (bound : ∀ e ∈ S, ∀ v, (d ((num E).symm e)).1 = some v ∨
      (d ((num E).symm e)).2 = some v → p v ≤ f e) :
    ∑ v, p v ≤ ∑ e ∈ S, f e := by
  classical
  let F := fun e => d ((num E).symm e)
  let OK := fun W : Finset (Option V) => fun T : Finset (Fin (Fintype.card E)) =>
    none ∈ W ∧ T ⊆ S ∧ T.card+1 = W.card ∧
    (∀ e ∈ T, (F e).1 ∈ W ∧ (F e).2 ∈ W) ∧
    (∑ u ∈ W, u.elim 0 p) ≤ ∑ e ∈ T, f e
  let L := univ.filter fun W => ∃ T, OK W T
  have ini : L.Nonempty :=
    ⟨{none}, mem_filter.mpr ⟨mem_univ _, ∅, by simp [OK]⟩⟩
  obtain ⟨W, hw, hmax⟩ := exists_max_image L card ini
  obtain ⟨T, hn, hsub, hcard, hin, hs⟩ := (mem_filter.mp hw).2
  have closed {x y} (hx : (vertex V).symm x ∈ W) (a : adjacent (graph d) S x y) :
      (vertex V).symm y ∈ W := by
    by_contra hy
    obtain ⟨e, he, ee⟩ := a
    have eq : F e = ((vertex V).symm x, (vertex V).symm y) ∨
        F e = ((vertex V).symm y, (vertex V).symm x) := by
      change (vertex V (F e).1, vertex V (F e).2) = _ ∨
        (vertex V (F e).1, vertex V (F e).2) = _ at ee
      rcases ee with a|a <;> simp only [Prod.mk.injEq] at a <;>
        rw [← a.1, ← a.2] <;> simp
    have ne : e ∉ T := by
      intro h
      have b := hin e h
      rcases eq with g|g <;> rw [g] at b
      · exact hy b.2
      · exact hy b.1
    have inc : ((vertex V).symm y).elim 0 p ≤ f e := by
      cases q : (vertex V).symm y with
      | none => exact (hy (q.symm ▸ hn)).elim
      | some v =>
        apply bound e he v
        change (F e).1 = _ ∨ (F e).2 = _
        rcases eq with g|g <;> simp [g, q]
    have mem : insert ((vertex V).symm y) W ∈ L := by
      refine mem_filter.mpr ⟨mem_univ _, insert e T, mem_insert_of_mem hn,
        insert_subset he hsub, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem ne, card_insert_of_notMem hy, hcard]
      · intro z hz
        rcases mem_insert.mp hz with rfl|t
        · rcases eq with g|g <;> simp [g, hx]
        · exact ⟨mem_insert_of_mem (hin _ t).1, mem_insert_of_mem (hin _ t).2⟩
      · rw [sum_insert hy, sum_insert ne]; exact add_le_add inc hs
    have h := hmax _ mem; rw [card_insert_of_notMem hy] at h; omega
  have all : W = univ := by
    apply eq_univ_of_forall
    intro u
    have goal (z) (h : Relation.ReflTransGen (adjacent (graph d) S) (vertex V none) z) :
        (vertex V).symm z ∈ W := by
      induction h with
      | refl => simpa
      | tail _ a ih => exact closed ih a
    simpa using goal (vertex V u) (ht.2 _ _)
  subst W
  have ht' := ht.1
  rw [card_univ] at hcard
  obtain rfl := eq_of_subset_of_card_le hsub (by omega)
  simpa [Fintype.sum_option] using hs

end

/-! ## From edge users to a game in the original strategy space -/

section

namespace Market
variable {N : ℕ} {V E : Type} [Fintype V] [Fintype E]

abbrev make (N : ℕ) (d : Ends V E) (a : E → ℝ) : Game where
  numPlayers := N
  numFacilities := Fintype.card E
  strategies := fun _ => by classical exact univ.filter (IsSpanningTree (graph d))
  slope := fun e => a ((num E).symm e)
  intercept := fun _ => 0

variable {d : Ends V E} {a : E → ℝ} {A : E → Finset (I N)} {c : E → V} {r : I N → V → ℕ}

lemma avail (i : I N) (T : Finset (Fin (Fintype.card E))) :
    T ∈ (make N d a).strategies i ↔ IsSpanningTree (graph d) T := by
  classical
  change T ∈ univ.filter (IsSpanningTree (graph d)) ↔ _
  simp

lemma fee (a : E → ℝ) (d : Ends V E) (A : E → Finset (I N)) (j : Fin (Fintype.card E)) :
    (make N d a).latency j ((make N d a).load (pick A) j) =
    a ((num E).symm j) * ((A ((num E).symm j)).card : ℝ) := by
  have eq : (make N d a).load (pick A) j = (A ((num E).symm j)).card := by
    change (univ.filter fun i : I N => j ∈ pick A i).card = _
    congr 1; ext; simp [mem_pick]
  rw [eq]; simp [Game.latency]

lemma bill (h : Oriented d A c r) (p : I N → V → ℝ)
    (paid : ∀ i e, i ∈ A e → a e * ((A e).card:ℝ) = p i (c e)) (i : I N) :
    (make N d a).cost (pick A) i = ∑ v, p i v := by
  have b := h.bij i
  change (∑ e ∈ pick A i, (make N d a).latency e ((make N d a).load (pick A) e)) = _
  refine sum_bij (fun e _ => c ((num E).symm e)) (fun _ a => b.1 a)
    (fun _ hx _ hy eq => b.2.1 hx hy eq) (fun _ a => ?_) ?_
  · obtain ⟨x, hx, he⟩ := b.2.2 a; exact ⟨x, hx, he⟩
  · intro j hj; rw [fee]; exact paid _ _ ((mem_pick ..).mp hj)

lemma realize {P : E → Finset (I N)} {z : E → V} {s : I N → V → ℕ}
    (hN : 5 ≤ N) (ha : ∀ e, 0 ≤ a e) (h : Oriented d A c r) (hp : Oriented d P z s)
    (p q : I N → V → ℝ)
    (paid : ∀ i e, i ∈ A e → a e * ((A e).card:ℝ) = p i (c e))
    (paidP : ∀ i e, i ∈ P e → a e * ((P e).card:ℝ) = q i (z e))
    (low : ∀ i e v, (d e).1 = some v ∨ (d e).2 = some v →
      p i v ≤ a e * ((A e).card:ℝ) + if i ∈ A e then 0 else a e)
    {b : ℝ} (adv : b * (∑ v, ∑ i, q i v) < ∑ v, ∑ i, p i v) :
    (∃ G : Game, G.Valid ∧ graphicWithPlayers N G ∧ (∀ e, G.intercept e = 0) ∧ sumExceeds G b) := by
  let G := make N d a
  have valid : G.Valid :=
    ⟨by change 0 < N; omega, fun i => ⟨_, (avail ..).mpr (h.tree i)⟩,
      fun e => ha _, fun _ => le_rfl⟩
  have graphic : graphicWithPlayers N G :=
    ⟨⟨_, graph d, fun i T => avail i T⟩, rfl⟩
  refine ⟨G, valid, graphic, (fun _ => rfl), pick A, ⟨fun i => (avail ..).mpr (h.tree i), ?_⟩, pick P,
    (fun i => (avail ..).mpr (hp.tree i)), ?_⟩
  · intro i T hT
    rw [G.cost_deviate (pick A) i T, bill h p paid i]
    apply cover ((avail ..).mp hT) (p := p i)
    intro j _ v he
    change p i v ≤ (make N d a).latency j ((make N d a).load (pick A) j) +
        if j ∈ pick A i then 0 else a ((num E).symm j)
    simp only [fee, mem_pick]
    exact low _ _ _ he
  · change b * (∑ i : I N, G.cost (pick P) i) < ∑ i : I N, G.cost (pick A) i
    rw [sum_congr rfl (fun i _ => bill hp q paidP i), sum_congr rfl (fun i _ => bill h p paid i)]
    rw [sum_comm, sum_comm (f := p)]
    exact adv
end Market

end

/-! ## Vertex labels and incidence requirements -/

section

abbrev J (N : ℕ) := Fin (N-1)

structure Team (N : ℕ) where
  mem : Finset (I N)
  size : mem.card = 1 ∨ mem.card = 2

/-- The members of a team pay x at this vertex. Other players pay y.
Seeds start the construction. Tips are the vertices in the current boundary. -/
structure Row (N : ℕ) extends Team N where
  x : ℝ
  pos : 0 < x
  seed : Bool
  tip : Bool

variable {N : ℕ} {V : Type}
namespace Row

def rate (r : Row N) : ℝ := r.x / r.mem.card

def y (r : Row N) : ℝ := r.x + r.rate

def price (r : Row N) (i : I N) : ℝ := if i ∈ r.mem then r.x else r.y

def other (r : Row N) : ℝ := if r.seed then N*r.x else r.rate

lemma fee (r : Row N) : r.rate * (r.mem.card:ℝ) = r.x := by
  have h := r.size
  exact div_mul_cancel₀ _ (by exact_mod_cast (show r.mem.card ≠ 0 by omega))

lemma pos_rate (r : Row N) : 0 < r.rate := by
  have h := r.size
  exact div_pos r.pos (by exact_mod_cast (show 0 < r.mem.card by omega))

lemma pos_y (r : Row N) : 0 < r.y := add_pos r.pos r.pos_rate

lemma le_y (r : Row N) : r.x ≤ r.y := le_add_of_nonneg_right r.pos_rate.le

lemma bound (r : Row N) (i : I N) : r.price i ≤ r.y := by
  unfold price; split; exact r.le_y; exact le_rfl
end Row

def serves (row : V → Row N) (back : V → J N → V) (i : I N) (v : V) (e : V × J N) : Prop :=
  (row e.1).seed = false ∧ i ∈ (row e.1).mem ∧ back e.1 e.2 = v

/-- Each nonseed star points back to older vertices. At a closed vertex,
each player outside its team is served by exactly one later star. -/
structure Layout (N : ℕ) (V : Type) where
  row : V → Row N
  depth : V → ℕ
  back : V → J N → V
  link : ∀ v j, (row v).seed = false →
    let u := back v j
    depth u < depth v ∧ (row u).tip = false ∧ (row u).y = (row v).x ∧
      ∀ i ∈ (row v).mem, i ∉ (row u).mem
  uniq : ∀ i v, (row v).tip = false → i ∉ (row v).mem → ∃! e, serves row back i v e

def credit (N : ℕ) : ℝ := ((N:ℝ)-1)/(2*(N:ℝ)+1)

def gain (b : ℝ) (r : Row N) := (∑ i, r.price i) - b * N * r.other

def value (b : ℝ) (r : Row N) := gain b r +
  if r.tip then credit N * ((N:ℝ) - r.mem.card) * r.y else 0

def weight (r : Row N) := if r.tip then (4-(r.mem.card:ℝ))*r.x else 0

lemma priceSum (r : Row N) :
    ∑ i, r.price i = (r.mem.card:ℝ)*r.x + ((N:ℝ)-r.mem.card)*r.y := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ r.mem)]
  have eq : (univ.filter fun i => i ∈ r.mem) = r.mem := by ext; simp
  have eq' : (univ.filter fun i => i ∉ r.mem) = univ \ r.mem := by ext; simp
  rw [eq, eq']
  congr 1
  · calc
      _ = ∑ _i ∈ r.mem, r.x := sum_congr rfl (fun i h => ite_eq_left h)
      _ = _ := by simp
  · calc
      _ = ∑ _i ∈ univ \ r.mem, r.y := sum_congr rfl (fun i h => ite_eq_right (mem_sdiff.mp h).2)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _),
          Nat.cast_sub (card_le_card (subset_univ _)), card_univ, Fintype.card_fin]

end

/-! ## Two profiles on the same graph -/

section

/-- At v, the three kinds of edges are the terminal edge, the team edge
to the root and the N − 1 spokes. A seed has unused loops in the spoke slots. -/
abbrev Edge (N : ℕ) (V : Type) := V × Option (Option (J N))
namespace Layout
variable {N : ℕ} {V : Type} (L : Layout N V)

def ends : Ends V (Edge N V)
  | (v, some (some j)) => (some v, some (L.back v j))
  | (v, _) => (some v, none)

def assigned : Edge N V → V
  | (v, some (some j)) => L.back v j
  | (v, _) => v

def users : Edge N V → Finset (I N)
  | (v, none) => if (L.row v).tip then univ \ (L.row v).mem else ∅
  | (v, some none) => (L.row v).mem
  | (v, some (some _)) => if (L.row v).seed then ∅ else (L.row v).mem

/-- In the equilibrium, a nonmember reaches the root either directly or
through a vertex where the player belongs to the team. -/
def rank (i : I N) (v : V) : ℕ := if i ∈ (L.row v).mem then 0 else 1

lemma side {v : V} {j : J N} {i : I N} (h : i ∈ L.users (v, some (some j))) :
    (L.row v).seed = false ∧ i ∈ (L.row v).mem := by
  cases b : (L.row v).seed <;> simp [users, b] at h ⊢
  exact h

lemma endmem {v : V} {i : I N} :
    i ∈ L.users (v, none) ↔ (L.row v).tip = true ∧ i ∉ (L.row v).mem := by
  cases b : (L.row v).tip <;> simp [users, b]

lemma oriented : Oriented L.ends L.users L.assigned L.rank := by
  constructor
  · intro i v
    have test (w : V) (j : J N) (a : i ∈ L.users (w, some (some j)))
        (e : L.assigned (w, some (some j)) = v) :
        (L.row v).tip = false ∧ i ∉ (L.row v).mem ∧ serves L.row L.back i v (w, j) := by
      obtain ⟨s, m⟩ := L.side a
      have t := L.link w j s
      subst v
      exact ⟨t.2.1, t.2.2.2 i m, s, m, rfl⟩
    by_cases o : i ∈ (L.row v).mem
    · refine ⟨(v, some none), ⟨o, rfl⟩, ?_⟩
      rintro ⟨w, _|(_|j)⟩ ⟨a, e⟩
      · change w=v at e; subst w; exact ((L.endmem.mp a).2 o).elim
      · change w=v at e; subst w; rfl
      · exact ((test w j a e).2.1 o).elim
    cases b : (L.row v).tip with
    | true =>
      refine ⟨(v, none), ⟨L.endmem.mpr ⟨b, o⟩, rfl⟩, ?_⟩
      rintro ⟨w, _|(_|j)⟩ ⟨a, e⟩
      · change w=v at e; subst w; rfl
      · change w=v at e; subst w; exact (o a).elim
      · have := (test w j a e).1; simp [b] at this
    | false =>
      obtain ⟨⟨z, l⟩, h, u⟩ := L.uniq i v b o
      change (L.row z).seed = false ∧ i ∈ (L.row z).mem ∧ L.back z l = v at h
      refine ⟨(z, some (some l)), ⟨by simp [users, h.1, h.2.1], h.2.2⟩, ?_⟩
      rintro ⟨w, _|(_|j)⟩ ⟨a, e⟩
      · change w=v at e; subst w; have := (L.endmem.mp a).1; simp [b] at this
      · change w=v at e; subst w; exact (o a).elim
      · have eq := u (w, j) (test w j a e).2.2
        exact congrArg (fun t : V × J N => (t.1, some (some t.2))) eq
  · rintro i ⟨v, _|(_|j)⟩ h
    · exact ⟨none, .inl rfl, by simp⟩
    · exact ⟨none, .inl rfl, by simp⟩
    · obtain ⟨a, b⟩ := L.side h
      have m := (L.link v j a).2.2.2 i b
      refine ⟨some v, .inr rfl, ?_⟩
      intro w hw
      obtain rfl := Option.some.inj hw
      simp [assigned, rank, b, m]

def tag (hN : 5 ≤ N) : I N ≃ Option (J N) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]; omega)
variable (hN : 5 ≤ N)
include hN
def port (hN : 5 ≤ N) (i : I N) (v : V) : Option (Option (J N)) :=
  some (if (L.row v).seed then none else tag hN i)

def compare (hN : 5 ≤ N) (e : Edge N V) : Finset (I N) :=
  univ.filter fun i => L.port hN i e.1 = e.2

lemma orientedP : Oriented L.ends (L.compare hN) Prod.fst (fun _ => L.depth) := by
  constructor
  · intro i v
    refine ⟨(v, L.port hN i v), ⟨by simp [compare], rfl⟩, ?_⟩
    rintro ⟨w, j⟩ ⟨a, e⟩
    change w=v at e; subst w
    exact Prod.ext rfl ((mem_filter.mp a).2.symm)
  · rintro i ⟨v, _|(_|j)⟩ h
    · exact ⟨none, .inl rfl, by simp⟩
    · exact ⟨none, .inl rfl, by simp⟩
    · have s : (L.row v).seed = false := by
        by_contra! e; simp [compare, port, e] at h
      refine ⟨some (L.back v j), .inl rfl, ?_⟩
      intro w hw; obtain rfl := Option.some.inj hw
      exact (L.link v j s).1
end Layout

end

/-! ## Edge costs and the Nash certificate -/

section

namespace Layout
variable {N : ℕ} {V : Type} (L : Layout N V)

def slope : Edge N V → ℝ
  | (v, none) => if (L.row v).tip then (L.row v).y / (↑N - ↑(L.row v).mem.card)
                else (L.row v).y
  | (v, some none) => (L.row v).rate
  | (v, some (some _)) => if (L.row v).seed then (L.row v).y else (L.row v).rate

def toll (i : I N) (e : Edge N V) :=
  L.slope e * ((L.users e).card : ℝ) + if i ∈ L.users e then 0 else L.slope e

variable (hN : 5 ≤ N)
include hN
lemma rempos (v : V) : (0:ℝ) < ↑N - ↑(L.row v).mem.card := by
  have c := (L.row v).size
  exact sub_pos.mpr (by exact_mod_cast (show (L.row v).mem.card < N by omega))

lemma pos (e : Edge N V) : 0 ≤ L.slope e := by
  obtain ⟨v, _|(_|j)⟩ := e
  · simp only [slope]; split
    · exact div_nonneg (L.row v).pos_y.le (L.rempos hN v).le
    · exact (L.row v).pos_y.le
  · exact (L.row v).pos_rate.le
  · simp only [slope]; split
    · exact (L.row v).pos_y.le
    · exact (L.row v).pos_rate.le

lemma capPaid (v : V) (h : (L.row v).tip = true) :
    L.slope (v, none) * ((L.users (v, none)).card:ℝ) = (L.row v).y := by
  simp only [slope, users, h, ite_true, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]
  rw [Nat.cast_sub (show (L.row v).mem.card ≤ N by have := (L.row v).size; omega)]
  exact div_mul_cancel₀ _ (L.rempos hN v).ne'

lemma paid (i : I N) (e : Edge N V) (h : i ∈ L.users e) :
    L.slope e * ((L.users e).card:ℝ) = (L.row (L.assigned e)).price i := by
  obtain ⟨v, _|(_|j)⟩ := e
  · obtain ⟨t, o⟩ := L.endmem.mp h
    rw [L.capPaid hN v t]; simp [assigned, Row.price, o]
  · change i ∈ (L.row v).mem at h
    simp [slope, users, assigned, Row.fee, Row.price, h]
  · obtain ⟨s, o⟩ := L.side h
    have eq := L.link v j s
    simp [slope, users, s, assigned, Row.price, eq.2.2.2 i o, eq.2.2.1, Row.fee]

lemma paidP (seedOne : ∀ v, (L.row v).seed = true → (L.row v).mem.card = 1)
    (i : I N) (e : Edge N V) (h : i ∈ L.compare hN e) :
    L.slope e * ((L.compare hN e).card:ℝ) = (L.row e.1).other := by
  obtain ⟨v, j⟩ := e
  have a : L.port hN i v = j := (mem_filter.mp h).2
  subst j
  cases s : (L.row v).seed with
  | true =>
    simp [port, slope, compare, s, Row.other, Row.rate, show (L.row v).mem.card = 1 from by
      exact seedOne v s, mul_comm]
  | false =>
    have sing : L.compare hN (v, L.port hN i v) = {i} := by
      ext x; simp [compare, port, s]
    have sp : L.slope (v, L.port hN i v) = (L.row v).rate := by
      simp only [port, s, Bool.false_eq_true, ite_false]
      cases tag hN i <;> simp [slope, s]
    rw [sing, sp]; simp [Row.other, s]

/-- If player i switches to any tree using e, the cost of e covers the
charge at either nonroot endpoint, even when i already uses e. -/
lemma low (seedBack : ∀ v j, (L.row v).seed = true → L.back v j = v) (i : I N) (e : Edge N V) (w : V)
    (hw : (L.ends e).1 = some w ∨ (L.ends e).2 = some w) :
    (L.row w).price i ≤ L.toll i e := by
  obtain ⟨v, _|(_|j)⟩ := e
  · simp [ends] at hw; subst w
    apply le_trans ((L.row v).bound _)
    unfold toll
    cases s : (L.row v).tip with
    | true =>
      rw [L.capPaid hN v s]
      apply le_add_of_nonneg_right; split; exact le_rfl; exact L.pos hN _
    | false => simp [users, s, slope]
  · simp [ends] at hw; subst w
    unfold toll; by_cases o : i ∈ (L.row v).mem <;>
      simp [Row.price, users, slope, Row.fee, o, Row.y]
  · simp [ends] at hw
    cases s : (L.row v).seed with
    | true =>
      have eq := seedBack v j s
      rw [eq] at hw
      have u := hw.elim id id; subst w
      simpa [toll, users, s, slope] using (L.row v).bound i
    | false =>
      have link := L.link v j s
      rcases hw with hv|hv <;> subst w
      · by_cases o : i ∈ (L.row v).mem <;>
          simp [toll, Row.price, users, slope, s, Row.fee, o, Row.y]
      · apply le_trans ((L.row (L.back v j)).bound _)
        rw [link.2.2.1]
        simp only [toll, users, s, slope, Bool.false_eq_true, ite_false, Row.fee]
        exact le_add_of_nonneg_right (by split; exact le_rfl; exact (L.row v).pos_rate.le)

def Clean : Prop := (∀ v, (L.row v).seed = true → (L.row v).mem.card = 1) ∧
    (∀ v j, (L.row v).seed = true → L.back v j = v)

lemma exhibit [Fintype V] (hc : L.Clean) {b : ℝ} (adv : 0 < ∑ v, gain b (L.row v)) :
    (∃ G : Game, G.Valid ∧ graphicWithPlayers N G ∧ (∀ e, G.intercept e = 0) ∧ sumExceeds G b) := by
  apply Market.realize hN (L.pos hN) L.oriented (L.orientedP hN)
    (fun i v => (L.row v).price i) (fun _ v => (L.row v).other)
    (L.paid hN) (L.paidP hN hc.1) (L.low hN hc.2)
  simp only [gain, sum_sub_distrib, sub_pos] at adv
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [mul_sum, mul_assoc] using adv
end Layout

end

/-! ## Dividing the players who still need a connection -/

section

variable {N : ℕ}

abbrev Pack (N : ℕ) := Finset (Finset (I N))

def Part (S : Finset (I N)) (F : Pack N) : Prop :=
  (∀ A ∈ F, (A.card = 1 ∨ A.card = 2) ∧ A ⊆ S) ∧
  (∀ i ∈ S, ∃! A, A ∈ F ∧ i ∈ A) ∧
  ∑ A ∈ F, A.card = S.card

lemma splitPair (S : Finset (I N)) :
    ∃ F, Part S F ∧ 2*F.card ≤ S.card+1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : S.card = 0
    · rw [card_eq_zero.mp a]; exact ⟨∅, by simp [Part], by simp⟩
    by_cases b : S.card = 1
    · refine ⟨{S}, ⟨by simp [b], ?_, by simp⟩, by simp [b]⟩
      intro i hi
      exact ⟨S, ⟨mem_singleton_self _, hi⟩, fun _ h => mem_singleton.mp h.1⟩
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    let D : Finset (I N) := {i, j}
    have c : D.card = 2 := card_pair ne
    have sub : D ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
    have sc := card_sdiff_of_subset sub
    have ss : S \ D ⊂ S := ssubset_iff_of_subset (sdiff_subset) |>.mpr ⟨i, hi, by simp [D]⟩
    obtain ⟨F, ⟨u, z, v⟩, r⟩ := ih _ ss
    have diff (A) (h : A ∈ F) (l) (hl : l ∈ A) := mem_sdiff.mp ((u A h).2 hl)
    have out : D ∉ F := fun t => (diff D t i (by simp [D])).2 (by simp [D])
    refine ⟨insert D F, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro A h; rcases mem_insert.mp h with rfl|h
      · exact ⟨.inr c, sub⟩
      · exact ⟨(u A h).1, (u A h).2.trans sdiff_subset⟩
    · intro l hl; by_cases t : l ∈ D
      · refine ⟨D, ⟨mem_insert_self _ _, t⟩, ?_⟩
        rintro A ⟨ha, la⟩
        exact (mem_insert.mp ha).resolve_right (fun h => (diff _ h l la).2 t)
      · obtain ⟨A, ⟨hA, lA⟩, un⟩ := z l (mem_sdiff.mpr ⟨hl, t⟩)
        refine ⟨A, ⟨mem_insert_of_mem hA, lA⟩, ?_⟩
        rintro B ⟨hB, lB⟩
        exact un B ⟨(mem_insert.mp hB).resolve_left (fun e => t (e ▸ lB)), lB⟩
    · rw [sum_insert out, v]; omega
    · rw [card_insert_of_notMem out]; omega

def singles (S : Finset (I N)) : Pack N := S.image fun i => {i}

lemma splitOne (S : Finset (I N)) :
    Part S (singles S) ∧ ∀ A ∈ singles S, A.card = 1 := by
  have eq (A) (a : A ∈ singles S) : A.card = 1 ∧ A ⊆ S := by
    obtain ⟨i, h, rfl⟩ := mem_image.mp a; simp [h]
  refine ⟨⟨fun A a => ⟨.inl (eq A a).1, (eq A a).2⟩, ?_, ?_⟩, fun A a => (eq A a).1⟩
  · intro i h; refine ⟨{i}, ⟨mem_image_of_mem _ h, mem_singleton_self _⟩, ?_⟩
    rintro A ⟨ha, m⟩; obtain ⟨j, _, rfl⟩ := mem_image.mp ha; simp_all
  · unfold singles; rw [sum_image (by intro i _ j _ h; simpa using h)]; simp

end

/-! ## Attaching a star to N − 1 copies -/

section

variable {N : ℕ} {V : Type}

def pending (r : Row N) : Finset (I N) := if r.tip then univ \ r.mem else ∅

def closed (r : Row N) : Row N := {r with tip := false}

def child (r : Row N) (T : Team N) : Row N := ⟨T, r.y, r.pos_y, false, true⟩

def kid (r : Row N) {F : Pack N} (h : Part (pending r) F) (u : ↥F) :=
  child r ⟨u.val, (h.1 u u.property).1⟩

lemma pending_iff (r : Row N) (i : I N) : i ∈ pending r ↔ r.tip = true ∧ i ∉ r.mem := by
  cases e : r.tip <;> simp [pending, e]

lemma pending_card (r : Row N) (e : r.tip = true) :
    ((pending r).card:ℝ) = (N:ℝ) - r.mem.card := by
  rw [pending, ite_eq_left e, card_sdiff_of_subset (subset_univ _),
    Nat.cast_sub (card_le_card (subset_univ _)), card_univ, Fintype.card_fin]

abbrev Bigger (N : ℕ) (F : V → Pack N) :=
  (V × J N) ⊕ (Σ v, ↥(F v))
namespace Layout
variable (L : Layout N V) (F : V → Pack N) (h : ∀ v, Part (pending (L.row v)) (F v))

def nextRow (h : ∀ v, Part (pending (L.row v)) (F v)) : Bigger N F → Row N
  | .inl (v, _) => closed (L.row v)
  | .inr ⟨v, u⟩ => kid (L.row v) (h v) u

def nextDepth : Bigger N F → ℕ
  | .inl (v, _) => L.depth v
  | .inr ⟨v, _⟩ => L.depth v + 1

def nextBack : Bigger N F → J N → Bigger N F
  | .inl (v, b), j => .inl (L.back v j, b)
  | .inr ⟨v, _⟩, j => .inl (v, j)

/-- Replicate the existing graph N − 1 times with a common root. For each
group of unserved players, add a vertex with a spoke to each copy. -/
def grow (h : ∀ v, Part (pending (L.row v)) (F v)) : Layout N (Bigger N F) where
  row := L.nextRow F h
  depth := L.nextDepth F
  back := L.nextBack F
  link := by
    rintro (⟨v, b⟩|⟨v, u⟩) j s
    · have p := L.link v j s
      exact ⟨p.1, rfl, p.2.2.1, p.2.2.2⟩
    · refine ⟨Nat.lt_succ_self _, rfl, rfl, ?_⟩
      intro i hi
      exact ((pending_iff _ _).mp (((h v).1 _ u.property).2 hi)).2
  uniq := by
    rintro i (⟨v, b⟩|⟨v, u⟩) s ni
    · change i ∉ (L.row v).mem at ni
      cases e : (L.row v).tip with
      | false =>
        obtain ⟨⟨w, j⟩, ⟨a, o, c⟩, un⟩ := L.uniq i v e ni
        change L.back w j = v at c
        refine ⟨(.inl (w, b), j), ⟨a, o, by simp [nextBack, c]⟩, ?_⟩
        rintro ⟨(⟨x, d⟩|⟨x, t⟩), l⟩ ⟨hs, hm, hb⟩
        · simp only [nextBack, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨z, rfl⟩ := hb
          have eq := un (x, l) ⟨hs, hm, z⟩
          exact congrArg (fun a : V × J N => (Sum.inl (a.1, d), a.2)) eq
        · simp only [nextBack, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have y := ((pending_iff _ _).mp (((h x).1 _ t.property).2 hm)).1
          simp [e] at y
      | true =>
        obtain ⟨A, ⟨a, m⟩, un⟩ := (h v).2.1 i ((pending_iff ..).mpr ⟨e, ni⟩)
        refine ⟨(.inr ⟨v, ⟨A, a⟩⟩, b), ⟨rfl, m, rfl⟩, ?_⟩
        rintro ⟨(⟨x, d⟩|⟨x, t⟩), l⟩ ⟨hs, hm, hb⟩
        · simp only [nextBack, Sum.inl.injEq, Prod.mk.injEq] at hb
          have y := (L.link x l hs).2.1
          rw [hb.1, e] at y; contradiction
        · simp only [nextBack, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have eq := un _ ⟨t.property, hm⟩
          subst A; rfl
    · exact (Bool.noConfusion s)

lemma cleanGrow (hc : L.Clean) : (L.grow F h).Clean := by
  constructor
  · rintro (⟨v, b⟩|⟨v, u⟩) a
    · exact hc.1 v a
    · contradiction
  · rintro (⟨v, b⟩|⟨v, u⟩) j a
    · change Sum.inl (L.back v j, b) = _
      rw [hc.2 v j a]
    · contradiction
end Layout

end

/-! ## The value of the boundary and the gain from a new star -/

section

variable {N : ℕ}

/-- D measures the cost assigned to a unit of weight on the last layer. -/
def score (b D : ℝ) (r : Row N) := value b r - D * weight r

lemma initial (hN : 5 ≤ N) (b : ℝ) (r : Row N) :
    score b (2*N) r ≤ gain b r := by
  have hn : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hc : credit N ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 2*N+1)).mpr (by linarith)
  cases e : r.tip
  · simp [score, weight, value, e]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr
      (show (r.mem.card:ℝ) ≤ N from by exact_mod_cast (show r.mem.card ≤ N by have := r.size; omega))))
    r.pos_y.le
  have hx := r.pos
  simp only [score, value, weight, e, ite_true]
  rcases r.size with ht|ht <;> simp only [Row.y, Row.rate, ht, Nat.cast_one, Nat.cast_ofNat] at h ⊢ <;>
    nlinarith

/-- The credit assigned to a closed vertex reappears in its children.
Each new star contributes an additional positive term when b is below the target. -/
lemma balance (b : ℝ) (r : Row N) (T : Team N) :
    value b (child r T) =
      credit N * ((N:ℝ)-1) * T.mem.card * r.y +
      (symmetricValue N - b) * N * (r.y / T.mem.card) := by
  unfold value gain
  rw [priceSum]
  simp only [Row.other, Row.y, Row.rate, child, Bool.false_eq_true, ite_false, ite_true]
  unfold credit symmetricValue
  rcases T.size with ht|ht <;> rw [ht] <;> push_cast <;> field_simp <;> ring

lemma childScore {b : ℝ} (hb : b < symmetricValue N) (D : ℝ) (r : Row N) (T : Team N) :
    credit N * ((N:ℝ)-1) * T.mem.card * r.y +
    (symmetricValue N - b) * N / 2 * r.y - D * ((4-(T.mem.card:ℝ))*r.y)
      ≤ score b D (child r T) := by
  rw [score, balance]
  simp only [weight, child, ite_true]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (Nat.cast_nonneg (α := ℝ) N)) r.pos_y.le
  rcases T.size with ht|ht <;> rw [ht] <;> push_cast <;> linarith

lemma countTeams (r : Row N) {F : Pack N} (h : Part (pending r) F) :
    ∑ u : ↥F, (u.val.card : ℝ) = (pending r).card := by
  have hs : ∑ u : ↥F, u.val.card = (pending r).card := by
    rw [← h.2.2, ← Finset.sum_attach F (fun A => A.card)]
    rfl
  exact_mod_cast hs

lemma totalChildren {b : ℝ} (hb : b < symmetricValue N) (D : ℝ) (r : Row N)
    {F : Pack N} (h : Part (pending r) F) :
    credit N * ((N:ℝ)-1) * (pending r).card * r.y +
    F.card * ((symmetricValue N - b) * N / 2 * r.y) -
      D * ((4*F.card - ((pending r).card:ℝ))*r.y)
      ≤ ∑ u : ↥F, score b D (kid r h u) := by
  refine le_trans ?_ (sum_le_sum (s := @univ ↥F _) (fun u _ =>
    childScore hb D r (⟨u.val, (h.1 u u.property).1⟩ : Team N)))
  simp only [sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    countTeams r h, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  linarith

end

/-! ## Choosing singletons or pairs to control the boundary -/

section

variable {N : ℕ}

/-- Pairs keep total boundary weight small for nonnegative D. For negative D
singletons make it large enough to give the inequality in the same direction. -/
lemma pickTeams (hN : 5 ≤ N) (D : ℝ) (r : Row N) (e : r.tip = true) :
    ∃ F, Part (pending r) F ∧
      D * ((4*F.card - ((pending r).card:ℝ))*r.y) ≤ D * (((N:ℝ)-1)*weight r) := by
  have hn : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hx := r.pos
  rcases le_total 0 D with hd|hd
  · obtain ⟨F, h, hg⟩ := splitPair (pending r)
    refine ⟨F, h, mul_le_mul_of_nonneg_left ?_ hd⟩
    have hg' : 2*(F.card:ℝ) ≤ (pending r).card + (1:ℝ) := by exact_mod_cast hg
    rw [pending_card r e] at hg' ⊢
    rcases r.size with ht|ht <;> simp only [weight, e, ite_true, Row.y, Row.rate, ht,
      Nat.cast_one, Nat.cast_ofNat] at hg' ⊢ <;> nlinarith
  · refine ⟨singles (pending r), (splitOne _).1, mul_le_mul_of_nonpos_left ?_ hd⟩
    have ha : (singles (pending r)).card = (pending r).card :=
      card_image_of_injective _ (fun i j h => by simpa using h)
    rw [ha, pending_card r e]
    rcases r.size with ht|ht <;> simp only [weight, e, ite_true, Row.y, Row.rate, ht,
      Nat.cast_one, Nat.cast_ofNat] <;> nlinarith

lemma bonus (hN : 5 ≤ N) (r : Row N) (e : r.tip = true) {F : Pack N}
    (h : Part (pending r) F) {d : ℝ} (hd : 0 < d) :
    ((N:ℝ)-1)*(d/6)*weight r ≤ F.card * (d * N / 2 * r.y) := by
  have hn : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hF : (1:ℝ) ≤ F.card := by
    by_contra! hlt
    have hlt' : F.card < 1 := by exact_mod_cast hlt
    have hf : F = ∅ := card_eq_zero.mp (by omega)
    have hz := h.2.2
    have hc := pending_card r e
    simp [hf] at hz
    rw [← hz] at hc
    rcases r.size with ht|ht <;> rw [ht] at hc <;> push_cast at hc <;> linarith
  have hx := r.pos
  calc
    _ ≤ ((N:ℝ)-1)*(d/6)*(3*r.y) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (by positivity))
      rcases r.size with ht|ht <;> simp [weight, e, ht] <;> linarith [r.le_y]
    _ ≤ (1:ℝ)*(d*N/2*r.y) := by linarith [mul_pos hd r.pos_y]
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by have := r.pos_y; positivity)

lemma stepRow (hN : 5 ≤ N) {b : ℝ} (hb : b < symmetricValue N) (D : ℝ) (r : Row N) :
    ∃ F, ∃ h : Part (pending r) F,
    ((N:ℝ)-1) * score b (D - (symmetricValue N - b)/6) r ≤
      ((N:ℝ)-1) * score b D (closed r) + ∑ u : ↥F, score b D (kid r h u) := by
  have gz : gain b (closed r) = gain b r := rfl
  cases e : r.tip
  · have he : Part (pending r) ∅ := by simp [Part, pending, e]
    refine ⟨∅, he, ?_⟩
    simp [score, weight, value, gz, show (closed r).tip = false from rfl, e]
  · obtain ⟨F, h, hd⟩ := pickTeams hN D r e
    refine ⟨F, h, ?_⟩
    have hc := totalChildren hb D r h
    have hx := bonus hN r e h (sub_pos.mpr hb)
    rw [pending_card r e] at hd hc
    have hz : score b D (closed r) = gain b r := by
      simp [score, weight, value, gz, show (closed r).tip = false from rfl]
    rw [hz, score, value, ite_eq_left e]
    linarith

end

/-! ## Descent from a hypothetical bound and the sharp ratio -/

section

variable {N : ℕ}

def Ceiling (N : ℕ) (b D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (L : Layout N V), L.Clean → ∑ v, score b D (L.row v) ≤ 0

/-- If b bounds the cost ratio, every expansion must respect it. Pulling
the bound back one layer lowers D by a fixed positive amount. -/
lemma descent (hN : 5 ≤ N) {b D : ℝ} (hb : b < symmetricValue N)
    (hd : Ceiling N b D) : Ceiling N b (D - (symmetricValue N-b)/6) := by
  classical
  intro V _ L hc
  choose F h H using fun v => stepRow hN hb D (L.row v)
  have big := hd _ (L.grow F h) (L.cleanGrow F h hc)
  have all := sum_le_sum (s := univ) (fun v _ => H v)
  have h1 : 1 ≤ N := by omega
  simp only [Bigger, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma,
    Layout.grow, Layout.nextRow, sum_const, card_univ, J, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub h1, Nat.cast_one] at big
  rw [← mul_sum, sum_add_distrib] at all
  have hn : (5:ℝ) ≤ N := by exact_mod_cast hN
  exact nonpos_of_mul_nonpos_right (all.trans big) (by linarith)

def seedRow (hN : 5 ≤ N) : Row N :=
  ⟨⟨{(⟨0, by omega⟩ : I N)}, Or.inl (card_singleton _)⟩, 1, one_pos, true, true⟩

def start (hN : 5 ≤ N) : Layout N Unit where
  row := fun _ => seedRow hN
  depth := fun _ => 0
  back := fun v _ => v
  link := by intro _ _ h; cases h
  uniq := by intro _ _ h; cases h

/-- After sufficiently many steps the bound fails already on a single seed. -/
lemma sharp (hN : 5 ≤ N) : ∀ b, b < symmetricValue N →
    ∃ G : Game, G.Valid ∧ graphicWithPlayers N G ∧ (∀ e, G.intercept e = 0) ∧ sumExceeds G b := by
  intro b hb
  by_contra hn
  have base : Ceiling N b (2*N) := by
    intro V _ L hc
    apply le_trans (sum_le_sum (fun v _ => initial hN b (L.row v)))
    exact le_of_not_gt (fun h => hn (L.exhibit hN hc h))
  let d := (symmetricValue N-b)/6
  have hd : 0 < d := div_pos (sub_pos.mpr hb) (by norm_num)
  have bound (m : ℕ) : Ceiling N b (2*N - m*d) := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact descent hN hb ih
  let r := seedRow hN
  have hw : 0 < weight r := by norm_num [weight, r, seedRow]
  have clean : (start hN).Clean := by simp [Layout.Clean, start, seedRow]
  obtain ⟨m, hm⟩ := exists_nat_gt ((2*N*weight r - value b r)/(d*weight r))
  have z := bound m Unit (start hN) clean
  simp only [Fintype.sum_unique, start, score] at z
  rw [div_lt_iff₀ (mul_pos hd hw)] at hm
  change value b r - (2*N - m*d) * weight r ≤ 0 at z
  linarith

/-- The general symmetric upper bound applies because the graph gives every
player exactly the same set of spanning trees. -/
lemma upper (N : ℕ) :
    NeverExceeds family (graphicWithPlayers N) sumExceeds (symmetricValue N) := by
  rintro M hM ⟨⟨m, ends, h⟩, he⟩ ⟨A, hA, P, hP, hlt⟩
  have sym : M.IsSymmetric := by
    intro i j
    ext T
    rw [h i T, h j T]
  have u := M.sumCost_le_of_isSymmetric hM sym hA hP
  rw [he] at u
  have hpos : (0 : ℝ) < 2*N+1 := by positivity
  rw [symmetricValue, div_mul_eq_mul_div, div_lt_iff₀ hpos] at hlt
  linarith

/-- Sharpness also holds in the original linear model, with a genuine
social optimum of strictly positive cost in the denominator. -/
theorem sharpWithOptimum (hN : 5 ≤ N) {b : ℝ} (hb : b < symmetricValue N) :
    ∃ G : Game, G.Valid ∧ graphicWithPlayers N G ∧ (∀ e, G.intercept e = 0) ∧
      ∃ A O : G.Profile, G.IsPureNash A ∧ G.IsProfile O ∧
        (∀ P, G.IsProfile P → G.sumCost O ≤ G.sumCost P) ∧
        0 < G.sumCost O ∧ b < G.sumCost A / G.sumCost O := by
  classical
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < symmetricValue N :=
    div_pos (by linarith : (0 : ℝ) < 5*N-2) (by positivity)
  obtain ⟨G, hG, hc, hz, A, hA, P, hP, hlt⟩ := sharp hN (max b 0) (max_lt hb hr)
  let S := univ.filter G.IsProfile
  obtain ⟨O, ho, hm⟩ := exists_min_image S G.sumCost
    ⟨P, mem_filter.mpr ⟨mem_univ _, hP⟩⟩
  have opt (T) (ht : G.IsProfile T) : G.sumCost O ≤ G.sumCost T :=
    hm _ (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have hO := (mem_filter.mp ho).2
  have ha := lt_of_le_of_lt
    (mul_nonneg (le_max_right b 0) (G.sumCost_nonneg hG P)) hlt
  have pos : 0 < G.sumCost O := by
    by_contra! h
    exact upper N G hG hc ⟨A, hA, O, hO,
      lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr.le h) ha⟩
  refine ⟨G, hG, hc, hz, A, O, hA, hO, opt, pos, (lt_div_iff₀ pos).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul (le_max_left _ _) (opt P hP) pos.le (le_max_right _ _)) hlt

/-- The original LoopGT statement, including existence, the upper bound
and sharpness for every fixed number of players N ≥ 5. -/
theorem solution : Stmt_solution := by
  intro N hN
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨G, hG, hc, _⟩ := sharp hN 0
    (div_pos (by linarith : (0 : ℝ) < 5*N-2) (by positivity))
  refine ⟨⟨G, hG, hc⟩, upper N, ?_⟩
  intro b hb
  obtain ⟨M, hM, hclass, _, h⟩ := sharp hN b hb
  exact ⟨M, hM, hclass, h⟩

end

end LoopGT.AffineCongestion.GraphicMatroidSymmetricNPlayersProof
