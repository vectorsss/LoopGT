module

public import LoopGT.Domains.AffineCongestion.Claims.AffineSeriesParallelSymmetricLower287Over200.Network

/-!
# A chain of nested series-parallel networks

The network `net k₀ L` is built from a list `L` of loads, the innermost level last. The innermost
network is a single edge with latency `x` used by `k₀ + 1` players. A level `l` puts a new edge in
parallel with the network built so far, for `l + 1` new players, and then composes `n` copies of
the result in series, where `n` is the number of players after the level. In the copy `s`, player
`i` takes the role of player `i + s` (modulo `n`), so that every player takes every role once and
all players pay the same cost `cc k₀ L`, the total cost of one copy. The slope of the new edge is
`cc / (l + 2)`, so that a player of the network built so far pays exactly what it would pay on the
new edge after moving there.

At the top, `top k₀ L` puts an edge of constant latency `cc k₀ L` in parallel with `net k₀ L`.
The routing `pneTop` of all players through `net k₀ L` is a pure Nash equilibrium
(`ok_pneTop` and `Routing.isPureNash`). The routing `optTop` sends one player through the new
edge of each level, `y₀` through the innermost edge and the others over the constant edge.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200

open Finset Fin.NatCast

/-- `j + 1` copies of `t` in series. -/
def Net.rep (t : Net) : ℕ → Net
  | 0 => t
  | j + 1 => .ser t (t.rep j)

theorem Net.Nonneg.rep {t : Net} (h : t.Nonneg) : ∀ j, (t.rep j).Nonneg
  | 0 => h
  | j + 1 => ⟨h, Net.Nonneg.rep h j⟩

namespace Routing

/-- `j + 1` copies of the routing `r` in series; in the copy `s`, player `i` takes the role of
player `i + s`. -/
def rot {t : Net} {k : ℕ} (r : Routing t (k + 1)) : (j : ℕ) → Routing (t.rep j) (k + 1)
  | 0 => r
  | j + 1 => .ser (.relabel (Equiv.addRight ((j + 1 : ℕ) : Fin (k + 1))) r) (r.rot j)

/-- `j + 1` copies of the routing `r` in series, with the same roles in every copy. -/
def rep {t : Net} {n : ℕ} (r : Routing t n) : (j : ℕ) → Routing (t.rep j) n
  | 0 => r
  | j + 1 => .ser r (r.rep j)

/-- The same routing for a number of players written differently. -/
def cast {t : Net} {n m : ℕ} (h : n = m) (r : Routing t n) : Routing t m := h ▸ r

theorem total_cast {t : Net} {n m : ℕ} (h : n = m) (r : Routing t n) :
    (r.cast h).total = r.total := by
  subst h
  rfl

theorem cost_rot {t : Net} {k : ℕ} (r : Routing t (k + 1)) (j : ℕ) (i : Fin (k + 1)) :
    (r.rot j).cost i = ∑ s ∈ range (j + 1), r.cost (i + (s : Fin (k + 1))) := by
  induction j with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, add_zero]
    rfl
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    show r.cost (i + ((j + 1 : ℕ) : Fin (k + 1))) + (r.rot j).cost i = _
    exact add_comm _ _

theorem cost_rot_self {t : Net} {k : ℕ} (r : Routing t (k + 1)) (i : Fin (k + 1)) :
    (r.rot k).cost i = r.total := by
  rw [cost_rot, total,
    ← Fin.sum_univ_eq_sum_range (fun s => r.cost (i + (s : Fin (k + 1)))) (k + 1)]
  simp only [Fin.cast_val_eq_self]
  exact Equiv.sum_comp (Equiv.addLeft i) r.cost

theorem entry_rot {t : Net} {k : ℕ} (r : Routing t (k + 1)) (j : ℕ) :
    (r.rot j).entry = ((j : ℚ) + 1) * r.entry := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    rfl
  | succ j ih =>
    show r.entry + (r.rot j).entry = _
    rw [ih]
    push_cast
    ring

theorem ok_rot {t : Net} {k : ℕ} (r : Routing t (k + 1)) (h : r.Ok) (j : ℕ) : (r.rot j).Ok := by
  induction j with
  | zero => exact h
  | succ j ih => exact ⟨h, ih⟩

theorem total_rep {t : Net} {n : ℕ} (r : Routing t n) (j : ℕ) :
    (r.rep j).total = ((j : ℚ) + 1) * r.total := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    rfl
  | succ j ih =>
    show (ser r (r.rep j)).total = _
    rw [total_ser, ih]
    push_cast
    ring

end Routing

section Chain

variable (k₀ : ℕ)

/-- The number of players of `net k₀ L`, minus one. -/
def np : List ℕ → ℕ
  | [] => k₀
  | l :: L => np L + 1 + l

/-- The cost of every player of `net k₀ L` in the routing `pne k₀ L`. -/
def cc : List ℕ → ℚ
  | [] => (k₀ : ℚ) + 1
  | l :: L => ((np k₀ L : ℚ) + 1) * cc L + ((l : ℚ) + 1) * (cc L / ((l : ℚ) + 2) * ((l : ℚ) + 1))

/-- The entry cost of `net k₀ L` in the routing `pne k₀ L`. -/
def ee : List ℕ → ℚ
  | [] => (k₀ : ℚ) + 2
  | l :: L => ((np k₀ L : ℚ) + 1 + l + 1) * min (ee L) (cc k₀ L)

/-- The total cost of the routing `opt k₀ y₀ L`. -/
def oo (y₀ : ℕ) : List ℕ → ℚ
  | [] => (y₀ : ℚ) * y₀
  | l :: L => ((np k₀ L : ℚ) + 1 + l + 1) * (oo y₀ L + cc k₀ L / ((l : ℚ) + 2))

/-- The nested network. -/
def net : List ℕ → Net
  | [] => .edge 1 0
  | l :: L => ((net L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0)).rep (np k₀ L + 1 + l)

/-- The equilibrium routing of `np k₀ L + 1` players. -/
def pne : (L : List ℕ) → Routing (net k₀ L) (np k₀ L + 1)
  | [] => .edge 1 0 (k₀ + 1)
  | l :: L => ((pne L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 (l + 1))).rot (np k₀ L + 1 + l)

/-- A routing of `L.length + y₀` players: `y₀` through the innermost edge and one through the
new edge of each level. -/
def opt (y₀ : ℕ) : (L : List ℕ) → Routing (net k₀ L) (L.length + y₀)
  | [] => (Routing.edge 1 0 y₀).cast (Nat.zero_add y₀).symm
  | l :: L => (((opt y₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 1)).rep
      (np k₀ L + 1 + l)).cast (Nat.add_right_comm _ _ _)

/-- The network with an edge of constant latency `cc k₀ L` in parallel. -/
def top (L : List ℕ) : Net := (net k₀ L).par (.edge 0 (cc k₀ L))

/-- All players routed through `net k₀ L`, none on the constant edge. -/
def pneTop (L : List ℕ) : Routing (top k₀ L) (np k₀ L + 1) := (pne k₀ L).par (.edge 0 (cc k₀ L) 0)

/-- `L.length + y₀` players routed as in `opt k₀ y₀ L`, and `w` on the constant edge. -/
def optTop (y₀ : ℕ) (L : List ℕ) (w : ℕ) : Routing (top k₀ L) (L.length + y₀ + w) :=
  (opt k₀ y₀ L).par (.edge 0 (cc k₀ L) w)

theorem cc_nonneg : ∀ L, 0 ≤ cc k₀ L
  | [] => by simp only [cc]; positivity
  | l :: L => by
    have := cc_nonneg L
    simp only [cc]
    positivity

theorem cc_le_ee : ∀ L, cc k₀ L ≤ ee k₀ L
  | [] => by simp only [cc, ee]; linarith
  | l :: L => by
    have h := cc_le_ee L
    have h0 := cc_nonneg k₀ L
    simp only [cc, ee]
    rw [min_eq_right h]
    have hl : (0 : ℚ) < (l : ℚ) + 2 := by positivity
    have key : cc k₀ L / ((l : ℚ) + 2) * ((l : ℚ) + 1) ≤ cc k₀ L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl]
      nlinarith
    have hl1 : (0 : ℚ) ≤ (l : ℚ) + 1 := by positivity
    nlinarith

theorem net_nonneg : ∀ L, (net k₀ L).Nonneg
  | [] => by simp only [net, Net.Nonneg]; norm_num
  | l :: L => by
    have h0 := cc_nonneg k₀ L
    have h : ((net k₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0)).Nonneg :=
      ⟨net_nonneg L, by positivity, le_rfl⟩
    exact Net.Nonneg.rep h _

theorem top_nonneg (L : List ℕ) : (top k₀ L).Nonneg :=
  ⟨net_nonneg k₀ L, le_rfl, cc_nonneg k₀ L⟩

theorem cost_pne : ∀ (L : List ℕ) (i : Fin (np k₀ L + 1)), (pne k₀ L).cost i = cc k₀ L
  | [] => fun i => by simp [pne, Routing.cost, cc, np]
  | l :: L => fun i => by
    refine (Routing.cost_rot_self (k := np k₀ L + 1 + l)
      ((pne k₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 (l + 1))) i).trans ?_
    rw [Routing.total_par, Routing.total_edge]
    simp only [Routing.total, cost_pne L, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cc]
    push_cast
    ring

theorem entry_pne : ∀ L, (pne k₀ L).entry = ee k₀ L
  | [] => by
    simp [pne, Routing.entry, ee, np]
    ring
  | l :: L => by
    refine (Routing.entry_rot (k := np k₀ L + 1 + l)
      ((pne k₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 (l + 1))) _).trans ?_
    simp only [Routing.entry, entry_pne L, ee]
    have hl : ((l : ℚ) + 2) ≠ 0 := by positivity
    have : cc k₀ L / ((l : ℚ) + 2) * (((l + 1 : ℕ) : ℚ) + 1) + 0 = cc k₀ L := by
      push_cast
      field_simp
      ring
    rw [this]
    push_cast
    ring

theorem ok_pne : ∀ L, (pne k₀ L).Ok
  | [] => trivial
  | l :: L => by
    have h0 := cc_nonneg k₀ L
    have hl : (0 : ℚ) < (l : ℚ) + 2 := by positivity
    have h : ((pne k₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 (l + 1))).Ok := by
      refine ⟨ok_pne L, trivial, fun i => ?_, fun i => ?_⟩
      · rw [cost_pne]
        show cc k₀ L ≤ cc k₀ L / ((l : ℚ) + 2) * (((l + 1 : ℕ) : ℚ) + 1) + 0
        have : cc k₀ L / ((l : ℚ) + 2) * (((l + 1 : ℕ) : ℚ) + 1) = cc k₀ L := by
          push_cast
          field_simp
          ring
        rw [this, add_zero]
      · rw [entry_pne]
        show cc k₀ L / ((l : ℚ) + 2) * ((l + 1 : ℕ) : ℚ) + 0 ≤ ee k₀ L
        have h := cc_le_ee k₀ L
        have key : cc k₀ L / ((l : ℚ) + 2) * ((l : ℚ) + 1) ≤ cc k₀ L := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hl]
          nlinarith
        push_cast
        linarith
    exact Routing.ok_rot (k := np k₀ L + 1 + l) _ h _

theorem total_opt (y₀ : ℕ) : ∀ L, (opt k₀ y₀ L).total = oo k₀ y₀ L
  | [] => by
    refine (Routing.total_cast _ (Routing.edge 1 0 y₀)).trans ?_
    rw [Routing.total_edge, oo]
    ring
  | l :: L => by
    refine (Routing.total_cast _ (((opt k₀ y₀ L).par
      (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 1)).rep (np k₀ L + 1 + l))).trans ?_
    refine (Routing.total_rep
      ((opt k₀ y₀ L).par (.edge (cc k₀ L / ((l : ℚ) + 2)) 0 1)) _).trans ?_
    rw [Routing.total_par, Routing.total_edge, total_opt y₀ L]
    simp only [oo]
    push_cast
    ring

theorem ok_pneTop (L : List ℕ) : (pneTop k₀ L).Ok := by
  refine ⟨ok_pne k₀ L, trivial, fun i => ?_, fun i => i.elim0⟩
  rw [cost_pne]
  show cc k₀ L ≤ 0 * ((0 : ℕ) + 1) + cc k₀ L
  simp

theorem total_pneTop (L : List ℕ) :
    (pneTop k₀ L).total = ((np k₀ L : ℚ) + 1) * cc k₀ L := by
  refine (Routing.total_par (pne k₀ L) (.edge 0 (cc k₀ L) 0)).trans ?_
  rw [Routing.total_edge]
  simp only [Routing.total, cost_pne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem total_optTop (y₀ : ℕ) (L : List ℕ) (w : ℕ) :
    (optTop k₀ y₀ L w).total = oo k₀ y₀ L + w * cc k₀ L := by
  refine (Routing.total_par (opt k₀ y₀ L) (.edge 0 (cc k₀ L) w)).trans ?_
  rw [Routing.total_edge, total_opt]
  ring

/-- The game on `top k₀ L` with `np k₀ L + 1` players is valid, in the class of the challenge,
and has a pure Nash equilibrium of cost `(np + 1) * cc` and a profile of cost `oo + w * cc`. -/
theorem sumExceeds_top (y₀ : ℕ) (L : List ℕ) (w : ℕ) (hw : L.length + y₀ + w = np k₀ L + 1)
    (b : ℝ)
    (hb : b * ((oo k₀ y₀ L + w * cc k₀ L : ℚ) : ℝ) < (((np k₀ L : ℚ) + 1) * cc k₀ L : ℚ)) :
    family.valid ((top k₀ L).game (np k₀ L + 1)) ∧
      Challenges.AffineSeriesParallelSymmetric.IsSeriesParallelNetworkGame
        ((top k₀ L).game (np k₀ L + 1)) ∧
      sumExceeds ((top k₀ L).game (np k₀ L + 1)) b := by
  refine ⟨(top k₀ L).valid _ (top_nonneg k₀ L) (pneTop k₀ L) (Nat.succ_pos _),
    (top k₀ L).isSeriesParallelNetworkGame _, ?_⟩
  refine ⟨(pneTop k₀ L).profile, (pneTop k₀ L).isPureNash (ok_pneTop k₀ L),
    ((optTop k₀ y₀ L w).cast hw).profile, ((optTop k₀ y₀ L w).cast hw).isProfile, ?_⟩
  rw [Routing.game_sumCost, Routing.game_sumCost, Routing.total_cast, total_optTop,
    total_pneTop]
  exact hb

end Chain

end LoopGT.AffineCongestion.AffineSeriesParallelSymmetricLower287Over200
