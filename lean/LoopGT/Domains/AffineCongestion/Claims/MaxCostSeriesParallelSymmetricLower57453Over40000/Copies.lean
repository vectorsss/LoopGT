module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricLower57453Over40000.Chain

/-!
# From the total cost to the maximum cost, with many players

Given a network `t` with two routings `rf` and `ro` of the same `k + 1` players, the network
`(t.rep k).prep j` composes `k + 1` copies of `t` in series, with the players' roles rotated
between the copies (`Routing.rot`), and puts `j + 1` copies of the result in parallel, each for
its own `k + 1` players. Every player of `rf.rot k` pays `rf.total`, and every player of
`ro.rot k` pays `ro.total` (`Routing.cost_rot_self`), so the maximum costs of the two routings of
the parallel copies are the total costs of `rf` and `ro`. This is the construction of the proof
of Theorem 4 of B. Hao and C. Michini, *Inefficiency of pure Nash equilibria in series-parallel
network congestion games*, Optimization Online, November 2021, followed by parallel copies that
multiply the number of players.

If `rf` satisfies `Ok` and a newcomer pays at least `rf.total / (k + 1)` on `t`, a player of one
parallel copy pays at least its cost on entering another, so the routing is a pure Nash
equilibrium (`Routing.ok_prep`).

This file is a copy of the file of the same name of the solution
`max_cost_series_parallel_symmetric_lower_7179_over_5000`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000

open Finset

/-- `j + 1` copies of `t` in parallel. -/
def Net.prep (t : Net) : ℕ → Net
  | 0 => t
  | j + 1 => .par t (t.prep j)

theorem Net.Nonneg.prep {t : Net} (h : t.Nonneg) : ∀ j, (t.prep j).Nonneg
  | 0 => h
  | j + 1 => ⟨h, Net.Nonneg.prep h j⟩

/-- The number of players of `j + 1` copies with `n` players each. -/
def pcount (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => n + pcount n j

theorem le_pcount (n : ℕ) (hn : 0 < n) : ∀ j, j + 1 ≤ pcount n j
  | 0 => by
    show 1 ≤ n
    omega
  | j + 1 => by
    have := le_pcount n hn j
    show j + 1 + 1 ≤ n + pcount n j
    omega

namespace Routing

/-- `j + 1` copies of the routing `r` in parallel, each with its own players. -/
def prep {t : Net} {n : ℕ} (r : Routing t n) : (j : ℕ) → Routing (t.prep j) (pcount n j)
  | 0 => r
  | j + 1 => .par r (r.prep j)

theorem cost_prep {t : Net} {n : ℕ} (r : Routing t n) (v : ℚ) (h : ∀ i, r.cost i = v) :
    ∀ j i, (r.prep j).cost i = v
  | 0 => h
  | j + 1 => by
    show ∀ i : Fin (n + pcount n j), (par r (r.prep j)).cost i = v
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [cost, Fin.addCases_left]
      exact h i
    · simp only [cost, Fin.addCases_right]
      exact cost_prep r v h j i

theorem entry_prep {t : Net} {n : ℕ} (r : Routing t n) : ∀ j, (r.prep j).entry = r.entry
  | 0 => rfl
  | j + 1 => by
    show min r.entry (r.prep j).entry = r.entry
    rw [entry_prep r j, min_self]

theorem ok_prep {t : Net} {n : ℕ} (r : Routing t n) (v : ℚ) (h : ∀ i, r.cost i = v)
    (hok : r.Ok) (he : v ≤ r.entry) : ∀ j, (r.prep j).Ok
  | 0 => hok
  | j + 1 => by
    show (par r (r.prep j)).Ok
    refine ⟨hok, ok_prep r v h hok he j, fun i => ?_, fun i => ?_⟩
    · rw [h i, entry_prep]
      exact he
    · rw [cost_prep r v h j i]
      exact he

theorem game_maxCost {t : Net} {N : ℕ} (r : Routing t N) (v : ℚ) (h : ∀ i, r.cost i = v)
    (hN : 0 < N) : (t.game N).maxCost r.profile = (v : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc : (fun i : Fin N => (t.game N).cost r.profile i) = fun _ => (v : ℝ) :=
    funext fun i => (r.game_cost i).trans (by rw [h])
  show iSup (fun i : Fin N => (t.game N).cost r.profile i) = _
  rw [hc]
  exact ciSup_const

end Routing

/-- The game of the copies is valid, series-parallel, has at least `j + 1` players, and has a pure
Nash equilibrium whose maximum cost exceeds `b` times the maximum cost of a profile, if the total
cost of `rf` exceeds `b` times that of `ro`. -/
theorem maxExceeds_copies {t : Net} (ht : t.Nonneg) {k : ℕ} (rf ro : Routing t (k + 1))
    (hok : rf.Ok) (he : rf.total ≤ ((k : ℚ) + 1) * rf.entry) (j : ℕ) (b : ℝ)
    (hb : b * (ro.total : ℝ) < (rf.total : ℝ)) :
    family.valid (((t.rep k).prep j).game (pcount (k + 1) j)) ∧
      Challenges.MaxCostSeriesParallelSymmetric.IsSeriesParallelNetworkGame
        (((t.rep k).prep j).game (pcount (k + 1) j)) ∧
      j + 1 ≤ pcount (k + 1) j ∧
      maxExceeds (((t.rep k).prep j).game (pcount (k + 1) j)) b := by
  have hN : 0 < pcount (k + 1) j := lt_of_lt_of_le (Nat.succ_pos j) (le_pcount _ k.succ_pos j)
  have hf : ∀ i, (rf.rot k).cost i = rf.total := fun i => Routing.cost_rot_self rf i
  have ho : ∀ i, (ro.rot k).cost i = ro.total := fun i => Routing.cost_rot_self ro i
  have hfe : rf.total ≤ (rf.rot k).entry := by
    rw [Routing.entry_rot]
    exact he
  have hok' : ((rf.rot k).prep j).Ok :=
    Routing.ok_prep _ _ hf (Routing.ok_rot rf hok k) hfe j
  refine ⟨((t.rep k).prep j).valid _ ((Net.Nonneg.rep ht k).prep j) ((rf.rot k).prep j) hN,
    ((t.rep k).prep j).isSeriesParallelNetworkGame _, le_pcount _ k.succ_pos j, ?_⟩
  refine ⟨((rf.rot k).prep j).profile, ((rf.rot k).prep j).isPureNash hok',
    ((ro.rot k).prep j).profile, ((ro.rot k).prep j).isProfile, ?_⟩
  rw [Routing.game_maxCost _ _ (Routing.cost_prep _ _ hf j) hN,
    Routing.game_maxCost _ _ (Routing.cost_prep _ _ ho j) hN]
  exact hb

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricLower57453Over40000
