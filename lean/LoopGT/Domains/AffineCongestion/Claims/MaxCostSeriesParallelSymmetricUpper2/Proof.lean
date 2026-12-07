module

public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricUpper2
public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricUpper2.Basic
public import LoopGT.Domains.AffineCongestion.Claims.MaxCostSeriesParallelSymmetricUpper2.Network

/-!
# Solution `max_cost_series_parallel_symmetric_upper_2`: proof

Every pure Nash equilibrium `A` of a valid series-parallel network game with `N ≥ 1` players
satisfies `Max(A) ≤ 2 Max(P)` for every profile `P` (`maxCost_le`), for every `N`; so the
statement holds with `M = 1`, and `2 < 5/2`.

Write `f_e` and `o_e` for the loads of `A` and `P`. Give every path of `P` the coefficient `4`
and every path of `A` the coefficient `-1`: the edge values are `x_e = 4 o_e - f_e` and the value
is `4N - N = 3N`. With the weights `w_e = f_e(f_e + 1)`, the latency at one more player, the flow
lemma of `Network.lean` gives an `(s, t)`-path `q` with
`3N w(q) ≤ ∑_e max 0 (4 o_e - f_e) w_e ≤ ∑_e 6 o_e f_e(o_e) = 6 Sum(P) ≤ 6N Max(P)`, the middle
step facility by facility (`edge_le`). Every player of `A` may switch to `q`, which costs it at
most `w(q)`; so `Max(A) ≤ w(q) ≤ 2 Max(P)`.
-/

@[expose] public section

namespace LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2

open Finset
open LoopGT.AffineCongestion.Challenges.MaxCostSeriesParallelSymmetric

/-- On a valid series-parallel network game, every pure Nash equilibrium `A` and every profile
`P` satisfy `Max(A) ≤ 2 Max(P)`. -/
theorem maxCost_le {G : Game} (hG : G.Valid) (hsp : IsSeriesParallelNetworkGame G)
    {A P : G.Profile} (hA : G.IsPureNash A) (hP : G.IsProfile P) :
    G.maxCost A ≤ 2 * G.maxCost P := by
  obtain ⟨paths, hpaths, hstrat⟩ := hsp
  set N := G.numPlayers with hNdef
  let c : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ => 4) (fun _ => -1)
  let π : Fin N ⊕ Fin N → Finset (Fin G.numFacilities) := Sum.elim P A
  let w : Fin G.numFacilities → ℝ := fun e => G.latency e (G.load A e + 1)
  have hw : ∀ e, 0 ≤ w e := fun e => by
    simp only [w, Game.latency]
    have := hG.slope_nonneg e
    have := hG.intercept_nonneg e
    positivity
  have hπ : ∀ i ∈ (univ : Finset (Fin N ⊕ Fin N)), π i ∈ paths := by
    rintro (j | i) _
    · simp only [π, Sum.elim_inl]
      rw [← hstrat j]
      exact hP j
    · simp only [π, Sum.elim_inr]
      rw [← hstrat i]
      exact hA.1 i
  obtain ⟨q, hq, hle⟩ := exists_path_le c w hw hpaths π univ hπ
  have hN : (0 : ℝ) < N := by exact_mod_cast hG.numPlayers_pos
  have hV : ∑ i, c i = 3 * N := by
    simp [c, Fintype.sum_sum_type]
    ring
  have hx : ∀ e, (∑ i ∈ univ with e ∈ π i, c i) = 4 * (G.load P e : ℝ) - G.load A e := by
    intro e
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    show (∑ j : Fin N, if e ∈ P j then (4 : ℝ) else 0) +
        (∑ j : Fin N, if e ∈ A j then (-1 : ℝ) else 0) = _
    unfold Game.load
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have h1 : 3 * (N : ℝ) * ∑ e ∈ q, w e ≤ 6 * G.sumCost P := by
    have hmax : max 0 (∑ i, c i) = 3 * N := by
      rw [hV]
      exact max_eq_right (by positivity)
    rw [← hmax]
    refine hle.trans ?_
    rw [sumCost_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hx e]
    have := edge_le (G.load P e) (G.load A e) (hG.slope_nonneg e) (hG.intercept_nonneg e)
    simp only [w, Game.latency]
    push_cast
    linarith
  have h2 : G.maxCost A ≤ ∑ e ∈ q, w e := by
    have : Nonempty (Fin N) := ⟨⟨0, hG.numPlayers_pos⟩⟩
    refine ciSup_le fun i => ?_
    exact (hA.2 i q (by rw [hstrat i]; exact hq)).trans (cost_deviate_le G hG A i q)
  have h3 := sumCost_le G P
  have h4 : 3 * (N : ℝ) * G.maxCost A ≤ 3 * N * (2 * G.maxCost P) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * N)
    nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem solution : Stmt_solution := by
  unfold Stmt_solution upper
  refine ⟨1, ?_, ?_⟩
  · refine ⟨⟨1, 1, fun _ => {{0}}, fun _ => 1, fun _ => 0⟩, ?_, ?_⟩
    · exact ⟨by norm_num, fun _ => by simp, fun _ => by norm_num, fun _ => le_refl _⟩
    · refine ⟨⟨{{0}}, ?_, fun _ => rfl⟩, le_refl _⟩
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
      rw [huniv]
      exact IsSeriesParallelPaths.edge 0
  · unfold LoopGT.LowersUpperBound LoopGT.NeverExceeds LoopGT.Holds
    refine ⟨by unfold upperBaseline; norm_num, ?_⟩
    rintro G hG ⟨hsp, -⟩ ⟨A, hA, P, hP, hlt⟩
    have := maxCost_le hG hsp hA hP
    have hc : ((2 : ℚ) : ℝ) = 2 := by norm_num
    rw [hc] at hlt
    linarith

end LoopGT.AffineCongestion.MaxCostSeriesParallelSymmetricUpper2
