module

public import LoopGT.Domains.AffineCongestion.Claims.PavingMatroidSymmetricLower158Over107
public import LoopGT.Domains.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration.Proof

/-!
# Solution `paving_matroid_symmetric_lower_158_over_107`: proof

One symmetric paving matroid congestion game has a pure Nash equilibrium whose sum of costs is
`158/107` times the sum of costs of another profile, so every value below `158/107` is exceeded.

The matroid has rank `3` on the facilities `0, ..., 19`, and its only nontrivial line is
`L = {0, 1, 2, 3}`: the bases are the `3`-element sets that do not lie in `L`. A simple matroid
of rank `3` is paving, since all its circuits have at least three elements; `exists_paving` of the
calibration checks it from the bases, and `bases_exchange` proves the exchange property by hand.

The latencies are the constant `16` on `0` and `1`, `x` on `2` and `3`, `2x` on the hub `4`, and
`16x` on each of the fifteen filler facilities `5, ..., 19`. Twenty-one players play the
equilibrium: sixteen play `{2, 3, 4}`, paying `16 + 16 + 32 = 64` each, and five play the
disjoint filler triples `{5, 6, 7}`, ..., `{17, 18, 19}`, paying `48` each; the sum is `1264`. A
hub player cannot leave the hub `4` for a facility of `L`, since the set would lie in `L`, and any
other facility would cost it at least `32`; every facility would cost a filler at least `16`. In
the other profile, six players use the hub with `{2, 3}`, two use a filler with `{2, 3}`, and
thirteen use a filler with `{0, 1}`; it costs `856`, and `1264 / 856 = 158 / 107`.

The costs at both profiles are checked by the kernel with `decide +kernel`, on natural numbers
through `natCost` of the calibration; the equilibrium is checked through the latencies that each
player would face after a switch (`faced`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.PavingMatroidSymmetricLower158Over107

open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric
open LoopGT.AffineCongestion.Challenges.PavingMatroidSymmetric.Calibration

/-- The only line of the matroid with more than two points. -/
abbrev line : Finset (Fin 20) := {0, 1, 2, 3}

/-- The bases: the `3`-element sets of facilities that do not lie in `line`. -/
abbrev bases : Finset (Finset (Fin 20)) :=
  (Finset.univ.powersetCard 3).filter fun T => ¬ T ⊆ line

/-- The slopes, as natural numbers. -/
abbrev slopes : Fin 20 → ℕ :=
  ![0, 0, 1, 1, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]

/-- The intercepts, as natural numbers. -/
abbrev intercepts : Fin 20 → ℕ :=
  ![16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The game: `21` players, `20` facilities, the bases `bases` as every player's strategies. -/
abbrev game : Game where
  numPlayers := 21
  numFacilities := 20
  strategies := fun _ => bases
  slope := fun e => slopes e
  intercept := fun e => intercepts e

/-- The pure Nash equilibrium, of sum of costs `1264`. -/
abbrev eqm : game.Profile :=
  ![{2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4},
    {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4},
    {5, 6, 7}, {8, 9, 10}, {11, 12, 13}, {14, 15, 16}, {17, 18, 19}]

/-- The other profile, of sum of costs `856`. -/
abbrev other : game.Profile :=
  ![{2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6},
    {0, 1, 7}, {0, 1, 8}, {0, 1, 9}, {0, 1, 10}, {0, 1, 11}, {0, 1, 12}, {0, 1, 13},
    {0, 1, 14}, {0, 1, 15}, {0, 1, 16}, {0, 1, 17}, {0, 1, 18}, {0, 1, 19}]

/-- The game satisfies the standing assumptions. -/
theorem game_valid : game.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ :=
    ⟨{2, 3, 4}, show ({2, 3, 4} : Finset (Fin 20)) ∈ bases by decide +kernel⟩
  slope_nonneg _ := Nat.cast_nonneg _
  intercept_nonneg _ := Nat.cast_nonneg _

/-- The bases are the `3`-element sets that do not lie in `line`. -/
theorem mem_bases (T : Finset (Fin 20)) : T ∈ bases ↔ T.card = 3 ∧ ¬ T ⊆ line := by
  simp [bases, Finset.mem_powersetCard]

/-- The basis exchange property. If `T` minus `e` leaves `line`, any facility of `T'` outside
`T` will do; otherwise a facility of `T'` outside `line` will. -/
theorem bases_exchange : ∀ T ∈ bases, ∀ T' ∈ bases, ∀ e ∈ T, e ∉ T' →
    ∃ f ∈ T', f ∉ T ∧ insert f (T.erase e) ∈ bases := by
  intro T hT T' hT' e he he'
  obtain ⟨hc, hl⟩ := (mem_bases T).1 hT
  obtain ⟨hc', hl'⟩ := (mem_bases T').1 hT'
  have hcard : ∀ f, f ∉ T → (insert f (T.erase e)).card = 3 := by
    intro f hf
    rw [Finset.card_insert_of_notMem (fun h => hf (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem he, hc]
  by_cases hs : T.erase e ⊆ line
  · obtain ⟨f, hfT', hfl⟩ := Finset.not_subset.1 hl'
    have hfT : f ∉ T := by
      intro hfT
      by_cases hfe : f = e
      · exact he' (hfe ▸ hfT')
      · exact hfl (hs (Finset.mem_erase.2 ⟨hfe, hfT⟩))
    refine ⟨f, hfT', hfT, (mem_bases _).2 ⟨hcard f hfT, fun h => hfl (h ?_)⟩⟩
    exact Finset.mem_insert_self _ _
  · have hsub : ¬ T' ⊆ T := by
      intro h
      have := Finset.eq_of_subset_of_card_le h (by rw [hc, hc'])
      exact he' (this ▸ he)
    obtain ⟨f, hfT', hfT⟩ := Finset.not_subset.1 hsub
    exact ⟨f, hfT', hfT, (mem_bases _).2 ⟨hcard f hfT,
      fun h => hs ((Finset.subset_insert _ _).trans h)⟩⟩

/-- Every set of fewer than `3` facilities lies in a basis: add the facility `4`, which is off
`line`, if the set lies in `line`, and fill up to three facilities. -/
theorem bases_small : ∀ S : Finset (Fin 20), S.card < 3 → ∃ T ∈ bases, S ⊆ T := by
  intro S hS
  by_cases hl : S ⊆ line
  · have h4 : (4 : Fin 20) ∉ S := fun h => by simpa using hl h
    obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (n := 3)
      (Finset.subset_univ (insert 4 S)) (by rw [Finset.card_insert_of_notMem h4]; omega)
      (by simp)
    refine ⟨T, (mem_bases T).2 ⟨hT, fun h => ?_⟩, (Finset.subset_insert _ _).trans hST⟩
    simpa using h (hST (Finset.mem_insert_self 4 S))
  · obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (n := 3)
      (Finset.subset_univ S) (by omega) (by simp)
    exact ⟨T, (mem_bases T).2 ⟨hT, fun h => hl (hST.trans h)⟩, hST⟩

/-- The game is a symmetric paving matroid congestion game. -/
theorem game_paving : IsPavingMatroidGame game :=
  isPavingMatroidGame_of bases 3 (fun _ => rfl) ⟨{2, 3, 4}, by decide +kernel⟩
    (fun T hT => ((mem_bases T).1 hT).1) bases_exchange bases_small

theorem eqm_profile : game.IsProfile eqm := by
  unfold Game.IsProfile
  decide +kernel

theorem other_profile : game.IsProfile other := by
  unfold Game.IsProfile
  decide +kernel

/-- The number of players other than `i` that use the facility `e` at `eqm`. -/
def others (i : Fin 21) (e : Fin 20) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ e ∈ eqm j).card

/-- When player `i` switches to `S`, a facility `e` of `S` carries the other players that use it
and player `i`. -/
theorem load_deviate (i : Fin 21) (S : Finset (Fin 20)) {e : Fin 20} (he : e ∈ S) :
    game.load (game.deviate eqm i S) e = others i e + 1 := by
  have hset : (Finset.univ.filter fun j => e ∈ game.deviate eqm i S j) =
      insert i (Finset.univ.filter fun j => j ≠ i ∧ e ∈ eqm j) := by
    ext j
    rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_filter_univ]
    by_cases hj : j = i
    · subst hj
      simp only [Game.deviate, Function.update_self, true_or, iff_true]
      exact he
    · simp only [Game.deviate, Function.update_of_ne hj, hj, ne_eq, not_false_eq_true,
        true_and, false_or]
  unfold Game.load others
  rw [hset, Finset.card_insert_of_notMem (by simp)]

/-- The cost of a switch of player `i` to `S`, from the latencies that player `i` would face. -/
theorem natCost_deviate (i : Fin 21) (S : Finset (Fin 20)) :
    natCost game slopes intercepts (game.deviate eqm i S) i =
      ∑ e ∈ S, (slopes e * (others i e + 1) + intercepts e) := by
  unfold natCost
  have hS : game.deviate eqm i S i = S := by simp [Game.deviate]
  rw [hS]
  exact Finset.sum_congr rfl fun e he => by rw [load_deviate i S he]

/-- The latency that a hub player would face on each facility after a switch. -/
abbrev hubRow : Fin 20 → ℕ :=
  ![16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]

/-- The latency that each player would face on each facility after a switch. -/
abbrev faced : Fin 21 → Fin 20 → ℕ :=
  ![hubRow, hubRow, hubRow, hubRow, hubRow, hubRow, hubRow, hubRow, hubRow, hubRow, hubRow,
    hubRow, hubRow, hubRow, hubRow, hubRow,
    ![16, 16, 17, 17, 34, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32],
    ![16, 16, 17, 17, 34, 32, 32, 32, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 32, 32],
    ![16, 16, 17, 17, 34, 32, 32, 32, 32, 32, 32, 16, 16, 16, 32, 32, 32, 32, 32, 32],
    ![16, 16, 17, 17, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 16, 16, 16, 32, 32, 32],
    ![16, 16, 17, 17, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 16, 16, 16]]

theorem faced_eq : ∀ i e, slopes e * (others i e + 1) + intercepts e = faced i e := by
  decide +kernel

/-- The players' costs at `eqm`. -/
abbrev eqmCost : Fin 21 → ℕ :=
  ![64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 48, 48, 48, 48, 48]

theorem eqmCost_eq : ∀ i, natCost game slopes intercepts eqm i = eqmCost i := by
  decide +kernel

/-- Every latency that a player would face costs at least `16`. -/
theorem sixteen_le_faced : ∀ i e, 16 ≤ faced i e := by
  decide +kernel

/-- A hub player would pay at least `32` on any facility off `line`. -/
theorem thirtytwo_le_faced : ∀ i : Fin 21, (i : ℕ) < 16 → ∀ e, e ∉ line → 32 ≤ faced i e := by
  decide +kernel

/-- A player's cost at `eqm` is at most `64`, and `48` unless it is a hub player. -/
theorem eqmCost_le : ∀ i : Fin 21, eqmCost i ≤ 64 ∧ ((i : ℕ) < 16 ∨ eqmCost i = 48) := by
  decide +kernel

/-- Every basis costs player `i` at least its cost at `eqm`: three facilities of at least `16`,
and, for a hub player, one of them off `line`, of at least `32`. -/
theorem faced_ge : ∀ i, ∀ S ∈ bases, eqmCost i ≤ ∑ e ∈ S, faced i e := by
  intro i S hS
  obtain ⟨hc, hl⟩ := (mem_bases S).1 hS
  have hsum : ∀ U : Finset (Fin 20), U.card * 16 ≤ ∑ e ∈ U, faced i e := fun U => by
    simpa using Finset.card_nsmul_le_sum U (faced i) 16 fun e _ => sixteen_le_faced i e
  obtain ⟨hle, hi | h30⟩ := eqmCost_le i
  · obtain ⟨u, hu, hul⟩ := Finset.not_subset.1 hl
    rw [← Finset.add_sum_erase S _ hu]
    have h1 := hsum (S.erase u)
    rw [Finset.card_erase_of_mem hu, hc] at h1
    have h2 := thirtytwo_le_faced i hi u hul
    omega
  · have h1 := hsum S
    rw [hc] at h1
    omega

/-- No player lowers its cost at `eqm` by a unilateral switch. -/
theorem eqm_natNash : ∀ i, ∀ S ∈ game.strategies i,
    natCost game slopes intercepts eqm i ≤
      natCost game slopes intercepts (game.deviate eqm i S) i := by
  intro i S hS
  rw [eqmCost_eq, natCost_deviate]
  simp only [faced_eq]
  exact faced_ge i S hS

theorem eqm_sum : (∑ i, natCost game slopes intercepts eqm i) = 1264 := by
  decide +kernel

theorem other_sum : (∑ i, natCost game slopes intercepts other i) = 856 := by
  decide +kernel

/-- The game exceeds every value below `158/107`. -/
theorem game_sumExceeds {r : ℝ} (hr : r < 158 / 107) : sumExceeds game r :=
  sumExceeds_of_natCost (fun _ => rfl) (fun _ => rfl) eqm_profile eqm_natNash other_profile (by
    rw [eqm_sum, other_sum]
    rw [lt_div_iff₀ (by norm_num)] at hr
    push_cast
    linarith)

theorem solution : Stmt_solution := by
  refine ⟨by unfold lowerBaseline; norm_num, fun r hr => ⟨game, game_valid, game_paving, ?_⟩⟩
  exact game_sumExceeds (by push_cast at hr; exact hr)

end LoopGT.AffineCongestion.PavingMatroidSymmetricLower158Over107
