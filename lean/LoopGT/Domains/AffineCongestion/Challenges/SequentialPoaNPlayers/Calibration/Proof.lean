module

public import LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration
public import LoopGT.Domains.AffineCongestion.Lemmas.Basic

/-!
# Calibration of the challenge `sequential_poa_n_players`: proofs

Each theorem proves one `Stmt_*` of `Calibration.lean`.

General facts on sequential play, for a strategy profile `S` whose actions read the earlier
players only:

* `playFrom_of_lt`, `playFrom_of_le`: in `playFrom G S k h`, the players before `k` keep their
  entries of `h`, and every later player plays its strategy at the result itself;
  `eq_playFrom`: these two properties determine the result;
* `playFrom_outcome`, `outcome_mem`: playing on from any stage at the outcome gives the outcome
  again, and the outcome is a pure strategy profile;
* `sumCost_le_of_isSPEOutcome`: the trivial bound of [CJKU19], Section 6. In an SPE, player `i`
  pays at most what it would pay by switching to `P_i` at the outcome's history, at most
  `∑_{e ∈ P_i} (a_e n + b_e) ≤ n c_i(P)`, so `Sum(A) ≤ n Sum(P)`;
* `isSPEOutcome_of_single`: when every player has a single strategy, playing it is an SPE.

Two-player games (`two`) with natural coefficients: a player's cost is the natural number `nc`
(`cost_two_zero`, `cost_two_one`), `isSPEOutcome_two` builds an SPE from a choice of the first
player and a best reply of the second, and `isSPEOutcome_two_nec` gives what every SPE outcome
satisfies. The facts about the concrete games are then decided on natural numbers.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration

open LoopGT.AffineCongestion

/-! ### Sequential play in general -/

section General

variable {G : Game}

/-- Folding the updates over a list leaves the entries outside the list alone. -/
theorem foldl_update_of_not_mem (S : SeqStrategy G) (L : List (Fin G.numPlayers))
    (p : G.Profile) (j : Fin G.numPlayers) (hj : j ∉ L) :
    L.foldl (fun p j => Function.update p j (S j p)) p j = p j := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [List.foldl_cons, ih _ hj.2, Function.update_of_ne hj.1]

/-- Folding the updates over an increasing list, each entry of the list ends as its player's
action at the result, when every action reads only the earlier players. -/
theorem foldl_update_of_mem (S : SeqStrategy G)
    (hS : ∀ (i : Fin G.numPlayers) (h h' : G.Profile),
      (∀ j : Fin G.numPlayers, j < i → h j = h' j) → S i h = S i h')
    (L : List (Fin G.numPlayers)) (hL : L.Pairwise (· < ·)) (p : G.Profile)
    (j : Fin G.numPlayers) (hj : j ∈ L) :
    L.foldl (fun p j => Function.update p j (S j p)) p j =
      S j (L.foldl (fun p j => Function.update p j (S j p)) p) := by
  induction L generalizing p with
  | nil => simp at hj
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hj with rfl | hj
    · have ha : j ∉ L := fun h => lt_irrefl _ (hL.1 _ h)
      rw [foldl_update_of_not_mem S L _ j ha, Function.update_self]
      apply hS
      intro k hk
      have hk' : k ∉ L := fun h => lt_asymm hk (hL.1 _ h)
      rw [foldl_update_of_not_mem S L _ k hk', Function.update_of_ne hk.ne]
    · exact ih hL.2 _ hj

theorem mem_filter_finRange {N k : ℕ} (j : Fin N) :
    j ∈ (List.finRange N).filter (fun j : Fin N => k ≤ (j : ℕ)) ↔ k ≤ (j : ℕ) := by
  simp [List.mem_filter, List.mem_finRange]

/-- The players before stage `k` keep their entries of `h`. -/
theorem playFrom_of_lt (S : SeqStrategy G) {k : ℕ} (h : G.Profile) {j : Fin G.numPlayers}
    (hj : (j : ℕ) < k) : playFrom G S k h j = h j :=
  foldl_update_of_not_mem S _ h j (by rw [mem_filter_finRange]; omega)

/-- A player at or after stage `k` plays its strategy at the result of the play. -/
theorem playFrom_of_le {S : SeqStrategy G} (hS : IsSeqStrategy G S) {k : ℕ} (h : G.Profile)
    {j : Fin G.numPlayers} (hj : k ≤ (j : ℕ)) :
    playFrom G S k h j = S j (playFrom G S k h) :=
  foldl_update_of_mem S hS.1 _ ((List.pairwise_lt_finRange _).filter _) h j
    ((mem_filter_finRange j).2 hj)

/-- `playFrom G S k h` is the only profile that agrees with `h` before stage `k` and in which
every later player plays its strategy at the profile itself. -/
theorem eq_playFrom {S : SeqStrategy G} (hS : IsSeqStrategy G S) {k : ℕ} {h q : G.Profile}
    (h1 : ∀ j : Fin G.numPlayers, (j : ℕ) < k → q j = h j)
    (h2 : ∀ j : Fin G.numPlayers, k ≤ (j : ℕ) → q j = S j q) : q = playFrom G S k h := by
  have key : ∀ n (hn : n < G.numPlayers), q ⟨n, hn⟩ = playFrom G S k h ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hnk : n < k
      · rw [h1 _ hnk, playFrom_of_lt S h hnk]
      · rw [h2 _ (not_lt.1 hnk), playFrom_of_le hS h (not_lt.1 hnk)]
        exact hS.1 _ _ _ fun j hj => ih j hj j.isLt
  funext j
  exact key j j.isLt

/-- Every player plays its strategy at the outcome. -/
theorem outcome_apply {S : SeqStrategy G} (hS : IsSeqStrategy G S) (j : Fin G.numPlayers) :
    outcome G S j = S j (outcome G S) :=
  playFrom_of_le hS _ (Nat.zero_le _)

/-- The play from any stage, at the outcome, gives the outcome. -/
theorem playFrom_outcome {S : SeqStrategy G} (hS : IsSeqStrategy G S) (k : ℕ) :
    playFrom G S k (outcome G S) = outcome G S :=
  (eq_playFrom hS (fun _ _ => rfl) fun j _ => outcome_apply hS j).symm

/-- The outcome is a pure strategy profile. -/
theorem outcome_mem {S : SeqStrategy G} (hS : IsSeqStrategy G S) (j : Fin G.numPlayers) :
    outcome G S j ∈ G.strategies j := by
  have key : ∀ n (hn : n < G.numPlayers), outcome G S ⟨n, hn⟩ ∈ G.strategies ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rw [outcome_apply hS]
      exact hS.2 _ _ fun j hj => ih j hj j.isLt
  exact key j j.isLt

/-- A player's cost at any profile in which it plays `P i` is at most `n` times its cost at
`P`: each facility of `P i` carries at most `n` players there and at least one at `P`. -/
theorem cost_le_numPlayers_mul (hG : G.Valid) {Q P : G.Profile} {i : Fin G.numPlayers}
    (hQ : Q i = P i) : G.cost Q i ≤ G.numPlayers * G.cost P i := by
  unfold Game.cost
  rw [hQ, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  unfold Game.latency
  have hn : (G.load Q e : ℝ) ≤ G.numPlayers := by
    have : G.load Q e ≤ G.numPlayers := by
      unfold Game.load
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hl : (1 : ℝ) ≤ G.load P e := by
    have : 1 ≤ G.load P e := by
      unfold Game.load
      exact Finset.card_pos.2 ⟨i, by simpa using he⟩
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  have ha := hG.slope_nonneg e
  have hb := hG.intercept_nonneg e
  have h1 : G.slope e * G.load Q e ≤ G.slope e * G.numPlayers :=
    mul_le_mul_of_nonneg_left hn ha
  have h2 : 0 ≤ G.slope e * G.numPlayers * (G.load P e - 1) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  have h3 : 0 ≤ G.intercept e * (G.numPlayers - 1) := mul_nonneg hb (by linarith)
  nlinarith

/-- The trivial bound ([CJKU19], Section 6): an SPE outcome costs at most `n` times any pure
strategy profile. -/
theorem sumCost_le_of_isSPEOutcome (hG : G.Valid) {A P : G.Profile} (hA : IsSPEOutcome G A)
    (hP : G.IsProfile P) : G.sumCost A ≤ G.numPlayers * G.sumCost P := by
  obtain ⟨S, ⟨hS, hspe⟩, rfl⟩ := hA
  unfold Game.sumCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hhist : IsHistory G i (outcome G S) := fun j _ => outcome_mem hS j
  have h1 := hspe i _ hhist (P i) (hP i)
  rw [playFrom_outcome hS] at h1
  refine h1.trans (cost_le_numPlayers_mul hG ?_)
  rw [playFrom_of_lt S _ (Nat.lt_succ_self _), Function.update_self]

/-- `seqSumExceeds G t` gets weaker as `t` decreases on valid games. -/
theorem seqSumExceeds_anti (hG : G.Valid) {t t' : ℝ} (ht : t' ≤ t) (h : seqSumExceeds G t) :
    seqSumExceeds G t' := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  exact ⟨A, hA, P, hP, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right ht (G.sumCost_nonneg hG P)) hlt⟩

/-- `scaledSeqExceeds g G r` gets weaker as `r` decreases on valid games. -/
theorem scaledSeqExceeds_anti (g : ℕ → ℝ) (hG : G.Valid) {r r' : ℝ} (hr : r' ≤ r)
    (h : scaledSeqExceeds g G r) : scaledSeqExceeds g G r' := by
  have hn : (1 : ℝ) ≤ G.numPlayers := by exact_mod_cast hG.numPlayers_pos
  exact seqSumExceeds_anti hG (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn hr) (Real.exp_pos _).le) h

/-- In a game where every player has a single strategy `c i`, the strategies `S i _ = c i`
form a subgame perfect equilibrium with outcome `c`. -/
theorem isSPEOutcome_of_single (c : G.Profile) (hc : ∀ i, G.strategies i = {c i}) :
    IsSPEOutcome G c := by
  have hS : IsSeqStrategy G fun i _ => c i :=
    ⟨fun _ _ _ _ => rfl, fun i _ _ => by rw [hc]; exact Finset.mem_singleton_self _⟩
  refine ⟨fun i _ => c i, ⟨hS, fun i h _ T hT => ?_⟩, ?_⟩
  · rw [hc, Finset.mem_singleton] at hT
    subst hT
    apply le_of_eq
    congr 1
    funext j
    by_cases hj : (j : ℕ) < i
    · rw [playFrom_of_lt _ h hj, playFrom_of_lt _ _ (by omega),
        Function.update_of_ne (Fin.ne_of_lt hj)]
    · rw [playFrom_of_le hS h (by omega)]
      by_cases hji : (j : ℕ) = i
      · have : j = i := Fin.ext hji
        subst this
        rw [playFrom_of_lt _ _ (by omega), Function.update_self]
      · rw [playFrom_of_le hS _ (by omega)]
  · exact (eq_playFrom hS (fun j hj => absurd hj (Nat.not_lt_zero _)) fun _ _ => rfl).symm

end General

/-! ### Two players -/

section Two

/-- A game with two players. -/
abbrev two (m : ℕ) (σ : Fin 2 → Finset (Finset (Fin m))) (a b : Fin m → ℝ) : Game where
  numPlayers := 2
  numFacilities := m
  strategies := σ
  slope := a
  intercept := b

/-- With natural coefficients `α`, `β`, the cost of a player on `x` when the other player is on
`y`. -/
def nc {m : ℕ} (α β : Fin m → ℕ) (x y : Finset (Fin m)) : ℕ :=
  ∑ e ∈ x, (α e * (if e ∈ y then 2 else 1) + β e)

variable {m : ℕ} {σ : Fin 2 → Finset (Finset (Fin m))} {a b : Fin m → ℝ} {α β : Fin m → ℕ}

theorem cost_two_zero (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) (P : (two m σ a b).Profile) :
    (two m σ a b).cost P 0 = nc α β (P 0) (P 1) := by
  unfold Game.cost nc
  push_cast
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Game.latency, Game.load, Finset.card_filter, Fin.sum_univ_two, ha, hb, he,
    ite_true]
  split_ifs <;> push_cast <;> ring

theorem cost_two_one (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) (P : (two m σ a b).Profile) :
    (two m σ a b).cost P 1 = nc α β (P 1) (P 0) := by
  unfold Game.cost nc
  push_cast
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Game.latency, Game.load, Finset.card_filter, Fin.sum_univ_two, ha, hb, he,
    ite_true]
  split_ifs <;> push_cast <;> ring

theorem sumCost_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) (P : (two m σ a b).Profile) :
    (two m σ a b).sumCost P = ((nc α β (P 0) (P 1) + nc α β (P 1) (P 0) : ℕ) : ℝ) := by
  rw [Game.sumCost, Fin.sum_univ_two, cost_two_zero ha hb, cost_two_one ha hb]
  push_cast
  rfl

theorem valid_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) (hσ : ∀ i, (σ i).Nonempty) :
    (two m σ a b).Valid where
  numPlayers_pos := two_pos
  strategies_nonempty := hσ
  slope_nonneg e := by show 0 ≤ a e; rw [ha]; exact Nat.cast_nonneg _
  intercept_nonneg e := by show 0 ≤ b e; rw [hb]; exact Nat.cast_nonneg _

theorem isProfile_two {P : (two m σ a b).Profile} (h0 : P 0 ∈ σ 0) (h1 : P 1 ∈ σ 1) :
    (two m σ a b).IsProfile P := Fin.forall_fin_two.2 ⟨h0, h1⟩

/-- A first player's choice `x` and a reply `r` of the second player, best among its strategies
after every choice, with `x` best against the replies, give the SPE outcome `(x, r x)`. -/
theorem isSPEOutcome_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e)
    (x : Finset (Fin m)) (r : Finset (Fin m) → Finset (Fin m)) (hx : x ∈ σ 0)
    (hr : ∀ y ∈ σ 0, r y ∈ σ 1)
    (hbest : ∀ y ∈ σ 0, ∀ T ∈ σ 1, nc α β (r y) y ≤ nc α β T y)
    (h0 : ∀ T ∈ σ 0, nc α β x (r x) ≤ nc α β T (r T)) {y : Finset (Fin m)} (hy : r x = y) :
    IsSPEOutcome (two m σ a b) ![x, y] := by
  subst hy
  let S : SeqStrategy (two m σ a b) := fun i h => if (i : ℕ) = 0 then x else r (h 0)
  have hS : IsSeqStrategy (two m σ a b) S := by
    refine ⟨Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun h h' hh => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun _ _ => hx, fun h hh => hr _ (hh 0 (by simp))⟩⟩
    show r (h 0) = r (h' 0)
    rw [hh 0 (by simp)]
  refine ⟨S, ⟨hS, Fin.forall_fin_two.2 ⟨fun h _ T hT => ?_, fun h hh T hT => ?_⟩⟩, ?_⟩
  · change (two m σ a b).cost (Function.update (Function.update h 0 x) 1 (r x)) 0 ≤
      (two m σ a b).cost (Function.update (Function.update h 0 T) 1 (r T)) 0
    rw [cost_two_zero ha hb, cost_two_zero ha hb]
    simpa using h0 T hT
  · change (two m σ a b).cost (Function.update h 1 (r (h 0))) 1 ≤
      (two m σ a b).cost (Function.update h 1 T) 1
    rw [cost_two_one ha hb, cost_two_one ha hb]
    simpa using hbest _ (hh 0 (by simp)) T hT
  · funext i
    fin_cases i <;> rfl

/-- What an SPE outcome `A` of a two-player game satisfies: the second player's action is a best
reply to the first one's, and against every other choice `T` of the first player, some best
reply `R` would leave the first player at least its cost at `A`. -/
theorem isSPEOutcome_two_nec (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e)
    {A : (two m σ a b).Profile} (hA : IsSPEOutcome (two m σ a b) A) :
    A 0 ∈ σ 0 ∧ A 1 ∈ σ 1 ∧ (∀ T ∈ σ 1, nc α β (A 1) (A 0) ≤ nc α β T (A 0)) ∧
      ∀ T ∈ σ 0, ∃ R ∈ σ 1, (∀ T' ∈ σ 1, nc α β R T ≤ nc α β T' T) ∧
        nc α β (A 0) (A 1) ≤ nc α β T R := by
  obtain ⟨S, ⟨hS, hspe⟩, rfl⟩ := hA
  have hbest : ∀ h : (two m σ a b).Profile, h 0 ∈ σ 0 →
      S 1 h ∈ σ 1 ∧ ∀ T' ∈ σ 1, nc α β (S 1 h) (h 0) ≤ nc α β T' (h 0) := by
    intro h hh
    have hist : IsHistory (two m σ a b) 1 h := Fin.forall_fin_two.2 ⟨fun _ => hh,
      fun h1 => absurd h1 (by simp)⟩
    refine ⟨hS.2 1 h hist, fun T' hT' => ?_⟩
    have := hspe 1 h hist T' hT'
    change (two m σ a b).cost (Function.update h 1 (S 1 h)) 1 ≤
      (two m σ a b).cost (Function.update h 1 T') 1 at this
    rw [cost_two_one ha hb, cost_two_one ha hb] at this
    simpa using this
  set h0 : (two m σ a b).Profile := fun _ => ∅
  have hx : S 0 h0 ∈ σ 0 := hS.2 0 h0 fun j hj => absurd hj (Nat.not_lt_zero _)
  have hout : outcome (two m σ a b) S =
      Function.update (Function.update h0 0 (S 0 h0)) 1 (S 1 (Function.update h0 0 (S 0 h0))) :=
    rfl
  obtain ⟨hy, hyb⟩ := hbest (Function.update h0 0 (S 0 h0)) (by simpa using hx)
  rw [hout]
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    not_false_eq_true, Function.update_of_ne] at hyb ⊢
  refine ⟨hx, hy, hyb, fun T hT => ?_⟩
  obtain ⟨hR, hRb⟩ := hbest (Function.update h0 0 T) (by simpa using hT)
  refine ⟨_, hR, by simpa using hRb, ?_⟩
  have := hspe 0 h0 (fun j hj => absurd hj (Nat.not_lt_zero _)) T hT
  change (two m σ a b).cost (Function.update (Function.update h0 0 (S 0 h0)) 1
      (S 1 (Function.update h0 0 (S 0 h0)))) 0 ≤
    (two m σ a b).cost (Function.update (Function.update h0 0 T) 1
      (S 1 (Function.update h0 0 T))) 0 at this
  rw [cost_two_zero ha hb, cost_two_zero ha hb] at this
  simpa using this

/-- An SPE outcome `A` of cost `q` and a profile `P` of cost `p` with `r * p < q` show
`seqSumExceeds`. -/
theorem seqSumExceeds_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e)
    {A P : (two m σ a b).Profile} (hA : IsSPEOutcome (two m σ a b) A) (hP0 : P 0 ∈ σ 0)
    (hP1 : P 1 ∈ σ 1) {p q : ℕ} (hp : nc α β (P 0) (P 1) + nc α β (P 1) (P 0) = p)
    (hq : nc α β (A 0) (A 1) + nc α β (A 1) (A 0) = q) {r : ℝ} (h : r * p < q) :
    seqSumExceeds (two m σ a b) r :=
  ⟨A, hA, P, isProfile_two hP0 hP1, by rwa [sumCost_two ha hb, sumCost_two ha hb, hp, hq]⟩

/-- A two-player game does not exceed `r ≥ 0` if the profiles that pass the necessary condition
of `isSPEOutcome_two_nec` cost at most `K`, every profile costs at least `L`, and `K ≤ r * L`. -/
theorem not_seqSumExceeds_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) {r : ℝ} {K L : ℕ}
    (hr : 0 ≤ r) (hKL : (K : ℝ) ≤ r * L)
    (hK : ∀ x ∈ σ 0, ∀ y ∈ σ 1, (∀ T ∈ σ 1, nc α β y x ≤ nc α β T x) →
      (∀ T ∈ σ 0, ∃ R ∈ σ 1, (∀ T' ∈ σ 1, nc α β R T ≤ nc α β T' T) ∧
        nc α β x y ≤ nc α β T R) →
      nc α β x y + nc α β y x ≤ K)
    (hL : ∀ x ∈ σ 0, ∀ y ∈ σ 1, L ≤ nc α β x y + nc α β y x) :
    ¬ seqSumExceeds (two m σ a b) r := by
  rintro ⟨A, hA, P, hP, hlt⟩
  obtain ⟨hA0, hA1, hAb, hA2⟩ := isSPEOutcome_two_nec ha hb hA
  have h1 : ((nc α β (A 0) (A 1) + nc α β (A 1) (A 0) : ℕ) : ℝ) ≤ K := by
    exact_mod_cast hK _ hA0 _ hA1 hAb hA2
  have h2 : (L : ℝ) ≤ ((nc α β (P 0) (P 1) + nc α β (P 1) (P 0) : ℕ) : ℝ) := by
    exact_mod_cast hL _ (hP 0) _ (hP 1)
  rw [sumCost_two ha hb, sumCost_two ha hb] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

theorem isPureNash_two (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) {x y : Finset (Fin m)}
    (hx : x ∈ σ 0) (hy : y ∈ σ 1) (h0 : ∀ T ∈ σ 0, nc α β x y ≤ nc α β T y)
    (h1 : ∀ T ∈ σ 1, nc α β y x ≤ nc α β T x) : (two m σ a b).IsPureNash ![x, y] := by
  refine ⟨isProfile_two hx hy, Fin.forall_fin_two.2 ⟨fun T hT => ?_, fun T hT => ?_⟩⟩
  · rw [Game.deviate, cost_two_zero ha hb, cost_two_zero ha hb]
    simpa using h0 T hT
  · rw [Game.deviate, cost_two_one ha hb, cost_two_one ha hb]
    simpa using h1 T hT

theorem isPureNash_two_nec (ha : ∀ e, a e = α e) (hb : ∀ e, b e = β e) {x y : Finset (Fin m)}
    (h : (two m σ a b).IsPureNash ![x, y]) :
    (∀ T ∈ σ 0, nc α β x y ≤ nc α β T y) ∧ ∀ T ∈ σ 1, nc α β y x ≤ nc α β T x := by
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · have := h.2 0 T hT
    rw [Game.deviate, cost_two_zero ha hb, cost_two_zero ha hb] at this
    simpa using this
  · have := h.2 1 T hT
    rw [Game.deviate, cost_two_one ha hb, cost_two_one ha hb] at this
    simpa using this

end Two

/-! ### The games -/

section Games

theorem slope_one {m : ℕ} (e : Fin m) : (fun _ => (1 : ℝ)) e = ((fun _ => 1 : Fin m → ℕ) e : ℝ) :=
  by simp

theorem const_zero {m : ℕ} (e : Fin m) :
    (fun _ => (0 : ℝ)) e = ((fun _ => 0 : Fin m → ℕ) e : ℝ) := by simp

theorem intercept_A (e : Fin 3) : (![0, 0, 1] : Fin 3 → ℝ) e = ((![0, 0, 1] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem slope_B (e : Fin 3) : (![1, 0, 2] : Fin 3 → ℝ) e = ((![1, 0, 2] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem slope_C (e : Fin 3) : (![1, 3, 2] : Fin 3 → ℝ) e = ((![1, 3, 2] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem intercept_C (e : Fin 3) :
    (![4, 0, 0] : Fin 3 → ℝ) e = ((![4, 0, 0] : Fin 3 → ℕ) e : ℝ) := by fin_cases e <;> simp

theorem intercept_D (e : Fin 2) : (![1, 0] : Fin 2 → ℝ) e = ((![1, 0] : Fin 2 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem slope_E (e : Fin 3) : (![0, 1, 1] : Fin 3 → ℝ) e = ((![0, 1, 1] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem intercept_E (e : Fin 3) :
    (![2, 0, 1] : Fin 3 → ℝ) e = ((![2, 0, 1] : Fin 3 → ℕ) e : ℝ) := by fin_cases e <;> simp

theorem slope_JU (e : Fin 3) : (![1, 1, 2] : Fin 3 → ℝ) e = ((![1, 1, 2] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem slope_F (e : Fin 3) : (![1, 0, 0] : Fin 3 → ℝ) e = ((![1, 0, 0] : Fin 3 → ℕ) e : ℝ) :=
  by fin_cases e <;> simp

theorem intercept_F (e : Fin 3) :
    (![0, 2, 2] : Fin 3 → ℝ) e = ((![0, 2, 2] : Fin 3 → ℕ) e : ℝ) := by fin_cases e <;> simp

theorem gameASwapped_valid : gameASwapped.Valid :=
  valid_two slope_one intercept_A (by decide)

theorem gameB_valid : gameB.Valid :=
  valid_two slope_B const_zero (by decide)

theorem gameJU_valid : gameJU.Valid :=
  valid_two slope_JU const_zero (by decide)

theorem gameG1_valid : gameG1.Valid where
  numPlayers_pos := by decide
  strategies_nonempty _ := ⟨{0}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

theorem privateLinks_valid {N : ℕ} (hN : 1 ≤ N) : (privateLinks N).Valid where
  numPlayers_pos := hN
  strategies_nonempty i := ⟨{i}, Finset.mem_singleton_self _⟩
  slope_nonneg _ := zero_le_one
  intercept_nonneg _ := le_rfl

/-- Instance A does not exceed `1`: its only SPE outcome is the optimum. -/
theorem gameA_not_one : ¬ seqSumExceeds gameA 1 :=
  not_seqSumExceeds_two slope_one intercept_A (K := 2) (L := 2) zero_le_one (by norm_num)
    (by decide) (by decide)

/-- `({0}, {1})` is an SPE outcome of instance A. -/
theorem gameA_spe : IsSPEOutcome gameA ![{0}, {1}] :=
  isSPEOutcome_two slope_one intercept_A {0} (fun _ => {1}) (by decide) (by decide) (by decide)
    (by decide) rfl

/-- `({0}, {2})`, of cost `3`, is an SPE outcome of `gameASwapped`. -/
theorem gameASwapped_spe : IsSPEOutcome gameASwapped ![{0}, {2}] :=
  isSPEOutcome_two slope_one intercept_A {0} (fun z => if z = {0} then {2} else {0})
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gameASwapped_one : seqSumExceeds gameASwapped 1 :=
  seqSumExceeds_two slope_one intercept_A gameASwapped_spe (P := ![{1}, {0}]) (by decide)
    (by decide) (p := 2) (q := 3) (by decide) (by decide) (by norm_num)

theorem gameASwapped_not : ¬ seqSumExceeds gameASwapped (3 / 2) :=
  not_seqSumExceeds_two slope_one intercept_A (K := 3) (L := 2) (by norm_num) (by norm_num)
    (by decide) (by decide)

theorem gameB_not_one : ¬ seqSumExceeds gameB 1 :=
  not_seqSumExceeds_two slope_B const_zero (K := 1) (L := 1) zero_le_one (by norm_num)
    (by decide) (by decide)

theorem gameC_spe : IsSPEOutcome gameC ![{1}, {2}] :=
  isSPEOutcome_two slope_C intercept_C {1} (fun _ => {2}) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem gameC_not_one : ¬ seqSumExceeds gameC 1 :=
  not_seqSumExceeds_two slope_C intercept_C (K := 5) (L := 5) zero_le_one (by norm_num)
    (by decide) (by decide)

theorem gameF_valid : gameF.Valid :=
  valid_two slope_F intercept_F (by decide)

/-- `({0}, {1})`, the optimum of cost `3`, is an SPE outcome of instance F. -/
theorem gameF_spe : IsSPEOutcome gameF ![{0}, {1}] :=
  isSPEOutcome_two slope_F intercept_F {0} (fun _ => {1}) (by decide) (by decide) (by decide)
    (by decide) rfl

/-- Instance F does not exceed `1`: its only SPE outcome is the optimum. -/
theorem gameF_not_one : ¬ seqSumExceeds gameF 1 :=
  not_seqSumExceeds_two slope_F intercept_F (K := 3) (L := 3) zero_le_one (by norm_num)
    (by decide) (by decide)

theorem gameD_spe_one_one : IsSPEOutcome gameD ![{1}, {1}] :=
  isSPEOutcome_two slope_one intercept_D {1} (fun _ => {1}) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem gameD_spe_zero_one : IsSPEOutcome gameD ![{0}, {1}] :=
  isSPEOutcome_two slope_one intercept_D {0} (fun _ => {1}) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem gameE_spe : IsSPEOutcome gameE ![{1, 2}, {0, 2}] :=
  isSPEOutcome_two slope_E intercept_E {1, 2} (fun z => if z = {0, 1} then {1, 2} else {0, 2})
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gameJU_spe : IsSPEOutcome gameJU ![{1}, {2}] :=
  isSPEOutcome_two slope_JU const_zero {1} (fun z => if z = {0} then {1} else {2}) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem gameJU_not : ¬ seqSumExceeds gameJU (3 / 2) :=
  not_seqSumExceeds_two slope_JU const_zero (K := 3) (L := 2) (by norm_num) (by norm_num)
    (by decide) (by decide)

/-- In a valid one-player game, an SPE outcome is no costlier than any profile. -/
theorem exists_of_seqSumExceeds_one {G : Game} (hG : G.Valid) (hN : G.numPlayers = 1) {t : ℝ}
    (h : seqSumExceeds G t) : ∃ P, G.IsProfile P ∧ t * G.sumCost P < G.sumCost P := by
  obtain ⟨A, hA, P, hP, hlt⟩ := h
  have := sumCost_le_of_isSPEOutcome hG hA hP
  rw [hN, Nat.cast_one, one_mul] at this
  exact ⟨P, hP, hlt.trans_le this⟩

theorem gameG1_sumCost {P : gameG1.Profile} (hP : gameG1.IsProfile P) : gameG1.sumCost P = 1 := by
  have hP' : P = fun _ => {0} := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact Finset.mem_singleton.1 (hP 0)
  subst hP'
  simp [Game.sumCost, Game.cost, Game.latency, Game.load]

theorem privateLinks_sumCost (N : ℕ) : (privateLinks N).sumCost (fun i => {i}) = N := by
  simp [Game.sumCost, Game.cost, Game.latency, Game.load, Finset.filter_eq]

/-- `privateLinks N`, `N ≥ 1`, exceeds every `t < 1`. -/
theorem privateLinks_seqSumExceeds {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t < 1) :
    seqSumExceeds (privateLinks N) t := by
  refine ⟨_, isSPEOutcome_of_single (G := privateLinks N) (fun i => {i}) fun _ => rfl, _,
    fun i => Finset.mem_singleton_self _, ?_⟩
  rw [privateLinks_sumCost]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

end Games

/-! ### The targets -/

theorem lowerMonotone : Stmt_lowerMonotone := fun g _ hG _ _ hr h =>
  scaledSeqExceeds_anti g hG hr h

theorem upperMonotone : Stmt_upperMonotone := fun g _ hG _ _ hr h =>
  scaledSeqExceeds_anti g hG hr h

theorem upperFloor : Stmt_upperFloor := by
  intro c hc hup
  obtain ⟨g, hg, -, hnever⟩ := hup
  have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
  have hev : ∀ᶠ N : ℕ in Filter.atTop, g N / Real.log N < -(c : ℝ) / 2 :=
    hg (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN, hN2⟩ := (hev.and (Filter.eventually_ge_atTop 2)).exists
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have hgN : g N < -(c : ℝ) / 2 * Real.log N := (div_lt_iff₀ hlog).1 hN
  have hlt : (N : ℝ) ^ (c : ℝ) * Real.exp (g N) < 1 := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith [mul_neg_of_neg_of_pos hc' hlog]
  exact hnever (privateLinks N) (privateLinks_valid (by omega)) trivial
    (privateLinks_seqSumExceeds (by omega) hlt)

theorem lowerCeiling : Stmt_lowerCeiling := by
  rintro c hc ⟨g, hg, hall⟩
  have hc' : (1 : ℝ) < c := by exact_mod_cast hc
  set b : ℝ := ((c : ℝ) + 1) / 2 with hb
  have hb1 : 1 < b := by rw [hb]; linarith
  have hbc : b < c := by rw [hb]; linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, -(b - 1) < g N / Real.log N :=
    hg (Ioi_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hev.and (Filter.eventually_ge_atTop 2))
  obtain ⟨N, hN, -, hex⟩ := hall N₀
  obtain ⟨G, hG, hGN, hlt⟩ := hex b hbc
  have hG' : G.Valid := hG
  obtain ⟨A, hA, P, hP, hlt⟩ := hlt
  have hGN' : G.numPlayers = N := hGN
  rw [hGN'] at hlt
  have hle := sumCost_le_of_isSPEOutcome hG' hA hP
  rw [hGN'] at hle
  obtain ⟨hN1, hN2⟩ := hN₀ N hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos hNpos
  have hgN : -(b - 1) * Real.log N < g N := (lt_div_iff₀ hlog).1 hN1
  have hth : (N : ℝ) ≤ (N : ℝ) ^ b * Real.exp (g N) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h0 := G.sumCost_nonneg hG' P
  nlinarith [mul_le_mul_of_nonneg_right hth h0]

theorem knownTwoPlayers : Stmt_knownTwoPlayers :=
  ⟨gameJU_valid, rfl, fun _ hr =>
    seqSumExceeds_two slope_JU const_zero gameJU_spe (P := ![{0}, {1}]) (by decide)
      (by decide) (p := 2) (q := 3) (by decide) (by decide) (by push_cast; linarith),
    gameJU_not⟩

theorem nashNotSequential : Stmt_nashNotSequential := by
  refine ⟨⟨![{2}, {0}], isPureNash_two slope_one intercept_A (by decide) (by decide) (by decide)
    (by decide), ![{0}, {1}], isProfile_two (by decide) (by decide), ?_⟩, gameA_not_one⟩
  rw [sumCost_two slope_one intercept_A, sumCost_two slope_one intercept_A]
  have h1 : nc (fun _ => 1) ![0, 0, 1] (![{0}, {1}] 0 : Finset (Fin 3)) (![{0}, {1}] 1) +
      nc (fun _ => 1) ![0, 0, 1] (![{0}, {1}] 1 : Finset (Fin 3)) (![{0}, {1}] 0) = 2 := by
    decide
  have h2 : nc (fun _ => 1) ![0, 0, 1] (![{2}, {0}] 0 : Finset (Fin 3)) (![{2}, {0}] 1) +
      nc (fun _ => 1) ![0, 0, 1] (![{2}, {0}] 1 : Finset (Fin 3)) (![{2}, {0}] 0) = 3 := by
    decide
  rw [h1, h2]
  norm_num

theorem notNashOutcome : Stmt_notNashOutcome := by
  refine ⟨gameE_spe, fun h => ?_, seqSumExceeds_two slope_E intercept_E gameE_spe
    (P := ![{0, 1}, {0, 2}]) (by decide) (by decide) (p := 7) (q := 9) (by decide) (by decide)
    (by norm_num)⟩
  have := isPureNash_two_nec slope_E intercept_E h
  revert this
  decide

theorem subgamePerfect : Stmt_subgamePerfect :=
  ⟨gameB_valid, gameB_not_one⟩

theorem offPathActions : Stmt_offPathActions :=
  ⟨gameF_valid, gameF_spe, gameF_not_one⟩

theorem anticipation : Stmt_anticipation :=
  ⟨gameC_spe, gameC_not_one⟩

theorem worstEquilibrium : Stmt_worstEquilibrium := by
  refine ⟨seqSumExceeds_two slope_one intercept_D gameD_spe_one_one (P := ![{0}, {1}])
    (by decide) (by decide) (p := 3) (q := 4) (by decide) (by decide) (by norm_num),
    gameD_spe_zero_one, fun P hP => ?_⟩
  rw [sumCost_two slope_one intercept_D, sumCost_two slope_one intercept_D]
  have key : ∀ x ∈ gameD.strategies 0, ∀ y ∈ gameD.strategies 1,
      nc (fun _ => 1) ![1, 0] (![{0}, {1}] 0 : Finset (Fin 2)) (![{0}, {1}] 1) +
        nc (fun _ => 1) ![1, 0] (![{0}, {1}] 1 : Finset (Fin 2)) (![{0}, {1}] 0) ≤
      nc (fun _ => 1) ![1, 0] x y + nc (fun _ => 1) ![1, 0] y x := by
    decide
  exact_mod_cast key _ (hP 0) _ (hP 1)

theorem weakInequality : Stmt_weakInequality :=
  ⟨gameD_spe_one_one, gameA_spe⟩

theorem profileOptimum : Stmt_profileOptimum := by
  intro r
  constructor
  · intro h
    obtain ⟨P, hP, hlt⟩ := exists_of_seqSumExceeds_one gameG1_valid rfl h
    rw [gameG1_sumCost hP] at hlt
    linarith
  · intro hr
    have hc : IsSPEOutcome gameG1 fun _ => {0} :=
      isSPEOutcome_of_single (G := gameG1) (fun _ => {0}) fun _ => rfl
    have hP : gameG1.IsProfile fun _ => {0} := fun _ => Finset.mem_singleton_self _
    refine ⟨_, hc, _, hP, ?_⟩
    rw [gameG1_sumCost hP]
    linarith

theorem orderOfMoves : Stmt_orderOfMoves :=
  ⟨gameA_not_one, gameASwapped_one, gameASwapped_not, fun _ _ hS => hS.1⟩

theorem familyOfGames : Stmt_familyOfGames := by
  refine ⟨fun g r hg => ?_, gameASwapped_valid, rfl, rfl, fun h => absurd (h 0 1) (by decide),
    by norm_num, ?_, by unfold HasPlayers; decide,
    fun h => absurd ((profileOptimum 2).1 h) (by norm_num)⟩
  · rintro ⟨G, hG, hN, h⟩
    have hG' : G.Valid := hG
    have hN' : G.numPlayers = 1 := hN
    have h' : seqSumExceeds G (((1 : ℕ) : ℝ) ^ r * Real.exp (g 1)) := by
      unfold scaledSeqExceeds at h
      rwa [hN'] at h
    obtain ⟨P, hP, hlt⟩ := exists_of_seqSumExceeds_one hG' hN' h'
    have ht : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ r * Real.exp (g 1) := by
      rw [Nat.cast_one, Real.one_rpow, one_mul]
      exact Real.one_le_exp hg
    nlinarith [G.sumCost_nonneg hG' P]
  · show seqSumExceeds gameASwapped (((2 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp 0)
    rw [Real.rpow_zero, Real.exp_zero, mul_one]
    exact gameASwapped_one

end LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration
