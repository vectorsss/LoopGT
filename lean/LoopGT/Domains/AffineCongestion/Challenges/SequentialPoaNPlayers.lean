module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `sequential_poa_n_players`

The question (Correa, de Jong, de Keijzer and Uetz 2019, Section 6): "Whether instances can be
constructed where the sequential price of anarchy is asymptotically worse than √n remains open."
The players of a valid game of the Setup choose their strategies one after the other, in a fixed
order, each seeing the earlier choices; what is the worst case, over the games with `N` players,
the orders and the subgame perfect equilibria of this extensive-form game, of the ratio of the
sum social cost of the outcome to the optimum, as a function of `N`?

Source of the model: J. Correa, J. de Jong, B. de Keijzer and M. Uetz, *The inefficiency of Nash
and subgame perfect equilibria for network routing*, Mathematics of Operations Research 44(4),
2019, pp. 1286-1303, https://doi.org/10.1287/moor.2018.0968 (cited below as [CJKU19]; authors'
version https://wwwhome.ewi.utwente.nl/~uetzm/Preprints/sequentiality-journal-final.pdf), Section
3, and J. de Jong and M. Uetz, *The sequential price of anarchy for affine congestion games with
few players*, Operations Research Letters 47(2), 2019, pp. 133-139,
https://doi.org/10.1016/j.orl.2019.01.008 ([JU19]), Section 3, which defines the same quantity
for the general affine congestion games of the Setup.

## The sequential game

Solution concept: pure strategies of the extensive-form game with perfect information, and its
subgame perfect equilibria ([CJKU19], Section 3).

* Order. The players move in the order `0, 1, ..., N - 1` of their indices (the source's
  "arbitrary predefined order `1, 2, ..., n`"). The source takes the worst case over all orders
  too ([CJKU19], Section 1; [JU19], Section 3, "all possible permutations of the players"). A
  relabeling of the players of a valid game is a valid game with the same costs, so the worst
  case over games and orders is the worst case over games with this one order.
* Strategies (`IsSeqStrategy`). A strategy `S_i` of player `i` is "the full contingency plan of
  actions she would choose for each potential choice of actions `A<i`" of the players before
  her ([CJKU19], Section 3). Here `S i` takes a whole assignment `h : G.Profile` and must take
  the same value on two assignments that agree on the players `j < i`, so it reads `A<i` only;
  at every history whose entries `j < i` are strategies of their players, `S i h ∈ Σ_i`.
* Play (`playFrom`). From the state in which players `j < k` have played `h j`, the players
  `k, k + 1, ..., N - 1` choose in turn, each by its strategy applied to what was chosen before.
  The outcome of `S` (`outcome`) is the play from the root, `k = 0`.
* Subgame perfection (`IsSPE`). "For all `i` and for any choice of actions `A<i` of players
  `1, ..., i − 1`, player `i` cannot decrease her cost by switching to an action different from
  `S_i(A<i)`, in the subgame where the actions of `1, ..., i − 1` are fixed to `A<i`, and players
  `i + 1, ..., n` play strategies `(S_{i+1}, ..., S_n)`" ([CJKU19], Section 3). The inequality is
  weak, and the condition is required at every history of strategies of the earlier players, on
  the path of play or not.

`seqSumExceeds G r`: some outcome `A` of a subgame perfect equilibrium of `G` and some pure
strategy profile `P` of `G` satisfy `Sum(A) > r * Sum(P)`. The sequential price of anarchy
`SPoA(G) = max_{A ∈ SPE(G)} Sum(A) / Sum(OPT)` ([CJKU19], equation (2)) is above `r ≥ 0` exactly
when this holds, as for `sumExceeds` of the Setup. Let `W(N)` be the supremum of `SPoA(G)` over
the valid games `G` with `N` players.

## What a solution proves

A solution carries one rational value, so the challenge asks for the polynomial exponent of
`W(N)`: `γ = limsup_{N → ∞} log W(N) / log N`. The question, whether `W(N)` grows faster than
`√N`, is answered in the affirmative by `lower c` for any `c > 1/2`.

* `lower c` says that `c > 1/2` and that, with an error `g N = o(log N)` chosen by the solution,
  for infinitely many `N`, `W(N) ≥ N^c * e^{g N}`: `γ ≥ c`.
* `upper c` says that `c < 1` and that, with an error `g N = o(log N)`, every valid game with `N`
  players has `SPoA ≤ N^c * e^{g N}`: `γ ≤ c`.

If `γ = c` and the limsup is attained along a sequence with the error `o(log N)`, both `lower c`
and `upper c` hold. A growth such as `√N log N` is asymptotically worse than `√N` but has
exponent `1/2`, so it does not solve `lower`: the challenge asks for a polynomial improvement.

Published bounds:

* lower, exponent `1/2`: [CJKU19], Theorem 5 and the paragraph after Corollary 1, Section 6:
  the instance `Γ_x` with `p = x√x`, `x ≥ 4` a square, has `n = 6x^2` players and
  `SPoA ≥ x / 8 = √n / (8√6)`, already for symmetric network routing games with linear latencies
  `f_e(k) = a_e k`. For `N = 2` and `N = 3`, [JU19], Theorems 1 and 8, give `W(2) = 3/2` and
  `W(3) = 1039/488`.
* upper, exponent `1`: [CJKU19], Section 6, "trivially upper bounded by the number of players,
  `n`", for nonnegative affine latencies; also Section 1. No upper bound of a lower order is
  published.

Why the worst-case relation is meaningful (`LoopGT.Core`): `scaledSeqExceeds g G r` gets weaker
as `r` decreases on valid games. A valid game has `n ≥ 1` players, so `r ↦ n^r` is nondecreasing
and the threshold `n^r * e^{g n}` is nondecreasing in `r`; and `seqSumExceeds G t` gets weaker as
`t` decreases, since `Sum(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `t' ≤ t` gives
`t' * Sum(P) ≤ t * Sum(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers

open LoopGT.AffineCongestion

/-- A strategy profile of the sequential game of `G`: `S i h` is the set of facilities that player
`i` chooses when the earlier players `j < i` have chosen `h j`. `IsSeqStrategy` requires that it
read only those entries of `h`. -/
abbrev SeqStrategy (G : Game) : Type :=
  Fin G.numPlayers → G.Profile → Finset (Fin G.numFacilities)

/-- `h` is a history of the players before stage `k`: every player `j < k` has chosen one of its
own strategies, `h j ∈ Σ_j`. The entries `j ≥ k` are not read. -/
def IsHistory (G : Game) (k : ℕ) (h : G.Profile) : Prop :=
  ∀ j : Fin G.numPlayers, (j : ℕ) < k → h j ∈ G.strategies j

/-- `S` is a strategy profile of the sequential game ([CJKU19], Section 3): the action `S i h` of
player `i` depends on the actions `A<i = (h j)_{j < i}` of its predecessors only, and it is one of
the player's own strategies, `S i h ∈ Σ_i`, at every history of strategies of the predecessors. -/
def IsSeqStrategy (G : Game) (S : SeqStrategy G) : Prop :=
  (∀ (i : Fin G.numPlayers) (h h' : G.Profile),
      (∀ j : Fin G.numPlayers, j < i → h j = h' j) → S i h = S i h') ∧
    ∀ (i : Fin G.numPlayers) (h : G.Profile), IsHistory G i h → S i h ∈ G.strategies i

/-- The profile that results when the players `j < k` have chosen `h j` and the players
`k, k + 1, ..., N - 1` then choose in this order, each by its strategy: player `j` replaces the
entry `j` by `S j p`, where `p` holds the choices made before it. Entries `j ≥ k` of `h` are
overwritten, so they do not matter. -/
def playFrom (G : Game) (S : SeqStrategy G) (k : ℕ) (h : G.Profile) : G.Profile :=
  ((List.finRange G.numPlayers).filter fun j : Fin G.numPlayers => k ≤ (j : ℕ)).foldl
    (fun p j => Function.update p j (S j p)) h

/-- The outcome of the strategy profile `S`: the actions that the players choose when all of them
play by `S`, from the root of the game tree. -/
def outcome (G : Game) (S : SeqStrategy G) : G.Profile :=
  playFrom G S 0 fun _ => ∅

/-- `S` is a subgame perfect equilibrium of the sequential game of `G` ([CJKU19], Section 3): a
strategy profile such that, for every player `i` and every history `h` of strategies of the
players `j < i`, player `i` cannot decrease its cost by switching from `S i h` to another of its
strategies `T ∈ Σ_i`, the players after `i` playing by `S`. The inequality is weak. -/
def IsSPE (G : Game) (S : SeqStrategy G) : Prop :=
  IsSeqStrategy G S ∧
    ∀ (i : Fin G.numPlayers) (h : G.Profile), IsHistory G i h →
      ∀ T ∈ G.strategies i,
        G.cost (playFrom G S i h) i ≤
          G.cost (playFrom G S ((i : ℕ) + 1) (Function.update h i T)) i

/-- `A` is the outcome of a subgame perfect equilibrium of `G`: `A ∈ SPE(G)`, as [CJKU19], equation (2),
writes it. -/
def IsSPEOutcome (G : Game) (A : G.Profile) : Prop :=
  ∃ S : SeqStrategy G, IsSPE G S ∧ outcome G S = A

/-- The game `G` has a sequential value above `r` for the sum social cost: some outcome `A` of a
subgame perfect equilibrium of `G` and some pure strategy profile `P` of `G` satisfy
`Sum(A) > r * Sum(P)`. For `r ≥ 0` this says `SPoA(G) > r` ([CJKU19], equation (2)). -/
def seqSumExceeds (G : Game) (r : ℝ) : Prop :=
  ∃ A, IsSPEOutcome G A ∧ ∃ P, G.IsProfile P ∧ r * G.sumCost P < G.sumCost A

/-- The game `G`, with `n` players, has a sequential value above `n^r * e^{g n}`: some outcome `A`
of a subgame perfect equilibrium and some pure strategy profile `P` of `G` satisfy
`Sum(A) > n^r * e^{g n} * Sum(P)`. -/
def scaledSeqExceeds (g : ℕ → ℝ) (G : Game) (r : ℝ) : Prop :=
  seqSumExceeds G ((G.numPlayers : ℝ) ^ r * Real.exp (g G.numPlayers))

/-- `g` is `o(log N)`: `g N / log N → 0` as `N → ∞`, so `e^{g N}` is `N^{o(1)}`. -/
def IsLittleOLog (g : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => g N / Real.log N) Filter.atTop (nhds 0)

/-- The class of `lower` at `N`: the games with exactly `N` players. -/
def HasPlayers (N : ℕ) (G : Game) : Prop :=
  G.numPlayers = N

/-- The published lower bound on the exponent: `1/2`. [CJKU19], Theorem 5 and the paragraph
after Corollary 1 (Section 6): with `p = x√x`, the instance `Γ_x`, `x ≥ 4` a square, has
`n = 6x^2` players and a subgame perfect equilibrium of social cost at least `x / 8 = √n / (8√6)`
times the optimum, so `W(N) ≥ √N / (8√6)` for infinitely many `N`, which is `N^{1/2} * e^{g N}`
with the constant `g N = -log (8√6)`. -/
def lowerBaseline : ℝ := 1 / 2

/-- The published upper bound on the exponent: `1`. [CJKU19], Section 6: the sequential price of
anarchy "is trivially upper bounded by the number of players, `n`", for nonnegative affine
latencies, so `W(N) ≤ N = N^1`. -/
def upperBaseline : ℝ := 1

/-- `c` is a lower bound above `lowerBaseline` ([CJKU19], Theorem 5) on the exponent of the
sequential price of anarchy: `c > 1/2`, and for some `g = o(log N)` and infinitely many `N`
(beyond every `N₀`), every `b < c` is exceeded by a valid game with `N` players: some outcome `A`
of a subgame perfect equilibrium and some profile `P` have `Sum(A) > N^b * e^{g N} * Sum(P)`.
That is, `W(N) ≥ N^c * e^{g N}` for infinitely many `N`, so
`limsup_N log W(N) / log N ≥ c`. -/
def lower (c : Rat) : Prop :=
  ∃ g : ℕ → ℝ, IsLittleOLog g ∧
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      LoopGT.RaisesLowerBoundInLimit family
        (HasPlayers N) (scaledSeqExceeds g) (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([CJKU19], Section 6, the trivial bound `n`) on
the exponent of the sequential price of anarchy: `c < 1`, and for some `g = o(log N)`, every
valid game with `n` players, every outcome `A` of a subgame perfect equilibrium and every profile
`P` satisfy `Sum(A) ≤ n^c * e^{g n} * Sum(P)`. That is, `W(N) ≤ N^c * e^{g N}` for every `N`, so
`limsup_N log W(N) / log N ≤ c`. -/
def upper (c : Rat) : Prop :=
  ∃ g : ℕ → ℝ, IsLittleOLog g ∧
    LoopGT.LowersUpperBound family (fun _ => True) (scaledSeqExceeds g) (c : ℝ)
      upperBaseline

end LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers
