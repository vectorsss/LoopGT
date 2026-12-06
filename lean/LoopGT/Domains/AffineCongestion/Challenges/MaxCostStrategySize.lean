module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `max_cost_strategy_size`

The question ([CK05], Section 1.2): "An interesting open question is how the price of anarchy
goes from Θ(log N / log log N) to Θ(√N) as a function of the number of facilities in each
strategy." For the valid games of the Setup with `N` players whose strategies all have at most
`s` facilities, what is the pure price of anarchy of the maximum social cost, `PoA(N, s)`?

Here `PoA(N, s)` is the supremum, over the valid games `G` with `N` players in which every
strategy of every player, `S ∈ Σ_i`, has `|S| ≤ s`, over the pure Nash equilibria `A` and the
pure strategy profiles `P` of `G`, of `Max(A) / Max(P)`, stated through `maxExceeds` of the
Setup. It is nondecreasing in `s`, since the class grows with `s`.

A solution carries one rational value, so the challenge asks for one number that the published
bounds leave open: the polynomial exponent of `PoA(N, s)` in `N` when the size `s` of the
strategies is bounded, that is, does not grow with `N`. For each `s` let
`γ(s) = limsup_{N → ∞} log PoA(N, s) / log N`, and let `γ* = sup_s γ(s)`.

* `lower c` says that `c > 0` and that for some fixed `s`, `PoA(N, s) ≥ N^c * e^{g N}` for every
  `N ≥ 1`, with an error `g N = o(log N)` chosen by the solution; that is, for some fixed `s`,
  `liminf_N log PoA(N, s) / log N ≥ c`: the price of anarchy grows polynomially, with exponent at
  least `c`, already at bounded strategy size.
* `upper c` says that `c < 1/2` and that for every `s`, `PoA(N, s) ≤ N^c * e^{g N}` for every
  `N`, with an error `g N = o(log N)` that may depend on `s`; that is, `γ(s) ≤ c` for every `s`.

If `lim_N log PoA(N, s) / log N` exists for every `s` and the supremum `γ*` is attained, both
`lower c` and `upper c` hold exactly when `γ* = c`. `upper 0` is the statement that
`PoA(N, s) = N^{o(1)}` for every fixed `s`, as for singleton strategies; `lower c` for any
`c > 0` is the statement that bounded strategies already give a polynomial price of anarchy.

Published bounds:

* lower, exponent `0`: for singleton strategies (`s = 1`), `PoA(N, 1) = Ω(log N / log log N)`,
  which is `N^{o(1)}`. M. Gairing, T. Lücking, M. Mavronicolas and B. Monien, *The price of
  anarchy for restricted parallel links*, Parallel Processing Letters 16(1), 2006, pp. 117-131,
  https://doi.org/10.1142/S0129626406002514, Theorem 3.1 (Lemma 5.1 of their STOC 2004 paper,
  reference [10] of [CK05]), for identical users on identical links, which are the games of the
  Setup with singleton strategies, `a_e = 1` and `b_e = 0`. No published construction with
  strategies of bounded size has a price of anarchy that grows polynomially in `N`: the `Ω(√N)`
  construction of [CK05], Theorem 6, gives player 1 a strategy of `k` facilities for `N = k^2 -
  k + 1` players, so its strategies have size `k ≈ √N`, which grows with `N`, and at a fixed size
  `s` it gives only the constant ratio `s`.
* upper, exponent `1/2`: `PoA(N, s) ≤ 1 + √(5N/2)` for every `s`, which is `N^{1/2 + o(1)}`.
  G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600 (cited as [CK05]), Theorem 5 and
  the last line of its proof (Theorem 4 of the authors' version,
  https://cgi.di.uoa.gr/~gchristo/p67-christodoulou.pdf). No published upper bound depends on
  `s`. For `s = 1` and `b_e = 0`, Gairing et al., Theorem 4.2 (identical users on related links,
  latency `k / c_e`), give `O(log N / log log N)`, exponent `0`; that result does not cover the
  intercepts `b_e > 0` of the Setup, so it is not a baseline here.

The challenge does not ask for the dependence of `γ(s)` on `s`, nor for the regime in which `s`
grows with `N`, where [CK05], Theorem 6, gives `PoA(N, s) ≥ k` whenever `s ≥ k` and
`N ≥ k^2 - k + 1`.

Why the worst-case relation is meaningful (`LoopGT.Core`): `scaledMaxExceeds g G r` gets weaker
as `r` decreases on valid games. A valid game has `n ≥ 1` players, so `r ↦ n^r` is nondecreasing
and the threshold `n^r * e^{g n}` is nondecreasing in `r` (`e^{g n} > 0`); and `maxExceeds G t`
gets weaker as `t` decreases, since `Max(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `t' ≤ t` gives
`t' * Max(P) ≤ t * Max(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.MaxCostStrategySize

/-- Every pure strategy of every player of `G` has at most `s` facilities:
`|S| ≤ s` for every `i ∈ N` and every `S ∈ Σ_i`. -/
def StrategySizeAtMost (s : ℕ) (G : Game) : Prop :=
  ∀ i, ∀ S ∈ G.strategies i, S.card ≤ s

/-- The class of `lower` at the size `s` and the number of players `N`: `G` has exactly `N`
players and every pure strategy of every player of `G` has at most `s` facilities. -/
def SizeClass (s N : ℕ) (G : Game) : Prop :=
  StrategySizeAtMost s G ∧ G.numPlayers = N

/-- The published lower bound on the exponent: `0`. Gairing, Lücking, Mavronicolas and Monien,
*The price of anarchy for restricted parallel links*, Parallel Processing Letters 16(1), 2006,
Theorem 3.1 (STOC 2004, Lemma 5.1, cited in [CK05], Section 1.2): with singleton strategies
and identity latencies (identical users on identical links) the price of anarchy exceeds
`Γ^{-1}(m) - 2 = Ω(log m / log log m)`, `m` the number of links; the construction has
`N ≤ 2m` users, so this is `Ω(log N / log log N)`, which is `N^{o(1)}`: exponent `0`. No published
lower bound at a bounded strategy size grows polynomially in `N`. -/
def lowerBaseline : ℝ := 0

/-- The published upper bound on the exponent: `1/2`. [CK05], Theorem 5 (Theorem 4 of the
authors' version): `Max(A) ≤ (1 + √(5N/2)) * Max(P)` for every pure Nash equilibrium `A` and every
profile `P` of a game with `N` players, whatever the size of its strategies, so
`PoA(N, s) ≤ N^{1/2 + o(1)}` for every `s`. -/
def upperBaseline : ℝ := 1 / 2

/-- The game `G`, with `n` players, has a value above `n^r * e^{g n}` for the maximum social
cost: some pure Nash equilibrium `A` and some pure strategy profile `P` of `G` satisfy
`Max(A) > n^r * e^{g n} * Max(P)`. -/
def scaledMaxExceeds (g : ℕ → ℝ) (G : Game) (r : ℝ) : Prop :=
  maxExceeds G ((G.numPlayers : ℝ) ^ r * Real.exp (g G.numPlayers))

/-- `g` is `o(log N)`: `g N / log N → 0` as `N → ∞`, so `e^{g N}` is `N^{o(1)}`. -/
def IsLittleOLog (g : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => g N / Real.log N) Filter.atTop (nhds 0)

/-- `c` is a lower bound above `lowerBaseline` (Gairing et al., Theorem 3.1) on the exponent of
the price of anarchy at bounded strategy size: `c > 0`, and for some fixed size `s` and some
`g = o(log N)`, for every number of players `N ≥ 1` and every `b < c`, some valid game with `N`
players whose strategies have at most `s` facilities has a pure Nash equilibrium `A` and a
profile `P` with `Max(A) > N^b * e^{g N} * Max(P)`. That is, `PoA(N, s) ≥ N^c * e^{g N}` for every
`N ≥ 1`, so `liminf_N log PoA(N, s) / log N ≥ c`. -/
def lower (c : Rat) : Prop :=
  ∃ s : ℕ, ∃ g : ℕ → ℝ, IsLittleOLog g ∧
    ∀ N : ℕ, 1 ≤ N →
      LoopGT.RaisesLowerBoundInLimit family
        (SizeClass s N) (scaledMaxExceeds g) (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([CK05], Theorem 5) on the exponent of the price
of anarchy at bounded strategy size: `c < 1/2`, and for every size `s` some `g = o(log N)`
satisfies, for every valid game with `n` players whose strategies have at most `s` facilities,
every pure Nash equilibrium `A` and every profile `P`, that `Max(A) ≤ n^c * e^{g n} * Max(P)`. That
is, `PoA(N, s) ≤ N^c * e^{g N}` for every `N`, so `limsup_N log PoA(N, s) / log N ≤ c` for every
`s`. For every `s`, a valid game with one player whose only strategy is a single facility
satisfies the condition when `s ≥ 1`, and one whose only strategy is `∅` when `s = 0`, so this is
not vacuous. -/
def upper (c : Rat) : Prop :=
  ∀ s : ℕ, ∃ g : ℕ → ℝ, IsLittleOLog g ∧
    LoopGT.LowersUpperBound family (StrategySizeAtMost s) (scaledMaxExceeds g) (c : ℝ)
      upperBaseline

end LoopGT.AffineCongestion.Challenges.MaxCostStrategySize
