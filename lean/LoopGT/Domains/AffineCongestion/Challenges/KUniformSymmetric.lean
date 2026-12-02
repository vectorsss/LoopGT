module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Challenge `k_uniform_symmetric`

The question: for symmetric congestion games in which the strategies of every player are all the
sets of exactly `k` facilities, with affine latencies `f_e(x) = a_e * x + b_e`, `a_e, b_e ≥ 0`,
what is the pure price of anarchy of the sum social cost, as a function of the number of players
`N` and of `k`, and its supremum over all `N`?

The challenge states the worst case over the whole class, `PoA_unif`: the supremum, over the valid
games `G` of the Setup that are symmetric `k`-uniform games for some `k` (`IsKUniformGame` below),
with any number of players, over the pure Nash equilibria `A` and the pure strategy profiles `P` of
`G`, of `Sum(A) / Sum(P)`, stated through `sumExceeds` of the Setup. This is the supremum over all
`N` and all `k` of the function the question asks about. It is the quantity that both published
bounds below are about: the lower bound is reached only as `N` and `k` grow together, and the upper
bound holds for every `N` and every `k`, so no published pair of bounds is specific to a fixed `N`
or a fixed `k ≥ 2`. (For `k = 1`, symmetric singleton games, the value `4/3` is known: Lücking,
Mavronicolas, Monien and Rode, TCS 2008, and Fotakis, Theory Comput. Syst. 2010, as quoted by
[JKU16], Section 1.)

## Sources

* [JKSU17] J. de Jong, W. Kern, B. Steenhuisen and M. Uetz, *The asymptotic price of anarchy for
  k-uniform congestion games*, Approximation and Online Algorithms (WAOA 2017), Lecture Notes in
  Computer Science, Springer 2018, pp. 317-328, https://doi.org/10.1007/978-3-319-89441-6_23.
  The publisher's page was not open; the authors' final version,
  https://ris.utwente.nl/ws/files/30100390/JKSU2017_final.pdf, was read in full, and the numbering
  below is that version's.
* [JKU16] J. de Jong, M. Klimm and M. Uetz, *Efficiency of equilibria in uniform matroid
  congestion games*, SAGT 2016, LNCS 9928, pp. 105-116,
  https://doi.org/10.1007/978-3-662-53354-3_9; the published chapter,
  https://ris.utwente.nl/ws/files/5288654/chp_3A10.1007_2F978-3-662-53354-3_9.pdf, was read in
  full. Theorem 1: the price of anarchy of symmetric `k`-uniform congestion games with affine cost
  functions is at most `28/13`. Theorem 2: it is at least `7 - 4√2 ≈ 1.343` for large enough `k`.
  Both are superseded by [JKSU17].

The published bounds:

* lower, `PoA_unif ≥ 1.35188…`: [JKSU17], Section 6 ("Tight lower bound construction"). For
  parameters `α, β > 1` and a free parameter `|U|`, it builds a symmetric `k`-uniform game with
  `k = α|U|` whose pure Nash equilibrium and profile `OPT` have the ratio of [JKSU17], equation
  (12), `lowerValue α β` below, "= 1.35188…" at `α ≈ 2.3`, `β ≈ 2.5`. Its supremum over `α, β`
  equals the asymptotic upper bound `1/(1 - μ)` of [JKSU17], Theorem 1 and equation (11), so the
  construction is tight as `N → ∞`.
* upper, `PoA_unif ≤ 1.4131`: [JKSU17], abstract ("Our analysis also yields an upper bound on the
  price of anarchy < 1.4131, for all instances") and Section 7 ("Performing the same analysis with
  this weaker estimate still leads to a reasonably small PoA < 1.4131 for all instances"). It is
  the best published upper bound found; the best one stated as a numbered theorem is `28/13`,
  [JKU16], Theorem 1.

A solution with the value `c` proves `lower c`, `PoA_unif ≥ c` with `c > lowerBaseline`, or
`upper c`, `PoA_unif ≤ c` with `c < 1.4131`.

## The model of [JKSU17] and [JKU16] and how it maps to the Setup

* [JKSU17], Section 2: "An instance of the affine k-uniform congestion game is given by a
  parameter k ∈ N, a complete bipartite graph G = (N ∪ R, E) and non-negative affine cost
  functions (i.e., functions of type ax + b with a, b ∈ R+) cr for each r ∈ R. … Each player i ∈ N
  has to pick a prescribed number k of resources in R." Every player may pick any `k` of all the
  resources, so its strategies are `Finset.powersetCard k Finset.univ` on the facilities
  `Fin G.numFacilities`, which is `IsKUniformGame`. The game is symmetric.
* [JKU16], Section 2, is slightly more general: "A game is called k-uniform game if for each
  player, there is a subset Ri ⊆ R such that Si = {R' ⊆ Ri : |R'| = k}", symmetric if
  `Si = Sj`. A symmetric such game has one common `R' = Ri`; the facilities outside `R'` are in no
  strategy, have load `0` in every profile and change no cost, so deleting them gives a game of
  `IsKUniformGame` with the same costs. The two classes have the same worst case. The challenge
  takes the question's literal form, all sets of exactly `k` facilities.
* The cost of a resource used by `x` players is `a x + b`, `a, b ≥ 0` (in [JKU16],
  `cr(x) = αr + βr x`), the Setup's `slope * x + intercept` and its `Valid`. The players are a
  finite nonempty set, the Setup's `numPlayers_pos`. `Valid` requires a strategy, so
  `k ≤ numFacilities` in a valid game of the class. A game with `k = 0` has the one strategy `∅`,
  every profile costs `0`, and it exceeds no value `r ≥ 0`: it is in the class and no solution can
  use it.
* A Nash equilibrium is a profile at which no player lowers its cost by switching to another of its
  strategies, with a weak inequality ([JKU16], Section 2, `πi(s) ≤ πi(s'i, s−i)`; [JKSU17],
  Section 2, "no other choice would strictly decrease her cost"), the Setup's `IsPureNash`. These
  are pure equilibria of a complete-information game. The social cost is the sum of the players'
  costs ([JKU16], `C(s) = ∑ πi(s)`; [JKSU17], `cM = ∑ CiM`), the Setup's `sumCost`. The price of
  anarchy of an instance is the largest ratio of the cost of a Nash equilibrium to the optimum, and
  of a class its supremum over the instances ([JKU16], Section 2), what `sumExceeds` states.

Why the worst-case relation is meaningful (`LoopGT.Core`): `sumExceeds G r` gets weaker as `r`
decreases on valid games, since `Sum(P) ≥ 0` there (`a_e, b_e ≥ 0`), so `r' ≤ r` gives
`r' * Sum(P) ≤ r * Sum(P)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.Challenges.KUniformSymmetric

/-- `G` is a symmetric `k`-uniform congestion game for some `k` ([JKSU17], Section 2): the
strategies of every player are all the sets of exactly `k` facilities. -/
def IsKUniformGame (G : Game) : Prop :=
  ∃ k : ℕ, ∀ i, G.strategies i = Finset.powersetCard k Finset.univ

/-- The ratio `c_NE / c_OPT` of the instances of [JKSU17], Section 6, equation (12), as a function
of the parameters `α` and `β` (`k = α|U|`, and the Nash load of every overloaded resource is `β`
times its load in `OPT`):
`(2 + 1/(α - 1) + α(1 - 1/β)) / (2/β² + 1 - 1/β + 1/(α - 1) + α(1 - 1/β))`.
The paper derives it from the costs of the instance divided by `|U|²`: Nash cost
`(α - 1) + 1/2 + α(α - 1)(1 - 1/β)/2` and `OPT` cost
`(α - 1)/β² + ((α - 1)(1 - 1/β) + 1)/2 + α(α - 1)(1 - 1/β)/2`, then multiplies both by
`2/(α - 1)`. -/
def lowerValue (α β : ℝ) : ℝ :=
  (2 + 1 / (α - 1) + α * (1 - 1 / β)) /
    (2 / β ^ 2 + 1 - 1 / β + 1 / (α - 1) + α * (1 - 1 / β))

/-- The published lower bound, `1.35188…`: the supremum of `lowerValue α β` over `α, β > 1`.
[JKSU17], Section 6: "We construct examples with PoA = 1.35188 . . . as suggested by the analysis in
Sections 4 and 5", with the ratio of equation (12) "= 1.35188 . . ." at `α ≈ 2.3`, `β ≈ 2.5`.
The instance exists whenever `α|U|`, `(α - 1)|U|`, `|U|/β`, `(α - 1)|U|/β` and
`(α - 1)(1 - 1/β)|U|` are integers, so for all rational `α, β > 1` and suitable `|U|`, and it is a
pure Nash equilibrium against every deviation, with the ratio exactly
`lowerValue α β`; `lowerValue` is continuous on `α, β > 1`, so the supremum over rational
parameters is this one. The paper gives the value only to five decimals, as the maximum over
`α, β` ("according to WolframAlpha"); the exact value is this supremum, about `1.3518848`, which is
attained near `α ≈ 2.2899`, `β ≈ 2.5062` and equals `1/(1 - μ)` with `μ = 0.260292…` of
[JKSU17], equation (11). The set is bounded above, by `4` for example: the numerator exceeds the
denominator by `1 + 1/β - 2/β² < 2`, and the denominator is at least `2/β² + 1 - 1/β ≥ 7/8`,
so `lowerValue α β < 1 + 2 / (7/8) < 4`. -/
def lowerBaseline : ℝ :=
  ⨆ p : {p : ℝ × ℝ // 1 < p.1 ∧ 1 < p.2}, lowerValue p.1.1 p.1.2

/-- The published upper bound, `1.4131`. [JKSU17], abstract: "Our analysis also yields an upper
bound on the price of anarchy < 1.4131, for all instances"; Section 7: "Performing the same
analysis with this weaker estimate still leads to a reasonably small PoA < 1.4131 for all
instances." The bound holds for every number of players and every `k`. -/
def upperBaseline : ℝ := 14131 / 10000

/-- `c` is a lower bound above `lowerBaseline` ([JKSU17], Section 6) on `PoA_unif`:
`c > lowerBaseline`, and for every `b < c` some valid symmetric `k`-uniform game, for some `k`
and some number of players, has a pure Nash equilibrium `A` and a profile `P` with
`Sum(A) > b * Sum(P)`. That is, `PoA_unif ≥ c`. The limit form admits a bound that a sequence of
instances approaches, as `lowerBaseline` itself is approached. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBoundInLimit family IsKUniformGame sumExceeds (c : ℝ) lowerBaseline

/-- `c` is an upper bound below `upperBaseline` ([JKSU17], abstract and Section 7) on `PoA_unif`:
`c < 1.4131`, and every valid symmetric `k`-uniform game, with any `k` and any number of players,
every pure Nash equilibrium `A` and every profile `P` of it satisfy `Sum(A) ≤ c * Sum(P)`. That
is, `PoA_unif ≤ c`. A valid game of the class exists, for example the instances of [JKSU17],
Section 6, so this is not vacuous. -/
def upper (c : Rat) : Prop :=
  LoopGT.LowersUpperBound family IsKUniformGame sumExceeds (c : ℝ) upperBaseline

end LoopGT.AffineCongestion.Challenges.KUniformSymmetric
