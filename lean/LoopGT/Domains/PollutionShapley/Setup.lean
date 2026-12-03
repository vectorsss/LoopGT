module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `pollution_shapley`: Setup

Definitions only: the differential game of pollution reduction of Section 5 of

  L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7 (cited below as [PZ03]),

with the cooperative game that its Sections 3 and 5 build on it: the characteristic function,
the Shapley value, the imputation distribution procedures (IDP) and their time consistency.

Scope. [PZ03], Section 2, states the model with general convex costs `C_i(e_i)` and `D_i(S)`;
Section 3 runs the algorithm on that model; Section 5 fixes the functional forms
`C_i(e_i) = γ/2 (e_i - ē_i)^2` with `0 ≤ e_i ≤ ē_i`, and `D_i(S) = π S`, with the same `γ`
and `π` for every player and a player-specific `ē_i`. This Setup formalises the model of
Section 5 for any number `n ≥ 1` of players. The general model of Section 2 is not part of the
domain.

The model ([PZ03], (1) and Section 2): player `i` emits `e_i(τ)` at time `τ`; the pollution
stock `S` obeys `Ṡ(τ) = Σ_{j ∈ I} e_j(τ) - δ S(τ)`; player `i` bears the discounted cost
`∫ e^{-ρ(τ-t)} (C_i(e_i(τ)) + D_i(S(τ))) dτ` from the start `t` of a subgame `Γ(S, t)` on.

Solution concepts, as in [PZ03], Section 3:

* a coalition `K` minimises the sum of its members' costs (Steps 1 and 3), while the players
  outside `K` play their Nash emissions;
* the noncooperative benchmark is a feedback Nash equilibrium (Step 2), complete information,
  stationary strategies; this Setup takes the stationary strategies that are constant in the
  stock, the class in which [PZ03], Section 5.2, finds its equilibrium (`IsConstantFNE`);
* the cooperative solution is the Shapley value of the characteristic function (Steps 4, 5),
  allocated over time by an IDP (Definitions 1 and 2, Step 6).

Admissible emissions are open-loop: measurable paths with `0 ≤ e_i(τ) ≤ ē_i`. The stock is
the solution of (1) by variation of constants. For an emission path that is only measurable it
is the absolutely continuous solution of (1) (Carathéodory); for a continuous one it is the
classical solution.

Degenerate instances that the standing assumptions `Game.Valid` exclude, because the model of
[PZ03] does not have them (`domains/pollution_shapley/setup_review.md`):

* no players: the players are `i = 1, ..., n` ([PZ03], Section 2);
* a player without strategies: the emission set `[0, ē_i]` of [PZ03], Section 5, is empty
  when `ē_i < 0`;
* a nonpositive discount rate `ρ`, absorption rate `δ`, cost coefficient `γ` or marginal damage
  `π`, and a negative initial stock `S^0` (see `Game.Valid`).

DRAFT until the review in `domains/pollution_shapley/setup_review.md` is complete. After the
review this file is sealed or listed in `FROZEN`.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open MeasureTheory

/-- An instance of the model of [PZ03], Section 5. The players are `Fin numPlayers` (the source's
`I = {1, ..., n}`, indexed from `0` here). -/
structure Game where
  /-- The number of players `n = |I|`. -/
  numPlayers : ℕ
  /-- The common social discount rate `ρ` ([PZ03], Section 2). -/
  discountRate : ℝ
  /-- The natural rate of pollution absorption `δ` ([PZ03], (1)). -/
  absorptionRate : ℝ
  /-- The coefficient `γ` of the emission reduction cost `C_i(e_i) = γ/2 (e_i - ē_i)^2`, the same
  for every player ([PZ03], Section 5). -/
  costCoeff : ℝ
  /-- The marginal damage `π` of the damage cost `D_i(S) = π S`, the same for every player
  ([PZ03], Section 5). -/
  damageCoeff : ℝ
  /-- The maximal emission `ē_i` of player `i`: emissions satisfy `0 ≤ e_i ≤ ē_i`
  ([PZ03], Section 5). -/
  maxEmission : Fin numPlayers → ℝ
  /-- The initial stock of pollution `S^0 = S(0)` ([PZ03], (1)). -/
  initialStock : ℝ

namespace Game

/-- The standing assumptions of [PZ03], Sections 2 and 5. -/
structure Valid (G : Game) : Prop where
  /-- At least one player: `I = {1, ..., n}` with `n ≥ 1`. -/
  numPlayers_pos : 0 < G.numPlayers
  /-- `ρ > 0`: a discount rate over an infinite horizon; (6), (10), (12) and (14) divide by
  `ρ`. -/
  discountRate_pos : 0 < G.discountRate
  /-- `δ > 0`: a natural rate of absorption; (8) divides by `δ`. -/
  absorptionRate_pos : 0 < G.absorptionRate
  /-- `γ > 0` ([PZ03], Section 5: "`γ_i > 0`"). -/
  costCoeff_pos : 0 < G.costCoeff
  /-- `π > 0` ([PZ03], Section 5: "`π > 0`"). -/
  damageCoeff_pos : 0 < G.damageCoeff
  /-- `ē_i ≥ 0`, so that the emission set `[0, ē_i]` of player `i` is not empty. -/
  maxEmission_nonneg : ∀ i, 0 ≤ G.maxEmission i
  /-- `S^0 ≥ 0`: a stock of accumulated pollution. -/
  initialStock_nonneg : 0 ≤ G.initialStock

/-- A profile of emission paths: `e i τ` is the emission `e_i(τ)` of player `i` at time `τ`. -/
abbrev Emissions (G : Game) : Type := Fin G.numPlayers → ℝ → ℝ

/-- The profile in which every player `i` emits the constant `c i` at all times. -/
def constEmissions (G : Game) (c : Fin G.numPlayers → ℝ) : G.Emissions :=
  fun i _ => c i

/-- An admissible profile: every emission path is measurable and satisfies `0 ≤ e_i(τ) ≤ ē_i` at
all times ([PZ03], Section 5). -/
def Admissible (G : Game) (e : G.Emissions) : Prop :=
  ∀ i, Measurable (e i) ∧ ∀ τ, 0 ≤ e i τ ∧ e i τ ≤ G.maxEmission i

/-- The emission reduction cost `C_i(x) = γ/2 (x - ē_i)^2` of player `i` ([PZ03], Section 5). -/
noncomputable def emissionCost (G : Game) (i : Fin G.numPlayers) (x : ℝ) : ℝ :=
  G.costCoeff / 2 * (x - G.maxEmission i) ^ 2

/-- The damage cost `D_i(S) = π S` ([PZ03], Section 5), the same for every player. -/
noncomputable def damageCost (G : Game) (S : ℝ) : ℝ :=
  G.damageCoeff * S

/-- The stock at time `τ ≥ t` under the profile `e`, from the stock `S` at time `t`: the solution
of `Ṡ = Σ_{j ∈ I} e_j - δ S`, `S(t) = S` ([PZ03], (1)), by variation of constants:
`S(τ) = e^{-δ(τ-t)} S + ∫_t^τ e^{-δ(τ-s)} Σ_j e_j(s) ds`. -/
noncomputable def stock (G : Game) (e : G.Emissions) (S t τ : ℝ) : ℝ :=
  Real.exp (-(G.absorptionRate * (τ - t))) * S +
    ∫ s in t..τ, Real.exp (-(G.absorptionRate * (τ - s))) * ∑ j, e j s

/-- The total cost of the players in `K` in the subgame `Γ(S, t)` under the profile `e`, valued at
time `t`: `Σ_{i ∈ K} ∫_t^∞ e^{-ρ(τ-t)} (C_i(e_i(τ)) + D_i(S(τ))) dτ` ([PZ03], Section 3, Steps 1
and 3). For an admissible profile of a valid game the integrand is integrable on `(t, ∞)`. -/
noncomputable def coalitionCost (G : Game) (K : Finset (Fin G.numPlayers)) (e : G.Emissions)
    (S t : ℝ) : ℝ :=
  ∫ τ in Set.Ioi t, Real.exp (-(G.discountRate * (τ - t))) *
    ∑ i ∈ K, (G.emissionCost i (e i τ) + G.damageCost (G.stock e S t τ))

/-- The cost `W_i` of player `i` alone in `Γ(S, t)` under `e`: `coalitionCost` of `{i}`. -/
noncomputable def playerCost (G : Game) (i : Fin G.numPlayers) (e : G.Emissions) (S t : ℝ) : ℝ :=
  G.coalitionCost {i} e S t

/-- `e` is admissible and the players outside `K` emit the constants `eN` at all times ([PZ03],
Section 3, Step 3: "`e_j = e_j^N` for `j ∈ I \ K`"). -/
def FixesOutside (G : Game) (K : Finset (Fin G.numPlayers)) (eN : Fin G.numPlayers → ℝ)
    (e : G.Emissions) : Prop :=
  G.Admissible e ∧ ∀ j ∉ K, ∀ τ, e j τ = eN j

/-- `eN` is a feedback Nash equilibrium of [PZ03], Section 3, Step 2, in stationary strategies
that are constant in the stock: every player `i` emits `eN i` in every state; `eN i ∈ [0, ē_i]`;
and in every subgame `Γ(S, t)` with `S ≥ 0` and `t ≥ 0`, no admissible emission path of player
`i` lowers its cost `W_i` while the others emit `eN`.

Since the others' strategies do not depend on the stock, a deviation to any feedback strategy
produces an admissible open-loop path along its trajectory, so deviations by open-loop paths are
all the deviations. -/
def IsConstantFNE (G : Game) (eN : Fin G.numPlayers → ℝ) : Prop :=
  G.Admissible (G.constEmissions eN) ∧
    ∀ i S t, 0 ≤ S → 0 ≤ t → ∀ e, G.FixesOutside {i} eN e →
      G.playerCost i (G.constEmissions eN) S t ≤ G.playerCost i e S t

/-- `F(K, S, t)`: the minimal total cost of the coalition `K` in `Γ(S, t)` when the players
outside `K` emit their Nash emissions `eN` ([PZ03], Section 3, Steps 1 and 3; Step 1 is
`K = I`). The infimum is over the admissible emission paths of the members of `K`. For the empty
coalition it is `0`, the cost of no player. -/
noncomputable def coalitionValue (G : Game) (K : Finset (Fin G.numPlayers))
    (eN : Fin G.numPlayers → ℝ) (S t : ℝ) : ℝ :=
  sInf {c | ∃ e, G.FixesOutside K eN e ∧ c = G.coalitionCost K e S t}

/-- `e` attains the minimal cost of the coalition `K` in `Γ(S, t)` when the players outside `K`
emit `eN`: the optimal emissions `e^K` of [PZ03], Section 3, Steps 1 and 3. -/
def IsCoalitionOptimal (G : Game) (K : Finset (Fin G.numPlayers)) (eN : Fin G.numPlayers → ℝ)
    (e : G.Emissions) (S t : ℝ) : Prop :=
  G.FixesOutside K eN e ∧
    ∀ e', G.FixesOutside K eN e' → G.coalitionCost K e S t ≤ G.coalitionCost K e' S t

/-- `e` is an optimal emission profile of the grand coalition `I` in `Γ(S, t)` ([PZ03], Section 3,
Step 1): no player is outside `I`, so no emission is fixed. -/
def IsCooperativeOptimal (G : Game) (e : G.Emissions) (S t : ℝ) : Prop :=
  G.Admissible e ∧ ∀ e', G.Admissible e' →
    G.coalitionCost Finset.univ e S t ≤ G.coalitionCost Finset.univ e' S t

/-- `F_i(S, t)`: the cost-to-go of player `i` in `Γ(S, t)` at the Nash equilibrium `eN`
([PZ03], Section 3, Step 2). -/
noncomputable def nashCost (G : Game) (eN : Fin G.numPlayers → ℝ) (i : Fin G.numPlayers)
    (S t : ℝ) : ℝ :=
  G.playerCost i (G.constEmissions eN) S t

/-- The characteristic function `v(K, S, t)` of [PZ03], Section 3, Step 4, built on the Nash
equilibrium `eN`: `v({i}, S, t) = F_i(S, t)` for a single player, and `v(K, S, t) = F(K, S, t)`
for every other coalition, the empty one included (where it is `0`). -/
noncomputable def charFun (G : Game) (eN : Fin G.numPlayers → ℝ) (K : Finset (Fin G.numPlayers))
    (S t : ℝ) : ℝ :=
  if h : ∃ i, K = {i} then G.nashCost eN h.choose S t else G.coalitionValue K eN S t

/-- The Shapley value `φ_i(v, S, t)` of player `i` in `Γ(S, t)` ([PZ03], Section 3, Step 5):
`Σ_{K ∋ i} (n - k)! (k - 1)! / n! · [v(K, S, t) - v(K \ {i}, S, t)]`, `k = |K|`. -/
noncomputable def shapley (G : Game) (eN : Fin G.numPlayers → ℝ) (i : Fin G.numPlayers)
    (S t : ℝ) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
    ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
        (G.numPlayers.factorial : ℝ) *
      (G.charFun eN K S t - G.charFun eN (K.erase i) S t)

/-- The cooperative stock `S^I(t)` ([PZ03], Section 3 and (8)): the stock at time `t` under the
emission profile `eI` from `S(0) = S^0`. It is the cooperative trajectory when `eI` is an optimal
profile of the grand coalition in `Γ(S^0, 0)` (`IsCooperativeOptimal`). -/
noncomputable def coopStock (G : Game) (eI : G.Emissions) (t : ℝ) : ℝ :=
  G.stock eI G.initialStock 0 t

/-- The IDP of [PZ03], (4): `β_i(t) = ρ φ_i(v, S^I, t) - d/dt φ_i(v, S^I, t)`, where `S^I` is
the stock under `eI` from `S^0` and the Shapley value is that of the characteristic function on
the Nash equilibrium `eN`. The derivative is taken within `[0, ∞)`, the time domain of the
game, so that it is the right derivative at `t = 0`. -/
noncomputable def idp (G : Game) (eN : Fin G.numPlayers → ℝ) (eI : G.Emissions)
    (i : Fin G.numPlayers) (t : ℝ) : ℝ :=
  G.discountRate * G.shapley eN i (G.coopStock eI t) t -
    derivWithin (fun τ => G.shapley eN i (G.coopStock eI τ) τ) (Set.Ici 0) t

/-- `β` is an imputation distribution procedure, [PZ03], Definition 1, (2): for every player `i`,
`φ_i(v, S^0, 0) = ∫_0^∞ e^{-ρt} β_i(t) dt`, the integral taken as a Lebesgue integral of an
integrable function. -/
def IsIDP (G : Game) (eN : Fin G.numPlayers → ℝ) (β : Fin G.numPlayers → ℝ → ℝ) : Prop :=
  ∀ i, IntegrableOn (fun t => Real.exp (-(G.discountRate * t)) * β i t) (Set.Ioi 0) ∧
    G.shapley eN i G.initialStock 0 =
      ∫ t in Set.Ioi 0, Real.exp (-(G.discountRate * t)) * β i t

/-- `β` is a time-consistent IDP along the cooperative stock under `eI`, [PZ03], Definition 2,
(3): it is an IDP, and for every player `i` and every `t ≥ 0`,
`φ_i(v, S^0, 0) = ∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} φ_i(v, S^I(t), t)`. -/
def IsTimeConsistentIDP (G : Game) (eN : Fin G.numPlayers → ℝ) (eI : G.Emissions)
    (β : Fin G.numPlayers → ℝ → ℝ) : Prop :=
  G.IsIDP eN β ∧
    ∀ i, ∀ t, 0 ≤ t →
      IntervalIntegrable (fun τ => Real.exp (-(G.discountRate * τ)) * β i τ) volume 0 t ∧
        G.shapley eN i G.initialStock 0 =
          (∫ τ in (0 : ℝ)..t, Real.exp (-(G.discountRate * τ)) * β i τ) +
            Real.exp (-(G.discountRate * t)) * G.shapley eN i (G.coopStock eI t) t

/-- The cooperative game `Γ(S, t)` is convex, [PZ03], Proposition 2, (18): its characteristic
function satisfies `v(K) + v(M) ≥ v(K ∪ M) + v(K ∩ M)` for all `K, M ⊆ I` (the inequality for
costs, "strongly subadditive"). -/
def IsConvexGame (G : Game) (eN : Fin G.numPlayers → ℝ) (S t : ℝ) : Prop :=
  ∀ K M : Finset (Fin G.numPlayers),
    G.charFun eN (K ∪ M) S t + G.charFun eN (K ∩ M) S t ≤ G.charFun eN K S t + G.charFun eN M S t

/-- Every coalition's optimal emissions are interior: `ē_i ≥ n π / (γ (ρ + δ))` for every player
`i`, so that the grand coalition's emission (7), `ē_i - n π / (γ (ρ + δ))`, is nonnegative, and
so are the emissions (11) and (13) of the smaller coalitions. [PZ03] imposes `0 ≤ e_i ≤ ē_i`
(Section 5) and computes (6) to (15) from first-order conditions without it, so the closed forms
are stated under this condition. It is not a standing assumption of the source. -/
def InteriorEmissions (G : Game) : Prop :=
  ∀ i, (G.numPlayers : ℝ) * G.damageCoeff / (G.costCoeff * (G.discountRate + G.absorptionRate)) ≤
    G.maxEmission i

end Game

/-- The domain as a `Family`: the games of [PZ03], Section 5, under the standing assumptions
`Game.Valid`. -/
def family : LoopGT.Family where
  Inst := Game
  valid := Game.Valid

end LoopGT.PollutionShapley
