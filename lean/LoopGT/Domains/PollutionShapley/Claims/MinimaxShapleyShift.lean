module

public import LoopGT.Domains.PollutionShapley.Setup
public import LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction

/-!
# Claim `minimax_shapley_shift`

In every valid game of the Setup, the Shapley value built on the characteristic function of
von Neumann and Morgenstern, in which the players outside a coalition choose the admissible
emissions that maximise its cost, differs from the Shapley value of [PZ03], built on the constant
feedback Nash equilibrium, by a constant that depends on neither the stock nor the time:

  `φ^M_i(S, t) - φ_i(S, t) = π / (2 ρ (ρ + δ)) · (Σ_j m_j - n m_i)`,
  `m_j = min(ē_j, π / (γ (ρ + δ)))`,

where `m_j` is player `j`'s abatement at the Nash equilibrium, `ē_j - e_j^N`. So the IDPs built on
the two Shapley values along any stock path differ by `ρ` times that constant, and the two Shapley
values coincide for every player in every subgame if and only if every `ē_i ≥ π / (γ (ρ + δ))`
or all `ē_i` are equal. A player whose Nash abatement is below the average bears more under the
von Neumann-Morgenstern characteristic function, one whose abatement is above it bears less.

Baseline. [PZ03], Section 4.2, sets the von Neumann-Morgenstern characteristic function aside and
computes nothing with it. The challenge `minimax_characteristic_function`, whose definitions this
file imports, asks whether that cooperative game is convex and leaves out how its Shapley value and
IDP compare with those of [PZ03]; this claim answers that part. In a different pollution game
(stock `ẋ = Σ u_i`, finite horizon, no discounting, interior controls), E. Gromova, E. Marova and
D. Gromov, Journal of Dynamics and Games 7(2) (2020) 105-122,
https://doi.org/10.3934/jdg.2020007, Proposition 4.4, find that the two Shapley values are equal.

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7.

Definitions and the statement only. The proof is `minimaxShapleyShift` in
`MinimaxShapleyShift/Proof.lean`, which this file never imports. Besides the Setup it imports the
sealed challenge `minimax_characteristic_function`, for `minimaxCharFun`, so that the
characteristic function of von Neumann and Morgenstern is the reviewed one and is not defined
again.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.MinimaxShapleyShift

open LoopGT.PollutionShapley
open LoopGT.PollutionShapley.Challenges.MinimaxCharacteristicFunction

/-- The Shapley value of player `i` in `Γ(S, t)` built on the characteristic function of von
Neumann and Morgenstern (`minimaxCharFun`): the formula of `Game.shapley`, with `minimaxCharFun`
in place of `Game.charFun`. -/
def minimaxShapley (G : Game) (i : Fin G.numPlayers) (S t : ℝ) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Finset (Fin G.numPlayers))).filter (fun K => i ∈ K),
    ((G.numPlayers - K.card).factorial * (K.card - 1).factorial : ℝ) /
        (G.numPlayers.factorial : ℝ) *
      (minimaxCharFun G K S t - minimaxCharFun G (K.erase i) S t)

/-- The IDP of [PZ03], (4), built on `minimaxShapley` along the stock under `eI` from `S^0`: the
formula of `Game.idp`, with `minimaxShapley` in place of `Game.shapley`. -/
def minimaxIdp (G : Game) (eI : G.Emissions) (i : Fin G.numPlayers) (t : ℝ) : ℝ :=
  G.discountRate * minimaxShapley G i (G.coopStock eI t) t -
    derivWithin (fun τ => minimaxShapley G i (G.coopStock eI τ) τ) (Set.Ici 0) t

/-- The threshold `π / (γ (ρ + δ))`: a player emits `ē_i` minus it at the constant feedback Nash
equilibrium, if that is nonnegative, and `0` otherwise. -/
def nashThreshold (G : Game) : ℝ :=
  G.damageCoeff / (G.costCoeff * (G.discountRate + G.absorptionRate))

/-- `m_j = min(ē_j, π / (γ (ρ + δ)))`, the abatement `ē_j - e_j^N` of player `j` at the constant
feedback Nash equilibrium. -/
def nashAbatement (G : Game) (j : Fin G.numPlayers) : ℝ :=
  min (G.maxEmission j) (nashThreshold G)

/-- The shift `π / (2 ρ (ρ + δ)) · (Σ_j m_j - n m_i)` of player `i`. -/
def shapleyShift (G : Game) (i : Fin G.numPlayers) : ℝ :=
  G.damageCoeff / (2 * G.discountRate * (G.discountRate + G.absorptionRate)) *
    ((∑ j, nashAbatement G j) - (G.numPlayers : ℝ) * nashAbatement G i)

/-- The claim. Some valid game has a player whose shift is not zero (so some game is valid, the
second conjunct, which keeps the `Holds` part from being vacuous); and every valid game has a
constant feedback Nash equilibrium `eN`, and for every such `eN`:

* for every player `i` and all `S`, `t`, `φ^M_i(S, t) = φ_i(S, t) + shift_i`, where `φ` is the
  Shapley value of [PZ03] on `eN` (`Game.shapley`) and `φ^M` that on the characteristic function
  of von Neumann and Morgenstern (`minimaxShapley`);
* for every emission profile `eI`, every player `i` and every `t`, the IDPs along the stock under
  `eI` satisfy `β^M_i(t) = β_i(t) + ρ · shift_i`;
* the two Shapley values agree for every player and all `S`, `t` if and only if
  `ē_i ≥ π / (γ (ρ + δ))` for every player `i`, or `ē_i = ē_j` for all players `i`, `j`. -/
def Stmt_minimaxShapleyShift : Prop :=
  LoopGT.Witness family (fun G => ∃ i, shapleyShift G i ≠ 0) ∧
    LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN →
          (∀ i S t, minimaxShapley G i S t = G.shapley eN i S t + shapleyShift G i) ∧
          (∀ (eI : G.Emissions) i t,
            minimaxIdp G eI i t = G.idp eN eI i t + G.discountRate * shapleyShift G i) ∧
          ((∀ i S t, minimaxShapley G i S t = G.shapley eN i S t) ↔
            ((∀ i, nashThreshold G ≤ G.maxEmission i) ∨
              ∀ i j, G.maxEmission i = G.maxEmission j)))

end LoopGT.PollutionShapley.MinimaxShapleyShift
