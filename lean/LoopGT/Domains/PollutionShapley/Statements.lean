module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Domain `pollution_shapley`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof against these
definitions. New statements enter this file only after Reviewer approval and a human sign-off.
Sealed or listed in `FROZEN` after the Setup review.

The calibration targets are the results of [PZ03] (L. Petrosjan and G. Zaccour, *Time-consistent
Shapley value allocation of pollution cost reduction*, J. Econ. Dyn. Control 27 (2003) 381-398,
https://doi.org/10.1016/S0165-1889(01)00053-7): the closed forms (6) to (8) and (10) to (15) of
its Section 5, Proposition 1 (Section 3) for the model of Section 5, and Proposition 2.

Notation in the docstrings: `ρ = discountRate`, `δ = absorptionRate`, `γ = costCoeff`,
`π = damageCoeff`, `n = numPlayers`, `ē_i = maxEmission i`, `S^0 = initialStock`, and
`Σ ē = Σ_{i ∈ I} ē_i`.

[PZ03] computes (6) to (15) from first-order conditions and does not use its constraint
`0 ≤ e_i ≤ ē_i`. The closed forms hold when every optimal emission they give is in `[0, ē_i]`,
that is under `Game.InteriorEmissions` (`ē_i ≥ n π / (γ (ρ + δ))`), and they are stated under it
(`domains/pollution_shapley/setup_review.md`, "Open choices"). Proposition 1 is stated without
it, as in the source.

Every statement through `Holds` states `Witness` beside it for the same condition (`AGENTS.md`,
rule 2). A statement about every Nash equilibrium `eN`, or every optimal cooperative profile
`eI`, also states that one exists, so that it is not vacuous.
-/

@[expose] public section

namespace LoopGT.PollutionShapley

open Game

/-- Non-emptiness: some game satisfies the standing assumptions, so results about the family are
not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- Calibration, [PZ03], (6) and (7) (Section 5.1, Step 1): in every subgame `Γ(S, t)`, the
grand coalition's optimal emissions are the constants `e_i^I = ē_i - n π / (γ (ρ + δ))`, and its
minimal cost is
`F(I, S, t) = n π / (ρ (ρ + δ)) · ([Σ ē - n² π / (2 γ (ρ + δ))] + ρ S)`.
No player is outside the grand coalition, so its value does not depend on `eN`. -/
def Stmt_grandCoalition : Prop :=
  LoopGT.Witness family InteriorEmissions ∧
    LoopGT.Holds family InteriorEmissions (fun G =>
      ∀ S t, 0 ≤ S → 0 ≤ t →
        G.IsCooperativeOptimal
            (G.constEmissions fun i => G.maxEmission i - (G.numPlayers : ℝ) * G.damageCoeff /
              (G.costCoeff * (G.discountRate + G.absorptionRate))) S t ∧
          ∀ eN, G.coalitionValue Finset.univ eN S t =
            (G.numPlayers : ℝ) * G.damageCoeff /
                (G.discountRate * (G.discountRate + G.absorptionRate)) *
              ((∑ i, G.maxEmission i) - (G.numPlayers : ℝ) ^ 2 * G.damageCoeff /
                  (2 * G.costCoeff * (G.discountRate + G.absorptionRate)) +
                G.discountRate * S))

/-- Calibration, [PZ03], (8) (Section 5.1): under the grand coalition's emissions (7) from
`S(0) = S^0`, the stock is
`S^I(t) = e^{-δt} S^0 + (1/δ) [Σ_{i ∈ I} e_i^I] (1 - e^{-δt})` for every `t ≥ 0`. -/
def Stmt_cooperativeStock : Prop :=
  LoopGT.Witness family InteriorEmissions ∧
    LoopGT.Holds family InteriorEmissions (fun G =>
      ∀ t, 0 ≤ t →
        G.coopStock
            (G.constEmissions fun i => G.maxEmission i - (G.numPlayers : ℝ) * G.damageCoeff /
              (G.costCoeff * (G.discountRate + G.absorptionRate))) t =
          Real.exp (-(G.absorptionRate * t)) * G.initialStock +
            1 / G.absorptionRate *
              ((∑ i, (G.maxEmission i - (G.numPlayers : ℝ) * G.damageCoeff /
                  (G.costCoeff * (G.discountRate + G.absorptionRate)))) *
                (1 - Real.exp (-(G.absorptionRate * t)))))

/-- Calibration, [PZ03], (10) and (11) (Section 5.2, Step 2): the constant emissions
`e_i^N = ē_i - π / (γ (ρ + δ))` form a feedback Nash equilibrium, and the cost-to-go of player
`i` in `Γ(S, t)` at this equilibrium is
`F_i(S, t) = π / (ρ (ρ + δ)) · (π / (2 γ (ρ + δ)) + Σ ē - n π / (γ (ρ + δ)) + ρ S)`. -/
def Stmt_nashEquilibrium : Prop :=
  LoopGT.Witness family InteriorEmissions ∧
    LoopGT.Holds family InteriorEmissions (fun G =>
      G.IsConstantFNE (fun i => G.maxEmission i - G.damageCoeff /
          (G.costCoeff * (G.discountRate + G.absorptionRate))) ∧
        ∀ i S t, 0 ≤ S → 0 ≤ t →
          G.nashCost (fun j => G.maxEmission j - G.damageCoeff /
              (G.costCoeff * (G.discountRate + G.absorptionRate))) i S t =
            G.damageCoeff / (G.discountRate * (G.discountRate + G.absorptionRate)) *
              (G.damageCoeff / (2 * G.costCoeff * (G.discountRate + G.absorptionRate)) +
                (∑ j, G.maxEmission j) -
                (G.numPlayers : ℝ) * G.damageCoeff /
                  (G.costCoeff * (G.discountRate + G.absorptionRate)) +
                G.discountRate * S))

/-- Calibration, [PZ03], (12) and (13) (Section 5.3, Step 3): when the players outside a
coalition `K` play a feedback Nash equilibrium `eN` (constant in the stock), the optimal
emissions of the members are the constants `e_i^K = ē_i - k π / (γ (ρ + δ))`, `i ∈ K`, and the
minimal cost of `K` in `Γ(S, t)` is
`F(K, S, t) = k π / (ρ (ρ + δ)) · (Σ ē - k² π / (2 γ (ρ + δ)) - (n - k) π / (γ (ρ + δ)) + ρ S)`,
where `k = |K|`. [PZ03] derives it for every `K` and uses it so in its Appendix; it holds for
`K = ∅` (both sides are `0`) and `K = I` (it is (6)) too. -/
def Stmt_coalitionValue : Prop :=
  LoopGT.Witness family InteriorEmissions ∧
    LoopGT.Holds family InteriorEmissions (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ (K : Finset (Fin G.numPlayers)) S t, 0 ≤ S → 0 ≤ t →
          G.IsCoalitionOptimal K eN
              (fun i _ => if i ∈ K then
                  G.maxEmission i - (K.card : ℝ) * G.damageCoeff /
                    (G.costCoeff * (G.discountRate + G.absorptionRate))
                else eN i) S t ∧
            G.coalitionValue K eN S t =
              (K.card : ℝ) * G.damageCoeff /
                  (G.discountRate * (G.discountRate + G.absorptionRate)) *
                ((∑ i, G.maxEmission i) -
                  (K.card : ℝ) ^ 2 * G.damageCoeff /
                    (2 * G.costCoeff * (G.discountRate + G.absorptionRate)) -
                  ((G.numPlayers : ℝ) - K.card) * G.damageCoeff /
                    (G.costCoeff * (G.discountRate + G.absorptionRate)) +
                  G.discountRate * S))

/-- Calibration, [PZ03], (14) (Section 5.5, Step 5): with three players, the Shapley value of
every player in `Γ(S, t)` is
`φ_i(v, S, t) = 1 / (2 ρ (ρ + δ)) · (2 π (Σ ē + ρ S) - 9 π² / (γ (ρ + δ)))`. -/
def Stmt_shapleyThreePlayers : Prop :=
  LoopGT.Witness family (fun G => G.numPlayers = 3 ∧ G.InteriorEmissions) ∧
    LoopGT.Holds family (fun G => G.numPlayers = 3 ∧ G.InteriorEmissions) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ i S t, 0 ≤ S → 0 ≤ t →
          G.shapley eN i S t =
            1 / (2 * G.discountRate * (G.discountRate + G.absorptionRate)) *
              (2 * G.damageCoeff * ((∑ j, G.maxEmission j) + G.discountRate * S) -
                9 * G.damageCoeff ^ 2 / (G.costCoeff * (G.discountRate + G.absorptionRate))))

/-- Calibration, [PZ03], (15) (Section 5.6, Step 6): with three players, the IDP (4) along the
cooperative stock `S^I` from `S^0` is `β_i(t) = π S^I(t) + 9 π² / (2 γ (ρ + δ)²)` for every
`t ≥ 0`. -/
def Stmt_idpThreePlayers : Prop :=
  LoopGT.Witness family (fun G => G.numPlayers = 3 ∧ G.InteriorEmissions) ∧
    LoopGT.Holds family (fun G => G.numPlayers = 3 ∧ G.InteriorEmissions) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧ (∃ eI, G.IsCooperativeOptimal eI G.initialStock 0) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ eI, G.IsCooperativeOptimal eI G.initialStock 0 →
          ∀ i t, 0 ≤ t →
            G.idp eN eI i t =
              G.damageCoeff * G.coopStock eI t +
                9 * G.damageCoeff ^ 2 /
                  (2 * G.costCoeff * (G.discountRate + G.absorptionRate) ^ 2))

/-- Calibration, [PZ03], Proposition 1 (Section 3), with the IDP property (17) of Section 5.6:
for the model of Section 5, the IDP `β` of (4), along the cooperative stock from `S^0`, is a
time-consistent IDP (Definitions 1 and 2). Stated for every valid game, as Proposition 1 is
stated for the general model; [PZ03] assumes that the Shapley value is differentiable along the
cooperative trajectory, which here is part of what is to be proved. -/
def Stmt_timeConsistentIDP : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧ (∃ eI, G.IsCooperativeOptimal eI G.initialStock 0) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ eI, G.IsCooperativeOptimal eI G.initialStock 0 →
          G.IsTimeConsistentIDP eN eI (G.idp eN eI))

/-- Calibration, [PZ03], Proposition 2 (Section 5.6, proof in the Appendix): the cooperative game
`Γ(S, t)` is convex for every `t`: `v(K) + v(M) ≥ v(K ∪ M) + v(K ∩ M)` for all `K, M ⊆ I`.
Stated for every number of players, as the Appendix proves it with `|I| = n`, and for every
subgame with `S ≥ 0` and `t ≥ 0`. -/
def Stmt_convexGame : Prop :=
  LoopGT.Witness family InteriorEmissions ∧
    LoopGT.Holds family InteriorEmissions (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t → G.IsConvexGame eN S t)

end LoopGT.PollutionShapley
