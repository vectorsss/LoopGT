module

public import LoopGT.Domains.PollutionShapley.Setup
public import LoopGT.Domains.PollutionShapley.Claims.MinimaxShapleyShift

/-!
# Claim `shapley_side_payments`

The side payments that the Shapley value of [PZ03] needs, in every valid game of the Setup.

Let `a = π / (γ (ρ + δ))` (`nashThreshold`, from the sealed claim `minimax_shapley_shift`),
`x_i = ē_i / a`, `g(x, k) = x² / 2 - max(x - k, 0)² / 2` (`kink`) and, for `n` players,

  `D_n(x) = (1 / (n - 1)) Σ_{k=1}^{n-1} g(x, k) - (n / 2) max(x - 1, 0) - min(x, n)² / 2`
  (`transferIndex`),

and let `τ_i = γ a² / ρ · (D_n(x_i) - (1 / n) Σ_j D_n(x_j))` (`transfer`). Then, at the constant
feedback Nash equilibrium:

* in every subgame `Γ(S, t)`, the Shapley value of player `i` is its own cost under any optimal
  profile of the grand coalition plus `τ_i`, a constant: `φ_i(S, t) = W_i(e^I; S, t) + τ_i`, and
  the `τ_i` sum to `0`. Along the cooperative stock the IDP of [PZ03], (4), is player `i`'s
  instantaneous cooperative cost plus the constant flow `ρ τ_i`:
  `β_i(t) = C_i(e^I_i) + π S^I(t) + ρ τ_i`, `e^I_i = max(0, ē_i - n a)`;
* for `n ≥ 2`, `D_n` is `0` on `[0, 1]`, strictly decreasing on `[1, n]` and constant on `[n, ∞)`
  (for `n = 1`, `τ = 0` whatever `D_1` is), so a player with a larger `ē_i` never pays more:
  `ē_i ≤ ē_j` implies `τ_j ≤ τ_i`, strictly if `ē_i < ē_j`, `ē_i < n a` and `ē_j > a`;
* no side payment is needed, `τ = 0`, if and only if every `ē_i ≤ a`, or every `ē_i ≥ n a`
  (`InteriorEmissions`), or all `ē_i` are equal;
* with at most four players the IDP is nonnegative at every `t ≥ 0`; for every `n ≥ 5` some valid
  `n`-player game has a player whose IDP is negative at `t = 0`.

Baseline. [PZ03], (15), gives the IDP `π S^I(t) + 9 π² / (2 γ (ρ + δ)²)` for three players under
the interior condition (`π S^I(t) + n² π² / (2 γ (ρ + δ)²)` for `n` players). It equals each
player's own instantaneous cooperative cost, so no side payment is needed there; [PZ03] does not
remark on it. For the games in which a bound binds no source found computes the Shapley value, the
IDP or the side payments of this model (`domains/pollution_shapley/frontier.md`).

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7.

Definitions and the statement only. The proof is `shapleySidePayments` in
`ShapleySidePayments/Proof.lean`, which this file never imports. Besides the Setup it imports the
sealed claim `minimax_shapley_shift`, for `nashThreshold`, so that the threshold is not defined
again.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.ShapleySidePayments

open LoopGT.PollutionShapley
open LoopGT.PollutionShapley.MinimaxShapleyShift

/-- `g(x, k) = x² / 2 - max(x - k, 0)² / 2`: in units of `γ a²`, the flow cost to a coalition of
`k` players of a member with `ē = x a`, abatement and damage of its own emission together. -/
def kink (x k : ℝ) : ℝ :=
  x ^ 2 / 2 - (max (x - k) 0) ^ 2 / 2

/-- `D_n(x) = (1 / (n - 1)) Σ_{k=1}^{n-1} g(x, k) - (n / 2) max(x - 1, 0) - min(x, n)² / 2`. The
side payment of a player is `D_n` at its `ē_i / a` minus the mean over the players. -/
def transferIndex (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 n, kink x k) / ((n : ℝ) - 1) - (n : ℝ) / 2 * max (x - 1) 0 -
    (min x n) ^ 2 / 2

/-- `x_i = ē_i / a`, `a = π / (γ (ρ + δ))`. -/
def scaledEmission (G : Game) (i : Fin G.numPlayers) : ℝ :=
  G.maxEmission i / nashThreshold G

/-- The side payment `τ_i = γ a² / ρ · (D_n(x_i) - (1 / n) Σ_j D_n(x_j))` of player `i`: its
Shapley value minus its own cost under the cooperative emissions. Positive: the player pays. -/
def transfer (G : Game) (i : Fin G.numPlayers) : ℝ :=
  G.costCoeff * nashThreshold G ^ 2 / G.discountRate *
    (transferIndex G.numPlayers (scaledEmission G i) -
      (∑ j, transferIndex G.numPlayers (scaledEmission G j)) / (G.numPlayers : ℝ))

/-- The emission `e^I_i = max(0, ē_i - n a)` of player `i` in the optimum of the grand coalition. -/
def coopEmission (G : Game) (i : Fin G.numPlayers) : ℝ :=
  max 0 (G.maxEmission i - (G.numPlayers : ℝ) * nashThreshold G)

/-- The claim.

1. Some valid game has a nonzero side payment, and some valid game exists, so that the `Holds`
   part is not vacuous.
2. In every valid game: a constant feedback Nash equilibrium exists; the side payments sum to `0`;
   at every such `eN`, in every subgame `Γ(S, t)` and for every optimal profile `e` of the grand
   coalition there, `φ_i(S, t) = W_i(e; S, t) + τ_i`; and for every optimal profile `eI` of
   `Γ(S^0, 0)` and every `t ≥ 0`, `β_i(t) = C_i(e^I_i) + π S^I(t) + ρ τ_i`. A player with a
   larger `ē` never pays more, and strictly less under the stated condition; and `τ = 0` if and
   only if every `ē_i ≤ a`, or `InteriorEmissions`, or all `ē_i` are equal.
3. In every valid game with at most four players (some exists), the IDP is nonnegative at every
   `t ≥ 0`.
4. For every `n ≥ 5`, some valid `n`-player game has a player whose IDP is negative at `t = 0`. -/
def Stmt_shapleySidePayments : Prop :=
  LoopGT.Witness family (fun G => ∃ i, transfer G i ≠ 0) ∧
    LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        (∑ i, transfer G i = 0) ∧
        (∀ eN, G.IsConstantFNE eN →
          (∀ (S t : ℝ) (e : G.Emissions), G.IsCooperativeOptimal e S t →
            ∀ i, G.shapley eN i S t = G.playerCost i e S t + transfer G i) ∧
          (∀ eI : G.Emissions, G.IsCooperativeOptimal eI G.initialStock 0 →
            ∀ i t, 0 ≤ t →
              G.idp eN eI i t = G.emissionCost i (coopEmission G i) +
                G.damageCost (G.coopStock eI t) + G.discountRate * transfer G i)) ∧
        (∀ i j, G.maxEmission i ≤ G.maxEmission j → transfer G j ≤ transfer G i) ∧
        (∀ i j, G.maxEmission i < G.maxEmission j →
          G.maxEmission i < (G.numPlayers : ℝ) * nashThreshold G →
          nashThreshold G < G.maxEmission j → transfer G j < transfer G i) ∧
        ((∀ i, transfer G i = 0) ↔
          ((∀ i, G.maxEmission i ≤ nashThreshold G) ∨ G.InteriorEmissions ∨
            ∀ i j, G.maxEmission i = G.maxEmission j))) ∧
    LoopGT.Witness family (fun G => G.numPlayers ≤ 4) ∧
    LoopGT.Holds family (fun G => G.numPlayers ≤ 4) (fun G =>
      ∀ eN, G.IsConstantFNE eN → ∀ eI : G.Emissions,
        G.IsCooperativeOptimal eI G.initialStock 0 → ∀ i t, 0 ≤ t → 0 ≤ G.idp eN eI i t) ∧
    (∀ n : ℕ, 5 ≤ n →
      LoopGT.Witness family (fun G => G.numPlayers = n ∧
        ∃ eN, G.IsConstantFNE eN ∧ ∃ eI : G.Emissions,
          G.IsCooperativeOptimal eI G.initialStock 0 ∧ ∃ i, G.idp eN eI i 0 < 0))

end LoopGT.PollutionShapley.ShapleySidePayments
