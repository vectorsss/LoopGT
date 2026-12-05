module

public import LoopGT.Domains.PollutionShapley.Setup

/-!
# Claim `price_of_anarchy`

The price of anarchy of the game of [PZ03]: the ratio of the total cost of the players at the
constant feedback Nash equilibrium, `Σ_i F_i(S, t)`, to the minimal total cost of the grand
coalition, `F(I, S, t)`. For every valid game with `n` players and every subgame `Γ(S, t)` with
`S, t ≥ 0`,

  `Σ_i F_i(S, t) ≤ n² / (2n - 1) · F(I, S, t)`,

and for every `n ≥ 1` some valid `n`-player game attains it, with `ē_i = (2 - 1/n) π / (γ (ρ + δ))`
for every `i` and `S^0 = 0`. Under `InteriorEmissions` (`ē_i ≥ n π / (γ (ρ + δ))`), where no
emission bound binds, the sharp bound is `(2n² - 2n + 1) / n² = 2 - 2/n + 1/n² < 2`, attained at
`ē_i = n π / (γ (ρ + δ))`, `S^0 = 0`. For `n ≥ 2` the first bound is strictly larger than the
second (`n⁴ - (2n - 1)(2n² - 2n + 1) = (n - 1)⁴`), and it grows like `n / 2`: over the whole
family the price of anarchy is unbounded, while under the interior condition it stays below `2`.
So the worst case of the model is a game in which every player's Nash emission bound `e_i ≥ 0`
does not bind but the grand coalition's does.

Baseline. [PZ03] gives the closed forms (6), (7), (10) and (11) from which the interior value
follows, and computes no ratio; nothing is known for the games in which a bound binds. For a
different scalar linear-quadratic game (cost `∫ (q_i x² + r_i u_i²) dt`, no control bounds),
T. Başar and Q. Zhu, *Prices of anarchy, information, and cooperation in differential games*,
Dynamic Games and Applications 1(1) (2011) 50-73, https://doi.org/10.1007/s13235-010-0002-3,
study the same ratio.

* [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution cost
  reduction*, Journal of Economic Dynamics & Control 27 (2003) 381-398,
  https://doi.org/10.1016/S0165-1889(01)00053-7.

Definitions and the statement only. The proof is `priceOfAnarchy` in `PriceOfAnarchy/Proof.lean`,
which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.PollutionShapley.PriceOfAnarchy

open LoopGT.PollutionShapley

/-- The bound `n² / (2n - 1)` on the price of anarchy of the `n`-player games. -/
def anarchyBound (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)

/-- The bound `(2n² - 2n + 1) / n²` on the price of anarchy of the `n`-player games in which no
emission bound binds (`InteriorEmissions`). -/
def interiorAnarchyBound (n : ℕ) : ℝ :=
  (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) / (n : ℝ) ^ 2

/-- `Σ_{i ∈ I} F_i(S, t)`: the total cost of the players in `Γ(S, t)` at the Nash equilibrium
`eN`. -/
def nashTotalCost (G : Game) (eN : Fin G.numPlayers → ℝ) (S t : ℝ) : ℝ :=
  ∑ i, G.nashCost eN i S t

/-- The game `G` has a price of anarchy above `b` in its initial state: at a constant feedback
Nash equilibrium `eN`, the total cost of the players in `Γ(S^0, 0)` is more than `b` times the
minimal total cost `F(I, S^0, 0)` of the grand coalition. Since `F(I, S^0, 0) ≥ 0`, it gets
weaker as `b` decreases. -/
def AnarchyAbove (G : Game) (b : ℝ) : Prop :=
  ∃ eN, G.IsConstantFNE eN ∧
    b * G.coalitionValue Finset.univ eN G.initialStock 0 < nashTotalCost G eN G.initialStock 0

/-- `G` attains the ratio `r` in its initial state: at a constant feedback Nash equilibrium `eN`
the grand coalition's minimal cost `F(I, S^0, 0)` is positive and the total Nash cost is exactly
`r` times it. -/
def AttainsAnarchy (G : Game) (r : ℝ) : Prop :=
  ∃ eN, G.IsConstantFNE eN ∧ 0 < G.coalitionValue Finset.univ eN G.initialStock 0 ∧
    nashTotalCost G eN G.initialStock 0 = r * G.coalitionValue Finset.univ eN G.initialStock 0

/-- The claim.

1. Every valid game has a constant feedback Nash equilibrium, and at every such `eN`, in every
   subgame `Γ(S, t)` with `S, t ≥ 0`, `Σ_i F_i(S, t) ≤ n² / (2n - 1) · F(I, S, t)`.
2. For every `n ≥ 1` some valid `n`-player game attains `n² / (2n - 1)`.
3. Under `InteriorEmissions`, likewise with `(2n² - 2n + 1) / n²`.
4. For every `n ≥ 1` some valid `n`-player game under `InteriorEmissions` attains
   `(2n² - 2n + 1) / n²`.
5. For every `n ≥ 2`, `(2n² - 2n + 1) / n² < n² / (2n - 1)`, and some valid `n`-player game has
   a price of anarchy above `(2n² - 2n + 1) / n²`.
6. The price of anarchy is unbounded over the family: every `b` is exceeded by some valid game.

Each `Holds` stands beside a `Witness` of the same condition. -/
def Stmt_priceOfAnarchy : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t →
          nashTotalCost G eN S t ≤
            anarchyBound G.numPlayers * G.coalitionValue Finset.univ eN S t) ∧
    (∀ n : ℕ, 0 < n →
      LoopGT.Witness family (fun G => G.numPlayers = n ∧ AttainsAnarchy G (anarchyBound n))) ∧
    LoopGT.Witness family Game.InteriorEmissions ∧
    LoopGT.Holds family Game.InteriorEmissions (fun G =>
      (∃ eN, G.IsConstantFNE eN) ∧
        ∀ eN, G.IsConstantFNE eN → ∀ S t, 0 ≤ S → 0 ≤ t →
          nashTotalCost G eN S t ≤
            interiorAnarchyBound G.numPlayers * G.coalitionValue Finset.univ eN S t) ∧
    (∀ n : ℕ, 0 < n →
      LoopGT.Witness family (fun G => G.numPlayers = n ∧ G.InteriorEmissions ∧
        AttainsAnarchy G (interiorAnarchyBound n))) ∧
    (∀ n : ℕ, 2 ≤ n →
      interiorAnarchyBound n < anarchyBound n ∧
        LoopGT.Exceeds family (fun G => G.numPlayers = n) AnarchyAbove
          (interiorAnarchyBound n)) ∧
    (∀ b : ℝ, LoopGT.Exceeds family (fun _ => True) AnarchyAbove b)

end LoopGT.PollutionShapley.PriceOfAnarchy
