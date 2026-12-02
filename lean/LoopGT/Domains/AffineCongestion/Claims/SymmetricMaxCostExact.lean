module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Claim `symmetric_max_cost_exact`

The pure price of anarchy of the maximum social cost of symmetric congestion games with affine
latencies and exactly `N` players is `(5N + 1)/(2N + 2)` for every `N ≥ 3`, `5/3` for `N = 2` and
`1` for `N = 1`.

* Upper bound, every `N`: every pure Nash equilibrium `A` and every profile `P` of a valid
  symmetric game with `n` players satisfy `Max(A) ≤ (5n + 1)/(2n + 2) * Max(P)`. In the form
  `(5n + r)/(2n + 2)` of `symMaxExceeds`, `r = 1` improves `r = 5`, that is `5/2`.
* Upper bound for `N = 2` and `N = 1`: `5/3` and `1`, below `(5N + 1)/(2N + 2)`.
* Lower bounds: for `N ≥ 3`, every value below `(5N + 1)/(2N + 2)` is exceeded ([CK05],
  Theorem 8, the sealed calibration target `Stmt_symmetricMaxLowerBound`); for `N = 2`, a game
  with ratio exactly `5/3`; for `N = 1`, ratio `1`.

Baselines: G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion
games*, STOC 2005, pp. 67-73, https://doi.org/10.1145/1060590.1060600 ([CK05]). Theorem 7 gives
the upper bound `5/2` for every `N` (sealed calibration target `Stmt_symmetricMaxUpperBound`).
The authors' version of the paper says after its Theorem 6 that "the exact price of anarchy is
(5N + 1)/(2N + 2)" and leaves the details for a full version; the claim proves this for `N ≥ 3`,
and shows that it fails for `N = 1` and `N = 2`, where the values are `1` and `5/3`, below `3/2`
and `11/6`.

Definitions and the statement only. The proof is `symmetricMaxCostExact` in
`SymmetricMaxCostExact/Proof.lean`, which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AffineCongestion.SymmetricMaxCostExact

/-- The games of the class with exactly `N` players: symmetric, with `N` players. -/
def SymWith (N : ℕ) (G : Game) : Prop :=
  G.IsSymmetric ∧ G.numPlayers = N

/-- The game `G`, with `n` players, has a value above `(5n + r)/(2n + 2)` for the maximum social
cost: some pure Nash equilibrium `A` and some profile `P` of `G` satisfy
`Max(A) > (5n + r)/(2n + 2) * Max(P)`. The threshold increases with `r`; `r = 5` gives `5/2`
([CK05], Theorem 7) and `r = 1` gives `(5n + 1)/(2n + 2)` ([CK05], Theorem 8). -/
def symMaxExceeds (G : Game) (r : ℝ) : Prop :=
  maxExceeds G ((5 * (G.numPlayers : ℝ) + r) / (2 * (G.numPlayers : ℝ) + 2))

/-- The value `v` is the exact pure price of anarchy of the maximum social cost over the valid
symmetric games with `N` players, improving the upper bound `5/2` of [CK05], Theorem 7: such
games exist; `v < 5/2` and no such game has a pure Nash equilibrium `A` and a profile `P` with
`Max(A) > v * Max(P)`; and every value below `v` is exceeded by some such game. -/
def ExactValue (N : ℕ) (v : ℝ) : Prop :=
  LoopGT.Witness family (SymWith N) ∧
    LoopGT.LowersUpperBound family (SymWith N) maxExceeds v (5 / 2 : ℝ) ∧
      LoopGT.ExceedsInLimit family (SymWith N) maxExceeds v

/-- The pure price of anarchy of the maximum social cost of valid symmetric games with affine
latencies and `N` players is exactly `(5N + 1)/(2N + 2)` for every `N ≥ 3`, exactly `5/3` for
`N = 2` and exactly `1` for `N = 1`:

* valid symmetric games exist, and every pure Nash equilibrium `A` and every profile `P` of a
  valid symmetric game with `n` players satisfy `Max(A) ≤ (5n + 1)/(2n + 2) * Max(P)`, below the
  bound `(5n + 5)/(2n + 2) = 5/2` of [CK05], Theorem 7;
* for every `N ≥ 3` and every `b < (5N + 1)/(2N + 2)`, some valid symmetric game with `N` players
  has a pure Nash equilibrium `A` and a profile `P` with `Max(A) > b * Max(P)`;
* the exact value is `5/3` for `N = 2` and `1` for `N = 1` (`ExactValue`). -/
def Stmt_symmetricMaxCostExact : Prop :=
  LoopGT.Witness family (fun G => G.IsSymmetric) ∧
    LoopGT.LowersUpperBound family (fun G => G.IsSymmetric) symMaxExceeds (1 : ℝ) (5 : ℝ) ∧
    (∀ N : ℕ, 3 ≤ N →
      LoopGT.ExceedsInLimit family (SymWith N) maxExceeds
        ((5 * (N : ℝ) + 1) / (2 * (N : ℝ) + 2))) ∧
    ExactValue 2 (5 / 3 : ℝ) ∧
    ExactValue 1 (1 : ℝ)

end LoopGT.AffineCongestion.SymmetricMaxCostExact
