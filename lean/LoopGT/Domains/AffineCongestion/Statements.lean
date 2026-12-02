module

public import LoopGT.Domains.AffineCongestion.Setup

/-!
# Domain `affine_congestion`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof against these
definitions. New statements enter this file only after Reviewer approval and a human sign-off.
Sealed or listed in `FROZEN` after the Setup review.

The calibration targets are the theorems of Section 3 of [CK05] (G. Christodoulou and
E. Koutsoupias, *The price of anarchy of finite congestion games*, STOC 2005,
https://doi.org/10.1145/1060590.1060600), which fill Table 1 of the paper. The paper proves them
for the identity latency `f_e(k) = k` and states that they extend to `f_e(k) = a_e * k + b_e`
with `a_e, b_e ≥ 0` (Section 1.1 and Section 2); they are stated here for the affine latencies of
the Setup. Every lower-bound construction of the paper uses `f_e(k) = k`, which the family
contains (`a_e = 1`, `b_e = 0`).

"N" in the paper is the number of players, `Game.numPlayers` here. An upper bound on a worst case
(`NeverExceeds`) states `Witness` beside it for the same condition (`AGENTS.md`, rule 2).
-/

@[expose] public section

namespace LoopGT.AffineCongestion

open Game

/-- Non-emptiness: some game satisfies the standing assumptions, so results about the family are
not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-- Calibration, [CK05], Theorem 1: for linear congestion games, the pure price of anarchy of the
average social cost is at most `5/2`. Every pure Nash equilibrium `A` and every pure strategy
profile `P` of a valid game satisfy `Sum(A) ≤ 5/2 * Sum(P)`. -/
def Stmt_sumUpperBound : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.NeverExceeds family (fun _ => True) sumExceeds (5 / 2 : ℝ)

/-- Calibration, [CK05], Theorem 2: there are linear congestion games with 3 or more players with
pure price of anarchy of the average social cost equal to `5/2`. The proof builds, for every
number of players `N ≥ 3`, a game whose ratio is exactly `5/2`; so for each `N ≥ 3`, every value
below `5/2` is exceeded by a valid game with `N` players. -/
def Stmt_sumLowerBound : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    LoopGT.ExceedsInLimit family (fun G => G.numPlayers = N) sumExceeds (5 / 2 : ℝ)

/-- Calibration, [CK05], Theorem 3: for linear symmetric congestion games, the pure price of
anarchy of the average social cost is at most `(5N - 2) / (2N + 1)`, where `N ≥ 1` is the number
of players. -/
def Stmt_symmetricSumUpperBound : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    LoopGT.Witness family (fun G => G.IsSymmetric ∧ G.numPlayers = N) ∧
      LoopGT.NeverExceeds family (fun G => G.IsSymmetric ∧ G.numPlayers = N) sumExceeds
        ((5 * (N : ℝ) - 2) / (2 * (N : ℝ) + 1))

/-- Calibration, [CK05], Theorem 4: there are instances of symmetric linear congestion games for
which the price of anarchy of the average social cost is `(5N - 2) / (2N + 1)`. The construction
(`α_1 = N + 2`, `α_2 = 2`) attains the ratio exactly for every number of players `N ≥ 1`; so for
each `N ≥ 1`, every value below it is exceeded by a valid symmetric game with `N` players. -/
def Stmt_symmetricSumLowerBound : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    LoopGT.ExceedsInLimit family (fun G => G.IsSymmetric ∧ G.numPlayers = N) sumExceeds
      ((5 * (N : ℝ) - 2) / (2 * (N : ℝ) + 1))

/-- Calibration, [CK05], Theorem 5: the pure price of anarchy of the maximum social cost is
`O(√N)`, where `N` is the number of players. Stated as: one constant `C` such that, for every
`N ≥ 1`, the pure price of anarchy of the maximum social cost over the valid games with `N`
players is at most `C * √N`. (The proof gives `Max(A) ≤ (1 + √(5N/2)) * Max(P)`, so
`C = 1 + √(5/2)` suffices.) -/
def Stmt_maxUpperBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    LoopGT.Witness family (fun G => G.numPlayers = N) ∧
      LoopGT.NeverExceeds family (fun G => G.numPlayers = N) maxExceeds (C * Real.sqrt N)

/-- Calibration, [CK05], Theorem 6: there are instances of linear congestion games for which the
pure price of anarchy of the maximum social cost is `Ω(√N)`. The proof takes `N = k^2 - k + 1`
players for an integer `k` and builds a game with ratio exactly `k = √N + O(1)`. Stated as that
construction: for every `k ≥ 2`, every value below `k` is exceeded by a valid game with
`k^2 - k + 1` players. -/
def Stmt_maxLowerBound : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    LoopGT.ExceedsInLimit family (fun G => G.numPlayers = k ^ 2 - k + 1) maxExceeds (k : ℝ)

/-- Calibration, [CK05], Theorem 7: the pure price of anarchy of symmetric linear congestion games
for the maximum social cost is at most `5/2`. -/
def Stmt_symmetricMaxUpperBound : Prop :=
  LoopGT.Witness family (fun G => G.IsSymmetric) ∧
    LoopGT.NeverExceeds family (fun G => G.IsSymmetric) maxExceeds (5 / 2 : ℝ)

/-- Calibration, [CK05], Theorem 8: there are instances of symmetric congestion games for which
the price of anarchy of the maximum social cost is `(5N + 1) / (2N + 2)`. The theorem does not say
for which `N`. The construction needs `(N - 3) * α_1 = (N - 2) * (N + 5) / 2 * α_2` and an optimal
cost `(N - 1) * α_1 + (N - 1) * (N - 2) / 2 * α_2 > 0`, which hold together exactly when `N ≥ 3`
(for example `α_1 = (N - 2) * (N + 5)`, `α_2 = 2 * (N - 3)`); for `N = 1` the value `3/2` is
false, since a one-player game has ratio `1`. Stated for each `N ≥ 3`: every value below
`(5N + 1) / (2N + 2)` is exceeded by a valid symmetric game with `N` players. -/
def Stmt_symmetricMaxLowerBound : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    LoopGT.ExceedsInLimit family (fun G => G.IsSymmetric ∧ G.numPlayers = N) maxExceeds
      ((5 * (N : ℝ) + 1) / (2 * (N : ℝ) + 2))

end LoopGT.AffineCongestion
