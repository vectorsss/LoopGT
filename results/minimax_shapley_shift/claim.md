# Claim: the Shapley value on the von Neumann-Morgenstern characteristic function of [PZ03]

## Model

The sealed Setup `pollution_shapley`: the model of Section 5 of [PZ03] for any number `n ≥ 1`
of players. Player `i` emits `e_i(τ) ∈ [0, ē_i]` along a measurable open-loop path, the stock
obeys `Ṡ = Σ_j e_j - δ S`, and player `i` bears
`∫_t^∞ e^{-ρ(τ-t)} (γ/2 (e_i - ē_i)² + π S) dτ` in the subgame `Γ(S, t)`, with
`ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0` (`Game.Valid`). No other hypothesis: in particular the
claim does not assume `InteriorEmissions`, so it covers the games in which an emission bound binds.

Two characteristic functions of the cooperative game `Γ(S, t)`:

*   [PZ03]'s, `v(K, S, t)` (`Game.charFun`), built on the constant feedback Nash equilibrium `eN`
    (`Game.IsConstantFNE`): the players outside `K` emit `eN`, `K` minimises its total cost;
    a singleton gets its Nash cost.
*   von Neumann and Morgenstern's, `v^M(K, S, t)` (`minimaxCharFun`, defined in the sealed
    challenge `minimax_characteristic_function`, which the claim imports): the infimum over the
    admissible paths of `K` of the supremum over the admissible paths of the players outside `K`
    of the total cost of `K`. A singleton gets its guaranteed cost. [PZ03], Section 4.2, discusses
    this option and sets it aside.

`φ_i(S, t)` is the Shapley value of [PZ03] (`Game.shapley eN`), `φ^M_i(S, t)` the same formula on
`v^M` (`minimaxShapley`). `β_i(t)` is the IDP of [PZ03], (4), `ρ φ_i(S(t), t) - d/dt φ_i(S(t), t)`
along the stock `S(t)` under an emission profile `eI` from `S^0` (`Game.idp eN eI`), and `β^M_i`
the same on `φ^M` (`minimaxIdp`).

## Statement

Let `a = π / (γ (ρ + δ))` and `m_j = min(ē_j, a)`, the abatement `ē_j - e_j^N` of player `j` at the
Nash equilibrium (`nashAbatement`). Let

  `s_i = π / (2 ρ (ρ + δ)) · (Σ_j m_j - n m_i)`   (`shapleyShift`).

In every valid game a constant feedback Nash equilibrium `eN` exists, and for every such `eN`:

1.  `φ^M_i(S, t) = φ_i(S, t) + s_i` for every player `i` and all `S`, `t`;
2.  `β^M_i(t) = β_i(t) + ρ s_i` for every emission profile `eI`, every player `i` and every `t`;
3.  `φ^M_i(S, t) = φ_i(S, t)` for all `i`, `S`, `t` if and only if `ē_i ≥ a` for every `i`, or
    `ē_i = ē_j` for all `i`, `j`.

Moreover some valid game has `s_i ≠ 0` for some `i` (for example `n = 2`,
`ρ = δ = γ = π = 1`, `ē = (0, 1)`: `a = 1/2`, `m = (0, 1/2)`, `s = (1/8, -1/8)`).

The shifts sum to zero, as they must, since both games give the grand coalition the same value.
A player whose Nash abatement `m_i` is below the average `Σ_j m_j / n` bears more under the von
Neumann-Morgenstern characteristic function, one whose abatement is above it bears less. Since
`e_i^N = max(0, ē_i - a)`, `m_i < a` exactly when `ē_i < a`, that is when the bound `e_i ≥ 0`
cuts off the unconstrained Nash emission `ē_i - a`; so the two Shapley values differ exactly when
this happens for some player and not all `ē_i` are equal.

Lean: `LoopGT.PollutionShapley.MinimaxShapleyShift.Stmt_minimaxShapleyShift`, stated as
`Witness family (∃ i, s_i ≠ 0) ∧ Witness family (fun _ => True) ∧
Holds family (fun _ => True) (...)`.

## Why it holds (sketch)

Each coalition's cost is `|K| π S/(ρ+δ)` plus a constant, and after exchanging integrals the
flow cost is minimised pointwise. The outsiders' emissions enter the cost of `K` only through the
damage, with weight `|K| π/(ρ+δ) ≥ 0`, so in `v^M` they emit `ē_j`, while in `v` they emit
`e_j^N`. The members' optimal emissions are the same in both. Hence
`v^M(K) - v(K) = π/(ρ(ρ+δ)) · |K| · Σ_{j∉K} m_j`, a game of the form
`Σ_{i∈K} Σ_{j∉K} c_{ij}` with `c_{ij} = m_j`, whose Shapley value is
`½ Σ_j (c_{ij} - c_{ji}) = ½ (Σ_j m_j - n m_i)` times the constant. The difference does not
depend on `S` or `t`, which gives 2.

## Baseline

*   [PZ03] computes nothing on the von Neumann-Morgenstern characteristic function (Section 4.2).
*   The sealed challenge `minimax_characteristic_function` asks whether the game on `v^M` is
    convex, and leaves out the second part of the question Q11 (`frontier.md`): how its Shapley
    value and IDP compare with those of [PZ03]. This claim answers that part, for every valid
    game. It does not address convexity.
*   In a different pollution game, [GMG20], Proposition 4.4, finds the Shapley values on the α
    (von Neumann-Morgenstern) and δ ([PZ03]) characteristic functions equal. Their model has stock
    `ẋ = Σ u_i`, a finite horizon, no discounting, and controls that their regularity condition
    (15) keeps interior; there `V^δ(S) - V^α(S) = (1/3) D_S D_{N∖S} (T-t)³` is symmetric in the
    pairs `(i ∈ S, j ∉ S)`. In [PZ03]'s model the claim shows that equality holds when no bound
    cuts off a Nash emission (`ē_i ≥ a` for every `i`, weaker than `InteriorEmissions`). Otherwise
    it holds exactly when all `ē_i` are equal (part 3 of the Statement). So the Shapley values
    differ whenever some `ē_i < a` and the `ē_i` are not all equal, also when every player's bound
    binds.
*   [GP15] is reported by the review of round 1 (run
    `20261203T024215Z-reviewer-claude-code-4b53`) to compare, numerically, the Shapley values on
    the maxmin, Nash-outsider and Petrosyan-Gromova characteristic functions in a two-player model
    with absorption and a binding lower bound on emissions, and to find them different. The
    review calls it the closest prior instance of the claim's qualitative message. I could not
    read its text, because the only open copy sits behind a browser verification. So this is what
    the review reports, not my reading, and the source is in `unverified_sources`. Its model is
    not [PZ03]'s, and by that report it gives no closed form and no general statement.
*   No source treats [PZ03]'s model with a binding emission bound
    (`domains/pollution_shapley/frontier.md`; searches in `evidence.md`).

## Sources

*   [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution
    cost reduction*, Journal of Economic Dynamics and Control 27(3) (2003) 381-398,
    https://doi.org/10.1016/S0165-1889(01)00053-7.
*   [GMG20] E. Gromova, E. Marova and D. Gromov, *A substitute for the classical
    Neumann-Morgenstern characteristic function in cooperative differential games*, Journal of
    Dynamics and Games 7(2) (2020) 105-122, https://doi.org/10.3934/jdg.2020007,
    arXiv:1907.07528 (read in the arXiv version).
*   [GP15] E. Gromova and K. Plekhanova, *A differential game of pollution control with
    participation of developed and developing countries*, Contributions to Game Theory and
    Management 8 (2015) 64-83 (not read; see Baseline).
