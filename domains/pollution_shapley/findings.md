Written by agents, not reviewed by a human.

# Findings on the source of `pollution_shapley`

Source: L. Petrosjan and G. Zaccour, *Time-consistent Shapley value
allocation of pollution cost reduction*, Journal of Economic Dynamics &
Control 27 (2003) 381-398 ([PZ03]). Entries come from `setup_review.md`,
`setup_review_agent.md` and `calibration.md`.

## The closed forms assume interior emissions

*   **Where**: Section 5, (6) to (15).
*   **Found**: an unstated assumption. Section 5 imposes
    `0 ≤ e_i ≤ ē_i` and computes (6) to (15) from first-order conditions
    that do not use it. The formulas hold when every emission they give
    lies in `[0, ē_i]`, that is when `ē_i ≥ n π / (γ (ρ + δ))` for every
    player `i`; the statements are stated under this condition
    (`InteriorEmissions`).
*   **Lean target**: `grandCoalition`, `cooperativeStock`,
    `nashEquilibrium`, `coalitionValue`, `shapleyThreePlayers`,
    `idpThreePlayers`, `convexGame`.

## One cost coefficient `γ`

*   **Where**: Section 5, the definition of `C_i`.
*   **Found**: a typographic inconsistency. `C_i(e_i) = γ/2 [e_i - ē_i]^2`
    is followed by "`γ_i > 0`", after the text says that all parameters but
    `ē_i` are identical for all players; every later formula writes `γ`
    without an index. Both Setup reviews read one `γ > 0`. Section 2 also
    assumes `C'(e_i) < 0`, while `C_i'(ē_i) = 0` for the `C_i` of
    Section 5.
*   **Lean target**: `grandCoalition`.

## Indices around (9) to (11)

*   **Where**: Section 5.2, (9) to (11).
*   **Found**: typographic inconsistencies. (9) is indexed
    "`i = 1, ..., 3`" before Section 5.5 fixes three players, and the line
    after it writes `F'_i(S, )`; both Setup reviews read `i = 1, ..., n` and
    `F'_i(S, t)`. The sentence "where `n` is the total number of players"
    follows (11), which has no `n`, and refers to (10).
*   **Lean target**: `nashEquilibrium`.

## (11) needs a weaker condition, and the equilibrium is unique

*   **Where**: Section 5.2, (10) and (11); Section 4.2, on multiple
    equilibria.
*   **Found**: a statement that holds more generally. (10) and (11) need
    only `ē_i ≥ π / (γ (ρ + δ))` for every player `i`, weaker than the
    condition under which the closed forms are stated. For every game of
    Section 5, the constant feedback Nash equilibrium exists and is unique:
    `e_i^N = max 0 (ē_i - π / (γ (ρ + δ)))`, which is (11) when (11) is
    nonnegative. So the Shapley value of Step 5 is defined without the choice
    among equilibria that Section 4.2 discusses, within equilibria constant
    in the stock.
*   **Lean target**: `nashEquilibrium` (lemma `Game.isConstantFNE_iff`).

## (12) and (13) for every coalition

*   **Where**: Section 5.3, (12) and (13); the Appendix.
*   **Found**: a statement that holds more generally. The text announces
    "any coalition `K` of two players" and then gives (12) and (13) for any
    `k = |K|`, which the Appendix uses for every size. The formulas hold for
    every coalition, with `0` for `K = ∅` and (6) for `K = I`.
*   **Lean target**: `coalitionValue`.

## The proof of Proposition 1 stops before (3)

*   **Where**: Section 3, Proposition 1 and its proof; Section 5.6, the
    integration after (16).
*   **Found**: a proof that differs from its statement. The proof shows (2)
    and then states (3) as what is to be proved, and stops. In Section 5.6,
    "Substitute `S^I(t)` by its value in (6)" refers to (8). Proposition 1
    assumes that the Shapley value is differentiable along the cooperative
    trajectory. For the model of Section 5 this holds for every game,
    including those where the constraint `0 ≤ e_i ≤ ē_i` binds: every value
    of the characteristic function is affine in the stock and does not
    depend on the time. It holds for every optimal cooperative profile,
    since such a profile equals the constant optimum almost everywhere.
    (2) and (3) then hold without the interior condition.
*   **Lean target**: `timeConsistentIDP`.

## Proposition 2 at one subgame and for every `n`

*   **Where**: Section 5.6, Proposition 2, (18), and its proof in the
    Appendix, (A.1) and (A.2).
*   **Found**: a proof that differs from its statement, and a statement that
    holds more generally. (18) compares four values of the characteristic
    function at one `(S, t)`; the Appendix evaluates them at four different
    stocks `S^{K∪L}`, `S^{K∩L}`, `S^K`, `S^L`, and its reduction (A.1)
    writes `-l S^K` where `-l S^L` is meant. At one `(S, t)` the stock terms
    cancel and the difference is
    `π^2 (l - x)(k - x)(4 - 3k - 3l) / (2 γ ρ (ρ + δ)^2) ≤ 0`. Section 5.5
    restricts to three players before Proposition 2; the Appendix argues
    with `|I| = n`, and the inequality holds for every `n ≥ 1`.
*   **Lean target**: `convexGame`.
