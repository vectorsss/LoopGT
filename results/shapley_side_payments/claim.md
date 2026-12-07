# Claim: the side payments of the Petrosjan-Zaccour Shapley value when emission bounds bind

## Model

The sealed Setup `pollution_shapley`: the model of Section 5 of [PZ03] for any number `n ≥ 1`
of players. Player `i` emits `e_i(τ) ∈ [0, ē_i]` along a measurable open-loop path, the stock
obeys `Ṡ = Σ_j e_j - δ S`, and player `i` bears
`∫_t^∞ e^{-ρ(τ-t)} (γ/2 (e_i - ē_i)² + π S) dτ` in the subgame `Γ(S, t)`, with
`ρ, δ, γ, π > 0`, `ē_i ≥ 0`, `S^0 ≥ 0` (`Game.Valid`). No other hypothesis: the claim does not
assume `InteriorEmissions`, so it covers the games in which an emission bound binds.

The objects, all from the Setup:

*   `eN`: a constant feedback Nash equilibrium (`Game.IsConstantFNE`), the noncooperative benchmark
    of [PZ03]. In every valid game it exists and is unique among the strategies constant in the
    stock. Feedback equilibria that depend on the stock are outside this theorem's scope. They
    exist: the sealed solution `stock_dependent_feedback_equilibria_proof` of the challenge
    `stock_dependent_feedback_equilibria` proves that some valid game has a feedback Nash
    equilibrium in locally Lipschitz stationary strategies that depends on the nonnegative stock.
    That statement says nothing about the characteristic function, the Shapley value or the IDP
    built on such an equilibrium, and this claim does not either.
*   `φ_i(S, t)`: the Shapley value of [PZ03] on the characteristic function built on `eN`
    (`Game.shapley eN`).
*   `W_i(e; S, t)`: the cost of player `i` alone in `Γ(S, t)` under the profile `e`
    (`Game.playerCost`), for `e` an optimal profile of the grand coalition in `Γ(S, t)`
    (`Game.IsCooperativeOptimal`): what player `i` bears under cooperation without any transfer.
*   `β_i(t)`: the IDP of [PZ03], (4), `ρ φ_i(S^I(t), t) - d/dt φ_i(S^I(t), t)` along the cooperative
    stock `S^I(t)` under an optimal profile `eI` of `Γ(S^0, 0)` (`Game.idp eN eI`,
    `Game.coopStock`).

Defined in the claim file (`Claims/ShapleySidePayments.lean`): with `a = π / (γ (ρ + δ))`
(`nashThreshold`, from the sealed claim `minimax_shapley_shift`), `x_i = ē_i / a`,
`g(x, k) = x²/2 - max(x - k, 0)²/2` (`kink`),

  `D_n(x) = (1/(n-1)) Σ_{k=1}^{n-1} g(x, k) - (n/2) max(x - 1, 0) - min(x, n)²/2`  (`transferIndex`),

  `τ_i = γ a² / ρ · (D_n(x_i) - (1/n) Σ_j D_n(x_j))`  (`transfer`),

and `e^I_i = max(0, ē_i - n a)` (`coopEmission`), the emission of player `i` in the grand
coalition's optimum. For `n = 1`, `τ = 0` whatever `D_1` is (Lean reads `1/0` as `0`; the mean
removes `D_1`). Every property of the shape of `D_n` stated below is for `n ≥ 2`; it fails for
`n = 1`, where the sum is empty and `D_1(x) = -min(x, 1)²/2 - max(x - 1, 0)/2`.

## Statement

In every valid game a constant feedback Nash equilibrium `eN` exists, and it is the unique one
(`isConstantFNE_iff` in `lean/LoopGT/Domains/PollutionShapley/Lemmas/Value.lean`, a lemma of the
domain, proved outside this theorem). Moreover:

1.  **Shapley value = own cooperative cost + a constant side payment.** For every such `eN`, every
    `S`, `t`, every optimal profile `e` of the grand coalition in `Γ(S, t)` and every player `i`:
    `φ_i(S, t) = W_i(e; S, t) + τ_i`. The `τ_i` sum to `0`. Positive `τ_i`: player `i` pays.
2.  **The IDP.** For every optimal profile `eI` of `Γ(S^0, 0)`, every `i` and every `t ≥ 0`:
    `β_i(t) = γ/2 (e^I_i - ē_i)² + π S^I(t) + ρ τ_i`, player `i`'s instantaneous cost under
    cooperation plus a constant flow `ρ τ_i`.
3.  **Who pays whom.** `ē_i ≤ ē_j` implies `τ_j ≤ τ_i`; strictly, `τ_j < τ_i`, if moreover
    `ē_i < ē_j`, `ē_i < n a` and `ē_j > a`. (For `n ≥ 2`, `D_n` is `0` on `[0, 1]`, strictly
    decreasing on `[1, n]` with slope at most `-n/2`, and equal to `-n(8n - 7)/12` on `[n, ∞)`.
    For `n = 1`, `τ = 0`, so part 3 holds trivially whatever `D_1` is.)
4.  **When no payment is needed.** `τ_i = 0` for every `i` if and only if every `ē_i ≤ a`, or every
    `ē_i ≥ n a` (`InteriorEmissions`), or all `ē_i` are equal. The inequalities are not strict.
    `InteriorEmissions` says that the unconstrained optimum of every coalition is feasible. It
    does not say that every emission is strictly inside its bounds: a player with `ē_i = n a`
    emits `e^I_i = 0` in the grand coalition's optimum, at its lower bound, which is active there.
    Example: `n = 2`, `a = 1`, `ē = (2, 3)`. The capacities differ and are not all at most `a`,
    and the cooperative emissions are `(0, 1)`, so player `0`'s lower bound is active. Yet every
    `ē_i ≥ n a = 2`, so `τ = (0, 0)`.
5.  **Sign of the IDP.** In every valid game with `n ≤ 4`, `β_i(t) ≥ 0` for every `i` and
    `t ≥ 0` (and every optimal `eI`). For every `n ≥ 5` some valid `n`-player game has a player
    with `β_i(0) < 0` (in the proof: `ρ = δ = γ = 1`, `π = 2`, so `a = 1`, `S^0 = 0`,
    `ē = (x, 0, ..., 0)` with `x = 7/3` for `n = 5`, where `β_0(0) = -2/15`, and `x = (n-1)/2` for
    `n ≥ 6`).

Also: some valid game has `τ ≠ 0` (`n = 2`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0, 2)`:
`τ = (3/4, -3/4)`), and some valid game has `n ≤ 4`, so that neither `Holds` is vacuous.

So the Shapley value of [PZ03] is self-financing, with each player bearing exactly its own
cooperative cost, in three cases only:
*   when no player emits at the Nash equilibrium (every `ē_i ≤ a`);
*   when the unconstrained optimum of every coalition is feasible (every `ē_i ≥ n a`). At
    equality, `ē_i = n a`, player `i` emits zero under cooperation, at an active lower bound, as
    in the example `ē = (2, 3)` of part 4;
*   in the symmetric game (all `ē_i` equal).

In every other game it needs a constant stream of transfers, and these run from players with smaller maximal emissions `ē` to
players with larger ones: those that cooperation asks to abate more are compensated by those that
abate less. When the payments are large enough, an IDP flow becomes negative: the player is paid
more, at that instant, than it bears. This happens for some game exactly when `n ≥ 5`.

A negative `β_i(t)` is a negative instantaneous allocated cost: at that instant the scheme pays
player `i` a net amount above its own flow cost. It is not a failure of time consistency, since
the IDP still sums along the cooperative path to the Shapley value in every subgame
(`Game.idp`, [PZ03] (4)). It matters for implementation: the player receives money at that
instant rather than bearing a share of the cost.

Part 5's witness has players with `ē_j = 0`, but a negative IDP does not need them. Outside the
theorem, by exact rational arithmetic from the formula of part 2 (not proved in Lean as an
instance, trust level L5 for this example only): `n = 6`, `a = γ = 1`, `S^0 = 0`,
`x = (3, 7/6, 7/6, 7/6, 7/6, 7/6)`, where every player emits at the Nash equilibrium
(`x_j > 1`), gives `β_0(0) = -215/432 < 0`. The Reviewer of round 1 found the same value by a
brute-force computation of the Shapley value.

Lean: `LoopGT.PollutionShapley.ShapleySidePayments.Stmt_shapleySidePayments`, stated as
`Witness family (∃ i, τ_i ≠ 0) ∧ Witness family True ∧ Holds family True (parts 1 to 4) ∧
Witness family (n ≤ 4) ∧ Holds family (n ≤ 4) (β ≥ 0) ∧ ∀ n ≥ 5, Witness family (n players ∧ some
β_i(0) < 0)`. No predicate of the Core expresses the equalities of parts 1 and 2, so they stand in
`Holds`.

## Why it holds (sketch)

At `eN`, `v(K, S, t) = |K| π S/(ρ+δ) + γ a²/ρ · w(K)` with
`w(K) = Σ_{l∈K} g(x_l, |K|) + |K| Σ_{l∉K} max(x_l - 1, 0)`: members emit `max(0, ē_l - |K| a)`,
outsiders their Nash emission `max(0, ē_l - a)`. The Shapley value of the first part of `w`, a
game additive over players with size-dependent terms, follows from counting coalitions by size;
that of the second part, a cut game, is `(Σ_l p_l - n p_i)/2` (as in `minimax_shapley_shift`).
After an Abel summation, `φ_i(w) = min(x_i, n)²/2 + Σ_l max(x_l - n, 0) + D_n(x_i) - mean D_n`,
and the first two terms are player `i`'s own cooperative flow cost. Every optimal cooperative
profile equals the constant optimum almost everywhere, which gives part 1; part 2 is the IDP of
an affine function of the stock. For `n = 1`, `τ = 0` and parts 3 to 5 are immediate; take
`n ≥ 2`. For `1 ≤ x ≤ y ≤ n`, `g(y, k) - g(x, k) ≤ (y² - x²)/2` gives
`D_n(y) - D_n(x) ≤ -(n/2)(y - x)`, which with the two constant pieces gives parts 3 and 4. For
part 5, `D_n ≤ 0`, so `β_i(t) ≥ γ a² (min(x_i, n)²/2 + (1 - 1/n) D_n(x_i))`, and with
`D_n(x) ≥ x - 1/2 - (n/2)(x - 1) - x²/2` on `[1, n]` this is at least `γ a²` times
`x²/4 + 1/4`, `(x² - 2x + 4)/6` or `(x - 3)²/8` for `n = 2, 3, 4`. For `n ≥ 6`,
`D_n(x) ≤ -(n/2)(x - 1)` on `[1, n]` gives `β_0(0) ≤ γ a² (n - 1)(5 - n)/8 < 0` at
`x = (n-1)/2`; `n = 5` is the exact value `-2/15` at `x = 7/3`.

## Baseline

*   [PZ03] treats the interior case only: its closed forms (6) to (15) come from first-order
    conditions (`domains/pollution_shapley/findings.md`). Its IDP (15), for three players,
    `π S^I(t) + 9 π²/(2 γ (ρ+δ)²)`, equals each player's instantaneous cooperative cost
    `γ/2 (3a)² + π S^I(t)`, so in the interior case no side payment is needed. [PZ03] does not
    remark on this. Its introduction names "how to design transfer mechanisms" as the issue that
    the Shapley allocation addresses, but it computes no transfer. Part 4's case
    `InteriorEmissions` (every `ē_i ≥ n a`, equality included) is therefore a short corollary of
    [PZ03]. The rest of the claim concerns the games outside it, in which the unconstrained optimum
    of some coalition is infeasible and a bound cuts it off. No source found treats them
    (`domains/pollution_shapley/frontier.md`).
*   [LPHBA18] apply the model of [PZ03] to CO2 emissions and restate its closed forms. I read
    Sections 2 and 4.1 (model and IDP): the IDP (35) is the interior formula with `n² π²`, and no
    binding bound, transfer or sign of the IDP is discussed there.
*   [BT13] and [BT14], two versions of one work by Benchekroun and Taherkhani. They allocate the
    cost of pollution reduction by a time-consistent Shapley value and study how it changes when
    countries adapt, that is, when their damages change. The Reviewer of round 1 names this work
    the closest follow-up that uses the Shapley value of [PZ03] and its IDP. Each version has its
    own record in `sources.json`.
    *   [BT13], the working paper, CIREQ Cahier 03-2013 (May 2013). I read it in this round. Its
        model is that of [PZ03] with damages `π_i S` ((1) to (3)). After the interior cooperative
        and Nash solutions it says "We shall focus on interior solutions and therefore assume that"
        `π/(γ(ρ+δ)) ≤ ē_i` for all `i`, with `π = Σ_j π_j` ((8), (11)). With common damages this
        is `InteriorEmissions`, equality included. Its value functions, Shapley value ((13), (14))
        and IDP ((15)) are derived under (11), and Appendix A starts from the first-order
        conditions "for an interior solution". It computes no side payment and does not compare
        the Shapley value with a player's own cooperative cost. Of the IDP it studies only the
        derivatives in the damage parameters (Sections 4 and 6), not the sign of the IDP itself. The
        interior restriction that this baseline relies on is the working paper's.
    *   [BT14], the journal article. I read only its abstract (Springer, EconPapers), which
        mentions no binding bound, no side payment and no IDP. I did not read its text. It is in
        `unverified_sources`, and nothing in this claim rests on what the journal text contains.
        If it treated binding bounds or compared the Shapley value with own cooperative cost, parts
        1 to 4 could be partly known. The recheck of this unit (`review_recheck.md`, run
        `20261206T195306Z-reviewer-claude-code-1566`) reports that it read a copy of the journal
        article and found the same assumption at its (11). That is the recheck's reading, not mine.
*   The sealed claim `minimax_shapley_shift` compares two Shapley values of this model. This claim
    compares the Shapley value with the outcome without transfers. The two are different
    questions, but they share the cut-game step.
*   That an IDP can be negative is a known concern for IDPs in general. I found it mentioned in
    search results for other models (multistage games, randomly switching payoffs) but read none
    of those papers, so they are not cited here. For this model no source found states the sign of
    the IDP outside the interior case.

## Sources

*   [PZ03] L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation of pollution
    cost reduction*, Journal of Economic Dynamics and Control 27(3) (2003) 381-398,
    https://doi.org/10.1016/S0165-1889(01)00053-7.
*   [LPHBA18] M. Luqman, S. Peng, S. Huang, A. Bibi and N. Ahmad, *Cost allocation for the problem
    of pollution reduction: a dynamic cooperative game approach*, Economic Research-Ekonomska
    Istraživanja 31(1) (2018) 1717-1736, https://doi.org/10.1080/1331677X.2018.1515642
    (open copy https://hrcak.srce.hr/file/316734; Sections 2 and 4.1 read).
*   [BT13] H. Benchekroun and F. Taherkhani, *Adaptation and the Allocation of Pollution Reduction
    Costs*, Cahier 03-2013, CIREQ, Université de Montréal (2013),
    https://cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf (working paper; read).
*   [BT14] H. Benchekroun and F. Taherkhani, *Adaptation and the Allocation of Pollution Reduction
    Costs*, Dynamic Games and Applications 4(1) (2014) 32-57,
    https://doi.org/10.1007/s13235-013-0085-8 (journal version; abstract read, text not read).
