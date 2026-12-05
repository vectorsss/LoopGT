# Setup review (agent): pollution_shapley

Reviewer role: Setup Reviewer, run `20261203T005448Z-setup_reviewer-claude-code-0fff`.

Source: L. Petrosjan and G. Zaccour, *Time-consistent Shapley value allocation
of pollution cost reduction*, Journal of Economic Dynamics & Control 27(3)
(2003) 381-398, doi:10.1016/S0165-1889(01)00053-7, cited as [PZ03]. Read in
full from `notes/sources/pz2003.pdf`; the formulas of pp. 384 and 391-397 were
read from page images, since the text layer drops the Greek letters. My notes
from the source, written before I opened the Setup, are in the run directory
(`source_notes.md`).

Unit: `domains/pollution_shapley/domain.json`,
`lean/LoopGT/Domains/PollutionShapley/Setup.lean`,
`lean/LoopGT/Domains/PollutionShapley/Statements.lean`.

Checks run:

*   `python -m loopgt selftest pollution_shapley`: "checkers pass their
    fixtures". The unit has no checkers.
*   `python -m loopgt status`: ledger OK.
*   `lake build LoopGT.Domains.PollutionShapley.Statements`: succeeds.
*   A scratch file in the run directory elaborates `Stmt_nonempty` with the
    witness `n = 1`, `ρ = δ = γ = π = 1`, `ē = 0`, `S^0 = 0`. It also prints
    `Game.shapley` to confirm that the weights are
    `↑(n - k)! * ↑(k - 1)! / ↑n!`, with the factorials taken in `ℕ` and then
    cast.
*   I checked the closed forms by hand against the Setup's definitions, not
    only against the source's HJB equations. For constant emissions,
    `∫_t^∞ e^{-ρ(τ-t)} π S(τ) dτ = π S/(ρ+δ) + π Σ e/(ρ(ρ+δ))`. Each
    coalition problem therefore separates into one quadratic minimisation per
    instant, with marginal damage `kπ/(ρ+δ)`. This gives (7), (11) and (13)
    as optima, and (6), (10) and (12) as values of `coalitionCost`. (12) at
    `k = 1` is (10) and at `k = n` is (6). By symmetry (14) is `v(I)/3`.
    (15) is (4) applied to (14) along (8).
*   I checked (18) at one common `(S, t)`. The difference is
    `π²(k-x)(l-x)(4-3k-3l)/(2γρ(ρ+δ)²) ≤ 0` for every `n`, so the
    statement for every `n` is true.
*   Proposition 1 without `InteriorEmissions` still holds. The optimum is the
    projection onto `[0, ē_i]`, which is constant, so `v` is affine in `S`
    and `φ` is differentiable and bounded along `S^I`.

## Degenerate instances

| Instance | Source passage that rules it out | Field of `Valid` |
|---|---|---|
| no players, `n = 0` | Sec. 2: "player `i` (`i = 1, ..., n`)"; Def. 1 | `numPlayers_pos` |
| a player without strategies, `ē_i < 0` | Sec. 5: "`0 ≤ e_i ≤ ē_i`" | `maxEmission_nonneg` |
| `γ ≤ 0` | Sec. 5: "`γ_i > 0`" (one common `γ`, see Open choices) | `costCoeff_pos` |
| `π ≤ 0` | Sec. 5: "`π > 0`"; Sec. 2: `D'(S) > 0` | `damageCoeff_pos` |
| `ρ ≤ 0` | Sec. 2: `ρ` is the discount rate of an infinite-horizon cost; (6), (10), (12), (14) divide by `ρ` | `discountRate_pos` |
| `δ ≤ 0` | after (1): `δ` is the natural absorption rate; (8), (A.2) divide by `δ` | `absorptionRate_pos` |
| `S^0 < 0` | Sec. 2: `S(t)` is "the stock of accumulated pollution" | `initialStock_nonneg` |
| `n ≠ 3` in (14), (15) | Sec. 5.5: "From now on ... only three players" | not `Valid`: the condition `numPlayers = 3` of the two statements (right, since Secs. 2 to 5.4 allow any `n`) |
| closed-form emissions below `0`, `ē_i < nπ/(γ(ρ+δ))` | the source never states this condition (see Open choices) | not `Valid`: the condition `InteriorEmissions` of the closed-form statements |

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Game` | Secs. 2, 5 | right | one `γ`, one `π`, a vector `ē`, `S^0`, `ρ`, `δ`; Sec. 5: "all parameters are identical for all players but one (`ē_i`)" |
| `Game.Valid` | Secs. 2, 5 | right | the seven fields match my list of degenerate instances, and it adds nothing the source does not have |
| `Emissions`, `constEmissions` | Sec. 2 `e_i(t)` | right | |
| `Admissible` | Sec. 5 `0 ≤ e_i ≤ ē_i` | right | measurable paths; the bound is required at all times, which does no harm |
| `emissionCost` | Sec. 5 `C_i = γ/2 [e_i - ē_i]²` | right | |
| `damageCost` | Sec. 5 `D_i = πS` | right | |
| `stock` | (1) | right | variation of constants; agrees with (8), `S^N` and `S^K` for constant emissions |
| `coalitionCost` | Step 1, Step 3 objective `Σ_{i∈K} ∫_t^∞ e^{-ρ(τ-t)} {C_i + D_i} dτ` | right | every member bears `πS`; integrable for admissible profiles, so Lean's junk value 0 cannot occur |
| `playerCost` | Sec. 2 `W_i`; Step 2 | right | |
| `FixesOutside` | Step 3 "`e_j = e_j^N` for `j ∈ I\K`" | right | |
| `IsConstantFNE` | Step 2, Sec. 5.2, (9), (11) | right | a stationary feedback Nash equilibrium in strategies that do not depend on the stock, checked in every subgame with `S, t ≥ 0`. Deviations by arbitrary admissible paths: since the others' strategies do not depend on the state, this is exactly the feedback condition. For every valid game there is exactly one such equilibrium (the projection of (11) onto `[0, ē_i]`) |
| `coalitionValue` | Steps 1, 3: `F(I,S,t)`, `F(K,S,t)` | right | `sInf` over a nonempty set that is bounded below whenever `eN` is admissible; `0` for `K = ∅` |
| `IsCoalitionOptimal`, `IsCooperativeOptimal` | Steps 1, 3: `e^K`, `e^I` | right | |
| `nashCost` | Step 2 `F_i(S,t)` | right | |
| `charFun` | Step 4 | right | singletons take `F_i`, other coalitions take `F(K)`; `v(∅) = 0` (Step 5 needs it) |
| `shapley` | Step 5 | right | weights checked by elaboration |
| `coopStock` | Sec. 3 `S^I(t)`, (8) | right | the result does not depend on which optimal `eI` is used (an optimum is unique up to a null set, which does not change the stock) |
| `idp` | (4) | right | `derivWithin` on `[0, ∞)`: the right derivative at `t = 0` |
| `IsIDP` | Def. 1, (2) | right | requires integrability, which closes the Lean junk-integral loophole |
| `IsTimeConsistentIDP` | Def. 2, (3) | right | IDP plus (3) for all `t ≥ 0`, along `S^I`; the proof of Prop. 1 reads it this way |
| `IsConvexGame` | Prop. 2, (18) | right | inequality for costs, one `(S, t)`, all `K, M` |
| `InteriorEmissions` | not in the source; implied by Sec. 5 deriving (6) to (15) from first-order conditions under `0 ≤ e_i` | right | `ē_i ≥ nπ/(γ(ρ+δ))` for all `i` gives `e^K_i ≥ 0` for every `k ≤ n`; `e_i ≤ ē_i` holds automatically since `π > 0`. It is used as a statement condition only, not in `Valid` |
| `family` | | right | |
| `Stmt_nonempty` | nonempty target | right | `Witness family True`; witness elaborated |
| `Stmt_grandCoalition` | (6), (7) | right | value independent of `eN`, as `FixesOutside univ` fixes nothing |
| `Stmt_cooperativeStock` | (8) | right | |
| `Stmt_nashEquilibrium` | (10), (11) | right | under `InteriorEmissions`, which is stronger than what (11) needs; harmless for a calibration |
| `Stmt_coalitionValue` | (12), (13) | right | for every `K`, including `∅` and `I`; existence of an FNE stated |
| `Stmt_shapleyThreePlayers` | (14) | right | |
| `Stmt_idpThreePlayers` | (15) | right | |
| `Stmt_timeConsistentIDP` | Prop. 1, (17) | right | for every valid game, as Prop. 1 is general; true without the interior condition (see above) |
| `Stmt_convexGame` | Prop. 2, (18), Appendix | right | for every `n`, as the Appendix argues with `|I| = n`; true at one common `(S, t)` |
| `domain.json` targets | | right | one `nonempty` target and eight calibrations, names match `Statements.lean` |

Every `Holds` has a `Witness` beside it for the same condition. Every
statement that quantifies over all `eN` or all `eI` also states that one
exists.

## Checkers

The unit has no checkers, so there are no checks or fixtures to tabulate.

## Source records

| Source | Text read | Record |
|---|---|---|
| Petrosjan, Zaccour, JEDC 27(3) 381-398, 2003 | yes, in full (`notes/sources/pz2003.pdf`) | right: authors and full names, title, venue, volume 27, issue 3, pages and year 2003 agree with the PDF and with Crossref; the DOI matches the PII printed on p. 381; the link `https://doi.org/10.1016/S0165-1889(01)00053-7` resolves (HTTP 200) to Elsevier's linkinghub page for PII S0165188901000537; `read: full` is accurate |

## Required changes

none

## Suggestions

1.  `Stmt_nashEquilibrium` could be stated under the condition that (11)
    needs, `ē_i ≥ π/(γ(ρ+δ))`, instead of the stronger `InteriorEmissions`.
    The calibration would then cover the source's formula wherever it is
    right. This is not required, since a calibration under a stronger
    condition is still the cited formula.
2.  A short lemma-level target saying that the constant FNE is unique would
    show that the "for every `eN`" form of (12), (14), (15) and (18) is not
    hiding several characteristic functions. My hand argument says it is
    unique, so nothing depends on this.

## Open choices

*   **Scope.** The Setup covers the model of Sec. 5 (quadratic `C_i`, linear
    `D_i`, common `γ` and `π`) for any `n ≥ 1`. The general convex model of
    Sec. 2 is out of scope, and so are the alternative characteristic
    functions discussed in Sec. 4.2.
*   **`γ_i > 0` is read as one `γ > 0`.** The text says every parameter but
    `ē_i` is common, and every formula uses `γ` without an index.
*   **The constraint `0 ≤ e_i ≤ ē_i` stays in the model, and the closed forms
    are stated under `InteriorEmissions`.** The source imposes the constraint
    and computes interior solutions without stating when they are interior.
    I agree with this choice: putting interiority into `Valid` would add an
    assumption the source does not make, and dropping the constraint would
    change the model the source writes down.
*   **Equilibria constant in the stock.** Step 2 says "any feedback Nash
    equilibrium", and Sec. 5.2 looks for a stationary one and finds a
    constant one. `IsConstantFNE` covers these, and nonconstant stationary
    equilibria are not covered. The characteristic function is
    parameterised by the equilibrium, as Sec. 4.2 allows.
*   **Open-loop admissible paths for coalition optimisation and for
    deviations.** For deterministic problems, with state-independent
    strategies for the others, the value is the same as with feedback
    controls.
*   **Subgames are restricted to `S ≥ 0`, `t ≥ 0`.**
*   **`v(∅) = 0`.**
*   **`v({i})` is the Nash cost `F_i`**, as Step 4 says. It equals `F({i})`
    at an equilibrium.
*   **(2) is a Lebesgue integral with integrability required, and a
    time-consistent IDP is also an IDP.**
*   **The derivative in (4) is taken within `[0, ∞)`.**
*   **Proposition 2 is stated for every `n` and at one common `(S, t)`**,
    as (18) says. The Appendix's proof instead evaluates four different
    stocks.
*   **`δ > 0` and `ρ > 0`.** The source never writes these signs. It does
    divide by `δ` and `ρ`, and it names them an absorption rate and a
    discount rate.

## Doubts for a human

none

VERDICT: APPROVE
