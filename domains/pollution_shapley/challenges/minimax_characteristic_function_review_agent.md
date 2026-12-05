# Review of `pollution_shapley@minimax_characteristic_function`

Reviewer: Setup Reviewer, run `20261205T093719Z-setup_reviewer-claude-code-437f`
(claude-code, claude-opus-5-5). The question, [PZ03] (read in full from the copy
in `notes/sources/pz2003.pdf`: Sections 2 to 5 and the appendix) and the JSON
file were read before the Lean files; the notes written then are in the run
directory, `notes_question.md`.

Files reviewed:

*   `domains/pollution_shapley/challenges/minimax_characteristic_function.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/MinimaxCharacteristicFunction.lean`
    (unchanged since the earlier, approved round; reviewed again in full)
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/MinimaxCharacteristicFunction/Calibration.lean`
    (new in this round)

Builds: `lake build LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction`
and `lake build LoopGT.Domains.PollutionShapley.Challenges.MinimaxCharacteristicFunction.Calibration`
both complete successfully. `python -m loopgt freeze check`: frozen files OK.
Both Lean files import only the Setup (which brings the Core) and, for the
calibration, the challenge itself.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `stmt` (kind `conjecture`, no `lower` or `upper` side) | none: `Witness family True ∧ Holds family True (∀ S t ≥ 0, IsConvexMinimaxGame G S t)` | none: [PZ03] sets the von Neumann-Morgenstern option aside (Section 4.2) and proves nothing about it; the frontier lists no bound for this model | right: a conjecture needs no baseline, and the JSON file cites none |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `worstCost G K e S t` | [PZ03], Section 4.2 ("the left-out players maximize the cost of the considered coalition") | right | `sSup` of `Game.coalitionCost K e'` over admissible `e'` equal to `e` on every member of `K`. The outsiders choose admissible paths (`0 ≤ e_j ≤ ē_j`, measurable), as the question says. The set is nonempty when `e` is admissible and bounded above for a valid game (integrand bounded by a constant times `e^{-ρ(τ-t)}`; a non-integrable integrand would give `0`, also bounded), so `sSup` is never its default. |
| `minimaxCharFun G K S t` | [PZ03], Section 4.2 ("the minimum guaranteed cost") | right | `sInf` over admissible `e` of `worstCost K e`: inf over `K`'s paths outside, sup over the outsiders' paths inside, the guaranteed (upper) value for costs. No case split: singletons get their guaranteed cost, not `F_i`. `v(∅) = 0` (empty sum). `v(I)` equals `Game.coalitionValue Finset.univ`. No `eN` parameter, so it does not depend on the Nash equilibrium. |
| `IsConvexMinimaxGame G S t` | [PZ03], Proposition 2, (18); the Setup's `Game.IsConvexGame` | right | `v(K ∪ M) + v(K ∩ M) ≤ v(K) + v(M)` for all `K, M`, overlapping pairs included: the direction for costs ("strongly subadditive"). |
| `stmt` | the question, first part ("Is the resulting cooperative game convex for costs") | right | Every valid game, no `InteriorEmissions`, every subgame with `S ≥ 0`, `t ≥ 0` (the time domain and stock domain of the Setup, as in `Stmt_convexGame` and `IsConstantFNE`). `Witness` conjunct rules out vacuity (`AGENTS.md`, rule 2). The second part of the question is not stated; see Open choices 4. |
| Module docstring of the challenge | [PZ03], Sections 3, 4.2, 5, Proposition 2 | right | Quotes Section 4.2 accurately; the claims about dominance of `ē_j`, inf-sup = sup-inf, and `v(I)` match my own computation (`notes_question.md`). One imprecision, Suggestion 1. |
| `gameA`, `gameB`, `eNA` | the misreadings' instances A and B; [PZ03], (11) for `eN` | right | Both valid; `gameB` has `ē_0 = 0 < n π / (γ (ρ + δ)) = 1`. `eNA = 3/2 = ē_i - π / (γ (ρ + δ))`, (11). |
| `Stmt_witness` (kind `witness`) | `docs/domain_packs.md`, "Calibration of a challenge" | right | `stmt` quantifies over every valid game with condition `True`; both instances are valid, and `gameB` lies outside `InteriorEmissions`, so the class is not only the closed-form games. |
| `Stmt_outsidersMaximise` (distinguish, misreading 1) | Section 4.2 vs Section 3, Step 3 | right | `charFun eNA {0} 0 0 = nashCost eNA 0 0 0 = 13/8 < 15/8 = v^M({0})` (both values checked by hand). Outsiders at Nash, at their (dominant) best reply `3/2`, or minimising their own cost all give `13/8`, so the strict inequality fails under each variant. |
| `Stmt_outsidersOppose` (distinguish, misreading 2) | Section 4.2 (min over `K`, max over `I \ K`) | right | The admissible profile `(3/2, 0)` costs `{0}` only `7/8`; under the misreading `v^M({0})` would be an infimum over all admissible profiles, at most every such cost, so no profile could cost strictly less. |
| `Stmt_worstCaseFinite` (distinguish, misreading 3) | [PZ03], Section 5 (`0 ≤ e_i ≤ ē_i`); the question ("admissible emissions") | right | `worstCost` against the constant `3/2` is `15/8` and `v^M({0}) = 15/8`. Without `e_j ≤ ē_j` for the outsiders the set is unbounded and `sSup` gives `0`; without the bound or measurability for the members a non-integrable member path gives cost `0` and `sInf` gives `≤ 0`. Either way a conjunct fails. Dropping measurability for the outsiders alone cannot raise the supremum (a non-integrable path contributes no stock), so it is not a misreading with an effect. |
| `Stmt_singletonGuaranteed` (distinguish, misreading 4) | von Neumann-Morgenstern definition vs [PZ03], Step 4 | right | `15/8 - 13/8 = 1/4 = (n - 1) a² / (γ ρ)`. With the case split copied, `v({0})` would be `nashCost` and the difference `0`. |
| `Stmt_costDirection` (distinguish, misreading 5) | [PZ03], Proposition 2, (18) and the remark after it | right | `IsConvexMinimaxGame gameA 0 0`. In the direction for payoffs, `K = {0}`, `M = {1}` gives `15/4 ≤ 3`, false, so the target would fail under the misreading. |
| Calibration module docstring | the misreadings | right | Values `15/8`, `13/8`, `7/8`, `3`, the member emissions `3/2` and `1` and the costs `7/8` and `3/2` all agree with my computation. The argument for misreadings 6 to 8 is correct (below). |
| JSON file | `docs/domain_packs.md`, "Challenges" | right | `kind: conjecture`, no sides, a `witness` target and five `distinguish` targets, each `note` naming its misreading. |

## Misreadings

| Misreading | Ruled out by | Verdict |
|---|---|---|
| 1. Outsiders not maximising (Nash, best reply, own-cost coalition) | `Stmt_outsidersMaximise` | ruled out |
| 2. Infimum over the whole profile | `Stmt_outsidersOppose` | ruled out |
| 3. Admissibility dropped (bound or measurability) | `Stmt_worstCaseFinite` | ruled out |
| 4. Singleton keeps its Nash cost | `Stmt_singletonGuaranteed` (also `Stmt_outsidersMaximise`) | ruled out |
| 5. Convexity in the direction of payoffs | `Stmt_costDirection` | ruled out |
| 6. Convexity weakened to subadditivity or one pair | no target; checked by reading | not a required change: `IsConvexMinimaxGame` quantifies over all `K, M`. The weakened predicate is implied by the intended one, so a fact true of the intended and false of the weakened one would exhibit a game that is not convex for costs, i.e. refute `stmt`. By my computation (`notes_question.md`) and the calibration's, `stmt` is true, so no true distinguishing target exists and none can be asked for. |
| 7. Shapley comparison on a narrower family, or equality | cannot be stated from the challenge's definitions | not applicable: the challenge defines no Shapley value on `minimaxCharFun` |
| 8. IDP reusing `Game.idp`, or the wrong trajectory | cannot be stated from the challenge's definitions | not applicable: the challenge defines no IDP on `minimaxCharFun` |

The challenge cannot be satisfied trivially: the condition is `True` and
`Stmt_witness` gives valid instances, and `minimaxCharFun` is not constant
(`v(∅) = 0`, `v({0}) = 15/8`, `v({0,1}) = 3` in `gameA`, from
`Stmt_worstCaseFinite` and `Stmt_costDirection`).

## Required changes

none

## Suggestions

1.  [wording] In the challenge's docstring, "The characteristic function",
    the sentence saying that the integrand is nonnegative and that the stock
    stays in `[0, S + Σ_j ē_j / δ]` needs `S ≥ 0`, which `stmt` assumes; it
    could say "from `S ≥ 0`". Boundedness, the point of the sentence, holds
    for every `S`. (The earlier round made the same suggestion; the file is
    sealed content and was not changed, which is fine.)
2.  The stated part is very likely true by a short argument: with `ē_j`
    dominant for the outsiders, `v^M(K) = k a S + (1/ρ)[k a Σ_j ē_j -
    Σ_{i∈K} g_i(k)]`, `g_i(k) = max_{x∈[0,ē_i]} (k a x - γ x²/2)` convex and
    nondecreasing in `k`, so `v^M` is submodular. The open content of Q11 is
    its second part. The owner may want to register the comparison of the
    Shapley values and of the IDPs as a question of its own, with Lean
    counterparts of `Game.shapley` and `Game.idp` on `minimaxCharFun`;
    misreadings 7 and 8 already give a candidate formula,
    `φ^M_i - φ^PZ_i = a/(2ρ) (Σ_j m_j - n m_i)`, `m_j = min(ē_j, a/γ)`.
    This is outside the unit.

## Open choices

1.  Information structure of the outsiders: [PZ03] does not fix it for the
    von Neumann-Morgenstern option. The challenge uses open-loop admissible
    paths, with the outsiders knowing the whole path of `K`. Since `ē_j` is
    dominant, feedback or nonanticipative outsiders give the same value; the
    docstring says so.
2.  Order inf-sup (upper value), matching "the minimum guaranteed cost" of
    Section 4.2; equal to sup-inf here by the same dominance.
3.  Singletons use the same formula as every coalition, not their Nash cost,
    as the question replaces the characteristic function as a whole.
4.  Scope: only the first part of Q11 (convexity for costs) is stated; the
    comparison of the Shapley values and IDPs, which asks for a description
    rather than a proposition, is left out and said to be left out
    ("What is left out"). A solution therefore answers the first part only.
5.  Domain of the subgames: every valid game, no `InteriorEmissions`, every
    `S ≥ 0` and `t ≥ 0`, matching "for the games of the Setup" and the
    sealed `Stmt_convexGame`.
6.  Misreading 6 is excluded by the definition's `∀ K M`, checked by
    reading, since no true `distinguish` target can separate it (above).

## Doubts for a human

none

VERDICT: APPROVE
