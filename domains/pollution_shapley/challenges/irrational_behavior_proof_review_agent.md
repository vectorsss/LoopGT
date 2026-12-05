# Review of the challenge `pollution_shapley@irrational_behavior_proof`

Reviewer: Setup Reviewer, run `20261205T114628Z-setup_reviewer-claude-code-dcc1`
(Claude Code, claude-opus-5-5). Unit: `challenges/irrational_behavior_proof.json`,
`Challenges/IrrationalBehaviorProof.lean`,
`Challenges/IrrationalBehaviorProof/Calibration.lean`. The sealed Setup was not
reviewed again.

Order of work: notes on what a faithful statement must say, from the question
alone (`runs/<run>/notes_question.md`); then [IK10] from its page on
cyberleninka (an OCR of the printed article, formulas partly garbled); then the
three files, the Setup definitions they use (`nashCost`, `idp`, `coopStock`,
`IsConstantFNE`, `IsCooperativeOptimal`, `IsTimeConsistentIDP`) and
`Holds`/`Witness` of `Core.lean`.

## The question and the statement

The question is a yes-or-no question over every valid game; `kind` is
`conjecture`, with no side and no baseline, which is right: there is no value to
improve.

`stmt` unfolds to: `Witness family (fun _ => True)` and, for every valid game,
a constant feedback Nash equilibrium and an optimal cooperative profile from
`(S^0, 0)` exist, and for every such `eN`, `eI`, every player `i` and every
`t ≥ 0`, the discounted IDP is interval integrable on `[0, t]` and

`∫_0^t e^{-ρτ} idp eN eI i τ dτ + e^{-ρt} nashCost eN i (coopStock eI t) t ≤ nashCost eN i S^0 0`.

This is the question's inequality: direction `≥` for costs; weak; `F_i =
nashCost` (the Nash cost-to-go, valued at time `t`, so `e^{-ρt}` brings it back
to `0`, as in [IK10], (26), with `t_0 = 0`); `β_i = idp`, the IDP (4); the tail
evaluated at the cooperative stock `S^I(t)` ([IK10]: "subgames ... with initial
conditions `(x^N(t), t)` on the coalitional trajectory", which for the one
coalition `I` is the cooperative trajectory); `t` over `[0, ∞)`; the whole
family, with no `InteriorEmissions`, no fixed `n`, no equal bounds.

Compared with the version approved in the previous round, the definitions are
unchanged in substance: `stmt` is now built from three named parts,
`gameClass := fun _ => True`, `deviationCost` and `ConditionAt`, whose
unfolding is the earlier `stmt` word for word.

Checks of step 3 of the role:

*   Not trivially satisfiable or refutable: the condition is not constant in
    the game (on `game2` it holds with slack `(1 - e^{-1})/8`, on `game1` with
    equality), and `gameClass` excludes no valid game.
*   The extra conjuncts add no route to a solution the question does not
    mean: the existence of `eN` and `eI` is known for every valid game
    (`exists_isConstantFNE`, `isCooperativeOptimal_coop`), and the interval
    integrability of `e^{-ρτ} idp` on `[0, t]` is part of
    `IsTimeConsistentIDP`, which the Setup's calibration target
    `Stmt_timeConsistentIDP` proves for every valid game and every such `eN`,
    `eI`. So `¬ stmt` can only be a game where the inequality itself fails.
*   `∀` over `eN` and `eI` rather than the specific ones: the constant FNE is
    unique (`isConstantFNE_iff`) and all optimal cooperative profiles give the
    same stock (`coopStock_eq`), so this is the question.
*   Imports: the challenge imports only the Setup; the calibration imports
    only the challenge. Both build.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (conjecture) | `stmt` | the question, Q9 | right: no baseline to check |

The partial result cited in the docstring and `frontier.md` ([IK10], Section 5,
(26) and (27), proved under first-order formulas, so under the interior
condition) is context, not a baseline; it agrees with what I read of [IK10].

## Calibration

| Target | Kind | What it says | Misreading ruled out | Verdict |
|---|---|---|---|---|
| `Stmt_witness` | witness | `game1`..`game4` are valid members of `gameClass`, `game3`, `game4` outside `InteriorEmissions`; `game1`, `game2` have an `eN` and an `eI` | vacuity of the quantifiers over `eN`, `eI` in the targets below | right |
| `Stmt_costDirection` | distinguish | `game2`, `t = 1`: `ConditionAt` holds and `F_0(S^0,0) - deviationCost = (1 - e^{-1})/8 > 0` | 1 (`≤`): strict slack makes the `≤` form false | right |
| `Stmt_cooperativeStock` | distinguish | `game2`, `t = 1`: `coopStock = 0`, Nash stock `1 - e^{-1}`, and with `F_0` at the Nash stock the right side exceeds `F_0(S^0, 0)` | 2 (Nash stock): the misread condition is false where the intended one holds | right; I rechecked the excess `(1 - e^{-1})(4e^{-1} - 1)/8 > 0` |
| `Stmt_discounting` | distinguish | `game1`, `t = 1`: equality, and both misread right sides (no `e^{-ρt}`, no `e^{-ρτ}`) exceed `F_0(S^0, 0)` | 3; the variant "F at time 0" is the same proposition, as the model is autonomous | right |
| `Stmt_weakInequality` | distinguish | equality at `t = 0` in every game; equality for every `t ≥ 0` on `game1` | 4 (strict): fails at `t = 0` in every game | right |
| `Stmt_wholeFamily` | distinguish | `gameClass` holds of games with `n = 1`, `n = 2`, outside `InteriorEmissions`, with unequal bounds | 5 (narrowed family) | right; the predicate passed to `Holds` adds no narrowing either (read directly) |
| `Stmt_nashNotShapley` | distinguish | `game2`, `t = 1`: slack `(1 - e^{-1})/8`, `F_0(S^I(1),1) = 5/8 ≠ 1/2 = φ_0(S^I(1),1)`, `φ_0(S^0,0) < deviationCost` | 6: `φ` on the left makes the condition false; `φ` on the right gives slack `1/8`, contradicting the second conjunct | right |
| `Stmt_theIDP` | distinguish | `game1`, `t = 1`: `perturbedIDP = idp + 2e^{-τ} - 1` is an IDP (`IsIDP`) and with it the right side exceeds `F_0(S^0, 0)` by `e^{-1} - e^{-2}` | 7 (every IDP) | right; I rechecked `∫_0^∞ (2e^{-2τ} - e^{-τ}) = 0` and `∫_0^1 = e^{-1} - e^{-2}` |
| `Stmt_nashNotGuaranteed` | distinguish | `game2`: `F_0(S^0,0) = 5/8`, while against player 1 at `ē_1` every admissible path of player 0 costs at least `7/8` (attained) | 8 (max-min cost): the guaranteed cost is `≥ 7/8 ≠ 5/8` | right; I rechecked the `7/8` |

The kinds the doc requires for a conjecture are present: `witness`, and at
least one `distinguish`. Every misreading of the task has a `distinguish`
target; none is left uncovered. The instances' closed forms (`F = S/2 + 3/8`
on `game1`; `F_i = S/2 + 5/8`, `φ_i = S/2 + 1/2`, `β_i = 1/2` on `game2`) agree
with my own computation from [PZ03], (6) to (15).

## Source records

The challenge has no `sources.json`; its citations are in its docstrings.

| Source | Text read | Verdict |
|---|---|---|
| [PZ03], DOI 10.1016/S0165-1889(01)00053-7 | not again (the sealed Setup's source; record checked in the Setup review) | right |
| [IK10], Contributions to Game Theory and Management 3 (2010) 171-181, cyberleninka link | yes, the OCR on the linked page | right for authors, title, journal, year and the content of (21), (24) to (26) and the remarks after (26); volume and pages are not printed on the page, so not checked |
| [Y06], IGTR 8(4) (2006) 739-744, DOI 10.1142/S0219198906001223 | no (the docstring says so) | consistent with [IK10]'s reference list (IGTR 8, 739-744) |

## Required changes

none

## Suggestions

1.  The docstring of `Stmt_nashNotShapley` could say explicitly that the
    reading "`φ_i` on the right side" leaves the condition true on `game2`
    and is told apart only by the value of the slack, not by the truth of the
    condition there.
2.  As the previous round noted, in this model `F_i - φ_i` is constant in
    `(S, t)` (both are affine in `S` with slope `π/(ρ+δ)` and do not depend on
    `t`), so with Proposition 1 the condition reduces to `φ_i(S^0, 0) ≤
    F_i(S^0, 0)`, individual rationality of the Shapley value, which
    subadditivity of `v` for costs gives. `frontier.md` could record this
    after a solution; it is outside the unit.

## Open choices

1.  `∀` over every constant FNE `eN` and every optimal cooperative profile
    `eI` from `(S^0, 0)`, with existence conjuncts, rather than the specific
    ones; equivalent by uniqueness.
2.  Interval integrability of the discounted IDP on `[0, t]` is part of the
    condition, as in `IsTimeConsistentIDP`; known for every valid game by the
    Setup's calibration, so it adds no way to refute.
3.  The inequality is weak; the OCR of [IK10], (26), prints `>`, but equality
    at `t = t_0` rules the strict reading out.
4.  The condition is taken from `(S^0, 0)` only, `t_0 = 0`, as the question
    states it.

## Doubts for a human

none

VERDICT: APPROVE
