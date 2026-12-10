# Review of the challenge `maximin_share@mms_three_agents_goods`

Run `20261210T005841Z-setup_reviewer-claude-code-4dfe`, Setup Reviewer, review of the content and
the calibration together.

Unit:

*   `domains/maximin_share/challenges/mms_three_agents_goods.json`
*   `lean/LoopGT/Domains/MaximinShare/Challenges/MmsThreeAgentsGoods.lean`
*   `domains/maximin_share/challenges/mms_three_agents_goods/calibration.json`
*   `lean/LoopGT/Domains/MaximinShare/Challenges/MmsThreeAgentsGoods/Calibration.lean`

What I read, in this order:

1.  The question, as the task quotes it. My notes on what a faithful statement must say
    (`runs/<run>/notes.md`) were written before I opened any file of the unit.
2.  The JSON file, for its citations, and then the two sources, before the Lean file:
    *   [FST21] U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair
        allocations*, arXiv:2104.04977v2: Sections 1, 2 and 7, and Section 5 in part.
    *   [FN22] U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to
        three agents*, arXiv:2205.05363v1: Sections 1, 2 and 3.1 to 3.5.
3.  The challenge's Lean file with the Setup and the Core, then the calibration.

I recomputed the facts about the calibration's instances by enumerating all allocations
(`runs/<run>/check.py`).

## Sides and baselines

Both sides are about the gap `c = 1 - r`, so they change places with the question's two bounds.

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| `lower` (an upper bound `1 - c` on `r`) | `lowerBaseline = 1/40` | [FST21], Theorem 1: an instance with three agents and nine items in which in every allocation some agent gets at most `39/40` of her MMS, `Gap(3, 9) ≥ 1/40`. Nonnegative additive valuations. | right |
| `upper` (a lower bound `1 - c` on `r`) | `upperBaseline = 1/12` | [FN22], Theorem 12: for three agents with additive valuations over goods, an allocation with `ρ ≥ 11/12`; any number of items. Computer assisted, as the file says. | right |

No newer bound turned up: two web searches found none, and arXiv:2612.06238v1 (3 December 2026)
still gives `39/40` as the upper bound.

## Definitions and statements

| Definition / statement | Source | Verdict | Note |
|---|---|---|---|
| `lowerBaseline`, `upperBaseline` | [FST21], Thm 1; [FN22], Thm 12 | right | See above. |
| `lower c` | question: "an upper bound below `39/40`", "shown by one instance that has no `r`-MMS allocation for any `r > u`" | right | `1/40 < c`, and for every real `b < c` some valid instance with three agents has no `(1 - b)`-MMS allocation. With `u = 1 - c`: for every `r > u` some instance has no `r`-MMS allocation, that is, the quantity is at most `u`. An instance of the kind the question describes proves it. |
| `upper c` | question: "a lower bound above `11/12`", "every such instance has an `ℓ`-MMS allocation" | right | `c < 1/12`, and every valid instance with three agents has a `(1 - c)`-MMS allocation. The conjunct `Witness family (fun _ => True)` is what `AGENTS.md`, rule 2, asks for, and it holds. |
| Predicates and type | JSON file | right | `RaisesLowerBoundInLimit` and `LowersUpperBound` are the predicates the Lean file states. `Rat` loses nothing: the exact value is rational ([FN22], Corollary 11). |
| The relation `exceedsGap` gets weaker as the bound decreases | `Core.lean` | right | On a valid instance every MMS is nonnegative, so an `r`-MMS allocation is `r'`-MMS for `r' ≤ r`. Proved as `lowerMonotone`. |
| No trivial solution | | right | The class is all valid instances with three agents, the condition is `True`, and the quantity is not constant: `unitItems 1` has no gap above any `δ`, `unitItems 3` has gap `0`, `nineItems` has gap `1/40`. No `c < 1/40` wins `upper`, and no `c > 1` wins `lower`. |
| Certificates | JSON file | none | No side names a checker's certificate type. |
| Imports | `docs/domain_packs.md` | right | The challenge imports only the Setup; `Calibration.lean` imports only the challenge. |

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `lowerMonotone` | monotone, lower | The side's `exceedsGap`, on every valid instance, is weaker at `δ' ≤ δ`; `Witness` beside it. | right |
| `upperMonotone` | monotone, upper | The contrapositive, for the same relation. | right |
| `upperFloor` | floor, upper | `¬ upper c` for every `c < 1/40`, by the instance of [FST21], Section 2. The strict form is the right one: that instance does not exceed `1/40` itself, and `¬ upper (1/40)` is open. | right |
| `lowerBaselineHolds` | baseline, lower | `lowerBaseline = 1/40` and `ExceedsInLimit` at it: [FST21], Theorem 1, in the challenge's terms. | right |
| `knownNineItems` | known | The matrices are those of [FST21], Section 2. Enumeration: every MMS is `40` and the largest `r` is exactly `39/40`. | right |
| `gapSides` | distinguish (1) | `¬ upper (-1)` fails if `exceeds` is "no `r`-MMS allocation". The equivalence for `upper` puts `1/12` and `1 - c` in their places; with `inLimit` and `lowerBaselineHolds` it covers the half passages. | right (Suggestions 1 and 2) |
| `inLimit` | distinguish (2) | `lower c` is exactly "`c > 1/40`, and for every `r > 1 - c` some valid instance has no `r`-MMS allocation". `nineItems` exceeds every gap below `1/40` and not `1/40`. | right |
| `everyInstance` | distinguish (3) | `¬ upper 0` fails for "some instance has an `ℓ`-MMS allocation". The equivalence for `¬ lower c`, beside an instance with an `r`-MMS allocation for every `r`, excludes "every instance lacks one". | right |
| `anyNumberOfItems` | distinguish (4) | `upper c` quantifies over every `m : ℕ` and every nonnegative `3 × m` matrix. An instance with ten items is in the class; it has the gap `1/40`. | right |
| `goodsThreeAgents` | distinguish (5) | The chore is not valid and would exceed every positive gap. `¬ lower c` for `c > 1` fails with chores, or with no agents. `inLimit` fixes `Instance 3`. | right |
| `zeroShare` | distinguish (6) | One item has MMS `0` and exceeds no gap, which fails for the ratio, the `sSup` and the strict inequality. | right |
| `maximinShare` | distinguish (7) | Enumeration: four unit items give `1` with the MMS, `3/4` with the proportional share and `1/2` with the share `2`; three unit items have MMS `0` over four bundles. `proportionalItems` is [FN22], Proposition 13, times `3` without its item `e_1`: MMS `36, 36, 33`, largest `r = 1`, and `11/12` with U's proportional share. | right |
| `oneAllocation` | distinguish (8) | Three unit items have an `r`-MMS allocation exactly when `r ≤ 1`, and `¬ upper 0`. Each of the three misreadings fails both. | right |

Each of the eight misreadings is ruled out by the target that names it. Every hypothesis can hold
(`δ' ≤ δ`, `c < 1/40`, `1/40 < c`, `1 < c`, `0 < δ`), and every bound variable ranges over `ℚ`,
`ℝ`, `ℕ`, instances or matrices. No target assumes the answer: the equivalences hold whichever
`c` satisfies `lower` or `upper`. The kinds that `seal` needs for a bound with two sides are there.

## Sources (`mms_three_agents_goods/sources.json`)

| Source | Text read | Record |
|---|---|---|
| [FST21], WINE 2021, LNCS 13112, pp. 355-372, doi 10.1007/978-3-030-94676-0_20, arXiv:2104.04977v2 | the arXiv version, in part (above); not the proceedings | right. Authors, title, pages and DOI match Crossref, the id and version match arXiv, and both links open. Crossref dates the volume 2022; 2021 is the year of the conference. Crossref gives no volume number; `13112` matches how later papers cite it. |
| [FN22], arXiv:2205.05363v1, 2022 | in part (above) | right. Authors, title, year, id and version match arXiv, and the link opens. The note says that the appendices' code was neither read nor run. |

`python -m loopgt status`: ledger OK.

## Builds

`lake build` of `LoopGT.Domains.MaximinShare.Challenges.MmsThreeAgentsGoods`, of its
`.Calibration` and of `.Calibration.Proof`: each completed successfully. The audit table is the
one the task gives; I did not run the audit again.

## Required changes

none

## Suggestions

1.  [wording] The docstring of `Stmt_gapSides`, second item, says that with "no `r`-MMS
    allocation" as the relation and the baseline `11/12`, `c = 2` would win the side. That holds
    with `RaisesLowerBound`, as misreading 1 has it, but not with the side's own
    `RaisesLowerBoundInLimit`: every valid instance has a `0`-MMS allocation, so the value `0 < 2`
    is never exceeded. Naming `RaisesLowerBound` would make it exact. The target is not affected:
    `¬ upper (-1)` and `lowerBaselineHolds` already exclude the relation.
2.  [calibration] `Stmt_gapSides` could state `upperBaseline = 1/12` outright, as
    `Stmt_lowerBaselineHolds` does for `1/40`. With the two baselines swapped, its equivalence is
    unprovable without settling the question, rather than plainly false.

## Open choices

*   **The gap in place of `r`.** The Core states worst cases as largest values, so the challenge
    states `1 - r` and its sides change places. A solver must submit `1 - u` or `1 - ℓ`; the
    module docstring says so.
*   **An upper bound in the limit.** The question shows `u` by one instance that serves every
    `r > u`; in `lower` the instance may depend on `r`. Both say that the quantity is at most `u`,
    one instance implies the other form, and by [FN22], Corollary 11, the minimum over the
    instances is attained.
*   **Rational values of a solution.** The instances have real values; only the bound `c` is
    rational.

## Doubts for a human

none

## Unverified sources

*   U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, WINE
    2021, LNCS 13112, pp. 355-372, DOI 10.1007/978-3-030-94676-0_20. I read the arXiv version
    (arXiv:2104.04977v2) in part: Sections 1, 2 and 7, with Theorem 1 and its proof, and Section 5
    in part; not the proceedings version, so whether it keeps the numbering is unverified.
*   U. Feige and A. Norkin, *Improved maximin fair allocation of indivisible items to three
    agents*, arXiv:2205.05363v1. I read Sections 1, 2 and 3.1 to 3.5, with Theorems 12 and 14 and
    Proposition 13; not the rest of Section 3 or the appendices, and I did not rerun the mixed
    integer program on which the baseline `11/12` rests.

VERDICT: APPROVE
