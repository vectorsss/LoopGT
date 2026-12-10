# Setup review (agent): maximin_share

Reviewer: Setup Reviewer, run `20261210T002137Z-setup_reviewer-claude-code-fba9`,
independent of the Modeler. Date: 2026-12-10.

Source: the owner's statement of the question `mms_three_agents_goods`
(`notes/sources/maximin_share/mms_three_agents_goods_statement.md`, read in
full, cited as [S]), and the report on its literature, read in full. For the
calibration I read the two papers that the unit cites, in the copies beside the
statement: [FST21], arXiv:2104.04977v2, Sections 1, 2 and 7, and [FN22],
arXiv:2205.05363v1, Sections 1 to 3.3. My notes on the source, written before I
opened the unit, are in the run directory (`notes_source.md`).

Unit: `domains/maximin_share/domain.json`,
`lean/LoopGT/Domains/MaximinShare/Setup.lean`,
`lean/LoopGT/Domains/MaximinShare/Statements.lean`.

Commands run:

*   `python -m loopgt selftest maximin_share`: "checkers pass their fixtures"
    (the unit has no checkers).
*   `python -m loopgt status`: ledger OK. `python -m loopgt freeze check`:
    frozen files OK.
*   `lake build LoopGT.Domains.MaximinShare.Statements` and
    `lake build LoopGT.Domains.MaximinShare`: both complete. The only warnings
    are the eight `sorry` of `Proofs.lean`, which is not part of the unit: no
    target is proved yet, and this review judges what the targets say.
*   `lake env lean` on a scratch file of the run directory (`Check.lean`), no
    errors. It proves three things from the Setup alone: `NeverExceeds family
    (fun _ => True) exceedsGap (1 - ℓ)` is equivalent to "every valid instance
    has an allocation with `v_i(A_i) ≥ ℓ * MMS_i` for every `i`";
    `ExceedsInLimit family (fun _ => True) exceedsGap (1 - u)` is equivalent to
    "for every `r > u` some valid instance has no `r`-MMS allocation"; and the
    supremum and the infimum in `Instance.mms` are attained for three agents.
    Printed with their types, the fractions of the statements are real numbers.
*   A brute force over the `3^9` partitions of the instance of [FST21],
    Section 2 (`bf.py`): the maximin shares are 40, 40, 40, and the largest `r`
    is exactly `39/40`.

## Degenerate instances

| Instance | Passage of the source that rules it out | Field of `Valid` |
|---|---|---|
| no agents, or any number but three | [S], Definitions: "$n$ agents; here $n = 3$" | excluded by the type: `family.Inst` is `Instance 3` |
| an item of negative value (a chore) | [S], Definitions: "a real value $v_i(j) \ge 0$" | `value_nonneg` |
| infinitely many items | [S], Definitions: "a finite set $M$ of items" | excluded by the type `Fin numItems` |
| an agent without strategies | does not arise: the model has no strategies, and every instance has an allocation | nothing to exclude |

The Setup admits these, and so does [S], so they are no gaps: no items or fewer
than three ("any finite number of items"), an agent who values every item `0`,
and an agent whose maximin share is `0`. An instance in which every maximin
share is `0` has an `r`-MMS allocation for every `r`, so it witnesses no upper
bound.

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Instance` | [S]: finite set `M`, `n` agents, real `v_i(j)` | right | any number of items, zero included; real values |
| `Instance.Valid` | [S]: `v_i(j) ≥ 0` | right | this property and no other |
| `Instance.Partition` | [S]: "a partition of $M$ into $n$ bundles", "every item is given to exactly one agent, and a bundle may be empty" | right | a function from items to bundles is a labelled partition with empty bundles allowed; all items are allocated |
| `Instance.bundle` | [S]: `A_k`, `B_k` | right | the fibre of `k` |
| `Instance.bundleValue` | [S]: "the sum of the values of its items" | right | additive; the empty bundle has value `0` |
| `Instance.mms` | [S]: `MMS_i = max min_k v_i(B_k)` | right | maximum outside, minimum inside, over all `n` bundles, in agent `i`'s own values; not the proportional share, against which the report warns. Finite nonempty index types for `n = 3`, so no junk value |
| `Instance.IsMMSAllocation` | [S]: `v_i(A_i) ≥ r * MMS_i` for every `i` | right | weak inequality, any real `r`, agent `i` gets bundle `i`, a product and no division, so a share of `0` does no harm |
| `Instance.HasMMSAllocation` | [S]: "has an $r$-MMS allocation" | right | the allocation is chosen after the instance and serves all agents |
| `family` | [S]: "every instance with three agents" | right | |
| `exceedsGap` | [S], the quantity; [FST21], Section 1.1 (`Gap`) and Section 7 (`δ_3`) | right | no `(1 - δ)`-MMS allocation. Both directions of the question unfold to [S]'s words (above), with `r > u` strict, as in [S] |
| `Stmt_nonempty` | none: the non-emptiness target | right | says that a valid instance with three agents exists |
| `Stmt_mmsIsGreatest` | [S], the maximin share in words; [FN22], Definition 1; [FST21], Definition 6 | right | `mms` belongs to the set and bounds it from above |
| `Stmt_mmsLeProportional` | [FN22], Proposition 7, `MMS_i ≤ PS_i` | right | `n = 3`, the part about goods. A minimum and a maximum in the wrong order would fail it |
| `Stmt_fewItems` | the definition; [FN22], Section 1, "fewer goods than agents" | right | true for every real `r`; the proportional share in place of `mms` would fail it |
| `Stmt_allButOneSame` | [FST21], Proposition 7 | right | `n = 3`; the case of "all agents" is included |
| `Stmt_nineItems` | [FST21], Theorem 1 and Section 2; Theorem 3 for `39/40` from below | right | the docstring says which theorem gives which half; the brute force confirms both for this instance |
| `Stmt_nineItemsGap` | [FST21], Theorem 1, `Gap(3, 9) ≥ 1/40` | right | follows from `Stmt_nineItems`; it ties `exceedsGap` to the known bound and would fail with the sign reversed |
| `Stmt_exceedsGapMonotone` | `lean/LoopGT/Core.lean`, "Worst cases over a family" | right | needs `MMS_i ≥ 0`, which `Valid` gives |
| `domain.json` | `docs/domain_packs.md` | right | one `nonempty` target, seven `calibration` targets; each names its statement; no checkers |

Every `Holds` has its `Witness` for the same condition. The literature's lower
bound `11/12` is left out of the targets, and the docstring gives the reason:
its proof is computer assisted.

## Source records

| Source | Text read | Record |
|---|---|---|
| U. Feige, A. Sapir, L. Tauber, *A Tight Negative Example for MMS Fair Allocations*, WINE 2021 | yes, the arXiv version, Sections 1, 2 and 7 | right: authors, title, pages and DOI agree with Crossref, the arXiv id and version with arXiv, and both links open. Crossref dates the volume 2022; the record has the year of the conference and its note says so |
| U. Feige, A. Norkin, *Improved maximin fair allocation of indivisible items to three agents*, 2022 | yes, Sections 1 to 3.3 | right: authors, title, year, arXiv id and version agree with arXiv, and the link opens |

## Required changes

none

## Suggestions

1.  [wording] `setup_review.md` and the module docstring of `Setup.lean` say
    that [S] is "quoted in full". The quotation is word for word, but it leaves
    out the section "References" of [S]; "its question, definitions and what
    answers it" would be exact.
2.  [wording] The module docstring of `Setup.lean`, "The quantity of the
    question", could recall that a claim through `NeverExceeds` states
    `Witness family (fun _ => True)` beside it (`AGENTS.md`, rule 2).
3.  [wording] The table of degenerate instances in `setup_review.md` could list
    infinitely many items, which the type `Fin numItems` excludes.

## Open choices

*   **The gap in place of `r`.** [S] asks for a smallest value over the
    instances and the Core states largest ones, so the Setup states `1 - r`. The
    two sides change places; nothing else changes.
*   **An upper bound in the limit.** [S] shows an upper bound `u` by one
    instance that serves every `r > u`; the Setup suggests `ExceedsInLimit`,
    where the instance may depend on `r`. Both say that the quantity is at most
    `u`, and one instance implies the other form.
*   **The number of agents** is a parameter of `Instance`, and `family` sets it
    to three, as [S] does.
*   **Items and agents** are numbered from `0`. No definition uses the order.

[S] itself fixes the real values, the complete allocations, the empty bundles
and the range of `r`, and the Setup follows it.

## Doubts for a human

none

VERDICT: APPROVE
