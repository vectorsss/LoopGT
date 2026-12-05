# Review: `shapley_side_payments`

Reviewer run `20261205T031506Z-reviewer-claude-code-d97b`, round 1. Unit reviewed:
`domains/pollution_shapley/claims/shapley_side_payments.json` and
`lean/LoopGT/Domains/PollutionShapley/Claims/ShapleySidePayments.lean`, as of commit `51313ab`.

Order of work: I read `claim.md` and the claim unit, did my own literature search and wrote
`review_literature.md`, and only then read the rest of `results/shapley_side_payments/`, the
proof files and the Explorer's `review_refutation.md`. I did not open
`domains/pollution_shapley/frontier.md`. Nobody was watching the run, so I decided everything
below myself.

## Summary of the claim

In every valid game of the sealed Setup (the model of [PZ03], Section 5, any `n ≥ 1`, no
interiority assumption), at the constant feedback Nash equilibrium:

1. the Shapley value of player `i` in every subgame is its own cost under any optimal cooperative
   profile, plus a constant `τ_i = γa²/ρ · (D_n(x_i) - mean D_n)`;
2. the IDP is the player's instantaneous cooperative cost plus `ρ τ_i`;
3. a larger `ē` never pays more, strictly under a stated condition;
4. `τ = 0` exactly when all `ē_i ≤ a`, or all `ē_i ≥ n a`, or all `ē_i` are equal;
5. the IDP is nonnegative for `n ≤ 4`, and for every `n ≥ 5` some game has a negative IDP at
   `t = 0`.

## Soundness

### Verification

`python -m loopgt audit pollution_shapley` (run in this review, exit 0):
`LoopGT.PollutionShapley.ShapleySidePayments.shapleySidePayments` is `proved`, with axioms
`propext`, `Classical.choice`, `Quot.sound` and no literature axioms. Every other target of the
domain is `proved` too. The proof (`Proof.lean`, line 527) is
`theorem shapleySidePayments : Stmt_shapleySidePayments`. There are no certificates and no
checker, so I had nothing to run `verify` on. Trust level L1, as stated.

### Faithfulness

The statement uses only the sealed Setup's objects: `Game.shapley`, `Game.playerCost`,
`Game.IsConstantFNE`, `Game.IsCooperativeOptimal`, `Game.idp`, `Game.coopStock`,
`Game.emissionCost`, `Game.damageCost`, `Game.InteriorEmissions`, and the sealed
`nashThreshold`. I read the Setup's definitions (`Setup.lean`, lines 60-264):

* `idp` is [PZ03]'s (4), `ρ φ_i(S^I(t), t) - d/dt φ_i(S^I(t), t)`, with the derivative taken
  within `[0, ∞)`;
* `playerCost` is the player's own discounted cost under a profile;
* `IsCooperativeOptimal` is optimality of the grand coalition over all admissible profiles.

So "own cooperative cost" and "IDP" in the text mean what they say. The claim's definitions,
`kink`, `transferIndex`, `transfer` and `coopEmission`, are explicit closed forms. None hides
an assumption.

The statement is a conjunction of Core predicates:

* `Holds family True (...)` sits beside `Witness family True`, and
  `Holds family (n ≤ 4) (...)` beside `Witness family (n ≤ 4)`, as rule 2 requires;
* `Witness family (∃ i, τ_i ≠ 0)` shows that the side-payment part has content;
* part 5's existence is a `Witness` for each `n ≥ 5`.

As the claim says, no Core predicate expresses the equalities of parts 1 and 2, and `Holds` is
the natural form. Parts 1 and 2 quantify over every constant FNE and every optimal profile, not
over a convenient choice of them. The restriction to equilibria constant in the stock is the
Setup's own (`IsConstantFNE`), and the first paragraph of `claim.md` states it. The uniqueness of
that equilibrium, which `claim.md` and `summary.md` state, is not part of this theorem. It is
proved in the domain, as `isConstantFNE_iff` in `Lemmas/Value.lean`, line 97.

### Independent checks, including the Explorer's refutation attempt

The Explorer (`review_refutation.md`) found no counterexample. It gives three instances and a
table. I recomputed every one of them with my own script,
`runs/20261205T031506Z-reviewer-claude-code-d97b/scratch/check.py`. It works in exact rational
arithmetic straight from the Setup's definitions:

* constant profiles and the closed-form discounted stock;
* coalition members at the pointwise optimum `max(0, ē_l - |K| a)` and outsiders at
  `max(0, ē_l - a)`;
* a singleton at its Nash cost, and the Shapley sum over all `2^n` coalitions;
* `β_i = ρ φ_i - (∂φ_i/∂S) Ṡ^I`.

The script does not use the claim's formula to compute `φ`. It uses it only to compare.

* `n = 1`, `ρ = δ = γ = 1`, `π = 2`, `ē = (0)`: `τ = 0`, `β_0(0) = 0`. Confirmed.
* `n = 2`, same parameters, `ē = (0, 2)`: brute-force `φ - W = (3/4, -3/4) = τ`. Confirmed.
  This is the claim's `Witness` for `τ ≠ 0`.
* `n = 5`, `ē = (7/3, 0, 0, 0, 0)`, `S^0 = 0`: `β_0(0) = -2/15`. Confirmed.
* The table for `n = 6..11` at `x = (n-1)/2`: I get the same values, `-5/6`, `-13/7`,
  `-203/64`, `-43/9`, `-267/40`, `-195/22`. All confirmed and negative.
* 3000 random games, `n = 1..6`, random rational `ρ, δ, γ, π`, `ē` on and off the kinks
  `k a`. I checked part 1 (at `S = 0`), `Σ τ = 0`, part 2 at `t = 0`, both orders of part 3,
  and both directions of part 4. There were 0 failures, and no negative IDP with `n ≤ 4`.
* Exhaustive grids with `a = 1`, step `1/6` (step `1/3` for `n = 4`), `x_i ∈ [0, n + 1]`: the
  minimum of `β(0)` is `0` for `n = 2, 3, 4`.

So nothing in the refutation report refutes the claim, and I found no counterexample myself.
The Lean proof covers what numerical tests cannot: irrational parameters, optimal profiles that
differ from the constant optimum on null sets, and all `t ≥ 0`.

### Honest labelling

* The title, the five parts of the statement, the scope (constant FNE only, stock-dependent
  equilibria excluded) and the trust level are right.
* The proof sketch's ingredients are cited or standard: the cut-game Shapley value, with a
  pointer to `minimax_shapley_shift`, and Petrosjan's IDP formula.
* The interior case of part 4 is correctly called "a short corollary of [PZ03]".

Two textual statements claim more than is proved, or claim something false (Required changes 1
and 2):

* the shape of `D_n` is stated for every `n`, but it holds and is proved only for `n ≥ 2`;
* `summary.md` claims priority it does not have.

### Source records

* I read [PZ03] from the copy in `notes/sources/pz2003.pdf`, text extracted: the title page with
  PII `S0165-1889(01)00053-7`, the introduction on page 383, Section 5 on page 391, and
  Section 5.6 with (15) to (17) and Proposition 2. The quotation "how to design transfer
  mechanisms so that each player would be better off under cooperation (after transfer)" is on
  page 383.
* (15) reads `β_i(t) = π S^I(t) + 9π²/(2γ(ρ+δ)²)`, `i = 1, 2, 3`. It equals
  `γ/2 (3a)² + π S^I(t)`, as `claim.md` says.
* [PZ03] makes no remark that this equals each player's own cost.
* I read [LPHBA18] from https://hrcak.srce.hr/file/316734. The authors, title, venue, volume,
  pages and DOI are printed there, and (35) is `π y^I(t) + n²π²/(2γ(ρ+δ)²)`, the interior
  formula, as `claim.md` says.
* `evidence.md` cites Wu, Tur and Ye, arXiv:2504.12059, which has no record (Required change 3).

## Significance

* **Novelty (criterion 4).** My search (`review_literature.md`) found no source that computes
  any of the following for [PZ03]'s model when an emission bound binds: the Shapley value, its
  gap to each player's own cooperative cost, the direction of these payments, or the sign of the
  IDP.
  * Every follow-up I read keeps the interior assumption or changes the model: Benchekroun and
    Taherkhani (2014, working paper read, interior by its (11)), Liu et al. (2016), Gromova and
    Plekhanova, and Wu, Tur and Ye (2025).
  * The strongest baseline is [PZ03] itself. In the interior case, its (14) and (15) imply,
    though [PZ03] does not say so, that the Shapley IDP is each player's own instantaneous
    cost. That is part 4's interior case, a corollary.
  * The rest is new: the closed form of `τ` in every game, the exact characterisation of the
    games that need no transfer, the direction of the payments, and the exact threshold `n = 5`
    for a negative IDP.
  * It answers, for the allocation [PZ03] proposes, the question [PZ03]'s introduction poses
    ("how to design transfer mechanisms"). That question has a motivation independent of the
    proof.
* **Meaningful (criterion 5).** Binding bounds are not a corner here.
  * A bound binds in the grand coalition when `ē_i < n a`. Since `n a` grows with `n`, any
    heterogeneous game with several players and a small emitter is in this region.
  * The transfers are nonzero on an open set of parameters.
  * The negative IDP does not need the witness's non-emitters. For `n = 6`, `a = γ = 1`, I find
    `β_0(0) = -215/432 < 0` at `x_0 = 3` with every other `x_j = 7/6 > 1`, where every player
    emits at the Nash equilibrium. The same holds for `n = 8` and `n = 10` (`check.py` in my
    run directory, and `robust.py` beside it).
* **Standard argument (criterion 6).** The proof's steps are each standard:
  * the linear-state reduction to pointwise minimisation;
  * the Shapley value of a game additive over members with size-dependent terms;
  * the cut game;
  * an Abel summation.

  But criterion 6 discounts a known argument only when the conclusion does not change at
  instances people care about. Here it changes. [PZ03]'s case needs no transfer and has a
  nonnegative IDP. Outside it, transfers are needed and run from small to large emitters, and
  from five players on the IDP can be negative. The exact threshold `n = 5`, with the extremum
  `-2/15` at `x = 7/3`, needs a piecewise-quadratic optimisation rather than a substitution.

**Strongest reason for a lower grade that I considered.** The two sibling claims of this
domain, `minimax_shapley_shift` and `price_of_anarchy`, were graded `INCREMENTAL` for using
the same linear-state reduction followed by a short computation. Is this claim another such
computation?

**Why it fails.**

* The siblings' new content was one formula, whose effect needed a corner: a player who emits
  nothing at Nash. Or it was a single worst case.
* This claim gives the complete Shapley allocation of the model in every valid game, and three
  qualitative conclusions that [PZ03]'s interior case hides. Transfers are needed exactly
  outside three named cases, they have a sign pattern, and the IDP turns negative from
  `n = 5`, in games where every player emits.
* That is a first answer to a question the source poses, valid on an open, interpretable part
  of parameter space.

**My confidence in the grade is medium.**

* I could not read the journal version of Benchekroun and Taherkhani (2014), only its working
  paper.
* The Russian-school proceedings on time consistency were mostly unreadable to my fetches.
* A general remark that Shapley IDPs can be negative may exist in that literature. It would not
  touch the closed form or the threshold.

## Required changes

1.  [wording] State `n ≥ 2` wherever the shape of `D_n` is stated.
    `claim.md` (part 3's parenthetical), `summary.md` ("an explicit function that is `0` on
    `[0, 1]`, strictly decreasing on `[1, n]` and constant on `[n, ∞)`"), the `claim` field of
    `result.json`, and the module docstring of `Claims/ShapleySidePayments.lean` state these
    properties for every `n`.
    * For `n = 1` they are false: the sum in `transferIndex` is empty, so
      `D_1(x) = -min(x, 1)²/2 - max(x - 1, 0)/2`. That is `-x²/2` on `[0, 1]`, not `0`, and
      `-x/2` on `[1, ∞)`, not constant. Exact values for `x = 0, 1/2, ..., 3`: `0, -1/8, -1/2,
      -3/4, -1, -5/4, -3/2`.
    * Every lemma on the shape of `D_n` in `Index.lean` carries `2 ≤ n`.
    * The theorem is not affected, since `τ = 0` for `n = 1`, and `claim.md` already says so.

    Done when: each of these four places restricts the description of `D_n`, including the
    value `-n(8n-7)/12` on `[n, ∞)` in `claim.md`, to `n ≥ 2`, or adds that for `n = 1` the
    transfer is `0` whatever `D_1` is.
2.  [wording] Drop or narrow the claim of priority in `summary.md`.
    "These are the first statements about the Shapley allocation of this model outside the
    interior case" is wrong. The sealed claim `minimax_shapley_shift` already states, in every
    valid game and therefore when bounds bind, the exact gap between [PZ03]'s Shapley value and
    the von Neumann-Morgenstern one, and the gap between their IDPs. `claim.md` itself names it
    as sharing the cut-game step.

    Done when: `summary.md` no longer says "first statements about the Shapley allocation", or
    narrows it to what no earlier source or claim gives: the closed form of the Shapley value
    and of its side payments, and the sign of its IDP, when a bound binds. If it keeps a
    priority statement, it names `minimax_shapley_shift`.
3.  [wording] Add a source record for Wu, Tur and Ye, arXiv:2504.12059.
    `evidence.md` ("Searches") cites "Wu, Tur and Ye, arXiv:2504.12059" as one of the two
    closest results, and `sources.json` has no record of it. Every source that the result's own
    files cite needs one (`docs/source_records.md`). What the arXiv abstract page shows:
    authors Yilun Wu, Anna Tur, Peichen Ye; title "Sustainable cooperation on the hybrid
    pollution-control game with heterogeneous players"; arXiv 2504.12059 (math.OC, v1, 16 April
    2025); no journal venue listed. Its `read` must say how far the Researcher read it, and
    `uses` stays empty, with a `note`.

    Done when: `sources.json` has a well-formed record of this text with `"arxiv":
    "2504.12059"` and `python -m loopgt status` accepts it, or `evidence.md` no longer cites it.

## Source checks

| Source | Text read | Record |
|---|---|---|
| [PZ03] L. Petrosjan, G. Zaccour, "Time-consistent Shapley value allocation of pollution cost reduction", JEDC 27(3) (2003) 381-398, DOI 10.1016/S0165-1889(01)00053-7 | yes: the copy `notes/sources/pz2003.pdf` (title page, introduction, Section 5, Section 5.6 with (15)-(17), Proposition 2); PII on the title page matches the DOI | right: authors, full names, title, venue, year, DOI; `model`, Section 5, and `contains_result`, Section 5.6 (15), say what the text says there (the interior case of part 4 follows from (15)) |
| [LPHBA18] M. Luqman, S. Peng, S. Huang, A. Bibi, N. Ahmad, "Cost allocation for the problem of pollution reduction: a dynamic cooperative game approach", Economic Research-Ekonomska Istraživanja 31(1) (2018) 1717-1736, DOI 10.1080/1331677X.2018.1515642 | yes: https://hrcak.srce.hr/file/316734, text extracted; title page and Section 4.1, (32)-(37) | right: authors, full names, title, venue, pages, year and DOI as printed; (35) is the interior formula with `n²π²` as the note says; empty `uses` with a note is correct |
| Wu, Tur, Ye, arXiv:2504.12059 | arXiv abstract page and HTML Sections 1-5.1, through a fetch agent | missing: cited in `evidence.md` without a record (Required change 3) |

## Suggestions

* Cite `isConstantFNE_iff` (`Lemmas/Value.lean`) where `claim.md` and `summary.md` say that the
  constant FNE is unique, so that a reader sees that this statement is proved too, outside this
  theorem.
* Part 5's witness uses players with `ē_j = 0`, which reads as a corner. A sentence that the
  IDP is negative also when every player emits at the Nash equilibrium would strengthen the
  case for relevance: for example `n = 6`, `a = γ = 1`, `x = (3, 7/6, ..., 7/6)`, with
  `β_0(0) = -215/432` by my exact computation. A Lean witness of it would be stronger still.
* Discuss Benchekroun and Taherkhani (2014) as a second baseline. It is the closest follow-up
  that uses [PZ03]'s Shapley value and IDP in closed form. It has heterogeneous damages `π_i`,
  and its working paper assumes interior emissions ((11)), computes no side payment and does
  not discuss the IDP's sign.
* Say what a negative `β_i` means for implementation. It is a negative instantaneous allocated
  cost, i.e. a net payment to player `i` above its own flow cost, not a violation of time
  consistency. One line would prevent a reader from taking it as a failure of [PZ03]'s IDP.
* `evidence.md` lists the unused hypotheses `0 ≤ x` in `Index.lean` and `Formula.lean`. They
  are harmless, and dropping them would make the lemmas reusable.

## Unverified sources

* H. Benchekroun and F. Taherkhani, "Adaptation and the Allocation of Pollution Reduction
  Costs", Dynamic Games and Applications 4(1) (2014) 32-57, DOI 10.1007/s13235-013-0085-8.
  * The journal text is paywalled. I read only its EconPapers record (abstract), and the
    working paper (CIREQ Cahier 03-2013, May 2013) in full.
  * If the journal version, unlike the working paper, treated binding emission bounds or
    compared the Shapley value with own cooperative cost, it could lower the grade. I think
    this unlikely (confidence high): the abstract matches the working paper, which assumes
    interior solutions throughout.

## Source records

```json
[
  {"authors": ["H. Benchekroun", "F. Taherkhani"],
   "title": "Adaptation and the Allocation of Pollution Reduction Costs",
   "venue": "Dynamic Games and Applications 4(1), pages 32-57",
   "year": 2014, "doi": "10.1007/s13235-013-0085-8", "arxiv": null,
   "links": ["https://econpapers.repec.org/RePEc:spr:dyngam:v:4:y:2014:i:1:p:32-57",
             "http://www.cireqmontreal.com/wp-content/uploads/cahiers/03-2013-cah.pdf"],
   "read": "abstract",
   "note": "Journal version: abstract only (EconPapers). The working paper, CIREQ Cahier 03-2013 (second link), was read in full by the Reviewer: the model of [PZ03] with damages pi_i S, interior emissions assumed ((11)), sensitivity of the Shapley value and its IDP to pi_i; no binding bound, no comparison with own cooperative cost, no sign of the IDP. The journal version might differ.",
   "uses": []}
]
```

The strongest reason to reject that I considered is a counterexample to any part, especially
part 5's threshold or part 4's "only if". Neither my exact brute-force check nor the Explorer's
found one, and the Lean audit proves the statement. The verdict is not `APPROVE` only because of
the three wording changes above. None of them touches the theorem.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: REVISE
