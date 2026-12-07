# Recheck of `shapley_side_payments` against two texts its review could not read

Run `20261207T085859Z-reviewer-claude-code-64f7`. I extracted both PDFs with `pdftotext -layout`
into the run directory (`benchekroun-taherkhani-2014.txt`, `petrosyan-zaccour-2018.txt`) and read
each from start to end, appendices and reference lists included: [1] is 26 pages, [2] is the 38
pages 595-632. Some formulas come out garbled in the extraction. Every passage cited below was
readable.

I searched the unit for every statement about these two sources: `claim.md`, `summary.md`,
`result.json`, `sources.json`, `review.md`, `review_second.md`, `review_literature.md`,
`evidence.md`, `response.md`, the claim JSON `domains/pollution_shapley/claims/shapley_side_payments.json`
and the statement file `Claims/ShapleySidePayments.lean`. The Lean files and the claim JSON cite
neither source. No baseline, bound or Lean definition of the unit rests on either text. What the
unit says about them is the novelty discussion, the source records and the unverified-source lists.

## [1] Benchekroun and Taherkhani, Dynamic Games and Applications (2014), DOI 10.1007/s13235-013-0085-8

### What the unit says of it

*   `claim.md`, Baseline, [BT13]/[BT14]: the authors allocate the cost of pollution reduction by
    a time-consistent Shapley value and study how it changes when countries adapt, that is,
    when their damages change. The journal abstract mentions no binding bound, no side payment
    and no IDP. *If* the journal text treated binding bounds or compared the Shapley value with
    own cooperative cost, parts 1 to 4 could be partly known. An earlier recheck reported the
    interior assumption at the journal's (11).
*   `claim.md`, on the working paper [BT13] (the same work): the model is that of [PZ03] with
    damages `π_i S`; the authors "focus on interior solutions" and assume
    `π/(γ(ρ+δ)) ≤ ē_i` for all `i`, `π = Σ_j π_j`, which with common damages is
    `InteriorEmissions`, equality included. Appendix A uses first-order conditions "for an
    interior solution". No side payment is computed, the Shapley value is not compared with own
    cooperative cost, and of the IDP only derivatives in the damage parameters are studied, not
    its sign.
*   `sources.json`: authors H. Benchekroun and F. Taherkhani (full names Hassan Benchekroun,
    Farnaz Taherkhani), the title, venue Dynamic Games and Applications 4(1) 32-57, year 2014,
    DOI 10.1007/s13235-013-0085-8, `read: abstract`. The note repeats the earlier recheck's
    report of (11).
*   `review.md` (Unverified sources): confidence "high" that the journal version does not treat
    binding bounds or compare the Shapley value with own cooperative cost. `review_second.md`:
    finding the threshold or the full characterisation in the journal version would lower the
    grade.

### What the text says

*   Title, authors (Hassan Benchekroun, Farnaz Taherkhani, McGill/CIREQ) and DOI
    10.1007/s13235-013-0085-8 are on page 1. The PDF is the online-first version, "© Springer
    Science+Business Media New York 2013". It does not print volume, issue or pages, so the
    `4(1), 32-57` of the record can be neither confirmed nor contradicted from this text. The
    2013 copyright agrees with the online-first date that `review.md` reports from Crossref.
*   Abstract: a time-consistent Shapley value allocation of the cost of pollution reduction and
    its sensitivity to adaptation, modelled as a change in each country's damage function. The
    abstract mentions no emission bound, side payment or IDP. That agrees with the unit.
*   Model, (1)-(3): `Ṡ = Σ e_i − δS`, `C_i(e_i) = γ/2 (e_i − ē_i)²`, `0 ≤ e_i ≤ ē_i`,
    `D_i(S) = π_i S`. Coalition values (6)-(7) are computed under the γ-core assumption. The
    text says this is equivalent to the approach of PZ for the linear-state game (citing Zaccour
    2003).
*   Page 4, after (10): "The cooperative (interior) solution is `e_i = ē_i − π/(γ(ρ+δ))` … We
    shall focus on interior solutions and therefore assume that `π/(γ(ρ+δ)) ≤ ē_i` for all
    `i = 1, …, n` (11)", with `π = Σ π_i` (8). The inequality is not strict. With common
    damages `π_i = π_0` it reads `ē_i ≥ n π_0/(γ(ρ+δ)) = n a`, which is `InteriorEmissions`,
    equality included. This is exactly what the unit says of the working paper, and what the
    earlier recheck reported.
*   Appendix A: "The first-order conditions give, for an interior solution: `e_i = ē_i − V'/γ`".
    Every value function (7), (9), (10), the Shapley value (13)-(14) and the IDP (15) rest on
    it. Appendix B uses (11) explicitly ("since `ē + ρS > nπ/(γ(ρ+δ))` by (11)"), and so do the
    proofs of Proposition 3 and Appendices D and E.
*   IDP: (15) is PZ's `β_j(t) = ρ φ_j − dφ_j/dt` along `S^I`. Section 4 (Propositions 7a, 7b)
    and Section 6 (Proposition 10) study only the signs of the *derivatives* of `β_m` in the
    damage parameters, at `t = 0` and as `t → ∞`. Nothing is said about the sign of `β` itself.
*   Section 6 (quadratic damages) has three players with `η_2 = η_3 = 0` and again uses
    first-order conditions "for an interior solution" (Appendix H).
*   Remark 2: the cooperative game is convex and the Shapley value is in the core, citing PZ
    Proposition 2. This is stated within the interior setting of (11).
*   Nowhere does the text compute a player's own cost under the cooperative profile, compare the
    Shapley value with it, compute a side payment or transfer, treat a binding emission bound,
    or discuss a negative IDP.

### Verdict for [1]

Nothing that the unit says of [1] is contradicted. The journal text has the same interior
assumption (11), non-strict, as the working paper. Its results are about comparative statics in
the damage parameters, not about side payments, binding bounds or the sign of the IDP. The
unit's statement of how far its novelty depends on this source holds. The guarded "if it
treated binding bounds …" in `claim.md` turns out not to apply. The `sources.json` record is
right in authors, title, DOI and year as far as this text shows. Its `read: abstract` is now an
understatement, but it is true of what the Researcher read.

## [2] Petrosyan and Zaccour, Handbook of Dynamic Game Theory (2018), DOI 10.1007/978-3-319-44374-4_12

### What the unit says of it

*   `sources.json`: authors L. A. Petrosyan and G. Zaccour, the title, venue "Handbook of Dynamic
    Game Theory, Springer, pages 595-632", year 2018, the DOI, `read: none`. Note: "Survey
    chapter by the authors of [PZ03] on time consistency, IDPs and the Shapley value in
    cooperative differential games; not read. It may restate the pollution example of [PZ03]
    and may remark on transfers or on the sign of IDPs; unlikely to treat binding emission
    bounds."
*   `review.md` (Unverified sources): "It may restate [PZ03]'s example and the general remark
    that IDPs can be negative, as the 2007 tutorial does." Confidence "medium-high" that it does
    not give the closed form at binding bounds, the self-financing characterisation or the
    threshold `n = 5`. `review_second.md`: finding these in the chapter would lower the grade.
*   `claim.md` and `summary.md` do not discuss the chapter. Only the unverified-source list of
    `summary.md` names it.

### What the text says

*   Chapter 13, pages 595-632, "© Springer International Publishing AG, part of Springer Nature
    2018", T. Başar and G. Zaccour (eds.), DOI 10.1007/978-3-319-44374-4_12. Authors Leon A.
    Petrosyan and Georges Zaccour. This matches the record.
*   Contents: literature background; a general differential game; a refresher on cooperative
    games (α-, β-, γ- and δ-characteristic functions, the δ-CF "attributed to Petrosjan and
    Zaccour (2003)", in which left-out players keep their Nash actions; the Shapley value and
    the core); time consistency and the IDP (Definitions 2-4, (13.13)-(13.15)); strong time
    consistency; games of random duration. It is a survey chapter on time consistency, IDPs and
    the Shapley value, as the record says.
*   Section 5.3 is a three-player pollution example, but not the model of [PZ03]. It has benefit
    `α e_i − e_i²/2`, damages `φ_i x` that differ across players, `x(0) = 0`, and no upper bound
    on emissions. The cooperative and Nash emissions (13.18) and `e_i^nc = (α(r+δ) − φ_i)/(r+δ)`
    are the unconstrained first-order solutions. The text computes the δ-CF values, the Shapley
    value of each player, notes that the game is convex so the Shapley value is in the core, and
    gives the IDP `α_i(t) = r Sh_i(x*(t)) − d/dt Sh_i(x*(t))`, "independently of the functional
    forms".
*   On transfers, page 602 says that `K_i(·; u*)` "is player i's payoff before any side payment
    is made, which does not correspond in general to the outcome that this player will indeed
    pocket in the game". The text computes no side payment and does not compare the Shapley
    value with a player's own cooperative payoff in the example.
*   On the sign of the IDP: Sections 5.2-5.3 put no sign condition on the IDP and say nothing
    about a negative one. Only Section 7.1 (random duration) writes the IDP as
    `α(t) = {α_i(t) ≥ 0}`, that is, it requires nonnegativity, without discussing when this
    fails. The chapter does not make the "general remark that IDPs can be negative" that
    `review.md` thought it might make.
*   There are no binding emission bounds, no closed form outside the interior case, no
    self-financing characterisation and no threshold in the number of players.

### Verdict for [2]

Nothing that the unit says of [2] is contradicted. The record's bibliographic fields are right.
Its note is speculation phrased as such ("may restate", "may remark", "unlikely"), and the text
bears it out. It does give a pollution example, though in a different parameterisation from
[PZ03]'s Section 5, and it does not treat binding emission bounds. Neither guess in
`review.md`'s "may restate … and the general remark that IDPs can be negative" came true. The
chapter has no such remark, and its example differs from [PZ03]'s. But that sentence describes
what the reviewer could not exclude. It does not claim anything about the text, so it is not a
contradiction. The medium-high confidence in `review.md` that the chapter gives none of the
claim's conclusions is confirmed.

One remark that is not a finding: the nonnegativity that Section 7.1 builds into its IDP
(`α_i(t) ≥ 0`) is relevant context for part 5 of the claim. For `n ≥ 5` the IDP `ρ φ_i − dφ_i/dt`
of some game is negative at `t = 0`, so it would fail that requirement. A later revision could
cite this as a source in which a nonnegative IDP is asked for. Nothing in the unit is wrong
without it.

## Summary

Both texts were read in full. Neither treats binding emission bounds, compares the Shapley value
with a player's own cooperative cost, computes side payments in the model of [PZ03], or states
the sign of an IDP for this model. Every statement the unit makes about them (the interior
assumption (11) of [1], its focus on derivatives of the IDP in the damage parameters, the
bibliographic records, and the hedged guesses about [2]) agrees with the texts or is not
contradicted by them. The novelty discussion, and so the grade, is unaffected.

READ: 1, 2
FINDING: NONE
RECHECK: CONSISTENT
