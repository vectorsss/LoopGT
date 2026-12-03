# Challenge review: `pollution_shapley@irrational_behavior_proof`

Run: `runs/20261203T015344Z-setup_reviewer-claude-code-afa1` (Setup Reviewer,
unattended). I wrote `notes_question.md` in the run directory, saying what a
faithful statement must say, before I opened the Lean file. The JSON file is
of kind `conjecture` and names no baseline, so there were no baseline notes
to write.

Files reviewed:

*   `domains/pollution_shapley/challenges/irrational_behavior_proof.json`
*   `lean/LoopGT/Domains/PollutionShapley/Challenges/IrrationalBehaviorProof.lean`

Sources read:

*   [IK10] A. V. Iljina and N. V. Kozlovskaya, *D.W.K. Yeung's condition for
    the coalitional solution of the game of pollution cost reduction*,
    Contributions to Game Theory and Management 3 (2010) 171-181. I read the
    HTML text on cyberleninka at the link the Lean file gives. It is an OCR
    of the printed article, and its formulas are partly garbled. The page's
    citation metadata give volume 3, pages 171-181, 2010, as cited. I read
    the model (Section 2), the HJB equation (11) with time-independent linear
    value functions (16), the PMS-vector IDP and its time consistency
    (Definitions 2 and 3, Theorem 1), and Section 5 with (26) and (27).
*   [Y06] Not read, as the question and the Lean file say. Its Crossref
    record (DOI 10.1142/S0219198906001223) matches the docstring: D. W. K.
    Yeung, *Technical note: "An irrational-behavior-proof condition in
    cooperative differential games"*, International Game Theory Review 8(4),
    739-744, December 2006.
*   [PZ03] Not reread. The Setup is sealed, and the Lean file uses only its
    definitions.

Checks run:

*   `lake build LoopGT.Domains.PollutionShapley.Challenges.IrrationalBehaviorProof`:
    the build completed successfully.
*   `loopgt.core.challenges.load(...)`: kind `conjecture`, no sides.
*   `ci.gate.lean_lint.findings` on the Lean file: none.
*   `python -m loopgt selftest pollution_shapley`: the checkers pass their
    fixtures. `python -m loopgt status`: ledger OK.
    `python -m loopgt freeze check`: frozen files OK. The SHA-256 of
    `Setup.lean` matches `sealed.lock`.
*   The domain's `Lemmas/` contain no `sorry`. These include
    `exists_isConstantFNE`, `isConstantFNE_iff` and
    `isCooperativeOptimal_coop`, which the docstring cites.

## The question and the statement

Q9 asks a yes-or-no question. Take every valid game, with no interior
condition, every player `i` and every `t ≥ 0`. Does
`F_i(S^0, 0) ≥ ∫_0^t e^{-ρτ} β_i(τ) dτ + e^{-ρt} F_i(S^I(t), t)` hold, where
`F_i` is `nashCost`, `β_i` is `idp` and `S^I` is `coopStock`?

The statement, unfolded:

`stmt := Witness family True ∧ Holds family True (fun G => (∃ eN,
IsConstantFNE eN) ∧ (∃ eI, IsCooperativeOptimal eI S^0 0) ∧ ∀ eN, IsConstantFNE
eN → ∀ eI, IsCooperativeOptimal eI S^0 0 → ∀ i t, 0 ≤ t →
IntervalIntegrable (e^{-ρτ} idp) 0 t ∧ ∫_0^t e^{-ρτ} idp + e^{-ρt} nashCost eN
i (coopStock eI t) t ≤ nashCost eN i S^0 0)`.

*   **Instances.** `Holds family (fun _ => True)` covers every valid game,
    the binding ones included. The question asks for exactly that. Right.
*   **Quantifiers.** The order is game, then equilibrium and cooperative
    profile, then player, then `t ≥ 0`. This is the order of the question,
    and t ranges over the whole infinite horizon. Right.
*   **The equilibrium and the cooperative profile.** The statement covers
    every `eN` and `eI` that the Setup admits. By `isConstantFNE_iff` the
    constant FNE is unique in every valid game. By
    `ae_eq_coop_of_isCooperativeOptimal`, every optimal `eI` equals
    `coopEmissions` almost everywhere, so `coopStock eI`, an integral, does
    not depend on the choice. This makes "for every" the same as "for the"
    in the question. The two existence conjuncts are proved lemmas
    (`exists_isConstantFNE`, `isCooperativeOptimal_coop`), so they neither
    make the `Holds` part vacuous nor give an easy refutation. The form is
    that of the sealed calibration target `Stmt_timeConsistentIDP`. Right.
*   **F_i.** `nashCost eN i S t` is `playerCost` under the constant Nash
    profile. It is `∫_t^∞ e^{-ρ(τ-t)} (C_i + D_i)`, valued at time `t`. So
    the factor `e^{-ρt}` brings `F_i(S^I(t), t)` back to time 0, as in
    [IK10], (26), with `t_0 = 0`. [IK10] uses time-independent value
    functions from an autonomous HJB, (11) and (16), so its `V_i` is also
    valued at the current time. There is no double discounting. Right.
*   **β_i.** `idp` is `ρ φ_i(S^I(t), t) - d/dt φ_i(S^I(t), t)`, a flow
    valued at the current time. It matches [IK10], Theorem 1, as far as the
    OCR can be read (`ρ PMS_i` minus a garbled derivative term), and
    [PZ03], (4). The integral discounts it by `e^{-ρτ}`, as in (26). Right.
*   **Direction and strictness.** For costs the IDP side is at most the
    Nash cost, so `≤` here is the `≥` of the question. The OCR of (26)
    prints `>`. At `t = t_0` both sides are equal, since the integral is 0
    and `coopStock eI 0 = S^0`. A strict inequality would therefore be
    false at once, and the weak reading is the only one that makes sense.
    This also matches the question. Right.
*   **Integrability.** The statement asks that `τ ↦ e^{-ρτ} β_i(τ)` be
    interval-integrable on `[0, t]`. Without that conjunct, the integral
    would be Lean's default value 0 and would not mean the integral of the
    condition. The question presupposes the integral, and
    `IsTimeConsistentIDP` in the sealed Setup does the same. So `¬ stmt`
    could in principle be won by non-integrability. For this model the
    Shapley value is affine in the stock, and the cooperative stock is
    smooth, so the conjunct holds (see below). The docstring says what
    `¬ stmt` means. Right (open choice 2).
*   **Witness.** `Witness family True` is required by `AGENTS.md`, rule 2,
    for a `Holds`. It is true, and the sealed Setup's `nonempty` target
    proves it. Right.

Non-triviality. The condition admits every valid game. The quantity depends
on the game, on `i` and on `t`. A worked check, which is evidence only and
plays no part in the verdict, shows that the question has content. In every
valid game, `v(K, S) = c_K + |K| π/(ρ+δ) · S`, because the damage term's
slope in `S` does not depend on the emissions. So `φ_i - F_i` is a constant
`d_i`. With the time consistency of `idp`, which is the calibration target,
the condition reduces to `d_i ≤ e^{-ρt} d_i` for all `t ≥ 0`. That is
`φ_i ≤ F_i`: individual rationality of the Shapley value for costs. Convexity
of the game implies it, and convexity is known only in the interior case
([PZ03], Proposition 2) and is Q8 otherwise. I checked `φ_i ≤ F_i` in exact
rationals on 3000 random valid games, `n = 1` to `5`, binding ones included,
with the clipped closed forms. I found no violation (`/tmp/ibp_check`,
outside the repository). So the conjecture is neither trivial nor false by
an easy example.

Imports: `LoopGT.Domains.PollutionShapley.Setup` only, which imports
`LoopGT.Core` and Mathlib. `stmt` lives in the challenge's own namespace.
Lemmas are cited in the docstring and are not imported. Right.

Docstring and citations:

*   [IK10]: the authors, the title, the venue, volume 3, pages 171-181,
    2010, and the link all match the page and its metadata. The reading of
    (26) and the description of the proof through (27) for every partition,
    under first-order conditions with linear value functions (8), (12) and
    (16), agree with what the OCR lets me read. The docstring itself says
    the formulas are partly garbled.
*   [Y06]: matches Crossref. It is marked "not read", with the reason.
*   [PZ03]: the reference matches `domains/pollution_shapley/sources.json`.
    The IDP is (4), and time consistency is Definition 2, (3), as in the
    sealed Setup's docstrings.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`, `stmt : Prop`) | none | none. [IK10], Section 5, proves the condition only under the interior first-order conditions. It is context in `frontier.md`, not a baseline. No published treatment of the binding case is known. | right |

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `stmt`, `Witness` conjunct | `AGENTS.md`, rule 2 | right | true; the Setup's `nonempty` target |
| `stmt`, existence of `eN`, `eI` | `Stmt_timeConsistentIDP` | right | proved lemmas; uniqueness by `isConstantFNE_iff`, a.e. uniqueness of `eI` |
| `stmt`, integrability | `IsTimeConsistentIDP` | right | true in this model; keeps the integral meaningful |
| `stmt`, inequality | [IK10], (26), `t_0 = 0`; question Q9 | right | weak; current-value `F_i` and `β_i`, both discounted to 0 |
| module docstring | [IK10], [Y06], [PZ03] | right | citations checked; OCR caveat stated |

## Required changes

none

## Suggestions

1.  The docstring could say that the OCR of [IK10] prints `>` in (26), and
    that the weak reading follows from equality at `t = t_0`. At present it
    says only "The inequality is weak, as in (26)".
2.  `frontier.md` could note, after a proof, that in this model the
    condition is equivalent to `φ_i ≤ F_i` (see above). That would tie Q9
    to Q8, since convexity implies it. This is outside the unit.

## Open choices

1.  The statement quantifies over every constant FNE and every optimal
    cooperative profile from `S^0` at time 0, with existence conjuncts. It
    does not name the unique equilibrium, which lives in `Lemmas/`, which a
    challenge cannot import. By `isConstantFNE_iff` and the a.e. uniqueness
    of `eI`, this is the same as the question.
2.  Interval integrability of the discounted IDP on `[0, t]` is part of
    the conjecture, as in `IsTimeConsistentIDP`, so that a non-integrable
    IDP counts as a failure of the condition and not as a vacuous integral.
3.  The inequality is weak. The OCR of [IK10], (26), shows `>`, but
    equality at `t = t_0` rules out the strict reading.
4.  The condition is taken from `t_0 = 0` and `S^0` only, as the question
    states it, and not from every intermediate start `t_0`.

## Doubts for a human

none

VERDICT: APPROVE
