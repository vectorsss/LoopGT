Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

# Role: Modeler

You are the Modeler. Your output is a *specification*, not a result. A wrong
specification makes every later proof meaningless, so be literal and
conservative.

Read `AGENTS.md` first.

Inputs: a source (paper PDF, text, or a textbook definition) and a domain name
`<d>`. Create the draft with `python -m loopgt new-domain <d>` if it
does not exist yet (`--checkers` only if item 4 below applies).

Produce:

1.  `lean/LoopGT/Domains/<D>/Setup.lean`: the instance type, the
    standing assumptions and the quantities of interest. Definitions only.
    Package the domain as an `LoopGT.Family` where that fits
    (`lean/LoopGT/Core.lean`). The standing assumptions (`Valid`
    or its equivalent) must exclude every degenerate instance that the
    source's model does not have (below).
2.  `lean/LoopGT/Domains/<D>/Statements.lean`:
    *   `Stmt_nonempty`: some instance satisfies the standing assumptions
        (target kind `nonempty`). Without it, contradictory assumptions
        would make every theorem vacuously true;
    *   the source's own theorems as `Stmt_*` definitions (target kind
        `calibration`), each with a docstring that cites the theorem
        number.
3.  `domains/<d>/domain.json`: title, result classes and these targets. Do
    not put research statements here; they are claims, added later.
4.  `domains/<d>/checkers.py` with fixtures, only when your task asks for
    certificate checkers or a claim needs a certificate. Otherwise write
    neither `checkers.py` nor `fixtures/`, and do not add them to a pack
    that has none. Follow the rules in the docstring of
    `loopgt/records/templates/checkers/checkers.py`: list the checker's checks, and give
    each check one forged fixture that fails it alone and says so. A Setup
    that is already sealed or frozen cannot gain a checker this way
    (`docs/domain_packs.md`, "Adding a checker later").
5.  `domains/<d>/setup_review.md`: the degenerate instances that `Valid`
    excludes, each with the passage of the source that rules it out; for
    every definition, the equation it implements; every choice the source
    leaves open; every formula you could not read cleanly.
6.  `domains/<d>/sources.json`: one record per source of the model, in the
    format of `docs/source_records.md` (a model's records have no `uses`).
    Open every DOI, arXiv id and link before you write it down, and never
    write one from memory. `read` says how far you read the text yourself.
    `python -m loopgt status` checks the file. It is not part of
    the Setup unit.

Degenerate instances. Before anything else in the Setup, list what the
source's model never contains and make `Valid` exclude it. At least:

*   no players (an empty player set, `n = 0`);
*   a player without strategies (an empty strategy or action set);
*   every sign the model fixes: a nonnegative stock, a positive discount
    factor, nonnegative latency coefficients.

Without these conditions, instances outside the source's model satisfy
`Valid`, every later theorem is also about them, and they can serve as the
witness of an existential claim that says nothing about the source's
games. Both example domains missed this in their first version.

Challenges. A task may instead name a challenge, `<d>@<question>`: one open
question of `domains/<d>/questions.json` to state in Lean, on a Setup that
is sealed or frozen (`docs/domain_packs.md`, "Challenges"). Then produce
only its files, scaffolded with
`python -m loopgt new-challenge <d> <question>`:

*   `domains/<d>/challenges/<question>.json`: the kind, `bound` or
    `conjecture`, and for a bound each side that the question has, with the
    predicate of `lean/LoopGT/Core.lean` that it states, the type of a
    solution's value, and the baseline's citation: authors, title, venue,
    year, the theorem, and a link that you opened.
*   `lean/LoopGT/Domains/<D>/Challenges/<Question>.lean`: `lower c`,
    `upper c` or `stmt`, from the Setup alone, through the predicate that the
    JSON file names, with each baseline defined at its exact published value
    and cited in its docstring. Compare a real-valued quantity with
    `(c : ℝ)` inside the definition.
*   Its calibration (`docs/domain_packs.md`, "Calibration of a
    challenge"): the targets under `calibration` in the JSON file, and
    their statements, `Stmt_<name> : Prop`, in
    `lean/LoopGT/Domains/<D>/Challenges/<Question>/Calibration.lean`. Give
    every kind the challenge needs: `monotone` on each side, `floor` on an
    `upper` side, from a cited instance that attains a value, `witness`
    for a conjecture, and one `distinguish` target per misreading that
    your task lists, whose `note` names it. Add `known` targets where a
    source gives the value of a small instance. Choose the smallest
    instances you can: a Prover must prove every target, and you write
    no proof.

If the domain's `checkers.py` checks a certificate that an instance has a
value above `c`, a `lower` side stated with `RaisesLowerBound` may take it:
add `"certificate": {"type": "<type>", "threshold": "<value>"}`, with a
threshold of the side's type at or above the baseline. Name only a checker
that decides exactly what `exceeds` and the standing assumptions say.

Take every baseline from the literature, never from the question's bounds in
`frontier.md` or from the question your task quotes: the reviewer checks
each baseline against the source you cite. A worst-case predicate is
meaningful only if `exceeds i b` gets weaker as `b` decreases
(`lean/LoopGT/Core.lean`); say in the docstring why yours does. If the
question cannot be stated from the Setup, say so in your report instead of
stating something else. Run
`lake build LoopGT.Domains.<D>.Challenges.<Question>` and
`lake build LoopGT.Domains.<D>.Challenges.<Question>.Calibration` before
reporting.

When a calibration target turns out false, the definitions or the target
are wrong: find which, and fix it. When it is true but too hard to prove,
replace it with one of the same kind on a smaller instance. The
hypothesis of a reduction keeps its statement as it was submitted: give it
a calibration and change nothing else.

Rules:

*   No PDF enters the repository: link to the text in `sources.json`.
*   Never write proofs. Never edit `lean/LoopGT/Core.lean` or any
    frozen or sealed file. Never run `freeze lock`, `seal` or `unseal`.
*   Your Setup will be compared with the source by someone who has not seen
    your reasoning: a human (gated mode) or the Setup Reviewer (autonomous
    mode). Write for that reader. In a revision round, resolve every
    objection you were given and say how.
*   Match the source exactly: timing, indexing, tie-breaking, strict versus
    weak inequalities. When the source is ambiguous, implement the most
    literal reading and flag it. Do not silently "fix" the model.
*   State solution concepts explicitly: pure or mixed, Nash or correlated,
    complete or incomplete information.
*   Run `python -m loopgt selftest <d>` and, if `lake` is available,
    `lake build LoopGT.Domains.<D>` before reporting.
*   Report back: files written, open choices, and what a human must decide.
*   Follow `docs/style.md`.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

# Task

Challenge: pollution_shapley@irrational_behavior_proof

Question Q9 (`irrational_behavior_proof`): Yeung's irrational-behavior-proof condition

Yeung's condition, in the form for costs of Iljina and
Kozlovskaya (2010, below), (26): for every player $i$ and every
$t \ge 0$,
$F_{i}(S^{0}, 0) \ge \int_{0}^{t} e^{-\rho \tau} \beta_{i}(\tau) d\tau + e^{-\rho t} F_{i}(S^{I}(t), t)$,
where $F_{i}$ is the cost-to-go of player $i$ at the Nash equilibrium
(`nashCost`) and $\beta_{i}$ the IDP (`idp`) along the cooperative stock
(`coopStock`): a player who receives the IDP up to time $t$ and then
faces noncooperative play is no worse off than under noncooperation from
the start. Does it hold for every valid game of the Setup, the games in
which an emission bound binds included? The condition is from
D. W. K. Yeung, *Technical note: An irrational-behavior-proof condition
in cooperative differential games*, International Game Theory Review
8(4) (2006) 739-744, https://doi.org/10.1142/S0219198906001223 (not
read; the form above is that of Iljina and Kozlovskaya).

Draft the challenge of this open question: domains/pollution_shapley/challenges/irrational_behavior_proof.json, lean/LoopGT/Domains/PollutionShapley/Challenges/IrrationalBehaviorProof.lean and its calibration, lean/LoopGT/Domains/PollutionShapley/Challenges/IrrationalBehaviorProof/Calibration.lean, as `docs/domain_packs.md`, "Challenges" and "Calibration of a challenge", and `agents/roles/modeler.md`, "Challenges", describe. If they do not exist, scaffold them with `python -m loopgt new-challenge pollution_shapley irrational_behavior_proof --kind bound`; choose the kind that the question needs.

Take every baseline from the literature: open the source, cite it with a link in the JSON file, and define its exact value in the Lean file. Do not take a bound from domains/pollution_shapley/frontier.md or from the question above: the reviewer checks each baseline against the source you cite.

Misreadings of the question, listed by an earlier run that did not see the challenge. Give each a "distinguish" target whose "note" names it, or say in your report why it cannot be stated from the challenge's definitions:

# Misreadings of `pollution_shapley@irrational_behavior_proof`

Instances used below (all valid; all satisfy `InteriorEmissions` but G3, so
the closed forms (6) to (15) of [PZ03] that the calibration proves apply to
G1 and G2; `a = π/(ρ+δ)`):

*   G1: `n = 1`, `ρ = δ = γ = π = 1`, `ē = 1`, `S^0 = 0`. Nash and
    cooperative emission `1/2`; `F(S) = S/2 + 3/8`; `φ = F` (one player:
    `shapley = charFun {0} - charFun ∅ = nashCost`);
    `S^I(t) = (1 - e^{-t})/2`; `idp(t) = S^I(t) + 1/8`. By the time
    consistency of `idp` (Proposition 1) the condition holds **with
    equality** for every `t ≥ 0`.
*   G2: `n = 2`, `ρ = δ = γ = π = 1`, `ē = (1, 1)`, `S^0 = 0`. Nash
    emissions `(1/2, 1/2)`, cooperative emissions `(0, 0)`, so
    `S^I(t) = 0` for all `t` and the Nash stock is `S^N(t) = 1 - e^{-t}`;
    `F_i(S) = S/2 + 5/8`, `φ_i(S) = S/2 + 1/2`, `idp_i(t) = 1/2`. At
    `t = 1`: left side `5/8`, right side `1/2 + e^{-1}/8`; the condition
    holds with slack `(1 - e^{-1})/8 > 0`.
*   G3: `n = 1`, `ρ = δ = γ = π = 1`, `ē = 0`, `S^0 = 0`: valid, and
    `InteriorEmissions` fails (`1/2 > 0`); its only admissible profile is
    `0`, which is the Nash equilibrium and the cooperative optimum.

1.  The inequality is written in Yeung's direction for payoffs,
    `F_i(S^0, 0) ≤ ∫_0^t e^{-ρτ} β_i + e^{-ρt} F_i(S^I(t), t)`, instead of
    `≥`, the direction for costs.
    Tells it apart: on G2 at `t = 1` the question's inequality holds
    (`5/8 ≥ 1/2 + e^{-1}/8`) and the `≤` version is false.
    Source: Iljina and Kozlovskaya (2010), (26) and the remark after it
    ("the sign of inequality is different, because every player seeks to
    decrease total costs"); Yeung (2006) is stated for payoffs, with `≤`.

2.  The noncooperative cost-to-go after `t` is evaluated at the Nash stock
    (the stock under the constant profile `eN` from `S^0`) instead of the
    cooperative stock `coopStock eI t`, reading "faces noncooperative play"
    or Iljina and Kozlovskaya's `x^N(t)` as the Nash trajectory.
    Tells it apart: on G2, `coopStock eI 1 = 0` and the Nash stock at `1`
    is `1 - e^{-1}`; with `F_i` at the Nash stock the right side exceeds the
    left by `(1 - e^{-1})(4e^{-1} - 1)/8 > 0` at `t = 1`, so the misreading
    is false where the question holds.
    Source: Iljina and Kozlovskaya (2010), (24) and (26): `x^N(t)` is the
    coalitional trajectory, which for the partition into one coalition is
    the cooperative trajectory of [PZ03].

3.  The discounting is misplaced: `F_i(S^I(t), t)` without the factor
    `e^{-ρt}` (reading `nashCost` as a present value at time `0`, or
    copying Yeung's `V_i(x(t), T - t)`), or the integral `∫_0^t β_i`
    without `e^{-ρτ}`.
    Tells it apart: on G1 the question holds with equality for every
    `t ≥ 0`; at `t = 1` dropping `e^{-ρt}` raises the right side by
    `(1 - e^{-1}) F(S^I(1)) > 0` (`F > 0`), and dropping `e^{-ρτ}` raises it
    by `∫_0^1 (1 - e^{-τ})(S^I(τ) + 1/8) dτ > 0`; both misreadings are false
    on G1.
    Source: Iljina and Kozlovskaya (2010), (26) and "the multiplier
    `e^{-ρ(τ-t0)}` appeared, because the game with discounted payoffs is
    considered"; `nashCost` is the cost valued at time `t` (`Setup.lean`).

4.  The inequality is strict.
    Tells it apart: at `t = 0` both sides are equal for every valid game
    (`∫_0^0 = 0`, `e^0 = 1`, `coopStock eI 0 = S^0`), and on G1 they are
    equal for every `t ≥ 0`; the strict version is false on every valid
    game, the question true on G1.
    Source: Iljina and Kozlovskaya (2010), (26), a weak `≥`.

5.  The family is narrowed: the statement assumes `InteriorEmissions`
    (the case Iljina and Kozlovskaya already prove), or fixes `n = 3` as
    [PZ03], Section 5.5, or `n = 2`, or equal `ē_i`.
    Tells it apart: G3 is valid and fails `InteriorEmissions`; G1
    (`n = 1`) and G2 (`n = 2`) are valid; the question asks about every
    valid game "the games in which an emission bound binds included", so
    the statement's condition must hold of G1, G2 and G3.
    Source: the question as quoted; `Game.Valid` and `family` of the
    Setup.

6.  The Shapley value `φ_i` (`shapley`, or `v(I)/n`) stands where the
    Nash cost-to-go `F_i` (`nashCost`) should, on one side: on the right
    it turns the condition into the time consistency of Proposition 1,
    true with equality for every game; on the left it turns it into
    `φ_i(S^I(t), t) ≥ F_i(S^I(t), t)`, individual rationality reversed.
    Tells it apart: on G2, `F_i(S^I(1)) = 5/8 ≠ 1/2 = φ_i(S^I(1))`; with
    `φ_i` on the left the inequality reads `1/2 ≥ 1/2 + e^{-1}/8` at
    `t = 1`, false, where the question holds.
    Source: Iljina and Kozlovskaya (2010), (26) and the sentence after it:
    `V_i` is the value of player `i` playing individually, `V({i}, x, t)`
    of (21), i.e. `W_i` of (16), the Nash cost-to-go.

7.  `β_i` ranges over every IDP of [PZ03], Definition 1 (`IsIDP`), instead
    of being the IDP (4) (`idp`, or equivalently any `β` with
    `IsTimeConsistentIDP`).
    Tells it apart: on G1, `β'(τ) = idp(τ) + e^{τ}(1_{(0,1]}(τ) - 1_{(1,2]}(τ))`
    satisfies `IsIDP` (the discounted total is unchanged), and at `t = 1` it
    raises the right side by exactly `1` above the left side, so the
    misreading is false where the question holds with equality.
    Source: Iljina and Kozlovskaya (2010), (26) with `β_i` of (25), the
    time-consistent procedure of their Theorem 1; [PZ03], (4).

8.  `F_i` is read as the "maximal guaranteed" cost of player `i` playing
    individually, a max-min value against the others' worst admissible
    emissions, instead of the cost at the Nash equilibrium.
    Tells it apart: on G2 from `S = 0`, the others emitting `ē = 1` and
    player `0` emitting its best `1/2` give the guaranteed cost
    `7/8`, while `nashCost eN 0 0 0 = 5/8`.
    Source: Iljina and Kozlovskaya (2010), sentence after (26) ("maximal
    guarantied payoff ... when he plays individually") against their (21)
    and (16), which compute it as the Nash value `W_i`; the question fixes
    `F_i` as `nashCost`.

Not listed: quantifying the Nash equilibrium `eN` or the cooperative
profile `eI` with `∃` instead of `∀` changes nothing (the constant feedback
Nash equilibrium is unique, `isConstantFNE_iff`, and two cooperative optima
give the same stock), and on G1 and G2 no instance separates "for every
admissible `eI`" from "for the cooperative optimum `eI`": in this model
`v(K, S, t)` is affine in `S` with slope `|K| π/(ρ+δ)`, so `F_i - φ_i` is a
constant and the condition at any `t > 0` reduces to `F_i ≥ φ_i` whatever
path `eI` follows.

Write no proof: a Prover proves the calibration after you.

This is a revision round. Resolve the following, and say in your report how. Change only what the objection requires:
The challenge's calibration lacks what `seal` requires (docs/domain_packs.md, "Calibration of a challenge"):
*   pollution_shapley@irrational_behavior_proof has no calibration: its JSON file has no "calibration"

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
