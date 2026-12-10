# Domain packs

The core knows nothing about any particular class of games. Everything
specific lives in a domain pack. A pack is the unit of reuse: adding a
research direction means adding a pack, not changing the core.

## Layout

```
domains/<name>/
  domain.json          manifest: title, Lean module, result classes, targets
  setup_review.md      human review checklist for the Setup
  setup_review_agent.md  the Setup Reviewer's review (autonomous mode)
  sources.json         the sources of the model, as records
  calibration.md       how each calibration target was proved, for readers
  findings.md          what formalising showed about the source
  frontier.md          open questions on the model; a survey writes it,
                       seal-solutions takes out a settled one
  questions.json       the register of the open questions: each id and its
                       number for good (Q13), and why a question left the
                       list; a survey retires, its pipeline numbers, and
                       seal-solutions retires a settled one
  statements/<question>_statement.md
                       the statement of a question that its owner wrote
                       down, without its hints; the paper that lists the
                       question commits it, and it stays as it was
                       (docs/agents.md, "A whole paper")
  runs.json            the agent runs that made the model; only pipelines
                       write it (docs/agents.md, "Records of runs")
  claims/<claim>.json  one research statement per file: theorem, statement
  challenges/<question>.json
                       one open question stated in Lean, per file
  challenges/<question>/calibration.json
                       the targets of its calibration (below)
  challenges/<question>/calibration_review_agent.md
                       the review of a calibration recorded after the seal
  challenges/<question>/certificate.json
                       optional: the declaration of its certificate module
  challenges/<question>/sources.json
                       the sources that it cites, as records
  challenges/<question>/unverified.json
                       those its review could not read in full
                       (docs/source_records.md)
  checkers.py          only if asked: certificate checkers (CHECKERS dict)
  fixtures/valid/      with checkers: certificates they must accept
  fixtures/forged/     with checkers: certificates they must reject
  explore/             optional: numerical toolkit of the domain
lean/LoopGT/Domains/<Name>.lean            imports the three files below
lean/LoopGT/Domains/<Name>/Setup.lean      definitions only
lean/LoopGT/Domains/<Name>/Statements.lean Stmt_* targets
lean/LoopGT/Domains/<Name>/Proofs.lean     agent-editable proofs
lean/LoopGT/Domains/<Name>/Claims/<Claim>.lean  definitions of one claim
lean/LoopGT/Domains/<Name>/Claims/<Claim>/      its proof and lemmas
lean/LoopGT/Domains/<Name>/Challenges/<Question>.lean
                                           definitions of one challenge
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Calibration.lean
                                           statements of its calibration
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Calibration/
                                           their proofs
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Certificate.lean
                                           optional: its certificate module
```

`<name>` is `snake_case` and `<Name>` is its `UpperCamelCase` form.

## Manifest

```json
{
  "name": "demo_nfg",
  "title": "One line for humans",
  "lean_module": "LoopGT.Domains.DemoNfg",
  "result_classes": ["construction", "property"],
  "targets": [
    {
      "theorem": "LoopGT.DemoNfg.someTheorem",
      "statement": "LoopGT.DemoNfg.Stmt_someTheorem",
      "kind": "calibration"
    }
  ]
}
```

*   `result_classes`: any of `property`, `bound`, `complexity`,
    `construction`.
*   `kind`: `nonempty` (a valid instance exists, so results are not
    vacuous), `calibration` (a known result from the source), or a
    free-form label such as `refutation`. A Setup needs at least one
    `nonempty` and one `calibration` target before it can be sealed.
*   The manifest lists only the targets that belong to the Setup. Research
    statements are claims (below).
*   `statement` is the full name of a `Prop` definition in a frozen or
    sealed file, a `Stmt_*`, not a term: the audit reads it from the built
    modules and parses no Lean (`docs/verification.md`). A refutation is a
    `Stmt_*` defined as the negation, for example
    `def Stmt_notClaimFromPaper : Prop := ¬ Stmt_claimFromPaper`.
*   The manifest is frozen with the Setup, because it decides what the
    audit checks.

## Claims

A research statement is a *claim*: a unit of its own, so that it can be
reviewed and protected after the Setup.

```
domains/<name>/claims/<claim>.json
lean/LoopGT/Domains/<Name>/Claims/<Claim>.lean        the statement
lean/LoopGT/Domains/<Name>/Claims/<Claim>/Proof.lean  the theorem
lean/LoopGT/Domains/<Name>/Claims/<Claim>/*.lean      its lemmas
results/<claim>/
```

`python -m loopgt new-claim <name> <claim>` writes the first
three, with the statement and the proof left as `sorry`. `<claim>.json` is
one target:

```json
{
  "theorem": "LoopGT.DemoNfg.BetterBound.betterBound",
  "statement": "LoopGT.DemoNfg.BetterBound.Stmt_betterBound"
}
```

A claim is self-contained, so that two open claims of one domain never
edit the same file or declare the same name:

*   `Claims/<Claim>.lean` contains only what the statement needs:
    definitions and the `Stmt_*`. It imports only what no later change can
    alter (the Setup, the Core, libraries), never the claim's folder,
    `Proofs.lean` or `Lemmas/`.
*   The proof is the theorem in `Claims/<Claim>/Proof.lean`, with its
    helper lemmas there or in other files of that folder. They may import
    the domain's files, but never change them. The domain's module does
    not import the claim's folder; the audit builds `Proof.lean` on its own
    and checks the theorem against the statement (`docs/verification.md`).
*   Every declaration of the claim lives in its namespace,
    `LoopGT.<Name>.<Claim>`. Lean finds the domain's names from
    there, but dot notation does not reach a definition of the claim: for
    a predicate on the Setup's `Game`, write `IsFoo G`, not `G.IsFoo`.

The gate enforces the first and the last under the strict rules: such a
pull request changes Lean files only inside its own claims, and the
challenge of a reduction's new hypothesis (below, "Reductions"), and a
claim it adds names its theorem and statement in the claim's namespace
(`docs/ci.md`). That namespace is no other claim's: a new claim whose name
differs from another claim's only by underscores, such as `better__bound`
beside `better_bound`, would have its namespace and its Lean files, and
is refused. The claims sealed before this layout keep their proofs in
`Proofs.lean`.

The claim name is also the result id, so `results/<claim>/` holds its
record, its source records (`docs/source_records.md`), its review and its
summary. If the record names a `lean_theorem`, it is the theorem of the
claim file, by its full name (`python -m loopgt status` checks it). That
theorem is what `seal-claim` and CI audit before the status says
`verified` or more, whatever trust level the record gives. A claim that a
certificate alone decides names a `certificate` and no theorem in its
claim file, as a solution by certificate does (below, "Solutions"): it is
then no audit target, and a checker decides it.

## Challenges

A *challenge* states one open question of the register in Lean, so that
anyone can solve it and machines alone can check the solution. It is a unit
of its own, `<name>@<question>`, reviewed and sealed after the Setup
(`docs/review_modes.md`, "Challenge"):

```
domains/<name>/challenges/<question>.json
lean/LoopGT/Domains/<Name>/Challenges/<Question>.lean
domains/<name>/challenges/<question>/calibration.json
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Calibration.lean
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Calibration/Proof.lean
```

The first two are its content: what a solution proves and what other units
import, which the seal locks. The others are its calibration (below,
"Calibration of a challenge"): evidence about that content, recorded beside
the seal, not part of it; the proofs are audited and never sealed.

`<question>` is the question's id in `questions.json`, and `<Question>` its
`UpperCamelCase` form. `python -m loopgt new-challenge <name> <question>`
writes the first four, for an open question, with an empty list of targets,
with `--kind conjecture` for a conjecture and `--type Int` or `--type Nat`
for a bound whose values are not rational.

The JSON file says what the challenge asks:

```json
{
  "question": "worst_case_ratio",
  "kind": "bound",
  "lower": {
    "predicate": "RaisesLowerBoundInLimit",
    "type": "Rat",
    "baseline": "<authors>, <title>, <venue> <year>, Theorem <n>, https://doi.org/<doi>"
  }
}
```

*   `kind`: `bound`, with a `lower` side, an `upper` side or both, or
    `conjecture`, with neither.
*   A side's `predicate` is the predicate of `lean/LoopGT/Core.lean` that
    its definition states: `RaisesLowerBound` or `RaisesLowerBoundInLimit`
    for `lower`, `LowersUpperBound` for `upper`. Its `type` is the type of
    a solution's value: `Rat`, `Int` or `Nat`.
*   A side's `baseline` cites the published bound that a solution must
    beat, with the theorem and a link: a DOI, an arXiv id or a web address.
    It comes from the literature, never from the question's bounds in
    `frontier.md`. The value itself is defined only in the Lean file, so a
    baseline need not be rational.
*   A direction whose solution is an instance, a lower bound that an
    instance attains or a counterexample to a conjecture, is best served
    by a certificate module (below, "Certificates checked in Lean"): its
    solutions give the data of the instance and are proofs, at trust level
    `L1`, and the module needs no review.
*   A `lower` side that states `RaisesLowerBound` may also take a
    certificate, `"certificate": {"type": "<type>", "threshold": "4/3"}`:
    a certificate type that the domain's `checkers.py` checks, and a value
    of the side's type at or above the baseline. A solution may then give a
    certificate of that type instead of a proof (below, "Solutions"). Its
    checker must decide exactly that a valid instance has a value above the
    certificate's `data.value`; the review of the challenge checks that,
    and that the threshold is at or above the baseline. Only an instance
    that attains a value can be certified, so the other predicates and
    conjectures take proofs only.

The Lean file defines what a solution proves, from the Setup alone, in the
namespace `LoopGT.<Name>.Challenges.<Question>`:

*   for a bound, `lower (c : Rat) : Prop`, which says that `c` is a lower
    bound above the baseline, through the side's predicate, and
    `upper (c : Rat) : Prop` likewise; a real-valued quantity is compared
    with `(c : ℝ)` inside the definition, so that the value stays exact;
*   for a conjecture, `stmt : Prop`.

```lean
/-- The published lower bound on the worst case: <authors> (<year>),
Theorem <n>. -/
def lowerBaseline : ℝ := 3 / 2

/-- `c` is a lower bound above `lowerBaseline` on the worst case of the
ratio, over the valid instances. -/
def lower (c : Rat) : Prop :=
  LoopGT.RaisesLowerBoundInLimit family (fun _ => True) exceedsRatio (c : ℝ)
    lowerBaseline
```

The domain's module does not import the file, so a draft that does not
build breaks nothing else; the audit builds it on its own and reports it
as `build_failed` if it does not build (`docs/verification.md`). Like a
claim's statement file, it imports only what no later change can alter:
the Setup, the Core and libraries.

Anyone may draft a challenge, in a pull request of its own that adds its
files, its calibration's included, for an open question on a sealed or
frozen Setup (`docs/ci.md`, "Result review"). The draft stays at the level
`draft` until the owner's pipeline, `auto-challenge`, has it reviewed and
seals it.

### Calibration of a challenge

A solution needs no review (below), so a challenge whose definitions do not
say what its question says would turn a wrong statement into a `verified`
result: an allocation that may leave goods unallocated, a period that need
not be the least one, `Set.ncard` of an infinite set, which is `0`. The
calibration tests the definitions with theorems that Lean proves, before
anyone solves the challenge, as a Setup's calibration tests the Setup.

`<question>/calibration.json` lists them:

```json
{
  "challenge": "<name>@<question>",
  "targets": [
    {"theorem": "LoopGT.<Name>.Challenges.<Question>.Calibration.upperFloor",
     "statement": "LoopGT.<Name>.Challenges.<Question>.Calibration.Stmt_upperFloor",
     "kind": "floor", "side": "upper",
     "source": "<authors>, <title>, <year>, Example <n>, https://doi.org/<doi>"},
    {"theorem": "...Calibration.notPartial",
     "statement": "...Calibration.Stmt_notPartial",
     "kind": "distinguish",
     "note": "an allocation that leaves a good unallocated"}
  ]
}
```

Each statement is a `Prop` definition in `Calibration.lean`, in the
namespace `LoopGT.<Name>.Challenges.<Question>.Calibration`, from the
challenge, the Setup, the Core and libraries; each theorem proves its
statement in `Calibration/Proof.lean`, from the three standard axioms alone.
The kinds:

| kind | needed | says |
|---|---|---|
| `floor` | on every `upper` side | `∀ c ≤ c₀, ¬ upper c`: an explicit instance, cited in `source`, attains `c₀`, so the side is not empty and no value at or below `c₀` wins it |
| `monotone` | on every side | the side's `exceeds` gets weaker as the bound decreases, without which `floor` and a solution mean little |
| `witness` | for a conjecture | a class that `stmt` quantifies over has a valid instance |
| `distinguish` | at least one | a fact that the intended definitions satisfy and a likely misreading of the question would not; `note` names the misreading |
| `known` | where a source gives one | the value or the truth of a small instance, cited in `source` |
| `ceiling` | optional, on a `lower` side | `∀ c ≥ c₁, ¬ lower c` |
| `baseline` | optional, on a `lower` side | the published bound holds in the challenge's terms |

The audit does not judge whether a target's hypotheses can hold
(`docs/verification.md`), so the reviewer does: every hypothesis must be
able to hold, and no target may assume the answer to the question on other
instances than its own, such as "the conjecture holds for every other
instance", which would show nothing about the definitions. A target states
the fact about its own instance, if need be through a definition that the
challenge's Lean file names and `stmt` uses. Targets about what `stmt`
implies, and about its negation, are fine.

A calibration is recorded in the section `attestations` of `sealed.lock`,
beside the seal, as a record of kind `calibration`
(`loopgt/core/attestations.py`). The record names, by their digests, the
content it is about, the files of other units that the material imports
and the two files of the material, and it names the review that approved
it and the theorems that the audit proved, each from the three standard
axioms alone. Records are only appended; nothing is removed.

*   **At the seal.** `seal` of a new challenge takes one review of its
    content and its calibration together, refuses a calibration without
    the kinds it needs, audits every target, and writes the seal and a
    record of origin `seal` in one write (`docs/review_modes.md`, "What
    `seal` requires"). Sealed with the build skipped, it has no record.
*   **After the seal.** A sealed challenge without a calibration in force
    gets one without being unsealed, from the owner: its material is
    written with the content fixed, a Setup Reviewer reviews the
    calibration alone in `<question>/calibration_review_agent.md`, and
    `attest` checks the review, the build and the audit and appends a
    record of origin `attest` (`docs/review_modes.md`, "What `attest`
    requires"). The seal does not change, so the units that import the
    challenge keep their level. `auto-challenge` refuses a sealed
    challenge: it does not calibrate one.
*   **In force.** A record is in force while its challenge is sealed or
    frozen with exactly the content it names, its material, the files the
    material imports and its review file are as it recorded them, and no
    `revoke` record withdraws it. Its material and its review file are
    then protected like sealed ones (`docs/verification.md`). A challenge
    is *calibrated* when it is sealed or frozen, not stale, and exactly
    one record of its calibration is in force and passes the checks of
    `attestations.problems`, which read the record of its review run as
    the repository publishes it; with none, or two, it is not. A change of
    its content, its material or its review takes its record out of force
    by itself.
*   **Withdrawn.** `python -m loopgt revoke <key> --reason <text>`, which
    only the owner runs, appends a `revoke` record. The challenge is then
    not calibrated, and every solution that relied on the record is stale
    (`docs/review_modes.md`, "Stale seals"). A new calibration needs a new
    review: one review backs one record.

No Solver of the owner's pipelines starts on a challenge that is not
calibrated, and no solution of it is sealed. The audit checks the
calibration's theorems with the other targets of the domain, each against
its statement in `Calibration.lean` (`docs/verification.md`), and CI
requires every theorem of a record that a pull request appends to be
proved (`docs/ci.md`).

## Solutions

A *solution* proves what a sealed or frozen, calibrated challenge asks. It is a claim
whose files are generated from the challenge, so it needs no review
(`docs/review_modes.md`, "Solutions"):

```bash
python -m loopgt new-solution <question> --side lower --value 17/12 \
  --agent "<agent and version>" --model "<model id>"
python -m loopgt new-solution <question> --proves    # or --refutes
```

writes, for the claim `<question>_lower_17_over_12`:

```
domains/<name>/claims/<claim>.json      the claim, and challenge, side, value
lean/LoopGT/Domains/<Name>/Claims/<Claim>.lean
                                        Stmt_solution := lower (17 / 12)
lean/LoopGT/Domains/<Name>/Claims/<Claim>/Proof.lean
                                        theorem solution, left as sorry
results/<claim>/result.json             candidate, L1, solves, declared
results/<claim>/claim.md
results/<claim>/summary.md
```

*   The value has one written form: an integer, or a fraction in lowest
    terms with a positive denominator, such as `17/12` or `-3/2`, of the
    type that the side names. The claim's name spells it out in words
    (`17_over_12`, `minus_3_over_2`), so that no two values share a Lean
    module.
*   The solver proves `Stmt_solution` in `Proof.lean` and other files of
    its folder, and changes nothing else that `new-solution` wrote: the
    gate compares each file with what it writes (`docs/ci.md`,
    "Solutions"). `declared` in `result.json` names the agent and the
    model; nothing checks them, and the site shows them as declared.
*   A solution has no review and no `sources.json`, since its challenge
    cites the baseline. It may carry the record of the runs that made it
    and what they searched without success, as `auto-solve` writes them
    (`docs/agents.md`, "Solving one challenge"): its contributor's report,
    which nothing checks.
*   On a direction that the challenge's certificate module serves,
    `new-solution ... --certificate` writes the data of the certificate,
    `results/<claim>/lean_certificate.json`, still empty, and a
    `Proof.lean` that waits for it; `certificate-proof` then writes the
    proof from the data (below, "Certificates checked in Lean"). The
    solution is a proof like any other, at trust level `L1`.
*   Otherwise, on a side that takes a certificate,
    `new-solution ... --certificate` writes
    `results/<claim>/certificate.json` in place of `Proof.lean`: the
    side's certificate type with the value as `data.value`, to which the
    solver adds the instance. The claim then names the certificate and no
    theorem, is no audit target, and its result is at trust level `L4`;
    the value must be above the side's threshold. The certificate lives
    with the result, never among the domain's fixtures, and once sealed it
    is part of the claim's unit.
*   After its merge, `seal-solutions` seals it and sets it `verified`. The
    site and the index of the questions then list it in the challenge's
    history of bounds, after the baselines. Its seal names the calibration
    records it relied on, under `relies_on`: if one of them stops counting,
    or the challenge's content changes, the solution is stale
    (`docs/review_modes.md`, "Stale seals").
*   A sealed solution that settles its challenge also retires its question:
    a proof or a refutation of a conjecture, or a bound that meets the best
    bound of the other side. `seal-solutions` then marks the question
    `answered` by that solution and takes its section out of
    `frontier.md` (`docs/review_modes.md`, "Solutions"). The question keeps
    its number, its page and its challenge.

## Certificates checked in Lean

A question whose answer is an instance, a lower bound that an instance
attains or a counterexample to a conjecture, has solutions that are mostly
data: a game, a profile, a list of equilibria. A proof by hand of such a
fact is long, and `native_decide`, which would let Lean run code, is
banned. So a challenge may come with a *certificate module* that checks an
instance by evaluation in Lean's kernel, by reflection
(`loopgt/records/lean_certificates.py`):

```
domains/<name>/challenges/<question>/certificate.json      its declaration
lean/LoopGT/Domains/<Name>/Challenges/<Question>/Certificate.lean
```

The Lean file, in the namespace
`LoopGT.<Name>.Challenges.<Question>.Certificate`, holds:

*   a data type, built from `Int`, `Rat`, `Nat`, `Bool`, lists, products
    and structures;
*   `check`, a `Bool` function by structural recursion, which the kernel
    can evaluate: no well-founded recursion, no `partial`, no `Float`;
*   `check_sound`, which says that what `check` accepts solves one
    direction of the challenge:
    `theorem check_sound (c : Rat) (d : Data) (h : check c d = true) :
    lower c` for a `lower` side, `upper c` likewise, of the side's type,
    and `theorem check_sound (d : Data) (h : check d = true) : ¬ stmt` to
    refute a conjecture, `stmt` to prove one.

`check` takes the value of a bound and compares the instance with it, so
that the proof needs no equation between the value the data gives and the
value the solution claims. The declaration names the direction and says
how the data is written in JSON:

```json
{
  "challenge": "<name>@<question>",
  "side": "lower",
  "objects": [["game", "profile"], ["row", "column"]]
}
```

Each entry of `objects` lists the keys of one kind of JSON object, in the
order of the fields of the structure or product that it stands for; no two
list the same keys. `new-challenge <name> <question> --certificate <side>`
scaffolds both files.

**A solution.** `new-solution <question> ... --certificate` writes
`results/<claim>/lean_certificate.json`:

```json
{"challenge": "<name>@<question>", "side": "lower", "value": "17/12",
 "data": null}
```

The solver puts the instance in `data`, found with any tool, and runs
`python -m loopgt certificate-proof <claim>`, which writes
`Claims/<Claim>/Proof.lean`:

```lean
set_option maxRecDepth 512 in
set_option maxHeartbeats 200000 in
theorem solution : Stmt_solution :=
  LoopGT.<Name>.Challenges.<Question>.Certificate.check_sound (17 / 12)
    ⟨[(1 : Rat), (1/2 : Rat)], 3, true⟩
    (by decide +kernel)
```

`decide +kernel` has the kernel evaluate `check` on the data, with Lean's
arithmetic on natural numbers, which uses GMP, and no compiled code. The
data passes into Lean as data only, so no code can ride in it: JSON
integers, rationals as strings `"p/q"` or `"p"`, written `(p/q : Rat)`,
booleans, arrays as lists and the declared objects as anonymous
constructors. Anything else is refused: a floating-point number, `null`,
another string, an object whose keys `objects` does not list, and nesting
deeper than 32. The limits of the elaboration and of the kernel's
recursion grow with the data: Lean's defaults stop at a few thousand list
elements. A list of 20,000 pairs of rationals, 660 KB of Lean, builds in
about 40 s; a check of 1023 Nash equilibria of a 10×10 game, 208 KB, in
about 26 s. A check that recurses in tail position, `ok x && check rest`,
needs the least depth of the kernel; one that sums a list first,
`x + total rest`, the most.

**Why nobody reviews it.** The solution's statement is still the one that
`new-solution` writes from the sealed challenge, and the audit proves it
from the three standard axioms, or not, like any proof
(`docs/verification.md`). `check` and `check_sound` are lemmas of that
proof. If `check` accepts data that does not solve the direction,
`check_sound` is not proved and the audit reports `sorry` or a forbidden
axiom; if `check_sound` states something else, the proof does not have the
solution's type; if `check` rejects the data, `decide` fails and the proof
does not build. In each case no solution counts. So the trust rests on the
audit alone, the module needs no review and no seal, and the result is at
trust level `L1`, as any proved solution, not `L4`: no checker's
implementation is trusted.

**Its rules.**

*   The module comes with its challenge's draft, both files, or, under the
    strict rules, in a pull request of its own that adds both files to a
    challenge that has none, sealed or not (`docs/ci.md`, "Result
    review"). Nothing changes a module once it is on `main`, so that no
    solution that rests on it breaks; an owner who must change one checks
    first that the audit still proves the solutions that import it.
*   It imports the challenge, the Setup, the Core and libraries alone. The
    Lean lint reads it under the strict rules in every pull request, as it
    reads a calibration (`docs/ci.md`, "Lean lint").
*   In `auto-challenge` the Modeler writes it with `check_sound` left as
    `sorry`, where the answer of a direction is an instance. The pipeline
    builds it, and a Prover proves `check_sound` while it proves the
    calibration. Its draft's commit holds it; the seal does not.
*   A solution that gives the data is checked by the gate as any solution
    (above, "Solutions"), and its `Proof.lean` must be exactly what
    `certificate-proof` writes from its `lean_certificate.json`, so that the
    data it publishes is what the audit proves. `seal-solutions`, the
    ledger and the site read it as the proof it is.
*   A Python checker of the domain, if there is one, may still serve the
    solver as a fast filter, and `selftest` still runs it: it decides
    nothing about such a solution.

## Reductions

A *reduction* is a solution under a hypothesis: it proves that a
conjecture, if it holds, solves a challenge. Its hypothesis is the
conjecture challenge `<hypothesis>` of another question of the same domain,
and its statement is `Challenges.<Hypothesis>.stmt →` what the solution
would state without it:

```bash
python -m loopgt new-solution <question> --side lower --value 17/12 \
  --assuming <hypothesis> --agent "<agent and version>" --model "<model id>"
```

writes the claim `<question>_lower_17_over_12_assuming_<hypothesis>`, whose
JSON file names `assuming` and whose statement imports both challenges.

*   If `<hypothesis>` has no challenge yet, `new-solution` first writes a
    draft conjecture challenge for it, its JSON file and its Lean file as
    `new-challenge --kind conjecture` would, without a calibration: the
    solver states the conjecture there, `stmt` and its docstrings, and
    submits the two files in the reduction's pull request.
    Its question is new: one that a register already has gets its
    challenge in a pull request of its own first (above, "Challenges").
    An existing hypothesis is used as it is, sealed or not.
*   A reduction takes a proof, never a certificate.
*   After the merge, the owner's `auto-challenge` reviews a new hypothesis
    as it was submitted, without drafting it again, since the reductions'
    proofs rest on its statement. If the review approves it, the pipeline
    seals it and registers its question, a section in `frontier.md` and
    the next number in `questions.json`. If not, the hypothesis and its
    reductions stay drafts.
*   `seal-solutions` seals a reduction once its challenge and its
    hypothesis are both sealed or frozen. It is then `verified` at trust
    level `L1`, at the lower review level of its two challenges
    (`docs/review_modes.md`), and the challenge's history of bounds shows
    it with its hypothesis.
*   A reduction beats the solutions of its side without a hypothesis and
    the reductions of its side under the same hypothesis; it is never
    compared with the other side, since a contradiction would only refute
    its hypothesis. A solution without a hypothesis need not beat a
    reduction. Once a solution proves the hypothesis, the bound itself may
    be submitted as a solution of its own.

## Life cycle

1.  `python -m loopgt new-domain <name>` creates a draft from
    `loopgt/records/templates/`, without certificate checkers. `--checkers` adds
    `checkers.py` and empty fixture directories from
    `loopgt/records/templates/checkers/`.
2.  The Modeler writes the Setup, the calibration statements, the review
    checklist and the source records (`docs/source_records.md`). It writes checkers and fixtures only when its task asks for
    them or a claim needs a certificate (`agents/prompts/modeler.md`);
    `auto-setup --checkers` asks for them.
3.  The Setup is reviewed and protected, in one of two ways
    (`docs/review_modes.md`):
    *   gated: a human reviews it against the source, ticks every box in
        `setup_review.md`, adds the spec files to `FROZEN` and locks;
    *   autonomous: the Setup Reviewer agent reviews it and `seal` seals
        it. `python -m loopgt auto-setup` runs steps 2 and 3
        unattended.
4.  Calibration (`agents/prompts/calibration.md`): agents re-prove known
    results and record what that showed about the source in `findings.md`.
    `python -m loopgt calibrate <name>` runs the Provers
    unattended.
5.  Open research (`agents/prompts/research_loop.md`). The Researcher
    starts from the open questions in `frontier.md`, which
    `python -m loopgt auto-research <name> --survey` writes
    (`agents/prompts/survey.md`). Nobody reviews that file: a claim's pull
    request must not change it (`docs/ci.md`), and the Reviewer does not
    take its baseline from it.

## What a pack freezes

`seal` protects these files automatically. After a human review, list them
in `FROZEN` (`checkers.py` and `fixtures/` only if the pack has them):

```
domains/<name>/domain.json
domains/<name>/checkers.py
domains/<name>/fixtures/
lean/LoopGT/Domains/<Name>/Setup.lean
lean/LoopGT/Domains/<Name>/Statements.lean
```

`Proofs.lean`, `Lemmas/`, `calibration.md`, `findings.md`, `frontier.md`
and `explore/` stay editable. `sources.json` only grows once the Setup is
sealed or frozen (`docs/source_records.md`).

## Adding a checker later

Checkers are part of the Setup unit: its files are the manifest,
`Setup.lean`, `Statements.lean`, and `checkers.py` and `fixtures/` if they
exist. So the time to add a checker is while the Setup is a draft: copy
`loopgt/records/templates/checkers/` into the pack (replace `__NAME__`), write the
checker and one forged fixture per check, and let the Setup review cover
it.

A Setup that is already sealed cannot gain a checker without a human:

*   Adding `checkers.py` or a fixture changes the unit's set of files, so
    the Setup drops back to `draft`, and with it every result on it;
    `auto-research` refuses to start. Editing an existing sealed
    `checkers.py` voids every run (`freeze check` reports it as modified).
*   Sealing the Setup again takes the owner: `seal` refuses a unit that
    has a seal, and only the owner runs `unseal`. In the owner's own pull
    request, `unseal`, the new checker and fixtures, a new review of the
    Setup and `seal` can go together, and the gate checks the changed seal
    as it checks a new one (`docs/ci.md`, "Result review"). The units that
    rest on the Setup pin only the files they import, which `unseal` names
    for each: they stay fresh if `Setup.lean` and `Statements.lean` did not
    change, and one that rests on a changed file, such as `checkers.py` for
    a side that takes a certificate, is stale: its result is lowered first,
    in a stage or pull request of its own, before the change
    (`docs/review_modes.md`, "Stale seals").
*   Or the gated path (`docs/review_modes.md`, "From `agent` to `human`"):
    a human reviews the Setup with its new checker and fixtures, lists the
    unit's files in `FROZEN` and locks them. The sealed files do not
    change, so the proofs stay valid, and the Setup's level becomes
    `human`.

An autonomous way to add a checker to a sealed Setup is not built yet. Do
not add a checker to a sealed pack from an agent run; record the need in
`notes/pending_human.md`. A challenge's certificate module is no part of
the Setup and needs no review: a pull request of its own may add one to a
sealed challenge (above, "Certificates checked in Lean").

## Design rules

*   Make the standing assumptions (`Valid` or its equivalent) exclude
    every instance the source's model does not have: no players, a player
    without strategies, a parameter of a sign the model fixes. Otherwise
    those instances satisfy `Valid`, every theorem is also about them, and
    they can witness existential claims about nothing in the source. The
    Setup Reviewer checks this first (`agents/roles/setup_reviewer.md`).
*   State results through the predicates in `lean/LoopGT/Core.lean`
    where they fit, so that "better" is machine-checkable. Report any result
    shape the Core cannot express: that is how the Core grows.
*   Make the solution concept explicit in the Setup: pure or mixed, Nash or
    correlated, the information structure, and for learning dynamics which
    information each player may use.
*   Prefer facts that are hard to find and easy to check. They make good
    certificates.
