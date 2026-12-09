# Verification layer

The verification layer contains no LLM. Agents propose. These mechanisms
decide.

## Frozen files

`FROZEN` lists the files only a human may change: the verifier itself, the
review rubric, the curated examples and every reviewed specification.

*   `python -m loopgt freeze lock` (human only) stores sha256 hashes
    in `frozen.lock`.
*   `python -m loopgt freeze check` runs first in every audit and
    every certificate check. A changed frozen file aborts verification.
*   `python -m loopgt freeze check --ref <revision>` also requires
    `FROZEN` and `frozen.lock` to match a trusted git revision. Use it for work
    that arrives as a branch or pull request: without it, an agent that rewrites
    both a frozen file and the lock passes the plain check.
*   `python -m loopgt run` holds hashes of the protected files in its
    own memory while an agent runs, makes the files read-only, and voids the run
    if any of them changed (`docs/agents.md`). This works for every agent.
*   In Claude Code, the optional hook `.claude/hooks/guard_frozen.py`
    blocks writes up front, and the owner's commands on seals: `seal`,
    `unseal`, `attest` and `revoke`. In a maintainer
    session (`AGENTS.md`, rule 1) it lets the frozen files and
    `freeze lock` through, never what `sealed.lock` protects or those
    commands. It copies the core's rule of what `sealed.lock` protects, and
    its strict reading of the lock, and a test keeps the copy equal to
    them. If `sealed.lock` is missing or does not parse as the core reads
    it, the hook protects what the committed version protects; if that does
    not parse either, it protects every path that either version names and
    what the newest committed version that parses protects, more and never
    less. Nothing depends on it.

## Sealed files

`sealed.lock` is the machine-written counterpart of `frozen.lock`. A
specification can be made immutable without a human, after an agent review
and a set of non-LLM checks (`python -m loopgt seal`,
`docs/review_modes.md`). The file has two sections: `units`, one seal per
unit, which records the digests of the unit's files, of the files of other
units that it imports, and of its review; and `attestations`, records of
evidence about one version of a unit's content, such as the calibration of
a challenge, which are only appended (`loopgt/core/freeze.py`,
`loopgt/core/attestations.py`). It is read strictly: a section it does not
know or lacks, a schema other than 2, a seal without files and digests or
without its imports, a seal or a record whose fields do not have their
form, a path that is not relative or climbs out of the repository, or JSON
nested deeper than any lock, makes it unreadable, never empty. So is the
form that seals had before the records of evidence, schema 1, which the
one migration of the seals replaced on `main`: a branch that still holds
it is started again from `main`.

Three kinds of files are protected exactly like frozen ones:

*   the files of every seal;
*   the review file that each seal names, as it was when the unit was
    sealed;
*   the material and the review file of every record in force: one whose
    unit is sealed or frozen with exactly the content it names, which no
    `revoke` record withdraws, and whose material, the files its material
    imports and its review file are as it recorded them. That is decided
    from the recorded digests alone.

Every run treats them as read-only and is voided if they change, and
`freeze check --ref` accepts new seals and new records, but no change to a
seal or a record that exists at the trusted revision, and no lower schema.
`freeze check` verifies the digests of the files of every seal and of the
review that each seal names, and those of the material and the review file
of every record that the current seal of its unit rests on: not revoked,
about exactly the content of that seal, and either recorded at its time or
later, or the record that the seal adopted. A seal of the very content that
a valid record in force is about writes no second record, so a calibration
attested before its challenge was unsealed and sealed again on the same
bytes is the one that the new seal rests on: the latest record of its unit
and kind made before the seal whose review is its own. It names the record
whose file changed. Any other record is history, which it does not read: a
revoked one, one about other content, one that a later record replaced,
and one that rests on the review of an earlier seal.

A record whose content, material, imports or review file then change
stops being in force by itself, and its files are free again. Outside the
owner's own work the gate fails a change that does so without a `revoke`
(`docs/ci.md`, "Protected files"). A judgment about a record reads the
record of its review run as the repository publishes it in its unit's
directory, `domains/<d>/runs/<run id>/run.json` or
`results/<claim>/runs/<run id>/run.json`, never the runs of the machine
(`loopgt/core/attestations.py`): the ledger, the index, the site, the
levels and the gate decide alike on every machine.

A revoke lasts. `seal` and `attest` refuse to record again the content,
material and imports of a revoked record, and so does the gate outside the
owner's own work: only the owner's `attest --again` records them again. A
seal that relied on a revoked record, as a solution's relies on the
calibration of its challenge, counts no more, even once a record of the
same bytes counts again: it is stale until it is sealed again, after
`unseal`.

The review run that a seal or a record rests on is a run of its own: one
that another run started inside it, whose record names a `parent_run`,
backs nothing, so that an agent cannot review what it wrote. `seal`,
`attest`, the check of a record and the gate refuse it alike.

Two choices of `seal` differ from what one might expect, on purpose:

*   A unit's content may import a unit that is still a draft. `seal`
    records the draft's bytes like any others, and the seal is stale from
    the start, so its results count as drafts until that unit is sealed or
    frozen. The material of a record may not: a record is in force or not,
    never stale, and nothing protects a draft's files, so their next edit
    would withdraw the record with no `revoke`. `seal`, `attest` and the
    launcher refuse such a calibration.
*   With the build skipped (`--skip-build`), `seal` compares the content
    and what it imports with what the review run saw, and not a
    challenge's material: it records no calibration then, and the
    challenge stays uncalibrated until `attest` records one, after a review
    of its material, unless an attested calibration of the same content
    already counts, which the seal keeps.

What differs from frozen files is not the protection but the *review
level*: `human` for frozen specifications, `agent` for sealed ones. The
audit and the ledger report it, and the ledger caps the status of
`agent`-level results. A seal whose imports changed is *stale*
(`docs/review_modes.md`, "Stale seals"): its results count as drafts.

## Lean audit (L1, L3)

`python -m loopgt audit <domain>`:

*   Targets are `Prop` definitions (`Stmt_*`) in a frozen `Statements.lean`
    or in a claim's sealed `Claims/<Claim>.lean`. Proofs live in an
    agent-editable `Proofs.lean`, or, for a claim, in its own module
    `Claims/<Claim>/Proof.lean`, which the domain's module does not import.
    The audit builds these modules after the domain's, all with one
    `lake build` and, where that fails, each on its own, so a claim whose
    proof does not build fails alone (`docs/domain_packs.md`).
*   A target's statement is the full name of a `Prop` definition, never a
    term (`docs/domain_packs.md`).
*   After the build, a fixed Lean program, `loopgt/core/AuditCheck.lean`,
    checks each target. It imports nothing but Lean and loads the built
    modules as data, so nothing in the audited files changes what it does:
    no notation, macro, elaborator or coercion of theirs applies, and none
    of their code runs. It decides two things from the declarations:
    *   the theorem's type is the statement, up to unfolding of
        definitions, as Lean's kernel decides it. Weakening the type of a
        theorem in the proof file does not help, and neither does a
        coercion from another type;
    *   which axioms the theorem depends on, collected from the
        declarations themselves, private helpers included.
*   Targets that load the same modules, such as the calibration targets of
    one challenge, share one run of the program: it loads the modules once
    and prints each target's report after a line that says which target it
    is. The report of a target is the one that a run for it alone prints,
    since the program only reads declarations. A target that a shared run
    does not settle, because the run failed or its lines are not the
    expected ones, is checked alone, so sharing a run changes no answer.
    `--jobs <n>` has up to `<n>` runs of the program go at the same time:
    they only read what the builds wrote, and the builds run one after the
    other.
*   The check also loads the module that states the target,
    `Statements.lean` or the claim's statement file, so a proof that
    brings its own declaration of the statement's name fails to load. It
    reports the module that declares the statement, which must be that
    sealed module (`Statements.lean` or `Setup.lean` for a Setup's
    target), so that a proof cannot declare a statement that the sealed
    file lacks; otherwise the target is a `statement_mismatch`.
*   The axioms must be the three standard ones plus approved registry
    entries, and an approved entry counts only if a frozen file declares
    it, so that an axiom of the same name elsewhere does not pass for it.
    `sorryAx` means unfinished. A custom `axiom` or `native_decide` shows
    up as a forbidden axiom: `native_decide` rests on `Lean.ofReduceBool`,
    which trusts the compiler. `decide +kernel` does not: the kernel
    evaluates the decision as it checks any proof, and the theorem depends
    on the standard axioms alone. Certificates checked in Lean rest on it
    (below).
*   A claim's statement must not be able to hold vacuously. `Holds`,
    `Bounded`, `Weaker`, `StrictlyWeaker`, `NeverExceeds` and
    `LowersUpperBound` say something of every valid instance that satisfies
    a condition, and hold whatever they say if none does (`StrictlyWeaker F
    new old` then says no more than `Witness F new`). So a claim that
    uses one states beside it, as a conjunct, that some valid instance
    satisfies that condition, the baseline `old` for `Weaker F new old` and
    `StrictlyWeaker F new old`:
    `Witness F cond ∧ Bounded F cond quantity bound`, the same family and
    condition written alike: the program compares them once the definitions
    of the Setup, the challenges and the claim are unfolded, and beta, eta
    and `let` taken away, at their heads and at the heads of the bodies of
    their `fun`s, in at most 64 steps, and asks the kernel nothing more. So
    `3 ≥ n` against `n ≤ 3`, `2 + 1` against `3`, a binder's type written in
    one of the two only, or a constant named inside the body of one only,
    count as written differently. The program reads the statement place
    by place, unfolding the definitions of the Setup, the challenges and
    the claim with their arguments: a conjunction where its holding makes
    the statement true (at the top, in the body of a `∀` or an `∃`, right
    of an implication, on either side of `∨`, under `¬ ¬`) guards, by each
    `Witness` it asserts, the predicates of the same family and condition
    anywhere inside it, the binders' variables taken as free variables. It
    reports the target as `vacuous` if such a predicate sits where its
    holding could make the statement true without that guard. So
    `∀ n, H n → (Witness (F n) cond ∧ Holds (F n) cond P)` passes. Under
    `¬` or left of an implication a predicate may appear: a refutation,
    `¬ Bounded F cond quantity bound`, passes. The program reads each
    predicate it allows, and each `Witness`, through its definition, so
    that none can hide another in its arguments. It is cautious elsewhere:
    in the arguments of any other constant, or of a variable at the head
    of an application, a predicate counts, and so do a declaration of the
    library whose value it cannot read, a partial application of a
    predicate, and a statement too large to read within its budget, which
    bounds both the steps of the reading and the copies it makes
    (`loopgt/core/AuditCheck.lean`). It does not judge whether the
    hypothesis of an implication can hold, or whether a bound variable's
    type has an element: `False → (Witness F cond ∧ Holds F cond P)`
    passes, as `False → 1 = 2` does. The review judges hypotheses, and
    whether a baseline states the source's condition
    (`agents/roles/reviewer.md`). Consequences for authors, each shape
    with a form that passes:
    *   a predicate in a field of a structure of the library counts
        wherever the structure stands: state the result with `∧`;
    *   a condition written as a negated `NeverExceeds`, `Bounded` or
        `Holds` sits where it needs a `Witness` of its own: write it with
        `Exceeds`;
    *   a predicate in the arguments of `Exceeds` or another predicate of
        the Core, of `∀ᶠ`, `∃!` or another constant of Mathlib, or in the
        type of an `∃`: state it as a conjunct of its own, `∀ᶠ n in
        atTop, P n` as `∃ N, ∀ n, N ≤ n → P n`, and `∃! n, P n` as
        `∃ n, P n ∧ ∀ m, P m → m = n`;
    *   a case split by `match` or `if`: one conjunct per case;
    *   a definition made by `irreducible_def`, which is an opaque
        constant: an ordinary `def`, with `@[irreducible]` if needed.

    A solution is not checked: its statement is its challenge's, which the
    challenge's review judged. The Setup's targets are not either: its `nonempty` target shows
    that its standing assumptions are satisfiable. A challenge's
    calibration is checked, like a claim.
*   The program prints one line, `loopgt-audit: ` and a JSON report. The
    audit reads that line and nothing else, and a second such line fails
    the target.
*   In CI, a solution that a pull request touches must be `proved`
    (`docs/ci.md`, "Solutions").
*   The audit of a domain also builds the module of each of its challenges
    (`docs/domain_packs.md`, "Challenges"), which nothing else imports, and
    reports one that does not build as `build_failed`, under the module's
    name, and a challenge whose JSON file cannot be read under the file's
    name.
*   It audits each challenge's calibration (`docs/domain_packs.md`,
    "Calibration of a challenge") like the Setup's targets, under the unit
    `<domain>@<question>`: each target that `<question>/calibration.json`
    lists, its theorem in the challenge's `Calibration/`, which it builds,
    against its statement in `Calibration.lean`. `seal` and `attest`
    require them `proved` from the standard axioms alone before they record
    the calibration; `seal-solutions` audits them again before it seals a
    solution of that challenge.

Statuses: `proved`, `sorry`, `forbidden_axioms`, `statement_mismatch`,
`vacuous`, `build_failed`.

Each command of the audit, a `lake build` or a check, may run an hour
before it fails its target alone (`lean_audit.run_subprocess`), and so may
each command of `seal-solutions` and of the Solvers' scheduler; CI's Lean
job has three hours in all. A proof by `decide +kernel` of a large
certificate takes its kernel's time once per build: 26 s for a 208 KB
certificate, 40 s for 660 KB.

## Certificates checked in Lean (L1)

A challenge may come with a certificate module, whose `check` decides an
instance and whose `check_sound` says that what `check` accepts solves one
direction of the challenge (`docs/domain_packs.md`, "Certificates checked
in Lean"). A solution of that direction then gives the instance as data,
in `results/<claim>/lean_certificate.json`, and
`python -m loopgt certificate-proof <claim>` writes its `Proof.lean` from
it: `check_sound` applied to the data, as a Lean term, and to
`by decide +kernel`.

*   The solution is an ordinary proof of its sealed statement. The audit
    checks it as any other: the theorem's type, and its axioms, those of
    `check`, `check_sound` and the kernel's evaluation included, which are
    the three standard ones.
*   So the module needs no review. A `check` that accepts too much leaves
    `check_sound` unproved, a `check_sound` that states something else
    gives the proof another type, and data that `check` rejects gives no
    proof: no solution counts in any of these cases.
*   The data reaches Lean as data only: integers, rationals written
    `(p/q : Rat)`, booleans, lists and anonymous constructors in the order
    that the challenge declares (`loopgt/records/lean_certificates.py`).
    Nothing else passes, so no code rides in it. The gate requires the
    proof to be exactly what `certificate-proof` writes from the data, so
    that the published data is what the audit proved.
*   The result is at trust level `L1`, not `L4`: it trusts what every
    proof trusts, the kernel's check during the build (below, "What the
    layer does not catch") and the Setup, and no checker's implementation.

## Certificates (L4)

`python -m loopgt verify <file>...`. A certificate that a Python checker
decides is at trust level `L4`; prefer a certificate checked in Lean
(above), at `L1`, wherever a challenge has a certificate module. Python
checkers stay as fast filters for solvers, and `selftest` still runs them.

*   The agent finds a certificate with any tool. A frozen checker
    re-checks it from the certificate data alone.
*   Floating-point literals are rejected when the file is parsed.
*   A checker that raises counts as a rejection.
*   `python -m loopgt selftest <domain>` runs the checkers against
    `fixtures/valid/` and `fixtures/forged/`. Every certificate type needs
    both kinds. A checker that accepts a forged fixture fails the self-test.
*   A result's certificates live in its own directory, `results/<id>/`, so
    that a fixture, which its checker must accept, cannot pass for one. A
    solution of a challenge may give a certificate instead of a proof
    (`docs/domain_packs.md`, "Solutions"); CI verifies every
    `results/<id>/certificate.json`, and `seal-solutions` verifies it again
    before it seals the solution.

## Result ledger

`python -m loopgt status` validates `results/*/result.json` against
the trust policy: no verified status for L5, a Lean theorem for L1 and L3,
which is the theorem that the result's claim names wherever the record
names one, a certificate for L4, a Reviewer `APPROVE` and a sealed or
frozen claim before `verified` (or, for a solution of a challenge, a seal
without a review at L1, `seal.seal_derived`), the grade `SUBSTANTIVE`
before `approved`, a human sign-off before `accepted`, and for each of
these a specification that is not stale. An informal result, at level I,
has none of these statuses and no Lean theorem; the ledger compares its
record and its `claim.md` with what the generator writes from its
challenge, and checks the form of its `proof.md`
(`docs/review_modes.md`, "Informal results"). `status` also lists the stale
results with the reason, and the informal results with what the solutions
of their challenges have since proved or contradicted. `status --write`
regenerates the index of the
models and the results, `results/README.md`, from the domain packs and the
records
(`docs/ci.md`, "Results index"). It runs no Lean: the index counts the
calibration targets that `calibration.md` records as proved, and the audit
is what certifies them.

## What the layer does not catch

*   **A wrong Setup.** If the specification does not match the source, all
    proofs are about the wrong model and every check passes. A human Setup
    review is the only real protection. An agent review (autonomous mode)
    lowers the risk but does not remove it, which is why its results stay
    at review level `agent`.
*   **A result that is true but known or uninteresting.** That is the
    Reviewer's and the human's job.
*   **Environment manipulation in Lean.** The audit trusts the `lake build`
    environment: the check reads the built modules but does not replay
    their declarations in the kernel, so a module built with the kernel's
    check switched off, or code that runs during the build, could forge
    them. The Lean lint keeps such commands out of every Lean file that
    agents write, under the strict rules, in every stage that a pipeline
    committed, in every pull request that a pipeline delivers alone on a
    `seal/` branch and in every calibration, and it asks that each of those
    files is a module, in which Lean runs no definition of the file that is
    not marked `meta`; and out of every pull request, whatever reads a file
    while it elaborates, such as `include_str`, or imports a module in a
    form the seals do not read, which would make a statement rest on bytes
    that no seal pins (`docs/ci.md`, "Lean lint"). The seals read a file's
    imports from its bytes as Lean reads them, a carriage return that
    stands alone included: it stays in a line comment, which runs to the
    next line break.
    The owner reviews the Lean files of the owner's own work. Comparator
    closes this gap (below).

## CI

Every pull request runs the unit tests, lint, `freeze check` and
`freeze check --ref origin/main`, `selftest` and `verify`, `status`, the
result-review gate and the Lean audit of every domain, with the checking
code taken from `main` (`docs/ci.md`). A pull request that is not a
maintainer's, or that comes from an agent's branch, fails if it changes a
protected file.

## Planned upgrades

*   Replace the check of `AuditCheck.lean` with
    [leanprover/comparator](https://github.com/leanprover/comparator),
    which also replays the proof in the kernel, in a sandbox. In CI it
    replaces the per-target check in `ci/lean/audit_domains.sh`
    (`docs/ci.md`).
*   Setup audit automation: a non-emptiness proof for every `Family`, so
    that contradictory assumptions cannot produce vacuous theorems.
*   A lean-lsp MCP server for the Prover.
*   Record the research run of every result, so that CI can check that
    the review came from a different run.
