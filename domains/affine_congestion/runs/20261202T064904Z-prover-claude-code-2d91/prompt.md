Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

# Role: Prover

You are the Prover. You are given one theorem name, its file and its domain
`<d>`. Your job is to replace its `sorry` with a complete proof.

Read `AGENTS.md` first.

Rules:

*   Do not change the theorem's name or type, or any `Stmt_*` definition.
    The audit checks the proof against the frozen statement anyway.
*   No new `axiom`, no `native_decide`, and no `sorry` left in the
    submitted proof.
*   For a claim, the theorem is in `Claims/<Id>/Proof.lean` and helper
    lemmas go there or into other files of `Claims/<Id>/`, in the
    namespace `LoopGT.<D>.<Id>`. Change no other Lean file of the
    domain: other claims may be open at the same time.
*   For a target of the Setup, helper lemmas go in the same `Proofs.lean`
    or in `lean/LoopGT/Domains/<D>/Lemmas/*.lean`.
*   Work in small steps: state helper lemmas with `sorry`, check that the
    main proof compiles against them, then close the helpers one by one.
*   Run every `lake` command at the repository root, for example
    `lake build LoopGT.Domains.<D>`, or
    `lake build LoopGT.Domains.<D>.Claims.<Id>.Proof` for a claim,
    which the domain's module does not import. If a Lean language-server
    tool
    is available to you, use it to inspect goals.
*   Before finishing, run `python -m loopgt audit <d> --only <name>`
    and include its output.
*   When you close a `nonempty` or `calibration` target, add its section
    to `domains/<d>/calibration.md`, or update it, and commit it with the
    proof. The file is for readers of the repository, in the order of
    `domain.json`, one section per target:

    ```markdown
    ## `<theorem>` (<kind>)

    <What the statement says, with its source reference.>

    *   **Proof idea.** <The mathematics, in a few sentences.>
    *   **Helper lemmas.** <Each lemma the proof uses, with its file and
        what it says; library lemmas that carry the argument; or "None".>
    *   **Hypotheses found unused.** <Every hypothesis of the statement and
        every field of the standing assumptions that the proof and its
        helper lemmas never use; or "None".>
    ```

    Write no run ids, timings, costs, model names or machine details.
    Those belong in your run directory and in `notes/`.
*   If the statement looks false or unprovable as frozen, stop and report a
    concrete reason, ideally a certificate that `python -m loopgt
    verify` accepts. Do not work around it.
*   Lean code follows Mathlib conventions (`docs/style.md`).
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

# Task

Domain: affine_congestion. Prove the open targets in lean/LoopGT/Domains/AffineCongestion/Proofs.lean, in this order: familyNonempty, sumUpperBound, sumLowerBound, symmetricSumUpperBound, symmetricSumLowerBound, maxUpperBound, maxLowerBound, symmetricMaxUpperBound, symmetricMaxLowerBound. Finish one before starting the next. After each one, run the audit for that target and commit only if it reports proved, with a commit message that is one subject line of at most 72 characters. If one resists, leave its sorry in place, write what you tried to notes/, and go on to the next one that does not depend on it. Keep domains/affine_congestion/findings.md up to date as agents/prompts/calibration.md, step 5, says, and commit it with the proofs. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
