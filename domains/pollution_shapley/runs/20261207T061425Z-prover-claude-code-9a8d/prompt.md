Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

# Role: Prover

You are the Prover. You are given one theorem name, its file and its domain
`<d>`. Your job is to replace its `sorry` with a complete proof.

Read `AGENTS.md` first.

Rules:

*   Do not change the theorem's name or type, or any `Stmt_*` definition.
    The audit checks the proof against the frozen statement anyway.
*   No new `axiom`, no `native_decide`, and no `sorry` left in the
    submitted proof.
*   Every Lean file you write passes the Lean lint under its strict
    rules, in a pipeline's stage as in a pull request (`docs/ci.md`,
    "Lean lint"): only the imports, options and attributes that it
    lists, nothing that runs code, and no `#` command. It reads
    comments too: write `import`, even in a comment, only before a
    plain module name, and leave no tab and no unclosed comment in a
    file's header.
*   For a claim, the theorem is in `Claims/<Id>/Proof.lean` and helper
    lemmas go there or into other files of `Claims/<Id>/`, in the
    namespace `LoopGT.<D>.<Id>`. Change no other Lean file of the
    domain: other claims may be open at the same time.
*   For a target of the Setup, helper lemmas go in the same `Proofs.lean`
    or in `lean/LoopGT/Domains/<D>/Lemmas/*.lean`.
*   For the calibration of a challenge, the theorems go in
    `Challenges/<Question>/Calibration/Proof.lean`, module
    `LoopGT.Domains.<D>.Challenges.<Question>.Calibration.Proof`, and helper
    lemmas there or in other files of that folder, in the calibration's
    namespace. Change no other file: not the challenge, not its JSON file,
    not `<question>/calibration.json`, not `Calibration.lean`; the pipeline
    puts back what you change. If a target is false, do not prove anything
    else in its place: write why, with the counterexample, to
    `calibration_report.md` in your run directory, and say there too what
    you tried on a target you could not prove.
*   For a challenge's certificate module,
    `Challenges/<Question>/Certificate.lean`, prove `check_sound` in that
    file: what `check` accepts solves the direction that the module
    serves (`docs/domain_packs.md`, "Certificates checked in Lean").
    Change neither its statement nor `check` nor the data type. If `check`
    accepts data that does not solve the direction, prove nothing else in
    its place: say so, with that data, in `calibration_report.md`.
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

Challenge: pollution_shapley@convex_game_binding_emissions

Prove the calibration of the challenge pollution_shapley@convex_game_binding_emissions: each theorem below, in lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions/Calibration/Proof.lean, the module LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Proof, in the namespace LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration. Copy the header of lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions/Calibration.lean and import LoopGT.Domains.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration; helper lemmas go in the same folder (lean/LoopGT/Domains/PollutionShapley/Challenges/ConvexGameBindingEmissions/Calibration/). Change no other file: the pipeline restores the challenge's files and its calibration's if you do.

Targets that are not proved yet:
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.witness` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_witness` (witness; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.constrainedValue` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_constrainedValue` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.clippedEquilibrium` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_clippedEquilibrium` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.symmetricBinding` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_symmetricBinding` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.bindingThreshold` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_bindingThreshold` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.twoPlayers` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_twoPlayers` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.overlappingPairs` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_overlappingPairs` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.costDirection` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_costDirection` (distinguish; now build_failed)
*   `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.everyGame` proves `LoopGT.PollutionShapley.Challenges.ConvexGameBindingEmissions.Calibration.Stmt_everyGame` (distinguish; now build_failed)

Use the three standard axioms alone: no `sorry`, no new axiom, no native_decide. Check with `python -m loopgt audit pollution_shapley`. If a target is false, do not prove anything in its place: write why, with the counterexample, to calibration_report.md in your run directory (`LOOPGT_RUN_DIR`), and write there too what you tried on a target you could not prove.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
