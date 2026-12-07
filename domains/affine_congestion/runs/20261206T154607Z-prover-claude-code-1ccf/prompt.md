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

Challenge: affine_congestion@sequential_poa_n_players

Prove the calibration of the challenge affine_congestion@sequential_poa_n_players: each theorem below, in lean/LoopGT/Domains/AffineCongestion/Challenges/SequentialPoaNPlayers/Calibration/Proof.lean, the module LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Proof, in the namespace LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration. Copy the header of lean/LoopGT/Domains/AffineCongestion/Challenges/SequentialPoaNPlayers/Calibration.lean and import LoopGT.Domains.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration; helper lemmas go in the same folder (lean/LoopGT/Domains/AffineCongestion/Challenges/SequentialPoaNPlayers/Calibration/). Change no other file: the pipeline restores the challenge's files and its calibration's if you do.

Targets that are not proved yet:
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.lowerMonotone` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_lowerMonotone` (monotone; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.upperMonotone` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_upperMonotone` (monotone; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.upperFloor` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_upperFloor` (floor; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.lowerCeiling` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_lowerCeiling` (ceiling; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.knownTwoPlayers` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_knownTwoPlayers` (known; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.nashNotSequential` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_nashNotSequential` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.notNashOutcome` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_notNashOutcome` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.subgamePerfect` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_subgamePerfect` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.anticipation` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_anticipation` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.worstEquilibrium` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_worstEquilibrium` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.weakInequality` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_weakInequality` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.profileOptimum` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_profileOptimum` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.orderOfMoves` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_orderOfMoves` (distinguish; now build_failed)
*   `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.familyOfGames` proves `LoopGT.AffineCongestion.Challenges.SequentialPoaNPlayers.Calibration.Stmt_familyOfGames` (distinguish; now build_failed)

Use the three standard axioms alone: no `sorry`, no new axiom, no native_decide. Check with `python -m loopgt audit affine_congestion`. If a target is false, do not prove anything in its place: write why, with the counterexample, to calibration_report.md in your run directory (`LOOPGT_RUN_DIR`), and write there too what you tried on a target you could not prove.

Do not commit. Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.
