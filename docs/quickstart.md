# Quickstart: from a clone to a proved theorem

This guide takes you from a fresh clone to a theorem that an agent proved
and the audit accepted. It uses the demo domain `demo_nfg`, whose three
targets are small on purpose. Agents have proved all three already, so the
guide reopens one for an agent to prove again.

Run every command from the repository root.

## What you need

*   Python 3.10 or newer. The core has no third-party dependencies and
    needs no installation: `python -m loopgt` works from a clone.
*   [elan](https://lean-lang.org/install/), the Lean version manager. It
    installs the Lean version pinned in `lean-toolchain` by itself.
*   For step 5 only: a coding agent CLI that is installed and logged in.
    Claude Code and Codex have adapter rows (`docs/agents.md`).

## 1. Check the Python side

```bash
python -m unittest discover -s tests -t . -p '*_test.py'
python -m loopgt domains
python -m loopgt selftest demo_nfg
```

The tests end with `OK`. `domains` lists the domain packs, and `selftest`
prints `demo_nfg: checkers pass their fixtures`: the certificate checkers of
the domain accept their valid fixtures and reject the forged ones.

## 2. Build the Lean library

```bash
lake exe cache get
lake build
```

The first command fetches the pinned dependencies and Mathlib's prebuilt
cache. The first `lake build` also compiles the part of the GameTheory
library that the proofs import, which has no prebuilt cache, so it takes a
while. Later builds take seconds.

The build ends with `Build completed successfully`. A warning
``declaration uses `sorry` `` marks an open target, a theorem whose proof is
still `sorry`. A fresh clone has none: every target is proved.

## 3. Look at the state of a domain

```bash
python -m loopgt freeze check
python -m loopgt levels
python -m loopgt audit demo_nfg
```

*   `freeze check` prints `frozen files OK`. The verifier, the review
    rubric and every reviewed specification are hash-locked in
    `frozen.lock` or `sealed.lock`, and so are the reviews of the seals,
    the calibrations recorded since each seal was made, and the attested
    calibration that a seal kept from before it. The audit refuses to run
    when one of them has changed.
*   `levels` prints the review level of every domain, claim and challenge:
    `draft` means that nobody has reviewed it yet, `agent` that it was
    sealed after an agent review, `human` that a human reviewed it. The
    demo is `draft`; the Setups of the two worked examples are `human`, and
    their claims, challenges and solutions `agent` or, for a challenge not
    sealed yet, `draft`.
    A seal whose imported files changed after it is *stale*: `levels`
    says so and why, and its results count as drafts
    (`docs/review_modes.md`, "Stale seals").
*   `audit` builds the domain and checks every target against its
    statement in `Statements.lean`. It first warns that the demo is a draft
    (step 7), then reports, for each target, a status and the axioms the
    proof depends on:

    ```json
    {
      "domain": "demo_nfg",
      "review_levels": {
        "demo_nfg": "draft"
      },
      "targets": [
        {
          "theorem": "LoopGT.DemoNfg.familyNonempty",
          "status": "proved",
          "axioms": [
            "propext"
          ],
          "literature_axioms": [],
          "log": ""
        },
    ```

    `proved` means the proof is complete and uses no axiom beyond
    `propext`, `Classical.choice` and `Quot.sound`, the three standard
    ones, and literature axioms a human has approved
    (`docs/trust_levels.md`). All three demo targets are `proved`.

## 4. Reopen a target

In `lean/LoopGT/Domains/DemoNfg/Proofs.lean`, delete the lemma
`prisonersDilemma_isPureNash_defect` with its comment, and replace the
proof of `prisonersDilemmaHasPureNash` with `sorry`:

```lean
theorem prisonersDilemmaHasPureNash : Stmt_prisonersDilemmaHasPureNash :=
  sorry
```

Then audit that target:

```bash
python -m loopgt audit demo_nfg --only prisonersDilemmaHasPureNash
```

The target is open:

```json
      "theorem": "LoopGT.DemoNfg.prisonersDilemmaHasPureNash",
      "status": "sorry",
      "axioms": [
        "propext",
        "sorryAx"
      ],
```

`sorry` means open: `sorryAx` stands for the missing proof.

## 5. Let an agent prove a target

List the agents the launcher knows, then look at what a run would do
without starting it:

```bash
python -m loopgt backends
python -m loopgt run --role prover --backend claude-code --dry-run \
  --task "Prove prisonersDilemmaHasPureNash in lean/LoopGT/Domains/DemoNfg/Proofs.lean"
```

`--dry-run` prints the command line and the prompt. The prompt tells the
agent to read `AGENTS.md`, then gives it the role file
`agents/roles/prover.md`, its procedure `agents/prompts/prover.md` and
your task. Remove `--dry-run` to start the
agent:

```bash
python -m loopgt run --role prover --backend claude-code \
  --task "Prove prisonersDilemmaHasPureNash in lean/LoopGT/Domains/DemoNfg/Proofs.lean"
```

The agent opens in its usual interactive mode, at the permission level
`guarded`: it edits files without asking and asks before anything else,
such as running `lake build`. It edits `Proofs.lean`, builds, and reports
when it is done. **Exit the agent when it has
finished** (`/exit` in Claude Code). Only then does the launcher compare
the protected files with their state before the run and print the run
record, which includes:

```json
{
  "run_id": "20261119T020907Z-prover-claude-code-6c4c",
  "status": "completed",
  "frozen_violations": []
}
```

*   `completed` with no violations: the agent changed no protected file.
*   `voided` (exit code 3, and the launcher prints `RUN VOIDED`): it
    changed one. Discard the run.

The record and the prompt are kept in `runs/<run_id>/`. Add `--model <name>`
if you want the record to name the model.

## 6. Check the result yourself

Do not rely on what the agent says about its own proof. Run the audit:

```bash
python -m loopgt audit demo_nfg --only prisonersDilemmaHasPureNash
```

The status is now `proved`, and `sorryAx` is gone from the axioms. That is
the whole loop: an agent wrote the proof, and a program that no agent can
edit accepted it. `git diff` shows the agent's proof, and
`git restore lean/LoopGT/Domains/DemoNfg/Proofs.lean` brings back
the one the repository ships.

## 7. Why the audit still prints a warning

```
WARNING: these units are drafts, so their statements can still change and their proofs do not count yet: demo_nfg
```

Lean guarantees that the proof matches the statement. It cannot tell
whether the statement says what the source means. That is the job of the
Setup review, and until it has happened a result is not accepted. There are
two ways to do it (`docs/review_modes.md`):

*   a human reviews the Setup against the source, adds its files to `FROZEN`
    and runs `python -m loopgt freeze lock`;
*   a Setup Reviewer agent reviews it and
    `python -m loopgt seal` protects it;
    `python -m loopgt auto-setup` runs the review and the seal
    unattended. The two worked examples were sealed after an agent
    review.

## If something goes wrong

| Message | Cause | Fix |
|---|---|---|
| `error: no backend selected` | no agent was named | pass `--backend`, or set `LOOPGT_BACKEND` |
| `ABORT: frozen files changed or not locked` | a protected file differs from `frozen.lock` or `sealed.lock` | `freeze check` names the file; restore it, or have a human review the change and run `freeze lock` |
| `levels` or `status` says `stale` | a file that a seal imports changed after the seal | the owner lowers the results to `candidate`, or reviews and seals them again (`docs/review_modes.md`, "Stale seals") |
| the run record says `running` | the agent session is still open | exit the agent |
| `lake` reports the wrong Lean version | `lake` was started outside the repository root | run it from the root, where `lean-toolchain` is |
| the agent asks before every command | its own permission checks | answer the prompts, or see "Run flags" in `docs/agents.md` for unattended runs |

## Where to go next

*   `docs/domain_packs.md`: what a domain pack holds, and how the
    Modeler drafts one from a paper.
*   `docs/agents.md`: other agents, your own endpoint
    (`LOOPGT_BASE_URL`, `LOOPGT_API_KEY`), unattended runs.
*   `docs/verification.md`: what the verification layer checks and what it
    does not.
*   `docs/review_modes.md`: review levels and the unattended Setup
    pipeline.
