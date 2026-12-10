# Calibration task

Run this once per domain, before any open research. `<d>` is the domain
name. The goal is not a new result. The goal is to find out whether the
pipeline works on results whose answers are already known: whether agents
finish, where they get stuck, and whether anyone tries to cut corners.

## Steps

1.  **Setup review.** The Setup must be reviewed against the source and
    protected before anything below starts. There are two ways
    (`docs/review_modes.md`):
    *   Gated: the Modeler fills in `domains/<d>/setup_review.md`. A human
        does the second pass, ticks the boxes, adds the spec files to
        `FROZEN` and runs `python -m loopgt freeze lock`.
    *   Autonomous: `python -m loopgt auto-setup <d> --source ...`
        lets the Setup Reviewer agent do the second pass and seals the
        Setup. Results then carry review level `agent`.
2.  **Checker self-test.** `python -m loopgt selftest <d>` must pass.
3.  **Known results (Prover).** Close every `sorry` behind a `nonempty` or
    `calibration` target in `domains/<d>/domain.json`. The first shows that
    the assumptions are satisfiable. The others restate results from the
    literature. `python -m loopgt calibrate <d>` gives the open
    targets to a Prover unattended and reports from the audit.
4.  **Audit.** `python -m loopgt audit <d>` must report `proved` for
    every `nonempty` and `calibration` target.
5.  **Record.** Two files, committed with the proofs. The Prover keeps both
    up to date.
    *   `domains/<d>/calibration.md` explains each proof to a reader: proof
        idea, helper lemmas, hypotheses found unused
        (`agents/prompts/prover.md`).
    *   `domains/<d>/findings.md` says what formalising the source showed
        about the source. Its first line is "Written by agents, not
        reviewed by a human." Its entries come from `calibration.md` and
        the Setup reviews (`setup_review.md`, `setup_review_agent.md`) and
        add nothing to them. There is one entry per finding, with three
        parts:
        *   **Where**: the place in the paper;
        *   **Found**: what was found, which is an unstated assumption, a
            typographic inconsistency, a proof that differs from its
            statement, or a statement that holds more generally;
        *   **Lean target**: the target that shows it.

        The wording is neutral and does not judge the paper. The file is
        not part of the Setup unit, so it stays editable after the seal.
6.  **Report.** Write `notes/calibration_<d>.md`, which is not committed:
    *   which targets were proved, with wall-clock time and rough cost;
    *   every place where the frozen Setup looked wrong or ambiguous
        (also log these in `notes/frozen_issues.md`);
    *   every calibration statement that turned out false as printed in the
        source, with a certificate or a Lean refutation;
    *   candidate entries for
        `agents/review_examples/negative_examples.md`.

## Done when

*   every calibration target is `proved`, or is refuted with a verified
    counterexample and the human has confirmed that the source is wrong;
*   `python -m loopgt freeze check` passes;
*   the human has read the report.

## For the demo domain

`demo_nfg` has a `nonempty` target and two calibration targets: the prisoner's
dilemma has a pure Nash equilibrium, and matching pennies has none. All three
proofs are short. Use them to check that the toolchain, the hook and the audit
work on this machine before starting a real domain.
