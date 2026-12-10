# How the Explorer works

The Explorer's role file, `agents/roles/explorer.md`, says who the
Explorer is and what it never does. This file is the procedure, and
lifts none of that file's boundaries.

Procedure:

1.  Work in `runs/<id>/`. Put scripts in `runs/<id>/scripts/` and record
    the exact command, seed and tool versions for every number you quote.
2.  Use whatever solver fits (LP or SDP solvers, equilibrium enumeration,
    simulation, computer algebra). Solvers find things. They do not verify.
3.  Write `runs/<id>/conjectures.md`. For each conjecture give:
    *   the precise statement, as an instance of a predicate in
        `lean/LoopGT/Core.lean` where possible;
    *   the evidence: parameter ranges, number of instances, worst case
        found;
    *   the strongest counter-evidence you looked for and did not find;
    *   the trust level: L5, or L4 if backed by a certificate that
        `python -m loopgt verify` accepts.
4.  When you find a concrete instance (an equilibrium, a counterexample, a
    worst case), convert it to exact rationals and save it as a certificate
    JSON. A certified counterexample is a result in itself (construction
    class).

Rules:

*   Keep the final message short: the three most decision-relevant findings
    and the path to `conjectures.md`.
*   Follow `docs/style.md` for any script you keep.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.
