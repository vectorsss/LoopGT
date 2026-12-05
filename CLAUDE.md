# Claude Code notes

Read and follow `AGENTS.md`. It is the single source of truth for roles,
rules and commands, shared with every other coding agent.

@AGENTS.md

What is specific to Claude Code:

*   **Subagents.** `bash agents/claude-code/install.sh` installs the
    subagents `modeler`, `explorer`, `prover`, `reviewer`,
    `setup-reviewer` and `solver` into
    `.claude/agents/`. Each is a thin wrapper around the matching file in
    `agents/roles/`.
*   **Hook.** The same script installs a PreToolUse hook that blocks,
    up front, writes to frozen files and to what `sealed.lock` protects:
    the sealed files, the review file of each seal, and the material and
    the review file of every record in force, such as an attested
    calibration. It also blocks
    `freeze lock` and the owner's commands on seals: `seal`, `unseal`,
    `attest`, `revoke` and `migrate-seals`. It reads a Bash command's
    words, so reading or naming a protected file passes. If `sealed.lock`
    does not parse, for example during a merge, it protects what the
    committed `sealed.lock` protects and blocks writes to the lock. It is
    a convenience, a copy of the core's rule that a test keeps equal to
    it. The checks that count are the ones in `docs/verification.md`. Run
    the script again after `agents/claude-code/` changes: the hook in
    `.claude/` is a copy.
*   **Maintainer session.** Start Claude Code with
    `LOOPGT_MAINTAINER=1` when you want it to make a change to frozen
    files for you (`AGENTS.md`, rule 1). The hook then lets the files
    `FROZEN` lists, `FROZEN` itself and `freeze lock` through; what
    `sealed.lock` protects, the locks and the commands on seals stay
    blocked.
