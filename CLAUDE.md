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
*   **Hook.** The same script installs a PreToolUse hook that blocks
    writes to frozen and sealed files, and `freeze lock` and `unseal`,
    up front. It reads a Bash command's words, so reading or naming a
    protected file passes. It is a convenience. The checks that count
    are the ones in `docs/verification.md`.
*   **Maintainer session.** Start Claude Code with
    `LOOPGT_MAINTAINER=1` when you want it to make a change to frozen
    files for you (`AGENTS.md`, rule 1). The hook then lets the files
    `FROZEN` lists, `FROZEN` itself and `freeze lock` through; sealed
    files, the locks and `unseal` stay blocked.
