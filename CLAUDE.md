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
    `attest` and `revoke`, in the forms that
    `hooks/guard_bash.py` reads: behind wrappers such as `timeout`,
    `uv run` or `sudo -u <user>`, in `bash -c`, `eval`, `watch` and
    `find -exec`, in command substitutions, in the here-document that a
    shell or Python reads its commands from, and in the ways Python runs
    the package, `-m runpy` and `-c` included; a form it does not read
    runs unseen, as any script can. It reads a
    Bash command's words, so reading or naming a protected file passes. If
    `sealed.lock` is missing or does not parse, for example during a
    merge, it protects what the committed `sealed.lock` protects and
    blocks writes to the lock; if neither parses, it protects every path
    they still name and what the last committed version that parses
    protects. It is a convenience, a copy of the core's rule that a test
    keeps equal to it. The checks that count are the ones in
    `docs/verification.md`. Run the script again after
    `agents/claude-code/` changes, from a checkout of `main`: the hook in
    `.claude/` is a copy of the checkout's.
*   **Maintainer session.** Start Claude Code with
    `LOOPGT_MAINTAINER=1` when you want it to change protected files for
    you (`AGENTS.md`, rule 1). The hook then lets every file and every
    command through, `freeze lock` and the commands on seals included,
    and blocks one thing: a write to its own copy in `.claude/`. What
    rule 1 still asks of such a session is not the hook's to check: your
    word before a freeze, and before a command on a seal, for the unit
    that you name.
