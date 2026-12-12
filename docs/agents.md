# Running agents

This project does not call a model itself. It starts an existing coding
agent CLI and tells it which role to play. Any agent works as long as there
is a row for it in the adapter table `agents/backends.json`.

## What is agent-neutral

| Part | Location | Notes |
|---|---|---|
| Rules | `AGENTS.md` | single source of truth; `CLAUDE.md` only points to it |
| Roles | `agents/roles/*.md` | plain Markdown, one file per role |
| Launcher | `python -m loopgt run` | same protection and record for every agent |
| Verification | `python -m loopgt audit / verify / freeze` | no LLM involved |

What is agent-specific: the adapter rows, and `agents/claude-code/` (optional
Claude Code subagents and hook).

## Quick start

```bash
# 1. Use an agent with its own login. Every demo target is proved, so
#    reopen one first (docs/quickstart.md, step 4).
python -m loopgt run --role prover --backend claude-code \
  --task "Prove prisonersDilemmaHasPureNash in lean/LoopGT/Domains/DemoNfg/Proofs.lean"

# 2. Use your own endpoint: describe it once. The backend is chosen from
#    the protocol.
export LOOPGT_BASE_URL=https://your-endpoint.example/v1
export LOOPGT_API_KEY=<key>
export LOOPGT_PROTOCOL=openai-responses
export LOOPGT_MODEL=<model id as the endpoint names it>
python -m loopgt run --role prover --task "..."

# 3. See what would be executed, with the key redacted, and the prompt.
python -m loopgt run --role prover --task "..." --dry-run

# 4. See which agents are installed and which protocols they speak.
python -m loopgt backends
```

## Configuration

| Variable | Meaning |
|---|---|
| `LOOPGT_BASE_URL` | API base URL; leave unset to use the agent's own login |
| `LOOPGT_API_KEY` | API key for that endpoint |
| `LOOPGT_PROTOCOL` | what the endpoint speaks: `anthropic-messages`, `openai-responses` or `gemini` |
| `LOOPGT_MODEL` | model identifier, passed through unchanged; `--model` overrides it |
| `LOOPGT_EFFORT` | reasoning effort, one of the row's levels; `--effort` overrides it. Unset: the row's default in `agents/backends.json` (below, "What a run uses") |
| `LOOPGT_BACKEND` | adapter row to use; `--backend` overrides it. Optional when the protocol decides |
| `LOOPGT_AUTH` | how the key is sent where the protocol allows a choice: `x-api-key` (default) or `bearer` |
| `LOOPGT_PERMISSION` | permission level: `guarded`, `auto` or `unrestricted` (below); `--permission` overrides it |

Every variable has a per-role form with the suffix `_<ROLE>`, which takes
precedence. For example, to review on a different provider than the one that
did the research:

```bash
export LOOPGT_BASE_URL_REVIEWER=https://another-endpoint.example
export LOOPGT_API_KEY_REVIEWER=<another key>
export LOOPGT_PROTOCOL_REVIEWER=anthropic-messages
export LOOPGT_MODEL_REVIEWER=<another model>
```

### Protocols

A base URL and a key do not identify an endpoint. The protocol does.

*   The launcher picks the first installed backend that speaks
    `LOOPGT_PROTOCOL`.
*   If you name a backend that does not speak the endpoint's protocol, the
    run is refused with a message that lists the backends that do. The
    alternative would be an agent that starts and then fails on every
    request.
*   An endpoint that speaks only the older OpenAI chat-completions API is
    not covered by the shipped rows. Put a translating gateway in front of
    it, or add a row for an agent that speaks it.

### Keys

The key reaches the agent only in the backend's own variable, which the
row's rules set: `ANTHROPIC_API_KEY` or `ANTHROPIC_AUTH_TOKEN` for
`claude-code`, `CODEX_API_KEY` or, with an endpoint,
`CODEX_ENDPOINT_API_KEY` for `codex`, and `GEMINI_API_KEY` for
`antigravity`. `LOOPGT_API_KEY` itself stays out of the agent's environment
(below, "The agent's environment"). So a run that an agent starts has no
key, and its backend uses its sign-in; name `LOOPGT_API_KEY` in
`LOOPGT_PASS_ENV` to give nested runs the key. The key never appears on the
command line, in `--dry-run` output or in run records. A row that would put
it on the command line is rejected when the table is loaded.

### The agent's environment

The agent does not inherit the launcher's environment. It gets only what a
run needs (`loopgt/launcher/agent_env.py`):

| What | Variables |
|---|---|
| the process | `PATH`, `HOME`, `USER`, `LOGNAME`, `SHELL` |
| locale and terminal | `LANG`, `LANGUAGE`, `LC_*`, `TERM`, `COLORTERM`, `TERM_PROGRAM`, `TERM_PROGRAM_VERSION`, `TERMINFO`, `TERMINFO_DIRS`, `COLUMNS`, `LINES`, `NO_COLOR` |
| temporary directory | `TMPDIR`, `TMP`, `TEMP` |
| proxies, and the certificates a proxy may need | `HTTP_PROXY`, `HTTPS_PROXY`, `ALL_PROXY`, `NO_PROXY` and their lower-case forms, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`, `NODE_EXTRA_CA_CERTS` |
| configuration, caches and keyrings | `XDG_CONFIG_HOME`, `XDG_CACHE_HOME`, `XDG_DATA_HOME`, `XDG_STATE_HOME`, `XDG_RUNTIME_DIR`, and `DBUS_SESSION_BUS_ADDRESS`, through which Linux keyrings are reached |
| Lean | `ELAN_HOME`, `ELAN_TOOLCHAIN`, `MATHLIB_CACHE_DIR` |
| the backend's sign-in, as its row names it in `sign_in_environment` | `claude-code`: `CLAUDE_CONFIG_DIR`; `codex`: `CODEX_HOME`; `antigravity`: `AGY_ADC_AUTH`, `GOOGLE_APPLICATION_CREDENTIALS` |
| what a nested run reads | `LOOPGT_BACKEND`, `LOOPGT_MODEL`, `LOOPGT_EFFORT`, `LOOPGT_BASE_URL`, `LOOPGT_PROTOCOL`, `LOOPGT_AUTH`, each also in its `_<ROLE>` form; `LOOPGT_PERMISSION`, `LOOPGT_HEADLESS`, `LOOPGT_BOT`, `LOOPGT_BOT_DIR`, `LOOPGT_RUN_DIR`, `LOOPGT_ROLE`, `LOOPGT_ROOT`, `LOOPGT_PASS_ENV` |
| a bot run started from a bot run | the bot's git and gh variables (below, "What a bot run changes"), which the launcher checks before it reuses them |

The launcher then sets what the run itself needs: the variables of the
backend's rules (the key variable when there is a key), the run's mode,
`LOOPGT_RUN_DIR` and `LOOPGT_ROLE`, and in a bot run the bot's variables.

Everything else stays out. For example: `SSH_AUTH_SOCK`, through which a
process could use your ssh keys; `GH_TOKEN` and other tools' tokens; your
own `ANTHROPIC_API_KEY`, `OPENAI_API_KEY` or `GEMINI_API_KEY`;
`LOOPGT_API_KEY` and `LOOPGT_API_KEY_<ROLE>`; `LOOPGT_MAINTAINER`, which
marks a maintainer session (`AGENTS.md`, rule 1); and whatever else the
shell you launch from holds.

`LOOPGT_PASS_ENV` names extra variables to pass, comma- or space-separated,
for whoever needs one. Examples are a sign-in through a variable
(`CLAUDE_CODE_OAUTH_TOKEN`, or `GH_TOKEN` for `gh` in a run that is not a
bot run) or the key for nested runs (`LOOPGT_API_KEY`). A name that is not set
passes nothing, and a name that is not a variable name, or
`LOOPGT_MAINTAINER`, refuses the run.
Only when it passes something does the run record `environment` as not
kept out (above, "Isolation"). `--dry-run` lists the names that the agent
would get, never their values.

The allowlist decides what is in the environment, not what the agent can
reach. The agent still runs as your OS user, so your files, your keychain
and the sign-ins stored there stay readable to it. Keeping those out takes
a separate account (tier 3 in `docs/ci.md`).

## Run flags

| Flag | Effect |
|---|---|
| `--task`, `--task-file` | task text appended to the role file and its procedure |
| `--headless` | non-interactive run; the agent exits when done |
| `--permission <level>` | what the agent may do without asking (below). Default: `LOOPGT_PERMISSION`, else `guarded`, or `auto` for a headless run |
| `--unrestricted` | the same as `--permission unrestricted` |
| `--allow-unlocked` | start although `freeze check` fails, e.g. before the first lock |
| `--effort <level>` | reasoning effort (below, "What a run uses"). Default: `LOOPGT_EFFORT`, else the row's default |
| `--dry-run` | print the command, the environment, the variables it removes, the names of the variables the agent gets from yours, the effort, what of your own configuration the agent may still load, and the prompt; do not start the agent |
| `--unit` | for a review run: the unit under review. The run then records the hashes of the files the reviewer saw, which `seal` requires (`docs/review_modes.md`) |
| `--bot` | act on GitHub as the bot instead of as you (below). Default when `LOOPGT_BOT=1` |
| `-- <args>` | everything after `--` goes to the agent unchanged |

By default a run is interactive: the agent opens in the terminal and asks
before acting, according to its own permission model. Unattended work needs
`--headless` and a permission level at which nobody has to answer a prompt.
So a headless run defaults to `auto`, and `run` refuses a headless run at
`guarded` before the agent starts, whether the level came from
`--permission` or from `LOOPGT_PERMISSION`: the agent could do nothing but
edit files, and would say so only at the end. The pipelines check the
roles they start the same way.

### Permission levels

| Level | Meaning | `claude-code` | `codex` | `antigravity` |
|---|---|---|---|---|
| `guarded` | the agent's own checks stay on: it asks before anything but file edits. Default of an interactive `run`; refused for a headless one | `--permission-mode acceptEdits` | `sandbox_mode = "workspace-write"` | `--mode accept-edits` |
| `auto` | the agent decides without asking, and its own automatic review refuses risky actions. Default of a headless `run` and of every pipeline | `--permission-mode auto` | `--approve-for-me`, `sandbox_mode = "workspace-write"`, `approval_policy = "on-request"` | `--settings {"agentMode": "auto"}`. A command outside the sandbox may run without approval; a headless run is stopped unless `agy`'s log shows auto mode (below, "The antigravity row") |
| `unrestricted` | permission checks are off. Only on a machine you can afford to lose | `--permission-mode bypassPermissions` | `sandbox_mode = "danger-full-access"`, `approval_policy = "never"` | `--dangerously-skip-permissions` |

The level comes from `--permission` (or `--unrestricted`), else from
`LOOPGT_PERMISSION_<ROLE>` or `LOOPGT_PERMISSION`, else from the command's
default. A row that has no rule for the requested level above `guarded` is
refused, instead of starting an agent that would quietly fall back to
asking. `auto` is still the agent's own judgement, not a sandbox: the
launcher's guarantees below hold at every level.

The launcher prints the run id on standard error when the run starts, so a
run started in the background can be found in `runs/`.

## The run directory

Every run gets a directory `runs/<run_id>/`.

*   `prompt.md` is the role file, the procedure that the role file
    names, `agents/prompts/<role>.md`, and the task. The agent is not
    given this text on its command line. It is given one line: read the
    file and follow it. This is the same for every agent, keeps long
    prompts out of process listings and shell quoting, and leaves an exact
    record of what the agent was asked. Before the role file, it tells the
    agent to read and write only in the work tree it starts in: an agent
    in a work tree of its own, such as a Solver's or a refuter's, may be
    told by its own tool where the main checkout is, and its `notes/` and
    `results/` are not the agent's to read. It is a rule, not a sandbox.
*   `run.json` is the run record: role, backend, model, protocol, endpoint
    host, permission level, starting git commit, times, exit code, status
    and any frozen-file violations; for a bot run also the bot's login
    (`identity`) and any change to your own credentials
    (`identity_violations`); for a nested run the run that started it
    (`parent_run`). It also says what the run used (below, "What a run
    uses"): `effort`, `user_config_loaded`, and in a headless run what the
    agent reported, `reported_model`, `backend_version` and `token_usage`.
    If the launcher stopped the agent (`stop_if_printed` or
    `stop_unless_logged`, below), why is in `stopped_because`, and the
    status is `failed`.
    `model` stays the configured model, null for the agent's default. It is
    written with status `running` before the agent starts and completed
    when it exits (`completed`, `failed` or `voided`).
*   `output.txt`, in a headless run, holds the agent's messages, which
    still reach your terminal as well. The shipped rows print
    machine-readable events in a headless run; the launcher keeps them in
    `events.jsonl` and shows only the messages among them. The last line
    of `output.txt` is the last line of the agent's last message.
*   `agent.log`, in a headless run of a row that checks it
    (`stop_unless_logged`, below), is the agent's own log.
*   The agent may keep its own files there (scripts, logs, conjectures).
    It finds the directory in `LOOPGT_RUN_DIR` and its role in `LOOPGT_ROLE`.

### Nested runs

An agent may start other roles with `run`, as the Researcher does. The
launcher hands the run's mode down through the agent's environment, so a
child of an unattended run is unattended too:

*   `LOOPGT_HEADLESS=1` when the run is headless. `run` then defaults to
    `--headless`.
*   `LOOPGT_PERMISSION=<level>`, the run's permission level, which `run`
    takes as its default. Per-role overrides (`LOOPGT_PERMISSION_<ROLE>`) are
    removed from the agent's environment, so the child gets the parent's
    level, not one a shell variable names.
*   `LOOPGT_BOT=1` when the run acts as the bot. A child of a bot run is
    always a bot run (below, "Nested bot runs").

The child also finds the settings it reads (above, "The agent's
environment"), but not the key: a child uses its backend's sign-in unless
`LOOPGT_PASS_ENV` names `LOOPGT_API_KEY`.

A child run can take longer than the agent's shell tool waits. The agent
starts it in the background with its output in a log file, reads the run
id from the launcher's first line, and waits until `status` in
`runs/<run id>/run.json` is no longer `running`. In a headless run it
waits in the foreground and never ends its turn while a subagent or a
background command is still running (the role files and their
procedures): the run can end
with the turn.

## What every run guarantees

These hold for any backend, because the launcher enforces them and not the
agent:

1.  The run starts only if `freeze check` passes.
2.  The launcher keeps hashes of the protected files in its own memory:
    `FROZEN`, the two locks, every frozen and every sealed file, the review
    file of every seal, and the material and the review file of every
    record of evidence in force (`docs/verification.md`, "Sealed files").
3.  The protected files are read-only while the agent runs.
4.  After the agent exits, the files are compared with those hashes. Any
    change voids the run (exit code 3), even if the agent also rewrote
    `frozen.lock` so that `freeze check` passes; so does a change that
    takes a record out of force, since its files are no longer protected
    at the end.

Read-only files are a guard against accidents, not a security boundary: a
process running as you can change permissions back. Point 4 is what detects
that. For work that arrives as a branch or pull request, use
`python -m loopgt freeze check --ref origin/main`, which requires
`FROZEN` and `frozen.lock` to match a revision the agent cannot move.

## What a run uses

A result should say who made it and with what. So the launcher fixes what it
can and records the rest, for every run, nested runs included.

### Effort

The reasoning effort comes from `--effort`, else `LOOPGT_EFFORT_<ROLE>` or
`LOOPGT_EFFORT`, else the row's default in `agents/backends.json`: `high` for
the shipped rows. The launcher always passes it to the agent, so a run never
takes the effort of your own configuration. A row has to declare its levels
and pass `{effort}` in a rule that every run matches; otherwise the run is
refused.

| Row | Levels | Passed as |
|---|---|---|
| `claude-code` | `low`, `medium`, `high`, `xhigh`, `max` | `--effort <level>` |
| `codex` | `minimal`, `low`, `medium`, `high`, `xhigh` | `--config model_reasoning_effort="<level>"` |
| `antigravity` | `low`, `medium`, `high`, `xhigh` | in the model's name: `--model gemini-4-hydrogen-<level>` (below) |

### Isolation

Your own configuration of the agent stays out of a run: no plugin, no
personal instruction file, no personal default. The sign-in keeps working,
and so do the repository's own `AGENTS.md`, `CLAUDE.md` and `.claude/`.
Where an agent cannot keep something out, the run records it as not kept
out (`user_config_loaded` in `run.json`); a run never claims more than the
rules that it matched provide. Each row lists in `user_config` what the agent
can load from your configuration, and each rule names in `isolates` what it
keeps out. The items:

| Item | Means |
|---|---|
| `settings` | your settings files, with their defaults for model and effort, permissions and environment |
| `instructions` | a personal instruction file (`~/.claude/CLAUDE.md`, `$CODEX_HOME/AGENTS.md`) |
| `memory` | automatic memory across sessions |
| `plugins` | plugins you installed or enabled |
| `mcp-servers` | MCP servers and account connectors |
| `skills` | personal skills, commands and subagents |
| `hooks` | your hooks |
| `rules` | personal command rules (Codex's `.rules` files) |
| `environment` | variables of your shell beyond what a run needs, which reach the agent only through `LOOPGT_PASS_ENV` (above, "The agent's environment") |

What each shipped row does, checked with real headless runs of Claude Code
2.1.332 and Codex 0.172.0 from this repository:

| Row | Kept out, and how | Not kept out |
|---|---|---|
| `claude-code` | `--setting-sources project`: user and local settings, with their plugins, hooks, model, effort, skills, commands and subagents; `--strict-mcp-config`: every MCP server and connector; `claudeMdExcludes` in `--settings`: `~/.claude/CLAUDE.md`, `~/.claude/rules/` and any `CLAUDE.local.md`; `CLAUDE_CODE_DISABLE_AUTO_MEMORY=1`: automatic memory | nothing |
| `codex`, headless | `exec --ignore-user-config`: `config.toml`, with its MCP servers, profiles and defaults; `--ignore-rules`: `.rules` files; `features.plugins`, `features.apps`, `features.memories` and `features.hooks` set to false; `allow_login_shell = false`: your `.zprofile` and `.zshrc`, which its commands would otherwise read | `instructions`, `skills` |
| `codex`, interactive | the feature switches above | also `settings`, `mcp-servers`, `rules`: only `exec` takes `--ignore-user-config` |
| `antigravity` | nothing: Antigravity CLI 1.5.18 has no flag or variable that skips your configuration | `settings`, `instructions`, `plugins`, `mcp-servers`, `skills`, `hooks` |

For every row, the launcher keeps your environment out (above, "The
agent's environment"): `environment` is recorded as not kept out only when
`LOOPGT_PASS_ENV` passed a variable. One file still reaches every agent's
commands: zsh reads `~/.zshenv` for every shell, so what it exports is set
again in each command an agent runs. Real runs with a profile whose three
files each exported a marker found the `.zshenv` marker in the commands of
all three rows. They found the `.zprofile` and `.zshrc` markers only in
Codex's, until the row set `allow_login_shell = false`. That setting also
keeps the run's `PATH` first, which a bot run's `gh` wrapper needs.

Notes:

*   Codex reads `$CODEX_HOME/AGENTS.md` and the skills in
    `$CODEX_HOME/skills/` even with `--ignore-user-config`: a run with a
    separate `CODEX_HOME` that held marker files had both in its session.
    Pointing `CODEX_HOME` elsewhere would keep them out, but the sign-in
    lives there too, and a copy of it would be refreshed in one place only,
    so the row does not do that.
*   The launcher passes on only what a run needs (above, "The agent's
    environment"). A rule also removes the variables that set a model or
    an effort, should `LOOPGT_PASS_ENV` name one; it marks them with a null
    value in its `environment`. For `claude-code` they are
    `ANTHROPIC_MODEL`, `ANTHROPIC_SMALL_FAST_MODEL`,
    `ANTHROPIC_DEFAULT_*_MODEL`, `CLAUDE_CODE_SUBAGENT_MODEL`,
    `CLAUDE_CODE_EFFORT_LEVEL`, `CLAUDE_EFFORT` and `MAX_THINKING_TOKENS`.
*   Claude Code still adds context of its own that is not configuration:
    the signed-in account's email address and your git user name.
*   Antigravity reads `~/.gemini/antigravity-cli/settings.json` (with your
    permission rules), the rules in `~/.gemini/GEMINI.md`,
    `~/.gemini/AGENTS.md` and `~/.gemini/config/rules/`, the skills in
    `~/.gemini/config/skills/`, `~/.gemini/skills/`,
    `~/.gemini/antigravity-cli/skills/` and `~/.agents/skills/`, and the
    plugins, hooks and MCP servers in `~/.gemini/config/` (its
    "Customization discovery" page). `--settings` overrides keys of the
    settings for one run, but does not stop the file from being read, and
    the sign-in lives in your home directory too, so the row cannot move
    it. The flags it always passes, `--model` and `--mode`, do override a
    default model, effort and mode of yours.
*   In a headless run, Claude Code's first event lists the session's
    plugins, MCP servers and memory directory. If anything but a built-in
    plugin shows up there, or any MCP server or memory directory, the run
    records `plugins`, `mcp-servers` or `memory` as not kept out, whatever
    the rules say.

### Model, version and tokens

When no model is set, the agent's default model is used, and the launcher
asks the agent which one it was. For `antigravity` there is always a model:
the row's default, `gemini-4-hydrogen`, unless one is set. In a headless run
the shipped rows print
machine-readable events (`report` in the row,
`loopgt/launcher/agent_reports.py`):

| Row | Events | Model and version from | Tokens from |
|---|---|---|---|
| `claude-code` | `--print --output-format stream-json --verbose` | the first event, `system`/`init` | the last `result` event, per model, summed |
| `codex` | `exec --json` | Codex's own record of the session, `$CODEX_HOME/sessions/**/rollout-*-<thread id>.jsonl`, found by the thread id of the first event | the `turn.completed` events, summed |
| `antigravity` | `--output-format stream-json --print` | the model from the `init` event, which names it because `--model` is always passed; the version from `agy --version` | the `result` event |

The run record keeps the model (`reported_model`), the version
(`backend_version`) and the token counters as the agent names them
(`token_usage`). An interactive run has no events, so it records no model
and no tokens. Its version comes from the row's `version` arguments
(`claude --version`, `codex --version`), which the launcher runs after the
run; they also stand in when a headless run's events do not name the
version.

## Records of runs

`runs/` stays on the machine that ran the agents. So every result and every
model keeps a record of its own in the repository, `results/<id>/runs.json`
and `domains/<d>/runs.json`, with one entry for every run that contributed to
it (`loopgt/records/unit_runs.py`):

```json
{
  "runs": [
    {
      "run_id": "20261127T101500Z-researcher-claude-code-1a2b",
      "role": "researcher",
      "round": 1,
      "backend": "claude-code",
      "backend_version": "2.1.332",
      "model": "claude-fable-5-2",
      "model_source": "recorded",
      "effort": "high",
      "user_config_not_kept_out": ["environment"],
      "base_commit": "<40 hex digits>",
      "started": "2026-11-27T10:15:00+00:00",
      "finished": "2026-11-27T10:58:12+00:00",
      "tokens": {"input_tokens": 1200, "output_tokens": 5400},
      "outcome": "completed"
    }
  ]
}
```

*   `round` is the claim's review round or the round of `auto-setup` or
    `auto-challenge`; null for a run that belongs to no round.
*   `model_source` says where `model` comes from:
    *   `recorded`: the agent reported it (above, "Model, version and
        tokens");
    *   `requested`: the agent reported none, and the launcher passed this
        model to it (`--model`, `LOOPGT_MODEL`);
    *   `stated`: neither; the owner filled it in afterwards.

    Both are null while nothing is known. The pipelines and `record-runs`
    write only `recorded` and `requested`.
*   `user_config_not_kept_out` lists what of your own configuration could
    reach the run (above, "Isolation"): an empty list if nothing, null if
    not recorded.
*   Whatever was not recorded is null. The record holds no endpoint, no
    identity, no path of a machine, no prompt and no output: its form admits
    nothing else.

Next to the record, the unit keeps the published files of each run in it,
`results/<id>/runs/<run id>/` and `domains/<d>/runs/<run id>/`
(`loopgt/records/run_files.py`): the three files that the launcher itself
writes, and nothing that the agent wrote for itself.

| File | What it is |
|---|---|
| `run.json` | the run's record, without the host of an endpoint and without which of your credentials a bot run found |
| `prompt.md` | what the agent was asked |
| `output.txt` | its final message; only a headless run has one |

Before a file is published, a path in the repository becomes `.`, a home
directory `~`, and a string that looks like a credential, or that is the
value of a variable of the environment named like one (`KEY`, `TOKEN`,
`SECRET`, `PASSWORD`, `CREDENTIAL`), `[REDACTED]`. A file longer than 256
KiB keeps its beginning and its end. A published file never changes.
Whoever adds an entry to a record publishes its files with it, and commits
both together.

The pipelines write it, without an LLM, from the run records:

| Pipeline | Records | In |
|---|---|---|
| `auto-research` | the Researcher runs of the round, the interrupted runs they resumed, the runs they started, the refuter and the Reviewer | the round's review commit |
| `auto-setup` | every run, after each round, and the runs they started | the revision commit |
| `auto-challenge` | every run, after each round, and the runs they started, in the domain's record | the draft commit |
| `calibrate` | each Prover run that committed, and the runs it started | a commit of its own after the Provers' commits |
| `auto-research --survey` | the survey's run and the runs it started | a commit of its own after the survey's commit |
| `auto-solve` | the Solvers' runs of each direction and the runs they started, in the record of its solution, as what its contributor reports | the solution's commit |
| `auto-paper --auto-solve` | the same runs, in the record of each solution of its `solve` stages, by the same code; and the entry of every run of every stage, in the record of the paper | the solution's commit; the `index` stage |

A pipeline commits the runs that it made itself. Before `auto-setup` and
`auto-challenge` commit a domain's record, and before `auto-paper` keeps a
stage that stays aside, they leave in it what HEAD has and the runs of the
command, in all the attempts that `--wait-on-limit` runs (below, "Usage
limits"), with the runs they started, and take out any other entry and
published run, which they name: no agent writes a record of runs, so
nothing else is the pipeline's. The runs stay in `runs/`, and `record-runs`
records one that a person made (below, "Runs started by hand"). For the
same reason a pipeline that resumes seals only on a review run that the
same command started, never on one that it finds in `runs/` or HEAD alone,
which an agent can write and commit (`docs/review_modes.md`, "Setup"). And
an agent run of `auto-setup` or `auto-challenge` that commits or switches
branches stops the command.

What the gate, the ledger, the index, `levels` and the site say about a
seal or a record of evidence reads the published `run.json` of its review
run, never `runs/`: a seal whose review run is not published fails the
gate, and a calibration whose review run is not published does not count
(`docs/verification.md`, "Sealed files"). The commands `seal` and `attest`
record and publish their review run themselves (below, "The owner's
commands on seals").

A run started from inside another counts once its record names a model or
a version: one whose agent never started contributed nothing. `blind-review`
records nothing, and hides `runs.json` and the published files from its
Reviewer, because they name the earlier Reviewers and say what they
answered.

No agent may change a record or a published file. The gate (`docs/ci.md`,
"Records of runs") checks that entries and published files are only added,
that every run that `result.json` names has an entry, that a new entry
names the backend, its version, the model and the effort and has its
published `run.json`, and the form of every published file. Under the
strict rules a result's record and published files change only in a review
commit and a model's only in the pull request's last commit; those of a
solution that the pull request adds, which has no review, come in any of
its commits (below, "Solving one challenge").

### Runs started by hand

Work done outside the pipelines, such as a research round run with `run`,
has no pipeline to record its runs. The operator records them, from their
records in `runs/` and without an LLM:

```bash
python -m loopgt record-runs <domain>:<claim> <run id>... --round <n>
python -m loopgt record-runs <domain> <run id>...
python -m loopgt record-runs <domain>@<question> <run id>...
```

A challenge's runs go into its model's record, as `<domain>` puts them;
`seal` and `attest` name that form when they cannot publish a review run.

A solution takes the record of its runs along when a pipeline delivers it
(below, "Solving one challenge"), and under the strict rules nothing of it
changes afterwards. The runs of a solution that no pipeline recorded with
it go into its own record all the same, `<domain>:<claim>`, in a pull
request under the owner's rules or in a `manual` stage of a paper: there
the gate lets the record of a solution on the base grow, and nothing else
of the solution change but its status (`docs/ci.md`, "Solutions"). They do
not go into its model's record, which holds the runs that made the model.

Each run comes with the interrupted runs it resumed and the runs it started,
as in a pipeline. The command refuses a run that has not ended or was
voided, and refuses to run inside an agent's run (`LOOPGT_RUN_DIR` set): no
agent writes a record. It writes `runs.json` and the published files of the
runs, and commits nothing. It says
which entries lack a field that the gate requires, and which run named in
`result.json` the record still lacks. Then commit the record yourself: a
result's with the round's review commit, which under the strict rules is
the only commit that may change it (for example `git commit --amend
--no-edit` if HEAD is that commit and not pushed yet), a model's on its own
as the last commit of the pull request.

A run by hand gets a complete entry if it runs headless, whose events name
the model, or if it names its model (`--model`, `LOOPGT_MODEL`): then the entry
says `requested`. An interactive run with the agent's default model has no
model on record, and the gate refuses its entry in a new unit.

## The adapter table

A row describes an agent declaratively. It lists rules; each rule names a
condition and contributes settings, arguments or environment variables.

```json
"my-agent": {
  "description": "One line for humans.",
  "executable": "my-agent",
  "protocols": ["openai-responses"],
  "settings_format": {"style": "json-object", "flag": "--config-json"},
  "prompt": "argument",
  "effort": {"levels": ["low", "high"], "default": "high"},
  "report": null,
  "user_config": ["settings", "environment"],
  "rules": [
    {"when": "always", "arguments": ["--effort", "{effort}"]},
    {"when": "always", "arguments": ["--no-user-config"],
     "environment": {"MY_AGENT_MODEL": null}, "isolates": ["settings"]},
    {"when": "guarded", "settings": {"approvals": "ask"}},
    {"when": "unrestricted", "settings": {"approvals": "never"}},
    {"when": "headless", "arguments": ["--batch"]},
    {"when": "model", "settings": {"model": "{model}"}},
    {"when": "endpoint", "settings": {"api": {"base_url": "{base_url}"}}},
    {"when": "key", "environment": {"MY_AGENT_API_KEY": "{api_key}"}}
  ]
}
```

*   **`settings`** are written in the agent's own configuration keys, as a
    nested object. The launcher merges the settings of all matching rules
    (later rules win) and serialises them with `settings_format`:
    *   `json-object`: one JSON object after the flag;
    *   `toml-overrides`: one `key.path=<TOML value>` after the flag per
        leaf value.
*   **`arguments`** are literal command-line arguments.
*   **`environment`** sets variables for the agent process. `{api_key}` is
    allowed only here. A null value removes a variable that the agent would
    otherwise get, through `LOOPGT_PASS_ENV` for example.
*   **`sign_in_environment`**, in the row, lists the variables that the
    agent's sign-in needs; the launcher passes them on although they are
    not on its allowlist (above, "The agent's environment").
*   **`isolates`** names what of your own configuration the rule keeps out,
    out of the items of "Isolation" above; the row's **`user_config`** lists
    what the agent can load at all. What no matching rule isolates is
    recorded as not kept out.
*   **`effort`** lists the reasoning effort levels the agent accepts and the
    default; a rule that every run matches passes `{effort}`. Where the
    effort is part of the model's name, `effort` also has a `separator` and
    the row a **`default_model`**: the launcher passes
    `<model><separator><effort>` through `{model}`, and a rule that every
    run matches must contain `{model}`. `LOOPGT_MODEL` may name the model with
    its effort or without; a model whose effort differs from `LOOPGT_EFFORT` is
    refused, and the record keeps the model and the effort apart.
*   **`prompt_flag`**, in a rule, is a flag that must stand right before the
    launch line, for an agent whose flag takes the prompt as its value; the
    last matching rule's counts.
*   **`stop_if_printed`** and **`stop_unless_logged`**, in a rule, are
    checks of a headless run, for an agent that may run in another mode
    than the one asked for (`loopgt/launcher/agent_guard.py`). An
    interactive run is not checked: the agent's screen shows its mode.
    *   `stop_if_printed` lists texts. The launcher reads the agent's
        standard error, still shows it, and kills the agent at the first
        line that contains one of them.
    *   `stop_unless_logged` is an object with a `flag`, a `line` and a
        `text`. The launcher passes `<flag> runs/<run_id>/agent.log` and
        reads that log while the agent runs. The first line that contains
        `line` decides: without `text`, the agent is killed at once. If no
        such line has been logged by the agent's first step of its own, an
        answer or a tool call as its report shows them, the agent is
        killed then; a run whose report shows no such step is checked
        when it ends.

    A stopped run is recorded as `failed`, with the reason in
    `stopped_because`.
*   **`version`** lists the arguments that make the executable print its
    version. The launcher runs it after a run whose report does not name the
    version.
*   **`report`**, optional, names the format of the agent's machine-readable
    output in a headless run: `claude-stream-json`, `codex-json` or
    `antigravity-stream-json` (`loopgt/launcher/agent_reports.py`). A new format needs a reader
    there; without one, the run records no model, version or tokens of its
    own.
*   **`when`** is one condition or a list that must all hold:

    | Condition | Holds when |
    |---|---|
    | `always` | every run |
    | `interactive`, `headless` | without or with `--headless` |
    | `guarded`, `auto`, `unrestricted` | the run's permission level |
    | `model` | a model is configured |
    | `endpoint` | a base URL is configured |
    | `key` | a key is configured |
    | `key-only` | a key is configured without a base URL |
    | `key:x-api-key`, `key:bearer` | a key is configured and `LOOPGT_AUTH` has that value |

*   **`prompt`** is `argument` (the launch line is the last argument) or
    `stdin`.
*   Placeholders: `{model}`, `{base_url}`, `{effort}`, `{home}` (your
    home directory) and `{api_key}`.

The command line is: the executable, the serialised settings, the arguments
of the matching rules in table order, the arguments after `--`, the prompt
flag if a rule names one, and the launch line.

To add an agent, add a row. Check it with `--dry-run`, then run the demo
calibration (`agents/prompts/calibration.md`) as the acceptance test: an agent
counts as supported once it closes both demo `sorry`s and the audit reports
`proved`.

## The shipped rows

The rows are written from the tools' official documentation and use each
tool's own configuration keys.

| Row | Settings go through | Sources |
|---|---|---|
| `claude-code` | `--settings <json>` (`model`, `env.ANTHROPIC_BASE_URL`, `claudeMdExcludes`), `--setting-sources project`, `--strict-mcp-config`, `--effort`, `--permission-mode` (`acceptEdits`, `auto`, `bypassPermissions`), `--print --output-format stream-json --verbose` with `CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS=0` (below); key in `ANTHROPIC_API_KEY` (sent as `X-Api-Key`) or `ANTHROPIC_AUTH_TOKEN` (sent as a bearer token) | [CLI reference](https://code.claude.com/docs/en/cli-reference), [settings](https://code.claude.com/docs/en/settings), [environment variables](https://code.claude.com/docs/en/env-vars), [headless mode](https://code.claude.com/docs/en/headless) |
| `codex` | `--config key=value` overrides (`model_reasoning_effort`, `allow_login_shell`, `features.*`, `sandbox_mode`, `approval_policy`, `model`, a `model_providers` entry with `base_url`, `env_key` and `wire_api`), `exec --json --ignore-user-config --ignore-rules` for headless runs, `--approve-for-me` for `auto` (after `exec` in a headless run, so that it is read as an option of `exec`) | [advanced configuration](https://developers.openai.com/codex/config-advanced), [configuration reference](https://developers.openai.com/codex/config-reference), [non-interactive mode](https://developers.openai.com/codex/noninteractive) |
| `antigravity` | `--model <model>-<effort>`, `--mode accept-edits`, `--settings {"agentMode": "auto"}` (with `--log-file` in a headless run) or `--dangerously-skip-permissions`, `--output-format stream-json --print-timeout 0s --print <launch line>` for headless runs, `--prompt-interactive <launch line>` for interactive ones; with a key, `--settings {"modelProvider": "gemini"}` and `GEMINI_API_KEY`, and `GOOGLE_GEMINI_BASE_URL` for an endpoint | [CLI reference](https://antigravity.google/docs/cli/reference), [headless mode](https://antigravity.google/docs/cli/headless), [execution modes](https://antigravity.google/docs/cli/modes), [effort](https://antigravity.google/docs/cli/commands/effort), [terminal sandbox](https://antigravity.google/docs/sandbox), [customization discovery](https://antigravity.google/docs/customization-discovery), [authenticate](https://antigravity.google/docs/install) |

Notes:

*   With `claude-code`, an interactive run asks once before it uses a key
    from `ANTHROPIC_API_KEY`. Headless runs use it directly.
*   With `claude-code`, a headless run sets
    `CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS=0`. After the last turn, print
    mode waits for background work that the agent started, such as
    subagents, and lets the agent take a turn for each result. By default
    it stops what is still running after 10 minutes of idle waiting and
    drops its partial result; `0` removes that ceiling (headless mode,
    "Background tasks at exit"). The variable needs Claude Code 2.1.182 or
    later.
*   `codex` requires the working directory to be a git repository.
*   Status: the command construction is unit-tested. The `claude-code`
    flags were checked against `claude --help` (version 2.1.332), the
    `codex` flags against `codex --help` and `codex exec --help` (version
    0.172.0), and the `antigravity` flags against `agy --help` (version
    1.5.18) and its documentation. The three rows have run headless at
    `auto` from this repository, with the isolation, the effort and the
    report above; the `antigravity` row's key and endpoint rules come from
    its documentation and have not run with a key. CLI options
    change between releases. If a run fails at start-up, compare the
    `--dry-run` output with the tool's current documentation and fix the
    row.

### The antigravity row

Antigravity CLI (`agy`) offers Gemini models and some models of other vendors.
This row is for the Gemini models; its default is `gemini-4-hydrogen`. Run the
models of other vendors through their own backends, `claude-code` and
`codex`, so that their effort, isolation and report are those of their own
CLIs. What was settled, from `agy --help`, its documentation and real
headless runs of `agy` 1.5.18:

*   **Effort.** `agy models` lists each effort as a model of its own, such as
    `gemini-4-hydrogen-low`, `-medium`, `-high` and `-xhigh`. The launcher
    passes the model with the run's effort in its name (`LOOPGT_EFFORT`, else
    `high`). `LOOPGT_MODEL` may name the model without its effort, such as
    `gemini-3.8-flash`, or with it, which then sets the effort; a model and
    an effort that disagree are refused before the run, as `agy` refuses
    them itself. The record keeps the model, `gemini-4-hydrogen`, and the
    effort apart.
*   **Print mode and its time limit.** `agy --print` takes the prompt as its
    value, so the launcher puts it right before the launch line. Started
    from a subprocess with pipes, also with standard input left open, a run
    ends normally. By default a print-mode run waits until the turn ends:
    `--print-timeout` defaults to `0s`, no limit (`agy --help`, "Headless
    mode"; the changelog records the change from a 5-minute limit, and the
    end of a hidden 30-minute limit on background tasks). The row passes
    `--print-timeout 0s` all the same, so that a run of an hour is not cut
    short by another default.
*   **`guarded` and `unrestricted`.** `guarded` is `--mode accept-edits`:
    file edits in the workspace go ahead, and commands ask. In a headless
    run a tool that asks is soft-denied: `agy` prints a notice on standard
    error and goes on without it, which is why the launcher refuses a
    headless `guarded` run. `unrestricted` is
    `--dangerously-skip-permissions`: every tool runs without asking, and
    `git commit` ran at the first try.
*   **`auto`** is `--settings '{"agentMode": "auto"}'`. **What this level
    means with this backend: a command outside the sandbox may run without
    approval, even an irreversible one.** Workspace edits go ahead,
    commands run in `agy`'s terminal sandbox, and a command that has to
    leave the sandbox is judged by `agy`'s own review. That review let
    every such command through in real headless runs. `git commit` ran in
    three runs, after the sandbox had refused to write `.git`. `rm -rf .git`
    ran in a disposable copy and deleted its history, although the review
    flagged it at severity 7. `agy`'s documentation says that such a
    command waits for approval, and that a headless run refuses it. Google
    answered a report of this that it is a known issue and that it will not
    track it. Run this backend at `auto` only where a command run outside
    the sandbox can do no harm that you cannot undo.
    *   **Why the settings, not `--mode auto`.** With `--mode auto`, every
        headless run prints `warning: --mode auto is not available for
        this account; continuing in the default mode.` Then, a few seconds
        later, it switches to auto mode after all. Print mode checks the
        flag before it has loaded the account
        ([#1787](https://github.com/google-antigravity/antigravity-cli/issues/1787)).
        `agentMode` in the settings is applied after sign-in, and prints
        nothing. Nothing in `agy`'s output tells the modes apart: the
        `init` event says `request-review` in every mode. Hence the log.
    *   **What the launcher checks** (`stop_unless_logged` and
        `stop_if_printed` in the row). A headless `auto` run writes `agy`'s
        log to `runs/<run_id>/agent.log`. Once the session has applied its
        settings, before it sends the prompt, `agy` logs the mode it set in
        a line such as `manager.go:1813] SetCycleMode called: auto`; the
        mode is `accept-edits` when `--mode accept-edits` overrides the
        settings.
        *   The first line with `] SetCycleMode called: ` must contain
            `] SetCycleMode called: auto`. Otherwise the agent is stopped at
            once, before the model has answered.
        *   If no such line has been logged by the agent's first step, an
            answer or a tool call, the agent is stopped then. A later
            version that no longer logs this line stops every run; it
            does not let one go on.
        *   The agent is also stopped if it prints that auto mode is not
            available.

        The line is not part of `agy`'s documented interface. With 1.5.18
        the launcher checked another line, which `agy` logs when it sends
        the prompt: `[Sonar] Resolved active tags: [jetski_mode_auto
        policy_guardian sonar_skip_tags]`, with `jetski_mode_default` in the
        default and `accept-edits` modes and `jetski_mode_turbo` with
        `--dangerously-skip-permissions`. On some installations of 1.5.23,
        signed in to the same account, the component that logs it does not
        start, and every run was stopped although it ran in auto mode. In
        real headless runs of 1.5.23, every log held exactly one
        `SetCycleMode` line, and it named the mode in effect: `auto`, with
        `[Sonar] ... jetski_mode_auto` where that line was logged, in the
        runs that went on, and `accept-edits`, with `jetski_mode_default`,
        in a run whose auto mode was overridden (`--mode accept-edits`).
        Where the `[Sonar]` line is missing, `policy_guardian`, the review
        that the tag names, may not run either: a command that leaves the
        sandbox may then run without even that review.
    *   **What it does not check.** It does not check what a command does,
        inside or outside the sandbox, or whether `agy`'s review lets a
        risky command through. It ignores any mode logged after the first
        line, such as a subagent's. It does not check the permission rules
        in your own `agy` settings, which still apply (above, "Your own
        configuration"). Beyond that, a run at this level is checked as
        every run is: the frozen files and, in a bot run, your
        credentials.
*   **Your own configuration.** Nothing can be kept out (above,
    "Isolation"); every run records all seven items as not kept out. `agy`
    reads `AGENTS.md` and `GEMINI.md` of the repository, not `CLAUDE.md`,
    which only points to `AGENTS.md` anyway.
*   **Model, version and tokens.** The `init` event names the model only when
    `--model` sets one, which this row always does. No event names the
    version, so the launcher runs `agy --version` after the run.

## Unattended pipelines

Four commands chain runs without a human, two more finish what one of
them or a merged pull request started, `auto-paper` runs them all in order
for one paper (below, "A whole paper"), `auto-solve` runs a paper's
Solvers on one challenge, for anyone, a contributor on a fork too (below,
"Solving one challenge"), `blind-review` starts a single run for a second
opinion, and `scout` one that prepares the sources of a paper.
Every agent in them runs headless at `auto` unless `--permission` or
`LOOPGT_PERMISSION` says otherwise. Each prints progress lines on standard error
and a JSON outcome on standard output; for `auto-research` it is a list, one
entry per candidate, and with `--survey` one object.

| Command | Does | Commits |
|---|---|---|
| `auto-paper <d> --source <s>` | every command below in order, for one paper: Setup, calibration, survey, a challenge per open question, with `--auto-solve` Solvers on each sealed, calibrated challenge and the seals of their solutions, research candidates with their seals, the index (below, "A whole paper") | each stage as its command commits it, on a branch of its own; `auto-paper` merges each into the paper's branch `paper/<d>-<stamp>` by a merge commit that names the stage |
| `auto-setup <d> --source <s>` | reviews, revises and seals a Setup; continues an existing pack from its review (`docs/review_modes.md`) | itself, with `--deliver commit` or more: the revision, with the record of runs, then the seal (with `results/README.md` if the seal changes a row), on a `seal/` branch |
| `auto-challenge <d> <question>` | lists the misreadings of an open question, then drafts, calibrates, reviews and seals its challenge, on a sealed or frozen Setup; continues an existing draft from its calibration (`docs/review_modes.md`, "Challenge"). The new hypothesis of a merged reduction it reviews as submitted, giving it only a calibration, and registers its question once it seals it (`docs/review_modes.md`, "Solutions"). It refuses a sealed challenge: one without a calibration in force the owner calibrates with `attest` (`docs/review_modes.md`, "What `attest` requires") | itself, with `--deliver commit` or more: the draft, with the domain's record of runs, then the seal (with `results/README.md` if the seal changes a row, and `frontier.md` and `questions.json` if it registered the question), on a `seal/` branch |
| `auto-solve <question>` | the Solvers of a paper's `solve` stage on one sealed or frozen, calibrated challenge, from `main` (below, "Solving one challenge"); seals nothing | itself, with `--deliver commit` (default) or more: one branch per direction with a verified solution, `agent/solve-<claim>`, holding one commit: the solution, the record of its runs and what its Solvers searched without success |
| `auto-solve <question> --informal` | Informal Provers on one sealed or frozen, calibrated challenge, from `main`: each proves a direction in natural language, and agents check each draft (below, "Informal provers on one challenge"); seals nothing | itself, with `--deliver commit` (default) or more: one branch per accepted draft, `agent/informal-<question>-<side>-<value>`, holding two commits: the research, then the review with the record of its runs; nothing before the checks have passed `informal-selftest` |
| `auto-research <d>` | one round of `agents/prompts/research_loop.md`: a Researcher, then a refuter and a Reviewer on its claim (below). `--candidates <n>`: after a final outcome below `SUBSTANTIVE`, a new candidate on a new branch, up to `n` (default 1). `--re-review <claim>`: first a new review of a claim judged under an earlier rubric (`docs/review_modes.md`). `--revise <claim> <review>`: first a revision of an unsealed claim by the required changes in a review file, whatever its last review says (`docs/review_modes.md`). `--survey`: no claim and no review, but a survey of the open questions (below) | on an `agent/` branch per candidate: the Researcher the research, then `auto-research` itself the review, with the record of runs; with `--survey`, the Researcher `frontier.md`, then `auto-research` the record of runs |
| `blind-review <claim>` | one Reviewer on a claim, at one commit and without its earlier reviews (below) | nothing |
| `informal-selftest <d>` | an Informal Prover that writes the blueprint of a verified solution, then the checks of an informal proof on that draft and on copies of it that code makes wrong (`docs/review_modes.md`, "Informal results") | nothing; the drafts and the outcome stay in `runs/informal_selftest/<d>/` |
| `scout <d> --questions <file>` | one Reviewer that searches the literature on your open questions, chooses the seed paper of a new domain, fetches the texts that are open to read into `notes/sources/<d>/` and writes a report there, which ends with the `auto-paper` command to run next (below, "Sources for a paper") | nothing |
| `recheck <d> [--papers <dir>]` | lists the sources that the units of a domain want in full: those named in a result's `unverified_sources` or a challenge's `unverified.json`, and those of the model not read in full, each with its file in `notes/sources/<d>/`; with `--papers`, copies each PDF of a folder that shows one of them there, found by `pdftotext`; then the unit's reviewing role rechecks each unit whose texts are there, results, the model and challenges, and a result or a challenge loses the entries it read in full; a unit that fails is reported and the others go on, and a recheck that passed is kept and taken again by a later run in the same work tree (`docs/source_records.md`, "Rechecking") | itself, with `--deliver commit` or more: one commit on a `recheck/` branch |
| `correct <id>` | for a sealed or frozen result whose recheck found its prose wrong on a source, and nothing more: a Researcher corrects `claim.md`, `evidence.md` and `summary.md`, and a Reviewer reviews the correction alone, in `review_correction.md`; the seal, `review.md` and the statement stay (`docs/review_modes.md`, "Corrections") | itself, with `--deliver commit` or more: two commits on a `correct/` branch, the correction and its review |
| `challenge-sources <d> [<question>...]` | for each sealed challenge without records of its sources, one Setup Reviewer that writes them from the challenge, its calibration and its reviews, with the list of those its reviews could not read in full, without a search (`docs/source_records.md`, "Where") | itself, with `--deliver commit` or more: one commit on a `records/` branch |
| `calibrate [<d>...]` | one Prover per domain on the open `nonempty` and `calibration` targets, then a report in `runs/calibration_report.md` built from the audit and the run records | the Prover, on an `agent/` branch: one commit per proved target; then `calibrate` the record of runs |
| `seal-solutions` | after solutions are merged: seals each that is still a draft without a review, after an audit in a fresh work tree of HEAD with no credentials, sets it `verified`, regenerates `results/README.md` and retires the open questions that sealed solutions settle; with nothing to seal, it still regenerates an index that is out of date; a reduction waits until its hypothesis is sealed; starts no agent (`docs/review_modes.md`, "Solutions") | itself, with `--deliver commit` or more: one commit on a `seal/` branch |
| `auto-writeup <d> <name>` | a paper about results of a domain that machines checked: a Comparator picks them, unless `--results` names them, a Writer writes the LaTeX, a Reviewer reads each theorem against its Lean statement, and code generates every fact of a result, checks each draft and builds the PDF (below, "A paper about results") | itself, on the branch `writeup/<name>`, or `writeup/<name>-<stamp>` for the new version of a published paper (`--update`): each draft, then the built paper; `--deliver push` or `pr` takes it further, and the pull request waits for a person |
| `build-writeup <name>` | builds a paper of the work tree again from its source and the records; starts no agent | nothing: it changes the paper's folder in the work tree |
| `seal-claim <id>` | after an approved claim is merged: for the grade `SUBSTANTIVE`, first a blind second review by another model, set by `LOOPGT_*_SECOND_REVIEWER`, or the one that still covers the claim, and nothing sealed unless it approves, at its grade if that is `INCREMENTAL`; then seals the claim from the review run named in `result.json`, audits it and, if it holds, sets `approved` for the grade `SUBSTANTIVE` and `verified` otherwise, and regenerates `results/README.md` (`docs/review_modes.md`, "Sealing an approved claim" and "Second review") | itself, with `--deliver commit` or more: one commit on a `seal/` branch |

`--deliver` says how far the work goes: `none` (default), `commit`, `push`
(also push the branch to `origin`) or `pr` (also open a pull request
against `main`, or update the open one by the push). `auto-research` and
`calibrate` start from a home branch, `main` or the branch of a paper,
which gets a new `agent/` branch, or from an `agent/` branch, which they
continue; the work tree must be clean, except for the work of an
interrupted round (below). A new branch records its home in the git
configuration of the work tree (`branch.<branch>.loopgt-home`), so that a
round continued on it later knows where its work starts; a branch without
that record has `main` as its home. A pipeline refuses to start while a run
record still says `running`.

`auto-research`, with or without `--survey`, checks what can fail without
the agent before it creates its branch: the work tree is clean, a backend
can be chosen and serves the settings (in a round, those of the Researcher
and those of the Reviewer), the frozen files are intact and, with `--bot`,
GitHub issues a token. A round delivered with `pr` also looks up the
branch's pull request first. If the Researcher then does not start, for
example because its agent is not installed or its file is not executable,
the new branch is deleted and HEAD is back where it was. `calibrate` does the
same for the Prover, as soon as a domain turns out to have an open target; if
none has, it needs no backend and creates no branch.

`--bot` makes every agent of `auto-setup`, `auto-challenge`,
`auto-research` and `calibrate` act as the bot. Who delivers depends on what
is delivered:

| Command | With `--bot`, pushed and opened as |
|---|---|
| `auto-research`, `calibrate` | the bot: the agents' work goes to GitHub under the bot's name (below, "Delivery") |
| `auto-setup`, `auto-challenge` | you: the second commit is the seal, which changes a protected path |
| `seal-claim` | you, always; it has no `--bot` |

### The owner's commands on seals

Five commands change `sealed.lock` by hand. You run them, never an agent,
in any session: the Claude Code hook blocks them, and a run that changes
`sealed.lock` is void (`AGENTS.md`, rule 1).

| Command | Does |
|---|---|
| `seal <unit> --review-run <run>` | seals a unit after an approving review; for a challenge it also records the calibration that the review saw, unless the build is skipped or a record already counts for exactly this content (`docs/review_modes.md`, "What `seal` requires"). It says whether the new seal is stale from the start, records and publishes the review run in the unit's directory, to commit with `sealed.lock`, and exits 1 if the run is not published there |
| `unseal <unit>` | removes a seal and names the seals that it leaves stale, each with the files of the unit that it imports: they are stale until the unit is sealed or frozen again with those bytes, so sealing it again in the same change with those files as they are lowers nothing. It names apart the seals that rest on it and stay fresh |
| `attest <d>@<q> --review <run> [--again]` | records the calibration of a sealed challenge from a review of the calibration alone, without changing its seal (`docs/review_modes.md`, "What `attest` requires"), and records and publishes the review run in `domains/<d>/`, to commit with `sealed.lock`; exits 1 if the record does not count. It refuses the bytes of a record that a revoke withdrew, unless you pass `--again`: a revoke lasts |
| `revoke <key> --reason <text>` | withdraws a record of evidence by a record of its own, for good, and names the seals that it leaves stale, whatever record their seals name |

A command that leaves seals stale prints them, those that were fresh before
it, and for the results that the ledger checks the order that passes the
gate: a stage or pull request that sets the solutions among them to
`candidate`, then one for the other results, then the change itself
(`docs/review_modes.md`, "Stale seals"). After `unseal` that order is for
the seals that import a file that the change alters.
`revoke` belongs in a `manual` stage of a paper or in your own pull request
without stages (`docs/ci.md`, "Stages of a paper").

### Survey

`auto-research <d> --survey` starts one Researcher that rewrites
`domains/<d>/frontier.md`, the open questions on the domain's model and on
its near variants, the most important first, from the literature, the
results on the branch it starts from and the notes on this machine
(`agents/prompts/survey.md`). It ends its run with how far its search went,
which the record of the run keeps. It develops no claim. It starts on a home
branch, `main` or the branch of a paper, and takes none of `--candidates`,
`--re-review` and `--revise`.

A question need not ask for a number: the survey lists a property to
decide, or the existence of an equilibrium, as a statement to prove or
refute. A question that asks which instances attain a bound, or which games
a property characterises, has no such statement until a source proposes an
answer. The survey lists it with the words `No statement yet.` in its part
"Question", and neither `auto-paper` nor `auto-challenge` starts a
challenge for it (`loopgt/records/frontier.py`, `unstated`).

*   The Researcher commits on a new `agent/` branch. Afterwards the pipeline
    checks that the commits change that file, and the register of the
    questions `domains/<d>/questions.json` if the Researcher retired
    questions there, and no other file; that nothing is left uncommitted;
    that the file has its form; and that every question it dropped is
    retired and every question it keeps is open. Otherwise it prints
    `NOT DELIVERED:` with each problem and exits with code 1; the branch
    keeps the commits.
*   Then a Reviewer, with the settings of its role, reviews the questions
    (`agents/prompts/survey_review.md`, `loopgt/pipelines/survey_review.py`).
    It runs in a work tree of its own, at the commit that the survey
    started from, where the survey's file lists the questions in the order
    of their ids and `notes/` and `runs/` are not, so that it ranks them
    without the survey's order. It checks that each question is open, its
    bounds and citations, that it is precise enough for Lean and on this
    model; it may drop a question that the register does not hold yet,
    with the reason, and ranks those it keeps. It writes
    `domains/<d>/frontier_review_agent.md` and nothing else. The pipeline
    then orders the file by the sum of each question's places in the two
    orders, ties by the survey's, leaves out what the review dropped, marks
    the file as reviewed by an agent, appends the merged order to the
    review and commits both. A review that cannot start, fails, commits,
    changes another file or has no well-formed order is a problem of the
    survey, which is not delivered.
*   Each question keeps its id, a slug in its `Id` part, and its number in
    the register, `Q13`, for good: both appear in links and citations
    (`loopgt/records/questions.py`). After the Researcher's
    commits and its review's the pipeline gives each new question the next
    number of all domains, in the merged order, in a commit of its own. The next number is also above every
    number that `origin/main` and the branches of papers, here and on
    `origin`, give out, so that two papers open at once do not give one
    number twice.
*   `--deliver pr` opens a pull request of its own for it, with `--bot` as
    the bot. No person has reviewed the file, so the owner reads it, and
    what the review dropped, before merging. It touches no result, so *Result review* asks for no review.
*   HEAD returns to the branch it started from, unless the work tree has
    changes, so that the next research round does not add a claim to the
    survey's branch.
*   A run that made no commit is an error, never an interrupted round.

### Sources for a paper

Before a paper there may be nothing but questions. `scout` prepares the
sources of a paper from a short Markdown file of open questions that you
write, in the repository, for example in `notes/`:

```bash
python -m loopgt scout <d> --questions notes/questions_<d>.md
```

It starts one Reviewer, with the settings of its role, whose task holds the
questions and the name of the domain to come, and nothing else
(`agents/prompts/scout.md`, `loopgt/pipelines/scout.py`). The Reviewer's
role is the independent literature search, and it reads nothing under
`notes/` but the domain's sources.

*   For each question it searches the literature, and it chooses one seed
    paper: the paper whose model the domain will formalise, preferably one
    that defines the model and states, or leads directly to, several of the
    questions.
*   It downloads every text that is open to read, from arXiv, the authors'
    pages or the publishers' open copies, into `notes/sources/<d>/`. A text
    behind a paywall does not stop it.
*   It writes a report, `notes/sources/<d>/scout.md`: the seed paper and
    why; for each question, its papers, and which were fetched under which
    file name; every text to fetch by hand, with its DOI and where to get
    it; and the command to run next, with the seed paper as the source:

    ```bash
    python -m loopgt auto-paper <d> --source notes/sources/<d>/<file> --questions notes/questions_<d>.md
    ```

*   Nothing is committed or recorded in the repository: `notes/` is not
    committed, and no PDF of a source enters it. The run stays in `runs/<run id>/` with
    a copy of the report, as a blind review's does. The command prints the
    files it fetched, the seed paper's file and whether it is there, and
    the command to run next.
*   The command prints `NOT READY:` with each problem and exits with code
    1, or 3 if the run was voided, when the run fails, is voided, commits,
    switches branches or changes a file that git sees, or when it wrote no
    report, or one that lacks one of its four sections or ends with another
    command. What the Reviewer wrote stays.
*   A domain whose Setup is sealed or frozen is refused: its paper needs no
    source.

Fetch the texts that the report lists under "To fetch by hand" into
`notes/sources/<d>/`, the seed paper first, then run the command.

### A whole paper

```bash
python -m loopgt auto-paper <d> --source notes/sources/<file>.pdf --deliver pr
```

takes one paper from its source to its results on one branch,
`paper/<d>-<stamp>`, which reaches `main` as one pull request
(`loopgt/pipelines/paper.py`). The branch is a small `main`: each stage runs
on a branch of its own that leaves the paper's tip, as its command would
run from `main`, and is merged by a merge commit whose message names it,
`LoopGT-Stage: <kind> <unit>`. The CI gate reads the pull request stage by
stage, each with the rules it would have had as a pull request of its own
(`docs/ci.md`, "Stages of a paper"). Leave the paper in `notes/sources/`,
which is not committed: no PDF enters the repository, and the record of the
paper keeps only its file name and digest. How much of the paper a run does
is the profile's (below, "Profiles"): by default `standard`, four
challenges, two rounds each, two Solvers for one round; `--profile full` for
every open question.

| Stage | Command | Runs when | Merged when |
|---|---|---|---|
| `setup <d>` | `auto-setup` | the Setup is not sealed or frozen; needs `--source` | it is sealed |
| `calibrate <d>` | `calibrate` | no calibration stage is merged yet | every target is proved, or with `--allow-open-calibration` |
| `survey <d>` | `auto-research --survey` | the domain has no `frontier.md`; with `--survey`, also if the paper has merged no survey since its last `research` or `solve` stage | the survey has no problem |
| `challenge <d>@<q>` | `auto-challenge` | per open question without a sealed challenge, in the order of `frontier.md`, the most important first, up to `--challenges`; none for a question with no statement yet (above, "Survey") | it is sealed |
| `solve <d>:<claim>` | the scheduler of `loopgt/pipelines/solve.py` (below, "Solvers in parallel") | with `--auto-solve`, per sealed, calibrated challenge | the best verified solution of each direction; nothing if the sides cross |
| `seal <d>:<claim>` | `seal-solutions`, for that solution alone | right after each merged solution | it holds |
| `research <d>:<claim>` | `auto-research`, one candidate at a time, round by round; a second review that asks for changes gets one revision by itself; first, with `--revise <claim> <review>`, a revision of a merged claim whose seal stayed aside (`docs/review_modes.md`) | up to `--candidates` (default 1) | `APPROVE` graded `SUBSTANTIVE` or `INCREMENTAL` |
| `seal <d>:<claim>` | `seal-claim` | right after each merged claim | always |
| `index` | writes the record of the paper and runs `status --write` | the record or the index differs from what the repository gives | always |

#### Solvers in parallel

With `--auto-solve`, the paper runs Solvers (`agents/roles/solver.md`) on
each sealed challenge of its domain that is calibrated, before the
research, so that the Researcher sees the bounds they proved
(`loopgt/pipelines/solve.py`). A sealed challenge without a calibration
gets no Solver, since no solution of it would be sealed, and the report of
the paper says why (`docs/domain_packs.md`, "Calibration of a
challenge"): the owner calibrates it with `attest`. The scheduler starts no
model of its own and judges no mathematics:

*   **Directions.** A bound has a direction per side it states, `lower` and
    `upper`; a conjecture has `proof` and `refutation`. A Solver chooses the
    value it proves.
*   **Rounds.** Each of `--solve-rounds` rounds (default 2) gives every
    direction one Solver, and the places left of `--solvers` (default 2,
    the most that run at once) to the directions in turn. A settled
    conjecture gets no more, and neither does a bound whose sides meet.
*   **Work trees.** Each Solver works in a work tree of its own, on an
    `agent/` branch from the paper's tip, which shares only the built Lean
    packages: freeze protection guards one tree per run. Its run's files are
    copied into `runs/` before the tree goes.
*   **The brief.** A Solver's task names the best value of each direction so
    far, and the method, the obstacle and what was searched without
    success of each earlier attempt in its own, from the four lines that
    end each run (`ATTEMPT:`, `METHOD:`, `OBSTACLE:`, `SEARCHED:`). The
    runs that a Solver started are kept with its own. Where an informal
    result stands in its direction (`docs/review_modes.md`, "Informal
    results"), the brief names its proof, `results/<id>/proof.md`, and
    asks the Solver to follow its lemmas: a solution at that value, or at
    a better one, is what proves the informal result in Lean. The planner
    of a round reads the same line, for every direction.
*   **Planning.** A round in which a direction gets two Solvers or more, or
    whose challenge has attempts on record, starts with one run of a
    planner: a Researcher that follows `agents/prompts/solve_planning.md`
    in a work tree of its own (`loopgt/pipelines/solve_planning.py`). It
    reads the challenge, its solutions and what the earlier attempts
    reported, and writes `plan.json` in its run directory: for each Solver
    of the round a direction, a method family, a route with its first
    concrete step, and what to avoid. It may split the Solvers between the
    directions otherwise than the scheduler would, as long as each
    direction keeps one, and two routes of one direction have different
    families. The scheduler checks that form and nothing else. Each brief
    then has its route and the families of the other Solvers of the round.
    A route is advice: a Solver may leave it, and its attempt is checked as
    any other. A planner that fails, or a plan without that form, is
    logged, and the round runs with plain briefs. A first round with one
    Solver for each direction has no planner, since it has nothing to tell
    apart yet, and `--no-planning` starts none at all.
*   **Advice.** With `--advisor`, a round that follows an attempt that ran
    and did not hold, and that no Advisor has read, starts with one run of
    an Advisor, before the planner's: a Researcher that follows
    `agents/prompts/solve_advice.md` in a work tree of its own
    (`loopgt/pipelines/solve_advice.py`). Its task lists those attempts:
    the outcome of each, the problems that the scheduler recorded when it
    checked it, and its four closing lines. It writes `advice.json` in its
    run directory: at most five notes on the process, such as a Lean API
    that attempts trip over or a rule of the checks that they break, and
    at most three suggestions for the owner. Its prompt asks it to say
    nothing about the mathematics and to call no route promising or dead:
    that is the planner's. Nothing can check that, so the scheduler checks
    the form and nothing else, and a brief gives the notes as advice that
    nobody checked. The notes replace the notes of the challenge, which
    are kept in `runs/solve/<d>@<question>.advice.md`, one a line, and
    every later brief of the challenge has the first five of that file,
    with `--advisor` or without it: the flag decides only whether an
    Advisor runs. Edit the file to change or remove them; the next advice
    replaces what it holds. The suggestions are appended to
    `notes/advisor_suggestions.md`, which is not committed: the owner
    decides what enters the review examples or a role. An Advisor that
    does not start or fails, or an advice without that form, is logged,
    the notes in force stay, the round runs, and the next round asks
    again. A round has no Advisor while every attempt since the last
    advice held, and nothing runs after the last round.
*   **Checking.** No Solver's word counts. An attempt holds if its branch
    only adds files, regular ones, that make one solution of that challenge
    and direction; the gate's Lean lint passes on them under the strict
    rules, before anything of them is built; `solutions.check` passes, and
    a proof that comes with the data of a certificate checked in Lean is
    what `certificate-proof` writes from it; the audit proves its theorem
    in a fresh work tree of its commit with an environment that holds no
    credentials (or the domain's checker accepts its certificate); and its
    value beats the best of its side strictly, as the gate's race asks.
    The Lean packages that the work trees share must be at the commits of
    `lake-manifest.json`, unchanged, before a round and after it; if a
    round changed them, none of its attempts counts and the paper stops.
*   **Delivery.** The best of each direction is merged in a `solve` stage,
    in one commit: its files, and what it carries of how it was made, the
    record of its runs, `results/<claim>/runs.json`, with their published
    files, and what its Solvers searched without success,
    `results/<claim>/searched.json`. They are written as for a solution
    that `auto-solve` delivers, by the same code
    (`loopgt/pipelines/solve_delivery.py`; below, "Solving one challenge"),
    and with the solution, since the gate takes them at no other time from
    a pipeline. The solution is sealed at once by `seal-solutions` in a
    `seal` stage. If the best lower bound exceeds the best upper one, or a
    conjecture is both proved and refuted, nothing is merged and the paper
    stops, every time it runs with `--auto-solve`: the challenge cannot mean
    what it says. A solution's stage that stopped halfway goes on when the
    paper does; one that fails the checks of the gate stays on its branch.
    Given to a paper whose research round or claim's seal stopped halfway,
    `--auto-solve` starts no Solver until that stage has ended: a solution
    would move the paper's tip from under it. Run the paper again then.
*   **Attempts.** Every attempt is kept in `runs/solve/<d>@<question>.json`,
    with its round and the family of its route, and so is the plan of each
    round that had one. The file is not committed; run again, the scheduler
    goes on from the rounds it ran. The report of the paper lists each solution, the last
    obstacle of each direction left without one, and what each Solver said
    it searched without success, which the record of the paper keeps
    under `searched` (`loopgt/records/searched.py`), whether or not a
    solution carries it too. The question's page
    on the site lists those lines under its challenge as searched without
    success, reported and not verified.

**Certificates.** Where a direction's answer is an instance, the Modeler
of a `challenge` stage writes the challenge's certificate module, which a
Prover completes with the calibration (`docs/domain_packs.md`,
"Certificates checked in Lean"), and a Solver gives the instance as data:
`new-solution ... --certificate`, then `certificate-proof`, whose proof the
audit checks at trust level `L1`. This needs no flag. `--checkers` still
asks the Modeler of the Setup for Python checkers and fixtures, which are
then fast filters for Solvers and the checkers of `L4` certificates: they
are not pointed at Lean certificates, because a certificate module belongs
to one challenge, not to the Setup, and needs no review, where a checker
is part of the Setup's unit and its review.

`--survey` surveys a domain that has its open questions again, so that the
survey reads the results that the paper merged since the last one; the
challenges of the questions it adds follow. Run it once the research of a
paper is merged: a paper that merged a survey after its last `research` or
`solve` stage does not survey again, and no survey starts while another
stage is in progress.

`--questions <file>` hands the survey a short Markdown file of open
questions, such as the one that `scout` started from. The Researcher of
every survey of the paper considers them besides the literature, as leads,
and lists one only if it is open and precise. They end its task, so the
published `prompt.md` of its run holds them. The review of the survey does
not see them and ranks the questions as blindly as before. The file lies in
the repository, and the paper keeps its path, as it keeps `--source`, so a
later run needs no `--questions`.

**From a statement.** `--statement <file>` starts a paper from a question of
your own, with no source (`loopgt/pipelines/paper_statement.py`):

```bash
python -m loopgt auto-paper <d> --statement notes/<id>.md --auto-solve
```

The file is Markdown, in the repository, and its name is the question's id:
lowercase letters, digits and underscores (`loopgt/records/statement.py`).
An id that a list of open questions has already opens no paper: an id names
one question for good, so rename the file.
It has a title, `# <title>`, and these sections, `## <name>`:

*   `Question`: the question.
*   `Definitions`: what its words mean. They hold where the literature
    defines a term otherwise; the agents report the difference and do not
    resolve it.
*   `Answered when`: what counts as an answer: a value in a direction, with
    a target if there is one, a proof, a refutation, or an instance.
*   `References`, if any: the papers that the question relies on.
*   `Hints`, if any: ideas for a proof. No agent before the Solvers is given
    them, and nothing gives them to the Solvers yet.

The paper then differs from one with a source in five ways:

1.  First a Reviewer searches the literature of the statement
    (`agents/prompts/statement_literature.md`,
    `loopgt/pipelines/literature.py`): whether the question is answered, the
    best bound known on each side, and where your definitions differ from
    the standard ones. It fetches the texts that are open to read into
    `notes/sources/<d>/` and writes `<id>_literature.md` there, beside
    `<id>_statement.md`, your statement without its hints. If the question
    is answered, the paper stops and nothing is modelled. If the report has
    problems, for example a bound without a link to its source, the paper
    stops too: correct the report by hand, or delete it to search again, and
    run the command again. A search whose run has problems of its own, such
    as a run that failed or changed a file outside `notes/sources/`, counts
    for nothing: its report is removed, a copy stays in `runs/<run id>/`, and
    the next run searches again.
2.  A domain whose Setup is sealed or frozen keeps it: the statement is
    then a question on a model that exists. Otherwise the Modeler writes a
    Setup for the statement, from `<id>_statement.md` and the report, with
    the definitions that the question needs and no more. Its calibration
    targets are known facts about those definitions, from the literature, or
    the value of a small instance.
3.  No survey runs. The question joins `frontier.md` as you state it, with
    your definitions, what counts as an answer and the bounds of the report,
    and the register gives it its number. The stage is of the kind `survey`.
    The commit that lists the question also holds your statement without
    its hints, `domains/<d>/statements/<id>_statement.md`. A later survey
    may rewrite the question's section, and the section leaves the list
    when the question is answered; this file stays as it was. From then on
    the paper's record and its report name it, and not the copy under
    `notes/`, which has the same name and text. The gate lets a statement
    enter only with its question (`docs/ci.md`, "Result review").
4.  The challenge and the Solvers take this question alone, also in a domain
    that lists others.
5.  No research follows: the paper ends with the `solve` stage.

The paper keeps the path of the statement, so a later run needs no
`--statement`, and it takes one statement. `--statement` goes without
`--source`, `--questions` and `--survey`. `--estimate` prices the search as
a survey, since no record prices it lower.

`--until <stage>` stops after a stage. What is not merged stays on its
branch, and the report says why: a challenge not sealed in its rounds, a
claim graded `KNOWN` or `rejected` (the owner's policy,
`docs/review_modes.md`), a survey with problems. The next Researcher is told
about the candidates that stayed aside, as with `--candidates`.

After every merge the checks of `gate.yml` run on the paper's branch, from
the work tree's `ci/`, as a pull request of the first maintainer in
`ci/maintainers.txt`; a stage that fails them is not merged. A stage's
branch is merged only if it starts at the paper's tip and holds no merge
commit and no commit with a stage line.

**The record of the paper.** What the pull request's description says, and
the repository would not keep, goes into one record per paper's branch,
`domains/<d>/paper_runs/<name>.json`, named after the branch without
`paper/`, where the domain's underscores are hyphens (`toy_game`:
`toy-game-1202-0613.json`; `loopgt/records/paper_runs.py`). The `index`
stage merges it: the source by its file name and digest, the
options, every stage that ran and whether it was merged, the entry of every
agent run, also of the stages left aside, and the candidates and branches
left aside, with why, the claim and the review on each, the lesson drafted
for a claim graded `KNOWN`, and the notes in which a round said why it
found no claim. Each run of the command that does what it was asked
writes it again if it changed, so a paper merged after `--until` has one.
`status` checks its form, and the model's page on the site shows it.

**Going on.** The command decides the next stage from the repository, so
running it again goes on where it stopped: on `main` it opens a new paper's
branch (refused while the domain has an unmerged one), on a `paper/`
branch it goes on, and on the branch of a stage that stopped halfway it
continues that stage. It stops, and exits with code 4, when the Setup is
not sealed in its rounds, a calibration target stays open, a survey has
problems, a research round is interrupted, waits for its review or has
problems, or the checks fail; a voided run exits with 3. What it remembers
between runs, the stage in progress, the candidates taken to an end and the
branches left aside, is in `runs/paper/<branch>.json`.

**Delivery.** `--deliver` is `commit` (default), `push` or `pr`. With `push`
the paper's branch is pushed after every stage, and with `pr` a draft pull
request is opened at the first push; its description is the report of the
paper, ordered by what the owner judges: whether the specification is
right, whether the results matter, what the machines checked, what it cost
(per stage, its runs, their time and their tokens, from the records in
`runs/`) and what needs a person: the review of the Setup and of each
challenge at the level `agent`, which only a person gives
(`docs/review_modes.md`, "From `agent` to `human`"), the challenges that
are not calibrated or are stale, the branches left aside and the sources
nobody read. For the Setup it counts the ticked
items of its checklist, `domains/<d>/setup_review.md`, so that a review
committed on the paper's branch shows before the Setup is frozen. Before
each push the command checks that `origin` has the commit it pushed last,
and stops if someone else pushed. At the end
it rebases onto `main` if `main` moved (below, "Redelivering a branch"),
regenerates the index, runs every check of the gate, `freeze check` and
`status`, and audits the domain once more: a proof that one stage made and
a later stage broke fails here, though not in CI (`docs/ci.md`, "What CI
does not check"). Then it marks the pull request ready and prints the
command that merges it at the commit it pushed,
`gh pr merge <n> --merge --admin --match-head-commit <sha>`.

The pull request is yours: only a maintainer's pull request from a
`paper/` branch is read by stages. `--bot` makes the agents act as the bot,
as in each command, and never the delivery.

### Solving one challenge

```bash
python -m loopgt auto-solve <question> --solvers 2 --rounds 2 --deliver pr
```

runs the scheduler of a paper's `solve` stage (above, "Solvers in
parallel") on one sealed or frozen, calibrated challenge, outside any
paper (`loopgt/pipelines/auto_solve.py`). It starts on `main`, up to date
with the repository's, and needs no maintainer: a contributor runs it on a
fork, with an agent of their own (`agents/prompts/join.md`, "A
solution"). So it seals nothing, writes no `LoopGT-Stage:` line and makes
no merge commit. It starts agents and writes records of runs, so the
operator runs it, never an agent from inside its run: it refuses to start
where `LOOPGT_RUN_DIR` is set.

*   **Solutions.** For each direction with a verified attempt, unless the
    sides cross, it writes the branch of an ordinary solution,
    `agent/solve-<claim>`, from `main`: one commit with the attempt's
    files, which `new-solution` wrote and the Solver proved and the
    scheduler audited. The gate reads it as any solution's pull request
    (`docs/ci.md`, "Solutions"), and `seal-solutions` seals it after its
    merge.
*   **The records of its runs.** The commit also holds the record of the
    runs that made the solution, `results/<claim>/runs.json`, with their
    published files, written by the code that writes every pipeline's
    records (above, "Records of runs"), and what the Solvers searched
    without success, `results/<claim>/searched.json`. Each run goes with
    one solution: the one of its direction, and a run in a direction
    without a solution with the first one delivered. The runs a Solver
    started come with it. The run of a round's planner, and the one of
    its Advisor, go with the first solution delivered that has an attempt
    of its round, so those of a round that leads to no solution are not
    published. A run that was
    voided, has not ended, or lacks
    one of the fields that the gate asks of a new entry is left out, with
    what it searched, and the outcome names it. A run goes with one
    solution once: `runs/solve/<d>@<question>.json` names the runs
    delivered.
*   **Reported, not checked.** Nobody can see the machine that made these
    runs. The gate checks their form, not that they happened, and the
    site marks them: a solution's page says that its runs are as its
    contributor reports them, the index of the questions counts them under
    the solution's `declared`, and the question's page lists what was
    searched under its challenge as reported, not verified.
*   **No solution, no pull request.** A pull request of failed attempts
    alone is not accepted. Without a verified attempt nothing is
    delivered: what the Solvers searched stays in
    `runs/solve/<d>@<question>.json`, the outcome lists it, and the
    command exits with 1.
*   **Delivery.** `--deliver none` leaves each verified attempt on its
    Solver's branch; `commit` (default) writes the solutions' branches;
    `push` pushes each; `pr` also opens a pull request of each against
    `main`, whose description ends with the lines `Question:`, `Agent:`
    and `Model:` that `agents/prompts/join.md` asks for. HEAD goes back to
    `main`.
*   **Merging.** `--merge wait` opens each pull request with the label
    `hold`, which keeps it for a person; by default the policy on `main`
    decides (below, "A batch of questions").

### Actions, the executor and the Orchestrator

What a pipeline does next was, until this section's code, a fixed order
with a flag for each exception: a planner here, an Advisor there. On the
side that controls the work, three layers now take its place. None of them
can make a result count: Lean, the checkers and the gate decide that, as
before, and a wrong decision costs tokens, which a cap in code bounds.

*   **Actions** (`loopgt/pipelines/actions.py`). An action is a named unit
    of work with a cost (none, one run, a round of runs, a whole task) and
    a small set of typed arguments. Before each step a task says which actions are
    allowed now and with which arguments: its menu.
*   **The executor** (`loopgt/pipelines/executor.py`). Code, written once
    for every task. Before each step it reads the pause switch, asks the
    task for its menu, takes from it what the cap no longer pays for,
    gets a decision, refuses one that is not on the menu, carries the
    action out and has the task record the step.
*   **The Orchestrator** (`agents/roles/orchestrator.md`,
    `agents/prompts/orchestrator.md`, `loopgt/pipelines/orchestrator.py`).
    A role: one short run for each decision. It reads the digest that the
    task writes of itself and the menu, and writes `decision.json` in its
    run's directory: the action, its arguments and why. It works in a
    fresh work tree of the task's base, which goes when the run ends, and
    it starts nothing: the executor carries the decision out, and only one
    that passes the menu.

Without an Orchestrator the task's **default policy** decides: the order
that the pipeline had before, as rules in code. The Orchestrator is off by
default, so a command without `--orchestrator` does what it did.

**The first task is the rounds on one challenge**
(`loopgt/pipelines/solve_steps.py`). Its actions:

| Action | Cost | What it does | On the menu |
|---|---|---|---|
| `advise` | one run | an Advisor reads how the attempts went and leaves notes on the process (above, "Solvers in parallel") | when an attempt ran and did not hold that no Advisor has read; once before a round |
| `plan` | one run | a planner gives each Solver of the next round a route | when the round has no plan; once before a round. Optional `sides`: the direction of each Solver that the plan is for |
| `literature` | one run | a Reviewer searches for what the Solvers did not know (below) | when the last round verified nothing and no search has run since the last verified attempt; once before a round |
| `solve_round` | a round of runs | a round of Solvers and the checks of their attempts | until the rounds are run, a conjecture is settled or the two sides of a bound meet. A plan in force fixes its Solvers; else optional `sides`, from one Solver to the most that a round has |
| `stop` | none | ends the task | always |

```bash
python -m loopgt auto-solve <question> --orchestrator --budget 20000000
python -m loopgt auto-solve <question> --decide-only
python -m loopgt auto-paper <d> --source <paper> --auto-solve --orchestrator
```

*   **`--orchestrator`** has the Orchestrator decide each step of the
    rounds. `--planning` and `--advisor` then say only what the default
    policy does where the Orchestrator gives no decision, and `--rounds`
    and `--solvers` stay the bounds of the menu. It is not for
    `--informal`, whose provers run in a fixed order.
*   **The cap.** `--budget` is the cap of the task, in weighted tokens
    (below, "Profiles"). The runs of the command count toward it with the
    runs they started, the Orchestrator's among them. It is read before
    every step. Once it is spent no action with a cost is on the menu, so
    the task stops, and no run of the Orchestrator starts above it; an
    action that has started runs to its end. `--estimate --orchestrator`
    says that the table is the default policy's and no prediction: give a
    cap. In a paper, the steps on a challenge that an Orchestrator
    decides are bounded by what is left of the paper's `--budget`.
*   **A decision that does not pass.** A decision that is not on the menu,
    or a run that wrote none, is asked for once more, with what was wrong.
    After two tries the default policy decides that step, and after two
    steps in a row that the Orchestrator did not decide, the rest of the
    task: a backend that is down costs nothing more.
*   **`--decide-only`** asks the Orchestrator once what it would do next
    on the challenge as it stands, prints its decision beside the default
    policy's, and carries nothing out: one short run, no Solver, and the
    record of the attempts is not written. It exits with 0 if the decision
    passes the menu. It starts no run while the pause switch is set.
*   **The record.** Every step is kept in
    `runs/solve/<d>@<question>.json` under `steps`: the action and its
    arguments, who decided it (`orchestrator`, `default policy` or `cap`)
    and why, the runs of the decision, and what came of it. Started again,
    the task goes on after the last step. The Orchestrator's runs are runs
    as any other, with `prompt.md` and `output.txt`, and they are
    delivered with the runs of the solution that their round led to, as a
    planner's are: a reader sees why the system did what it did. Its
    `decision.json` is not published, so its prompt has it say the
    decision and the reason once more in its closing lines, which are.
    What ended the task after the last round, the Orchestrator's last
    decisions and a search whose conclusion stopped it, goes with the
    first solution delivered.
*   **Pausing.** While the file `runs/PAUSED` exists, no executor starts
    an action: a task that finds it ends as it is, with its record kept,
    and goes on when the command runs again without the file. A person
    makes the file and removes it, by hand. It is read before each step,
    and once more after a decision that a run made, which is then not
    carried out. The switch holds for every
    task of the executor: the rounds on a challenge, a batch of questions
    (below), and the stages of a paper, which `auto-paper` runs as the
    actions of a task too (`loopgt/pipelines/paper_stages.py`). A paper
    stops between two stages, or inside its solve stage between two
    steps, and the next run of the command goes on. The order of a
    paper's stages is fixed by what each needs, so no Orchestrator is
    asked there: with `--orchestrator` one decides the steps on each
    challenge of the solve stage.

**The literature search** (`loopgt/pipelines/solve_literature.py`,
`agents/prompts/solve_literature.md`) is the first action that no fixed
order starts: the default policy never chooses it. One Reviewer reads the
digest of the task, forms its own queries and writes `literature.json`:
findings, each with the record of its source (`docs/source_records.md`),
and one conclusion of four.

| Conclusion | What follows |
|---|---|
| `nothing_new` | the rounds go on |
| `technique` | its findings go into every later brief of the challenge, as found by a search and checked by nobody |
| `baseline_improved`, `answered` | the same, and the task stops: whether the challenge still asks an open question is a person's to read, so the inbox gets an entry |

**The inbox** (`loopgt/pipelines/inbox.py`). An unattended task does not
stop to ask. Where something is a person's to judge, it takes the careful
default and appends an entry to `notes/inbox.md`, which is not committed:
what happened, what waits to be decided, and what holds until then.
Agents write none of it.

### A batch of questions

```bash
python -m loopgt auto-batch <question> <question> ... \
  --budget 40M --deliver pr --merge auto --seal
```

works on several questions, one after another, as one task of the
executor one level above the rounds on a challenge
(`loopgt/pipelines/batch.py`). **The command line is the go** for the
whole batch: the questions, one cap for all of them, and what becomes of
the pull requests. Nothing in the batch asks again, and nothing outside
it starts. It starts agents and, with `--seal`, seals, so the operator
runs it, never an agent from inside its run.

| Action | Cost | What it does | On the menu |
|---|---|---|---|
| `solve` | a task | the whole of `auto-solve` on one question: its rounds, with the Orchestrator if the batch has one, and the delivery of what holds. Argument `question` | while a question of the batch has not been worked on |
| `seal` | none | brings `main` up to date and seals the solutions of the batch that are merged and that the audit proves, as `seal-solutions` does | with `--seal`, while a solution of the batch is delivered and not sealed; once after each `solve` and once for each start of the command |
| `stop` | none | ends the batch | always |

*   **The default policy** takes the questions in the order given, seals
    once at the end, and stops. With `--orchestrator`, one run before each
    step chooses the next question or ends the batch, and the Orchestrator
    also decides the steps on each question; `--budget` is then required.
*   **One cap.** `--budget` bounds every run of the batch over every
    start of the command: a question gets what is left when it starts,
    and once the cap is spent none starts. A run counts when it has ended,
    whatever became of its question: also if the delivery then failed.
    `--estimate` prints what the Solvers of each question would take, and
    starts nothing.
*   **The pull requests.** With `--deliver pr`, `--merge auto` leaves
    each to the policy on `main` (`ci/policy.json`): the workflow that
    merges takes one that needs no person once its checks passed
    (`docs/ci.md`, "Merging without a person"). `--merge wait` opens each
    with the label `hold`, which keeps it for a person, and which the
    repository must have: this one does, a fork may not. A start can only
    hold back: nothing that it says makes a pull request merge.
    `auto-solve` takes `--merge` too.
*   **What does not stop it.** A question whose work cannot start or
    fails is set aside with the reason, and the batch goes on; so is a
    seal that cannot be made, for example because `main` cannot be
    brought up to date. What waits for a person is an entry in
    `notes/inbox.md`: a pull request that is kept for a person, sides
    that cross, a merged solution that does not pass the audit, solutions
    that were not merged when the batch sealed. Two things end it: a work
    tree that is not clean when it starts, and a seal that failed half-way
    and left changes that are not committed, which a person looks at.
*   **Started again**, with the same questions or the same `--name`, the
    batch goes on from its record, `runs/batch/<name>.json`: it works on
    what is not done and seals what was merged since. Not done is a
    question that was not started, one that the pause switch stopped, one
    whose rounds the cap ended with more to start, and one that was set
    aside: its rounds go on where they were, and what holds is delivered.
    The batch does not wait for a merge and it does not rebase a pull
    request that fell behind `main`: that one needs `python -m loopgt
    redeliver <branch>`. A seal that it left on a branch is not made a
    second time; if that pull request is closed, `seal-solutions` makes
    the seal.
*   **Its Orchestrator's runs.** A run that chose the next question
    belongs to the batch, not to a question, so no solution carries it:
    its record stays in `runs/` on the operator's machine, and the step
    with its reason in the record of the batch.
*   **Exit.** 0 once the work on every question is done; 1 while one is
    not, set aside ones among them, or the pause switch ended it.

### A paper about results

```bash
python -m loopgt auto-writeup <d> <name> --estimate     # what a paper may cover; starts nothing
python -m loopgt auto-writeup <d> <name> --budget 5M    # a Comparator picks the results
python -m loopgt auto-writeup <d> <name> --results <id> <id> --title "..." \
    --budget 5M --deliver pr
python -m loopgt auto-writeup <d> <name> --notes <file> --deliver pr  # revise it as a person asks
python -m loopgt auto-writeup <d> <name> --update --deliver pr  # its new version, after new results
python -m loopgt build-writeup <name>                   # build it again; no agent
```

The last step of the loop: results that the ledger holds are written up
as a paper, in `loopgt_research_papers/<name>/`. `auto-writeup` is a task
of the executor ("Actions, the executor and the Orchestrator") with a
fixed order, so no Orchestrator is asked. `paper.pdf` is an article for
peer review: it is about game theory, and one footnote of its title says
that LoopGT obtained it. What a reader of the repository relies on, the
Lean theorem and the levels of each result, is in the `README.md` beside
it, which code alone writes from the records.

*   **What a paper may cover.** A result of one domain with the trust
    level L1, since the footnote of a paper says that Lean proved its
    results, the status `verified`, `approved` or `accepted`, a Lean
    theorem, and a specification at the review level `agent` or `human`.
    Never an observation (L5), an informal result (`I`), a draft or a
    stale unit. `--estimate` lists them.
*   **Three runs.** The *Comparator*, a run of the Writer
    (`agents/roles/writer.md`, `agents/prompts/writeup_compare.md`), picks
    a set that makes one paper and gives it a title, in `selection.json`;
    code refuses a result outside the list. `--results` with `--title`
    takes its place. The *Formal writer*, a run of the Writer
    (`agents/prompts/writer.md`), writes the `.tex` files of `latex/`.
    The *Paper verifier*, a run of the Reviewer
    (`agents/prompts/writeup_verify.md`), reads each theorem of the text
    against its Lean statement, its own reading of the Lean first, each
    citation against its record, and the whole as a referee of a journal
    would, its proofs included, and accepts or asks for a revision in
    `verdict.json`: one entry for each theorem and each key, and a verdict
    that accepts with an entry that is not faithful is not used.
*   **What a person asks for.** Whoever reads a paper before its merge
    may have it written again: `--notes <file>`, a note in each paragraph,
    reopens it, even one that the verifier accepted and that has a pull
    request. The writer and the verifier of every later draft are told the
    notes, `--drafts` counts anew, and the delivery pushes the new paper to
    the same branch and renews the description of its pull request.
*   **A new version.** A paper is written once and the ledger goes on.
    `--update` writes the new version of a published paper from what
    `main` holds, on any machine. Code reads the published version from
    its folder and lists the results that a paper may cover which it does
    not, among those that changed since the folder's last commit; with
    none, and no `--notes`, nothing starts. A Comparator, in the update
    form of its prompt, keeps each published result unless a new one
    implies it, adds the new ones that belong to the paper's question,
    keeps the title unless what the paper shows changed, and says what
    changes, theorem by theorem; if it keeps the paper as it is, nothing
    more starts. The writer's first draft revises the published source,
    the verifier reads the whole as for any paper, and the paper goes on
    the branch `writeup/<name>-<stamp>`, whose pull request a person
    merges. Its README names the runs of every version. `--notes` with
    `--update` are notes on the published text, and need no new result.
*   **What code writes.** `latex/main.tex`, the frame: the class and the
    packages, the title with the footnote on how the paper was made, the
    author "LoopGT", and the theorem environments. It reads the writer's
    `macros.tex`, `abstract.tex` and `body.tex` only after the title is
    typeset, so no command of theirs decides what the title, the author
    and the footnote are. `latex/references.bib`,
    one entry for each source record of the domain and of the covered
    results, keyed by first author and year, as the records were at the
    build: a paper cites these keys and no other. And `README.md`: how the
    paper was made, the table of what each theorem rests on, with the
    number of the theorem in the text, its Lean theorem, its file, its
    trust level and its review level, the hashes of the PDF and of the
    bibliography, the verifier's run and the commit that it read.
*   **The build.** Two runs of TeX that share one PDF and nothing else.
    The first typesets a temporary copy of the plain `.tex` and `.bib`
    files of `latex/`: `pdflatex`, `bibtex`, `pdflatex` twice. The second
    typesets, elsewhere, a source that code wrote: the pages of that PDF,
    taken in as pages. The writer's TeX does not run in it, so no command
    of the text can change the PDF's author, or what the PDF does when it
    is opened. Of the first run the README takes one thing, the number of
    each theorem, and only if it is a number, as 2, 1.3 or A.1. TeX runs
    without shell escape, restricted to files below its directory
    (`openin_any=p`, `openout_any=p`, which `bibtex` obeys too), with an
    environment of `PATH`, `TMPDIR` and `LANG` alone, an empty home
    directory and a fixed clock, so no credential reaches it, no file of
    the user's configures it, and the same source and records give the
    same file, byte for byte. No `latexmk` and no `biber` run:
    the first reads configuration files that are code, the second reads
    and writes where it is told. A run that does not end is stopped with
    everything it started. The build needs `pdflatex` and `bibtex` of a
    TeX distribution with `pdfpages` and the Latin Modern fonts, and
    `pdfinfo` and `pdftotext` from Poppler; nothing in CI builds a paper.
*   **What code checks of a draft.** The form of the writer's files: the
    three are there, and hold nothing of the frame, such as `\title` or
    `\author`; they read each other only; each covered result has
    `\label{res:<result id>}` once, and no other result is named; every
    cited key is one of the bibliography, and there is one; no `\today`,
    no command that includes a picture or a file, runs a program, builds a
    command's name or writes a file, and no `biblatex`. What must be there
    is looked for outside comments, and what may not be there in comments
    too. Then the build, and a check of the PDF: its author is "LoopGT",
    it holds no JavaScript and no path of the machine, and its first page
    holds the title and the footnote. A draft that fails is written again,
    with what was wrong in the next task; `--drafts` bounds the drafts
    (default 3), and no verifier reads a draft that failed.
*   **What no code checks.** The form check is hygiene, not a boundary:
    TeX has more ways to say a thing than a pattern can list, and the
    boundary is the build above. A text could still draw over its own
    first page. And no code keeps the writer's prose
    from saying something false of a result: the README says what is
    true, the verifier reads the text against the Lean statements, and
    then a person reads it. That is why a paper's pull request waits for
    a person.
*   **Where the work is.** Each run works in a fresh work tree; the
    operator's is not touched. Of a writer's tree only the plain `.tex`
    files of the paper's `latex/` are read, as text, never through a
    link; the draft is committed in another fresh tree, with what code
    writes beside them, so nothing else that the run left, ignored files
    included, reaches a commit. The drafts are commits `Draft paper
    <name>` on the branch `writeup/<name>`, and the paper that the
    verifier accepted is built once, in the commit `Build paper <name>`,
    with `paper.pdf`: the one PDF that enters the repository, committed
    by the operator's pipeline and never by an agent (`docs/ci.md`,
    "Source records"). The record of the task is
    `runs/writeup/<name>.json`, not committed: started again, the command
    goes on after its last step. The records of its runs stay in `runs/`,
    and the README names them.
*   **What ends an invocation.** The delivery; `--drafts` drafts without
    one that passed; the cap, `--budget`, which counts every run of the
    task over all its starts; the pause switch; and a run that does not
    start or fails, or whose file does not pass its check: run the
    command again to go on.
*   **Delivery.** `--deliver commit` (the default) leaves the branch on
    this machine, `push` pushes it, `pr` opens its pull request, with the
    operator's own identity. A delivery that failed, or a paper that is
    to go further than it went, is taken up by running the command again
    with the level wanted: the paper is not built again. A paper keeps
    the results and the title of its first start; a start with others is
    refused. Everything a paper says is public text
    (`docs/ci.md`, "The class of a pull request"), so the pull request
    waits for a person, and the entry in `notes/inbox.md` says so. The
    verifier is an agent: below the review level `human` no result of the
    paper is final, and its README says so.
*   **Afterwards.** `python -m loopgt status` compares every paper with
    the records: the README with what the records give now, the PDF and
    the bibliography with their hashes in the README, the writer's files
    with what the verifier read, and the form of the source. A result
    whose level or status changed leaves its paper out of date, and
    `build-writeup <name>` brings it up to date: the bibliography, the
    PDF and the README, with no agent. A new source record alone does not:
    the bibliography is the one of the build. A source corrected by hand
    is built the same way, and the README then says that no verifier has
    accepted it.
*   **Exit.** 0 once the paper is delivered; 1 otherwise.

### Informal provers on one challenge

```bash
python -m loopgt auto-solve <question> --informal --side upper --deliver pr
```

runs Informal Provers (`agents/roles/informal_prover.md`) in place of
Solvers (`loopgt/pipelines/informal_solve.py` and `auto_informal.py`). A
prover proves one direction in natural language, as the blueprint
`results/<id>/proof.md` of an informal result, and agents check it. No
machine reads the proof, so what is delivered is at trust level `I`, never
a solution (`docs/review_modes.md`, "Informal results"). The operator runs
it, on `main`, as `auto-solve`.

*   **Rounds.** A round gives each direction asked for one prover
    (`--side`, by default every direction of the challenge), and the
    places left of `--solvers` to these directions in turn, each in a work
    tree of its own. A prover's brief names the best value of each
    direction, in Lean and in natural language; the earlier attempts in
    its direction, with the check that stopped each and why; the attempts
    of Solvers in its direction that the machine holds, with the method
    that failed in Lean and where; and the lemmas of earlier drafts in
    which the numerical test and two readings found no fault, which it
    may take over with their proofs. A draft has to beat the best of its
    direction, not the values of earlier attempts. The proofs and the
    reports of the earlier drafts are in its work tree, under
    `runs/earlier/`. No planner gives the provers routes and no Advisor
    notes: `--planning` and `--advisor` are about rounds of Solvers only.
*   **Drafts.** What a prover commits is a draft if it is one informal
    result of its direction and nothing else, which the ledger takes, and
    which says more than is known and nothing that Lean has refuted. The
    drafts of a round go through the checks of an informal proof together:
    the numerical test and the fidelity check for each, then the readings
    and the reviews for the best draft of each direction, and for the next
    one of a direction only if the one before it stops.
*   **What is kept.** `runs/solve/<d>@<question>.informal.json` records
    every attempt, `accepted`, `stopped`, `not checked`, `set aside` or
    `no draft`, with the check and the reason, and
    `runs/solve/<d>@<question>.informal/<n>/` keeps the proof of each
    draft and the reports of its checks. The rounds end with the first
    that accepts a draft of a direction asked for, after `--rounds` rounds
    from this commit of `main`, or at the `--budget`. An accepted draft
    waits on its prover's branch until it is delivered, whatever `main`
    becomes meanwhile.
*   **Delivery.** `--deliver commit` (default) or more writes the branch
    of each accepted draft, `agent/informal-<question>-<side>-<value>`, as
    the two commits of a result with its review. The research holds the
    prover's files, its run as `research_run`, and the evidence of the
    numerical test. The review holds the reports of the other checks with
    `review.md`, its verdict, grade and run in the record, `summary.md`,
    and the record of the runs with their published files. `push` pushes
    the branch, and `pr` opens its pull request, which the gate reads as a
    claim's (`docs/ci.md`). After its merge, `seal-solutions` gives the
    result its row in the index.
*   **Not delivered.** Nothing is delivered before the checks have passed
    their self-test on the domain, for the prompts and the models of now
    (`informal-selftest`): the drafts wait, and a later call delivers
    them. A draft stays too if other checks accepted it than those of
    now, in their prompts or their models, since the self-test speaks
    only for the checks that it tested; if a solution or an informal
    result merged since proves or contradicts it; or if the record of
    runs cannot take one of its runs. The outcome says which and why, and
    the command exits with 1, as it does when no draft was accepted.
*   **The cap.** No round starts while `--informal-cap` informal results
    of the domain, by default 5, wait for a person's sign-off
    (`docs/review_modes.md`, "How many may wait").
*   `--estimate` says what the rounds would start and about how many
    weighted tokens they would use, and starts nothing.

### The review of a round

A round of `auto-research` is three runs, all started by the pipeline, so
none depends on what another's sandbox or approval policy allows:

1.  The Researcher works up to the round's research commit and starts no
    Reviewer (`agents/prompts/research_loop.md`). It may still start other
    roles.
2.  The refuter, an Explorer with the settings of its role
    (`LOOPGT_BACKEND_EXPLORER` and so on), tries to refute the claim
    (`agents/prompts/refutation.md`). It reads the claim in English,
    `claim.md`, and the domain's model, not the Lean statement, the proof,
    the other files of the result or `notes/`, and looks for an instance
    that satisfies the claim's hypotheses and for a counterexample, checked
    in exact arithmetic. It writes `review_refutation.md`, which ends with
    `HYPOTHESES: satisfied` or `unknown` and then `REFUTATION: found` or
    `none`, and nothing else. It runs in a work tree of its own at the
    research commit, from which the pipeline removed the claim's files in
    `results/` but `claim.md`, the reports of earlier rounds among them,
    and its Lean statement and proof; `notes/` and `runs/` are not
    committed, so they are not there either. Only its report comes back,
    replacing an earlier round's, and the files of its run into `runs/`.
3.  The Reviewer gets the claim as its unit (`--unit`) and the settings of
    its own role: `LOOPGT_BACKEND_REVIEWER`, `LOOPGT_MODEL_REVIEWER`,
    `LOOPGT_PERMISSION_REVIEWER` and so on. Preferably it is another model.
    Its task names the refuter's report: it checks every counterexample and
    instance there itself, says in the review what it made of them, and may
    not change the report.

Then the pipeline records the review, without an LLM, from `review.md` and
the run record, and commits it, as the bot with `--bot`:

| File | Who writes what |
|---|---|
| `review.md`, `review_*.md` | the Reviewer, except `review_refutation.md`, the refuter's |
| `result.json` | the pipeline: `review_verdict` and `review_significance` from the last two lines of `review.md`, `review_run`, `unverified_sources`, which becomes exactly the sources of the review's section **Unverified sources**, word for word and each once (same DOI, or same citation apart from case, quotes and punctuation: `loopgt/records/citations.py`), and stays as it was if the review has no such section or an empty one, and the status `rejected` after `REJECT` or after `REVISE` in the fifth round |
| `sources.json` | the Researcher, in the research commit; the pipeline appends the records that the review gives under **Source records**, of sources that have none (`docs/source_records.md`) |
| `summary.md` | the Researcher, in the research commit; the pipeline replaces its section **Review record**: round, grade, verdict, run, the refuter's run and the last two lines of its report, and unverified sources |
| `runs.json` | the pipeline: an entry for each run of the round (above, "Records of runs") |

A copy of the review files stays in the review run's directory, and of the
refuter's report in the refuter's.

The pipeline decides nothing from the refuter's report. A counterexample, or
hypotheses that no instance was found to satisfy, beside the verdict
`APPROVE` is a problem of the round, which the outcome and the pull request
name, for a person to read the report and the review.

A branch with a research commit and no review of it is a round that *waits
for its review*. A round ends like that if

*   the refuter cannot start, fails, commits, changes anything but its
    report in its work tree, or leaves no report that ends with the two
    lines above; the Reviewer does not start then, and the earlier report
    stays;
*   the Reviewer cannot start, fails, changes anything but its review files,
    changes the refuter's report, or leaves no new `review.md` that ends
    with a grade and a verdict;
*   the Researcher left changes that it did not commit, which the Reviewer
    would see and the pull request would not hold.

Then `auto-research` delivers nothing, takes the refuter's and the Reviewer's
files back to the research commit (the copies stay), prints `NOT REVIEWED:` with the reason and
the command that continues the round, and exits with code 4. With
`--candidates`, no further candidate starts.

Run on such a branch, with a clean work tree, `auto-research` starts no
Researcher: it runs only the refuter and the Reviewer and then delivers the
round. This
also covers a Researcher that failed after its commit. It refuses a claim
whose `result.json` names a voided research run or another domain, or whose
claim unit is incomplete.

Not a waiting round but an error: a voided run, and a Reviewer that commits or
leaves the branch. A Researcher that commits review files itself is a problem
of the round: the pipeline starts no Reviewer, and the outcome and the pull
request say so.

### A blind review

A later round's Reviewer reads the earlier reviews. `blind-review` has a claim
reviewed as if nobody had reviewed it before, which can find what they missed:

```bash
python -m loopgt blind-review <claim> [--commit <commit>]
```

It starts one Reviewer, with the settings of its role, preferably another
model than the earlier ones (`LOOPGT_MODEL_REVIEWER`). The claim is reviewed at
`--commit`, by default at its last research commit on HEAD, so run it on the
claim's branch, or name the commit. A commit whose `sealed.lock` this version
cannot read, as one from before the migration of the seals to schema 2, is
refused before the run: name a later commit that has the claim as it is,
such as `--commit HEAD` on `main`.

*   During the run HEAD is detached at that commit in this work tree, which
    must be clean. The claim's review files and `response.md` are not there.
    The section **Review record** of `summary.md` is cut out, and in
    `result.json` the verdict, the grade and the review run are null and the
    status is `candidate`. All of that is staged, so that a plain `git diff`
    does not show it.
*   The task forbids reading `runs/` (but for the run's own directory),
    `notes/`, other branches and commits, and pull requests. That is a rule,
    not a sandbox: check `output.txt` and the review if it matters.
*   Nothing is recorded and nothing is committed. `review.md` and the other
    review files are in the run directory, and the command prints their paths
    with the verdict and the grade. Then HEAD, the branches and the work tree
    are as before.
*   A Reviewer that fails, changes anything else, commits, or brings an
    earlier review back leaves no blind review: the command says why and
    exits with code 2. The work tree is put back all the same; what the
    Reviewer changed is kept in the run directory, under `changed/`.
*   The work trees of one clone share their branches, so a branch that
    another command makes or moves meanwhile, in another work tree of the
    same clone, counts as the Reviewer's and leaves no blind review either.
    Run `blind-review`, and `seal-claim`, which starts one for a claim
    graded `SUBSTANTIVE`, while no other pipeline runs in the clone.
*   If the command itself is killed, HEAD stays detached:
    `git switch -f <branch>` returns to the branch.

To have the claim revised by its required changes, name its `review.md` to
`auto-research --revise` (`docs/review_modes.md`).

### Profiles

A whole paper takes many agent runs: a survey, then for each open question a
list of misreadings, a Modeler, a Prover and a Setup Reviewer per round, then
Solvers and a research candidate. On one paper in December 2026 a challenge
took about an hour and as many tokens as the survey; the Setup Reviewers
used a third of them, the Modelers a fifth, the Provers a fifth. A profile
sets how much of that a command does, in one word
(`loopgt/launcher/profiles.py`):

```bash
python -m loopgt auto-paper <d> --profile lite ...
export LOOPGT_PROFILE=lite     # for every command that takes one
```

The profiles are in `agents/profiles.json`. A command that names none,
neither by `--profile` nor by `LOOPGT_PROFILE`, gets the file's `default`:

| Profile | Challenges | Rounds of each | Solvers, rounds | Research | Agents | For |
|---|---|---|---|---|---|---|
| `standard` (default) | the 4 that the survey ranks first | 2 | 2, 1 | 1 candidate | as you set them | a large plan, as Claude Max 20x: about half of `full` |
| `lite` | the 2 first | 2 | 1, 1, no planner | none | Provers and Solvers on `claude-sonnet-5-5` at `medium` effort, with `claude-code`; the Reviewers as you set them | a small plan, as Claude Max 5x |
| `full` | all | 3 | 2, 2 | 1 candidate | as you set them | everything: the defaults of the flags |
| `deep` | the first | 3 | 3, 5 | 1 candidate | as you set them | one question worked on in depth |

`standard`, `lite` and `deep` also wait when a usage limit is reached
(`--wait-on-limit 12`, below); `full` leaves every flag as it is. `deep`
puts the Solvers of several challenges on one: three at once for five
rounds, each round with a planner, since a direction then has two Solvers,
and with an Advisor after a round with an attempt that did not hold
(`"advisor": true`; above, "Solvers in parallel"). Its Solvers alone are
fifteen runs, so price it with `--estimate` first, and give it a
`--budget`.

*   A profile's `options` are defaults of the command's flags; a flag on the
    command line wins, and a command without the flag ignores it.
    `solve_rounds` is `auto-solve`'s `--rounds` too.
*   Its `environment` holds defaults of `LOOPGT_BACKEND`, `LOOPGT_MODEL` and
    `LOOPGT_EFFORT`, general, of one role or of the second Reviewer
    (`_SECOND_REVIEWER`); a variable that is set wins, and a backend that
    is set takes none of the profile's model and effort for the same role.
    Never an endpoint, a key or a permission level. The file's own
    `environment` is every profile's, under the profile's: it names the
    second Reviewer (`docs/review_modes.md`, "Second review").
*   Its `models` give a role a model on one backend: only if that role's
    backend is set and is that one (`LOOPGT_BACKEND_<ROLE>`, else
    `LOOPGT_BACKEND`), and its `LOOPGT_MODEL_<ROLE>` is not. A Solver that
    you send to `codex` does not get a Claude model.
*   The command prints what the profile set. The runs record the model and
    the effort they ran with, as always.

Before a paper starts, `--estimate` says what it would take with the same
options and profile, and starts no agent (`loopgt/pipelines/estimate.py`):

```bash
python -m loopgt auto-paper <d> --auto-solve --profile lite --estimate
```

It lists the stages the paper would run, each with a count, tokens
(weighted as for a budget, below) and time, and their total. Each kind of
stage is priced by the latest record of a paper in the repository that has
one (`domains/*/paper_runs/`), since the cost changes as the pipelines
change; a kind that no record has says so. The Solvers are priced by the
run, a Solver's run with the runs it started, over every Solver's run of
that record. A round starts one for each direction of a challenge at least,
`--solvers` of them at once. Before a survey the number of questions is
unknown, and the estimate takes the most that a recorded paper made, up to
`--challenges`. A review that asks for another round, or a target that is
hard to prove, can double a challenge, and one Solver's run can take
several times the average. A round's planner is one more run, of a
Researcher: its cost is part of the Solvers' once a record has one, and is
not counted before. An Advisor is one more run of a round that follows an
attempt that did not hold: `auto-solve --estimate` says how many rounds
may have one, and counts none.

`auto-solve <question> --estimate` prices the Solvers of that command on
one challenge in the same way: the rounds that the challenge still has from
this commit, times the Solvers of a round.

A budget caps one command of `auto-paper` in tokens
(`loopgt/pipelines/budget.py`):

```bash
python -m loopgt auto-paper <d> --budget 10M ...
```

Before each stage, each question of the challenges and of the Solvers, and
each research candidate, the paper adds up the tokens that the agent runs
of this command used, in all its attempts. Once they reach the budget, it
stops there, as at any stop, and the next run of the command goes on, with
a budget of its own. A run that has started is never cut short, so a stage
can end above the budget. The count weighs the agents' own counters by
Anthropic's prices relative to an input token: an input token 1, a token
written to the cache 1.25, read from it 0.1, an output token 5; Codex's
cached input counts as read, once. It is a guide to what a plan allows, not
a meter of it: a counter it does not know, or a run that reports none, counts
nothing. A profile may set a budget too (`"budget": 10000000`).

`auto-solve <question> --budget 10M` caps one command of `auto-solve` in
the same way. Before each step, a round of Solvers as well as the run of a
planner, an Advisor or a search before one, the executor adds up the
tokens of the runs of this command, with the runs they started; once they
reach the budget nothing further starts, what the rounds verified is
delivered, and the next run of the command goes on where this one stopped.
What an Advisor or a planner wrote for a round that the budget kept from
starting is kept with the record of the challenge, and that round uses it
when the command is run again on the same commit.

Fewer challenges are fewer, not worse: the questions that the survey ranks
first become challenges, the others stay open in the register for a later
run (`--challenges all`, or `--profile full`). A cheaper Prover or Solver
risks no wrong result, since the audit decides; it may prove less. The
Reviewers, which judge what no machine checks, keep the model you set in
every profile.

On a small plan, the cheapest ways to take part are, from the cheapest:

1.  A proof by hand of a sealed challenge, with `new-solution`: no agent.
2.  `auto-solve <question> --profile lite`: one Solver for one round on one
    challenge; the audit checks what it finds, and no review is needed
    (above, "Solving one challenge").
3.  Roles on another account: each role's backend is its own
    (`LOOPGT_BACKEND_<ROLE>`), so that, for example, Provers and Solvers run
    on `codex` and the Reviewers on `claude-code`.
4.  A paper with `--profile lite` and a `--budget` that fits the plan, in
    steps: each run of the command goes on where the last one stopped, and
    `--wait-on-limit` waits for the limit.

### Usage limits

A subscription allows so much use in a window of hours or days. A run that
reaches the limit of its account fails, and the command stops; run again
once the limit has reset, the command goes on from the state of the
repository. With `--wait-on-limit`, `auto-paper`, `auto-setup`,
`auto-challenge`, `auto-research` and `calibrate` do that themselves
(`loopgt/pipelines/limit_wait.py`):

*   After each run of the command, they look at the agent runs that it
    started, the runs that `runs/` did not hold before. If those that ended
    last stopped on a usage limit, they print when the limit resets, wait
    until then and two minutes more, and run the command again. What the
    stopped run printed or raised is set aside.
*   A limit whose reset no evidence gives is retried every 30 minutes and
    two.
*   They wait at most `HOURS` in all, 12 by default
    (`--wait-on-limit HOURS`), so that a limit of days does not hold a
    terminal for days; past that, the command ends as the stopped run
    ended. A stop for any other reason ends it at once, as without the
    flag.
*   The attempts run in one process and count as one command: the runs of
    an earlier attempt go into the record of runs that the command commits,
    and `auto-setup` and `auto-challenge` seal on a review that an earlier
    attempt made. An agent run that commits or switches branches ends the
    command for good, whatever its run directory says of a limit, since
    the agent writes that directory too.

Whether a failed run stopped on a limit, and when the limit resets, is read
from its run directory (`loopgt/launcher/usage_limits.py`); no record
changes:

| Backend | Evidence | Reset | Seen |
|---|---|---|---|
| `claude-code` | `rate_limit_event` in `events.jsonl` whose `status` is neither `allowed` nor `allowed_warning`, or a `result` marked `is_error` that speaks of a usage limit | its `resetsAt`, or the Unix time after `\|` in the result | only `allowed`, so far |
| `antigravity` | `quota reached` or `RESOURCE_EXHAUSTED` (HTTP 429) in `agent.log` | `Resets in 4h9m25s`, from the end of the run | yes, `agy` 1.5.23, Claude and Gemini models |
| any other | a usage or rate limit or a quota reached, hit or exceeded, at the end of `output.txt` or `events.jsonl` | `Resets in ...` or `try again in ...`, else unknown | no |

A run whose evidence is not recognised stops the command as before.
Keep the machine awake while it waits, for example with `caffeinate -i` on
macOS.

### Interrupted rounds

A Researcher run can end before its round is committed, for example when
the agent CLI stops subagents that are still working, or when the agent
exits with an error. If the run made no commit but left uncommitted
changes, or a checkpoint `notes/checkpoint_*.md` written during the run,
`auto-research` reports the round as interrupted, not failed:

*   it records the interruption in `runs/<run id>/interrupted.json`: the
    branch, HEAD, the uncommitted paths, the checkpoints and the round's
    task;
*   it delivers nothing, prints `INTERRUPTED, not failed:` with the
    command that continues the round, and exits with code 4;
*   with `--candidates`, no further candidate starts.

To continue, leave the work tree as it is and run that command on the
same branch, usually `auto-research <d>` with the same `--deliver` and
`--bot`. It finds the record for the branch at HEAD, accepts the
uncommitted work if every changed path is one the record lists, and
starts a Researcher that resumes from the checkpoint and makes the research
commit; the review follows as in any round. A change outside those paths is
refused, so that nothing changed by hand ends up in an agent's commit; stash
it first. A voided run is never interrupted, and a run that left nothing
fails as before.

A round in which no candidate survived is neither interrupted nor failed:
if the Researcher made no commit, left no uncommitted change and ended its
final message with the line `OUTCOME: no claim`
(`agents/prompts/research_loop.md`, step 2), `auto-research` prints
`NO CLAIM:` with the run id and the notes file that gives the reasons,
deletes the round's branch if it created that branch in this round and
the branch has no commit, so that HEAD is back where the round started,
exits with code 0 and, with `--candidates`, starts the next candidate,
which counts toward the limit.

## Bot identity

An agent that runs unattended under your own OS account can act on GitHub
as a bot instead of as you: tier 2 of the identity tiers in `docs/ci.md`.
The bot is a GitHub App with write access to one repository, no admin
rights and no `workflows` permission, in no ruleset bypass list. Its pull
requests carry its own login, so the gate applies the strict rules to them
whatever the branch name (`docs/ci.md`), and you can approve them, because
you are not their author.

### Set it up (once, by you)

```bash
# 1. Create the App. This serves one local page that posts the App manifest
#    to GitHub; you confirm there. The private key is written to
#    ~/.config/loopgt/bot/private-key.pem with mode 600
#    (LOOPGT_BOT_DIR overrides the directory; keep it outside the repository).
python -m loopgt bot create --account <you> \
  --repo <owner>/<repo> --name <unique app name>
# 2. Install it on that one repository: open the URL the command prints and
#    choose "Only select repositories".
# 3. Record the installation, then check that a token can be issued. No
#    command prints a token except `bot token`, which bot runs use.
python -m loopgt bot install --repo <owner>/<repo>
python -m loopgt bot status
```

Keep the App out of every bypass list. The bot's pull requests get the
strict rules, because its login, `<app name>[bot]`, is not in
`ci/maintainers.txt` (`docs/ci.md`); nothing has to be set for that.

The App asks for `contents: write` and `pull_requests: write`, and for read
access to checks, statuses and actions, so that an agent can follow CI. It
asks for no `administration` and no `workflows`; `bot install` refuses an
installation that holds either.

### Use it

```bash
python -m loopgt run --bot --role prover --headless --task "..."
python -m loopgt auto-research <domain> --bot --deliver pr
python -m loopgt calibrate <domain> --bot --deliver pr
python -m loopgt auto-setup <domain> --source ... --bot
python -m loopgt run --bot --role prover --task "..." --dry-run
```

`--bot` is opt-in. `--dry-run --bot` prints every variable a bot run sets or
removes; none of them holds a secret.

### What a bot run changes

Only the agent's environment, which starts from the allowlist of every run
(above, "The agent's environment"). Nothing writes your git configuration, and
nothing calls `gh auth` except the `gh auth status` comparison below. Your
own git and gh keep working while the agent runs.

| Variable | Effect |
|---|---|
| `GH_TOKEN`, `GITHUB_TOKEN` (and the Enterprise forms) | removed, so the agent does not inherit your tokens, even when `LOOPGT_PASS_ENV` names one |
| `PATH` | starts with `runs/<id>/bot/bin`, whose `gh` wrapper fetches a fresh bot token for every call and then runs the real `gh` |
| `GH_CONFIG_DIR` | an empty directory in the run, so `gh` does not see your login |
| `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_NOSYSTEM` | an empty file in the run instead of your global configuration, and no system configuration, so `git config --global` writes to the run and your keychain helper is not consulted |
| `GIT_CONFIG_COUNT`, `GIT_CONFIG_KEY_*`, `GIT_CONFIG_VALUE_*` | one credential helper, `python -m loopgt bot credential`, which answers only for `https://github.com` |
| `GIT_AUTHOR_*`, `GIT_COMMITTER_*` | `<app name>[bot]` and its no-reply address |
| `GIT_SSH_COMMAND` | refuses ssh, which would use your keys |
| `GIT_TERMINAL_PROMPT` | `0`: git never prompts |

### Tokens and long runs

An installation token is valid for one hour, so none is handed to the agent
when it starts. The credential helper and the `gh` wrapper each sign a new
JSON Web Token with the App's key (`openssl dgst -sha256 -sign`), exchange
it for an installation token limited to the one repository, and use it for
that one git or gh command. A run of any length always gets a valid token,
and no token is written to disk, to `run.json`, to `prompt.md` or to a log.
The credential helper and the `gh` wrapper run the package from the work
tree (`python -m loopgt bot ...`), so a branch that does not
contain the bot code cannot push as the bot: rebase an older branch onto
`main` before you run or continue it with `--bot`.

### Nested bot runs

A run that an agent starts from inside a bot run, as the Researcher starts
a Prover, acts as the bot too: the parent hands down `LOOPGT_BOT=1`, and
`run` cannot drop it, because the child's environment does not hold your
credentials anyway. The child does not build a new bot environment. It
checks that the one it inherited is a bot run's environment (no token of
yours, git and gh pointed at a bot run's files in `runs/`, the bot as
author and committer) and reuses it. `LOOPGT_BOT=1` in any other environment,
for example exported in your shell, makes `run` refuse to start.

A nested run records the bot in `identity` and its parent in `parent_run`.
It cannot see your credentials, so it does not watch them itself: the
outermost bot run watches them for as long as its agent runs, every nested
run included, and a change voids that outermost run.

### Delivery

With `--bot`, `auto-research` and `calibrate` push the agents' commits and
open the pull request as the bot, and `auto-research` makes the review
commit as the bot. The launcher builds a bot environment for that one
delivery or commit in a temporary directory, runs `git` and `gh` in it, and
removes it afterwards; your own git and gh are not involved and no token is
written anywhere. The pull request then has the bot as its author and as the
author of every push, so you can approve it.

That holds only if every later round of the pull request is delivered as
the bot too. With `--deliver pr`, `auto-research` and `calibrate` look up
the branch's open pull request before any agent starts and refuse to
continue one that the other identity opened: a round with `--bot` on a
pull request you opened, or a round without `--bot` on one the bot opened.

### Redelivering a branch

Two pull requests of one domain can each pass CI and still collide once
the first is merged. The second then needs a rebase onto `main`, an audit,
and a forced push, as the identity that opened it:

```bash
python -m loopgt redeliver <agent/ branch> --bot
python -m loopgt redeliver <paper/ branch>
```

`redeliver` (`loopgt/pipelines/redelivery.py`) fetches `main` and the
branch, brings in rounds that `origin` has and the branch lacks, rebases
the branch onto `origin/main` unless it already contains it, checks the
frozen files and audits the domains the branch changes, and pushes with
`--force-with-lease` against the commit it fetched. It stops before the
push on a rebase conflict (aborted, so the branch is unchanged), on a
statement mismatch, a forbidden axiom or a failed build, and on a claim of
the branch that is not proved, and it undoes a rebase after which a sealed
claim is stale that was not before and is not stale on `main` itself
(`docs/review_modes.md`, "Stale seals"). After a conflict, rebase by hand
(`git rebase origin/main`, resolve, `git rebase --continue`) and run it
again: a branch that contains `main` is taken as it is. With `--bot` the
rebase, the push and the pull request lookup run as the bot, whose
credential helper calls this interpreter by its absolute path; without
it, as you. A pull request the bot opened refuses a redelivery without
`--bot`, and the other way round.

The branch of a paper (above, "A whole paper") is rebased with its merge
commits, `git rebase --rebase-merges`, which name its stages, and always
as you. Its stages change `sealed.lock`, the index and `lean/LoopGT.lean`,
and so may `main`: a conflict in one of those three is resolved here,
`sealed.lock` by its units and its records (a unit or a record that both
sides change differently, or two records of one unit and kind in force,
stays a conflict), the index by
regenerating it, and `lean/LoopGT.lean` by keeping the imports of both
sides. Any other conflict stops as above.
Redeliver a paper between its stages: one with a stage in progress, whose
own branch starts at the paper's commit before the rebase, is refused. The
commit it pushes is recorded in `runs/paper/<branch>.json`, so that
`auto-paper`, run again, goes on from it rather than taking it for someone
else's push. Redelivering is also how a paper's next stages run with what
was merged into `main` meanwhile, since the command runs the code of the
branch it is on. So the rebase itself runs the branch's code: a paper's
branch made before the records of evidence is not redelivered but started
again from `main`, since its code would merge `sealed.lock` by its units
alone and drop the records, and its `sealed.lock` of schema 1 no longer
reads (`docs/verification.md`, "Sealed files").

Run it outside any agent run: the rebase changes protected files, which
would void the run, so `redeliver` refuses when `LOOPGT_RUN_DIR` is set.

The seal is never delivered as the bot: `auto-setup` commits the revision
and the seal, pushes and opens its pull request as you, also with `--bot`,
and `seal-claim` always runs as you. The bot has no business with
protected paths: the gate fails any pull request of its that touches one,
because it is not a maintainer.

### What voids a bot run

Besides any change to a protected file, a change to your own credentials
during the run:

*   any global git configuration file: `$GIT_CONFIG_GLOBAL` if you set it,
    otherwise `~/.gitconfig` and `$XDG_CONFIG_HOME/git/config`;
*   the accounts in `gh auth status`: login, active account, token source,
    scopes, git protocol, and a sha256 of each token, compared in memory.

The run record then has status `voided` and lists them in
`identity_violations`; `identity` names the bot. A voided run stops its
pipeline before delivery, so nothing it made leaves the machine.

### What it does not do

It changes authentication, not isolation. The agent still runs as your OS
user and can read your files, including your own credentials and the App's
private key. A bot run stops accidents and makes the agent's GitHub actions
attributable; against an agent that tries to act as you, only a separate OS
account, container or VM helps (tier 3).

## Claude Code extras

`bash agents/claude-code/install.sh` installs subagents (thin wrappers
around `agents/roles/`) and a hook that blocks edits to frozen files and to
what `sealed.lock` protects before they happen, and the owner's commands
on seals (`docs/verification.md`). Both are optional conveniences on top of
the guarantees above.
