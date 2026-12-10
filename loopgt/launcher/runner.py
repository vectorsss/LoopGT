"""Runs one role with one agent backend.

``run`` is the only place where this project starts a coding agent. It is
the same for every agent, so nothing below depends on an agent-specific
feature such as hooks or sandboxes.

The run directory
=================

Every run gets a directory ``runs/<run_id>/``:

* ``prompt.md``: the role file, the procedure that it names and the task.
  The agent is not handed this text on its command line. It is handed one
  line that tells it to read
  the file. That works the same for every agent, keeps long prompts out of
  process listings, and leaves an exact record of what the agent was asked.
* ``run.json``: the run record. It is written with status ``running``
  before the agent starts and completed when it exits.
* ``output.txt``: in a headless run, the agent's messages, which reach the
  terminal as well. For a backend with a ``report`` format the agent prints
  events, which are kept in ``events.jsonl``, and only the messages among
  them are shown (``agent_reports``); otherwise the agent prints only its
  final message. Either way the last line of ``output.txt``
  (``final_line``) is the last line of the agent's last message.
* Anything the agent wants to keep: scripts, logs, conjectures.

The agent finds the directory in ``LOOPGT_RUN_DIR`` and its role in
``LOOPGT_ROLE``.

Nested runs
===========

An agent may start other roles with ``run`` itself, as the Researcher does.
Such a child run must not wait for a human who is not there, and must not
get more or less freedom than its parent. So the launcher hands both down
through the agent's environment:

* ``LOOPGT_HEADLESS=1`` when the run is headless; ``run`` then defaults to
  ``--headless``;
* ``LOOPGT_PERMISSION=<level>``, the run's permission level, which ``run``
  takes as its default. Per-role overrides (``LOOPGT_PERMISSION_<ROLE>``) are
  removed, so that the child gets the parent's level and not the one a
  shell variable names;
* ``LOOPGT_BOT=1`` when the run acts as the bot (below). A child of a bot run
  is always a bot run: it cannot fall back to the owner's credentials,
  which its environment does not hold.

The rest of the agent's environment is an allowlist (``agent_env``): what a
run needs and what a nested run reads, but not ``LOOPGT_API_KEY``.

A nested run records its parent in ``parent_run``.

What a run uses
===============

The record says what the run used, so that a result can say who made it
(``unit_runs``):

* ``effort``: the reasoning effort, which the launcher always passes
  (``command_line.effort_for``);
* ``user_config_loaded``: what of the user's own configuration the agent
  may still have loaded, out of ``backends.USER_CONFIG``: what the matching
  rules do not keep out, and what the agent's report shows it loaded;
  ``environment`` only when ``LOOPGT_PASS_ENV`` passed a variable;
* ``reported_model``, ``backend_version`` and ``token_usage``: what the
  agent's report says, in a headless run of a backend that has one
  (``agent_reports``). ``model`` stays the model that was configured, None
  for the agent's default. When the report names no version, as in an
  interactive run, the launcher asks the agent for it after the run with
  the row's ``version`` arguments (``probe_version``).

Review runs
===========

A review run names the unit it reviews (``run_record.RunOptions``), and
what it reviews: ``content``, the unit itself, or ``calibration``, the
calibration of a challenge alone. Its record holds what ``seal`` compares
with the files when it seals the unit or records its calibration:

* ``reviewed_files``, when the run starts: the hashes of the unit's files,
  and for a challenge of the material of its calibration that exists, all
  of which a review of the calibration needs (``seal.review_scope``);
* ``reviewed_imports``, when the run starts: the hashes of the files of
  other units that those files import, with the same functions as
  ``seal``. A unit whose imports ``seal`` would refuse is not reviewed;
* ``review_sha256``, when the run ends: the hash of the review file that
  the run was to write, or None if there is none.

Frozen files
============

1.  The frozen files must pass ``freeze.check`` before the agent starts.
2.  The launcher takes a snapshot of the protected files and keeps it in its
    own memory, where the agent cannot reach it.
3.  The protected files are read-only while the agent runs.
4.  After the agent exits, the launcher compares the files with the
    snapshot. Any difference marks the run as ``voided``.

Bot identity
============

With ``run_record.RunOptions.bot`` the agent acts on GitHub as a GitHub
App instead of as the owner (``github_app``, tier 2 of ``docs/ci.md``).
This changes only the agent's environment: the owner's git configuration
and gh login are hidden from it and keep working for the owner. The
launcher records the owner's credentials before the run (``identity``) and
voids the run if they changed. No token enters the environment, the run
record or the prompt.

A nested bot run cannot see the owner's credentials, so it does not watch
them: it checks that the environment it inherited is a bot run's
environment (``github_app.inherited_problems``) and reuses it. The
outermost bot run watches the owner's credentials for as long as its agent
runs, and so for every run nested in it; a change voids that outermost run.

The run record never contains the API key.
"""

from collections.abc import Callable, Mapping, Sequence
import contextlib
import dataclasses
import datetime
import json
import os
import pathlib
import secrets
import shutil
import re
import subprocess
import sys
from typing import TextIO
import urllib.parse

from loopgt.bot import github_app
from loopgt.bot import identity
from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import agent_env
from loopgt.launcher import agent_guard
from loopgt.launcher import agent_reports
from loopgt.launcher import backends
from loopgt.launcher import command_line
from loopgt.launcher import run_record

# An executor runs argv in cwd with env and optional stdin text, and returns
# the exit code.
Executor = Callable[
    [Sequence[str], pathlib.Path, Mapping[str, str], str | None], int]
# Records the owner's credentials from the owner's environment.
IdentityProbe = Callable[[Mapping[str, str]], Mapping[str, str | None]]
# Runs an agent's version command in cwd with env; returns the version or
# None.
VersionProbe = Callable[[Sequence[str], pathlib.Path, Mapping[str, str]],
                        str | None]

# One file per role: who it is and what it never does.
ROLES_DIR = 'agents/roles'
# How a role works, where its role file does not say: the prompt of the
# role's name, which follows the role file in the prompt of a run if the
# role file names it.
PROCEDURES_DIR = 'agents/prompts'
_VERSION = re.compile(r'\d+(?:\.\d+)+[0-9A-Za-z.+-]*')
_VERSION_TIMEOUT = 60


def list_roles(root: pathlib.Path) -> list[str]:
    """Lists the roles defined under ``agents/roles/``."""
    return sorted(path.stem for path in (root / ROLES_DIR).glob('*.md'))


def compose_prompt(root: pathlib.Path, role: str, task: str) -> str:
    """Builds the prompt for a role: its role file, its procedure, the task.

    The role file says who the role is and what it never does. Its
    procedure, ``agents/prompts/<role>.md``, says how it works, for a role
    whose file does not, and follows the role file: an agent then reads
    both without being told to open a second file. Only a procedure that
    the role file names is the role's: role files are protected and
    prompts are not, so a prompt that a pull request adds under a role's
    name, a Reviewer's for example, reaches no run.

    Args:
        root: Repository root.
        role: Name of a role file under ``agents/roles/``.
        task: What this run should do. May be empty for roles whose files
            already describe the whole job.

    Returns:
        The prompt text.

    Raises:
        RunRefusedError: If the role does not exist.
    """
    if role not in list_roles(root):
        raise run_record.RunRefusedError(
            f'unknown role "{role}"; available: {", ".join(list_roles(root))}')
    role_text = (root / ROLES_DIR / f'{role}.md').read_text('utf-8').strip()
    parts = [
        'Before anything else, read AGENTS.md in the repository root and '
        'follow it. Your role for this session is defined below.',
        STAY_IN_TREE,
        role_text,
    ]
    procedure = f'{PROCEDURES_DIR}/{role}.md'
    if f'`{procedure}`' in role_text and (root / procedure).is_file():
        parts.append((root / procedure).read_text('utf-8').strip())
    if task.strip():
        parts.append('# Task\n\n' + task.strip())
    return '\n\n'.join(parts) + '\n'


# Every run works in one work tree, which may be one of several of the same
# repository (``git worktree``). An agent may be told where the others are,
# and the pipelines' own trees are made to keep files out of its sight.
STAY_IN_TREE = (
    'Work only in this work tree, the directory you start in, which is the '
    'repository root. Read and write no file of another work tree or '
    'checkout of this repository, even if you know its path: `notes/`, '
    '`runs/`, `results/` and every other path mean the ones here. A file '
    'that is not here is not yours to read.')


def launch_line(run_dir: str) -> str:
    """Returns the one line an agent is started with.

    Args:
        run_dir: The run directory, relative to the repository root.

    Returns:
        An instruction to read the prompt file in the run directory.
    """
    return (
        f'Read the file {run_dir}/{run_record.PROMPT_NAME} and carry out the '
        f'instructions in it. Your run directory is {run_dir}/.')


def _not_started(argv: Sequence[str],
                 error: OSError) -> run_record.AgentNotFoundError:
    """Returns the error for an agent that the operating system cannot start.

    Its file does not exist, is not executable, or is no program.
    """
    if isinstance(error, FileNotFoundError):
        return run_record.AgentNotFoundError(
            f'`{argv[0]}` was not found in PATH. Install the agent or pick '
            'another backend (python -m loopgt backends).')
    return run_record.AgentNotFoundError(
        f'`{argv[0]}` cannot be executed: {error.strerror}. Repair the '
        'installation of the agent or pick another backend (python -m '
        'loopgt backends).')


def _show(line: str, copy: TextIO) -> None:
    for stream in (sys.stdout, copy):
        stream.write(line)
        stream.flush()


def _copy_output(process: subprocess.Popen,
                 stdin: str | None,
                 copy: TextIO,
                 report: tuple[TextIO, str] | None = None,
                 guard: agent_guard.Guard | None = None) -> None:
    """Feeds the agent its input, then copies its output here and to files.

    With a report, an events file and its format, every line goes to the
    file and only what the agent says is shown (``agent_reports``). With a
    guard, the agent's log is checked at its first step (``agent_guard``).
    """
    events, reader = (report[0],
                      agent_reports.reader(report[1])) if report else (None,
                                                                       None)
    try:
        if stdin is not None:
            process.stdin.write(stdin)
            process.stdin.close()
        for line in process.stdout:
            if reader is None:
                _show(line, copy)
                continue
            events.write(line)
            events.flush()
            shown = reader.feed(line)
            if shown.acts and guard is not None:
                guard.first_step(process)
            if shown.message:
                _show(shown.message + '\n', copy)
            if shown.notice:
                print(shown.notice, file=sys.stderr, flush=True)
    except BaseException:
        process.kill()
        raise


def run_subprocess(argv: Sequence[str], cwd: pathlib.Path,
                   env: Mapping[str, str], stdin: str | None) -> int:
    """Default executor: runs the agent attached to this terminal.

    In a headless run, the agent's standard output also goes to
    ``output.txt`` in its run directory, and with a report format to
    ``events.jsonl`` (module docstring). The checks of the run, if it has
    any, may stop it (``agent_guard``).

    Args:
        argv: The agent command line.
        cwd: Working directory (the repository root).
        env: The complete environment for the agent.
        stdin: Text for backends that read their prompt from standard input.

    Returns:
        The agent's exit code.

    Raises:
        AgentNotFoundError: If the executable is not installed, or cannot be
            executed.
        AgentStoppedError: If a check of the run stopped the agent.
    """
    env = dict(env)
    report_format = env.pop(run_record.REPORT_ENV, None)
    guard = agent_guard.Guard.take(env, cwd)
    run_dir = env.get(run_record.RUN_DIR_ENV)
    if not (run_record.inherited_headless(env) and run_dir):
        try:
            return subprocess.run(argv,
                                  cwd=cwd,
                                  env=env,
                                  input=stdin,
                                  text=True,
                                  check=False).returncode
        except OSError as error:
            raise _not_started(argv, error) from error
    with contextlib.ExitStack() as files:
        copy = files.enter_context(
            (cwd / run_dir / run_record.OUTPUT_NAME).open('w',
                                                          encoding='utf-8'))
        report = (files.enter_context(
            (cwd / run_dir /
             run_record.EVENTS_NAME).open('w', encoding='utf-8')),
                  report_format) if report_format else None
        try:
            # pylint: disable-next=consider-using-with
            process = subprocess.Popen(
                argv,
                cwd=cwd,
                env=env,
                stdin=None if stdin is None else subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE if guard and guard.texts else None,
                encoding='utf-8',
                errors='replace')
        except OSError as error:
            raise _not_started(argv, error) from error
        # From here on the agent has started, so its errors are its own.
        with process:
            watchers = guard.start(process) if guard else []
            try:
                _copy_output(process, stdin, copy, report, guard)
            finally:
                for watcher in watchers:
                    watcher.join()
    if guard:
        # A run whose report showed no step of the agent's own.
        guard.first_step(process)
        if guard.reason():
            print(f'stopped the agent: {guard.reason()}',
                  file=sys.stderr,
                  flush=True)
            raise run_record.AgentStoppedError(guard.reason(),
                                               process.returncode)
    return process.returncode


def probe_version(argv: Sequence[str], cwd: pathlib.Path,
                  env: Mapping[str, str]) -> str | None:
    """Default version probe: runs the command, reads the first version.

    Returns:
        The first dotted number in what the command printed, with any
        suffix such as ``-beta.1``, or None if it printed none or failed.
    """
    try:
        completed = subprocess.run(argv,
                                   cwd=cwd,
                                   env=dict(env),
                                   capture_output=True,
                                   text=True,
                                   timeout=_VERSION_TIMEOUT,
                                   check=False)
    except (OSError, subprocess.SubprocessError):
        return None
    found = _VERSION.search(completed.stdout or '')
    return found.group(0) if completed.returncode == 0 and found else None


def final_line(root: pathlib.Path, run_id: str) -> str | None:
    """Returns the last non-empty line of a headless run's output, stripped.

    Returns:
        The line, or None if the run kept no output or printed nothing.
    """
    try:
        text = (root / paths.RUNS_DIR / run_id /
                run_record.OUTPUT_NAME).read_text(encoding='utf-8',
                                                  errors='replace')
    except OSError:
        return None
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    return lines[-1] if lines else None


def _now() -> str:
    now = datetime.datetime.now(datetime.timezone.utc)
    return now.isoformat(timespec='seconds')


def _endpoint_host(base_url: str | None) -> str | None:
    """Reduces a base URL to its host, dropping any embedded credentials."""
    if not base_url:
        return None
    return urllib.parse.urlsplit(base_url).hostname or '<unparsed>'


def _base_commit(root: pathlib.Path) -> str | None:
    """Returns the current git commit, or None outside a git work tree."""
    try:
        completed = subprocess.run(['git', 'rev-parse', 'HEAD'],
                                   cwd=root,
                                   capture_output=True,
                                   text=True,
                                   check=False)
    except FileNotFoundError:
        return None
    return completed.stdout.strip() if completed.returncode == 0 else None


def default_permission(headless: bool) -> str:
    """Returns the permission level of a run for which none is given.

    An interactive run is ``guarded``: the owner answers its prompts. A
    headless run is ``auto``, because nobody answers a prompt there.
    """
    return backends.AUTO if headless else backends.GUARDED


def check_permission(headless: bool, permission: str) -> None:
    """Refuses a headless run at a level that needs someone to answer.

    At ``guarded`` the agent asks before anything but file edits. Headless,
    nobody answers, so the agent could do nothing, and it would say so only
    after it started.

    Raises:
        RunRefusedError: If the run is headless and ``guarded``.
    """
    if headless and permission == backends.GUARDED:
        raise run_record.RunRefusedError(
            f'a headless run cannot work at the permission level '
            f'"{backends.GUARDED}": the agent would ask before anything but '
            'file edits, and nobody answers. Use --permission '
            f'{backends.AUTO} (the default of a headless run when neither '
            f'--permission nor {run_record.PERMISSION_ENV} is set), or run '
            'without --headless')


def _require_intact(root: pathlib.Path, options: run_record.RunOptions) -> None:
    """Refuses to start a run on top of frozen files that already changed."""
    problems = freeze.check(root)
    if problems and not options.allow_unlocked:
        raise run_record.RunRefusedError('frozen files are not intact:\n  ' +
                                         '\n  '.join(problems))


def _save(root: pathlib.Path, record: run_record.RunRecord) -> None:
    run_dir = root / paths.RUNS_DIR / record.run_id
    run_dir.mkdir(parents=True, exist_ok=True)
    (run_dir / run_record.RECORD_NAME).write_text(
        json.dumps(dataclasses.asdict(record), indent=2) + '\n',
        encoding='utf-8')


def _review_scope(
    root: pathlib.Path, role: str, options: run_record.RunOptions
) -> tuple[dict[str, str | None] | None, dict[str, str] | None]:
    """Hashes what a review run is about to look at (module docstring,
    "Review runs").

    Returns:
        The files under review and the files they import, each with its
        hash; None and None for a run that reviews no unit.

    Raises:
        RunRefusedError: If the unit or the kind of review is unknown, the
            role does not review the unit, or ``seal`` would refuse what the
            unit rests on.
    """
    if options.review_unit is None:
        if options.review_kind != attestations.CONTENT_REVIEW:
            raise run_record.RunRefusedError(
                f'a review of the {options.review_kind} of a unit names the '
                'unit: pass --unit')
        return None, None
    unit_name = options.review_unit
    try:
        unit = seal.parse_unit(unit_name)
        files, found = seal.review_scope(root, unit, options.review_kind)
    except (seal.SealError, domains.DomainError) as error:
        raise run_record.RunRefusedError(
            f'cannot review "{unit_name}": {error}') from error
    if role != unit.reviewer_role:
        raise run_record.RunRefusedError(
            f'{unit_name} is reviewed by the role "{unit.reviewer_role}", '
            f'not "{role}"')
    return files, found


def _review_digest(root: pathlib.Path,
                   record: run_record.RunRecord) -> str | None:
    """Hashes the review file that a review run was to write, if it exists.
    """
    if record.reviewed_unit is None:
        return None
    unit = seal.parse_unit(record.reviewed_unit)
    if record.review_kind == attestations.CALIBRATION_REVIEW:
        name = challenges.calibration_review_file(unit.domain, unit.question)
    else:
        name = seal.review_file(unit)
    return freeze.current_digest(root, name)


def _new_record(root: pathlib.Path, role: str, backend: backends.Backend,
                settings: backends.Settings,
                options: run_record.RunOptions) -> run_record.RunRecord:
    """Creates the ``running`` record for a run that is about to start."""
    stamp = datetime.datetime.now(
        datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    files, found = _review_scope(root, role, options)
    return run_record.RunRecord(
        run_id=f'{stamp}-{role}-{backend.name}-{secrets.token_hex(2)}',
        status=run_record.RUNNING,
        role=role,
        backend=backend.name,
        model=settings.model,
        protocol=settings.protocol if settings.base_url else None,
        endpoint=_endpoint_host(settings.base_url),
        headless=options.headless,
        permission=options.permission,
        base_commit=_base_commit(root),
        started=_now(),
        reviewed_unit=options.review_unit,
        reviewed_files=files,
        review_kind=options.review_kind if options.review_unit else None,
        reviewed_imports=found)


def _close_run(
    record: run_record.RunRecord,
    exit_code: int,
    violations: Sequence[str],
    identity_violations: Sequence[str] = ()
) -> run_record.RunRecord:
    if violations or identity_violations:
        status = run_record.VOIDED
    else:
        status = run_record.COMPLETED if exit_code == 0 else run_record.FAILED
    return dataclasses.replace(record,
                               status=status,
                               finished=_now(),
                               exit_code=exit_code,
                               frozen_violations=tuple(violations),
                               identity_violations=tuple(identity_violations))


def _with_report(record: run_record.RunRecord, report: agent_reports.Report,
                 backend: backends.Backend) -> run_record.RunRecord:
    """Adds what the agent reported to a finished run's record.

    Where the effort is part of the model's name, the model is kept without
    it when it ends with the run's effort, so that the record holds the two
    apart; a model that ends otherwise is kept as the agent named it.
    """
    loaded = set(record.user_config_loaded or ()) | set(report.loaded)
    model = report.model
    suffix = f'{backend.effort_separator}{record.effort}'
    if backend.effort_separator and model and model.endswith(suffix):
        model = model[:-len(suffix)]
    return dataclasses.replace(
        record,
        reported_model=model,
        backend_version=report.version,
        token_usage=dict(report.tokens) if report.tokens else None,
        user_config_loaded=tuple(
            item for item in backends.USER_CONFIG if item in loaded))


@dataclasses.dataclass(frozen=True)
class _Ended:
    """How an agent's process ended.

    Attributes:
        exit_code: The agent's exit code.
        violations: The protected files that it changed.
        stopped: Why the launcher stopped it, or None.
    """
    exit_code: int
    violations: list[str]
    stopped: str | None = None


def _execute(root: pathlib.Path, executor: Executor,
             invocation: command_line.Invocation, env: Mapping[str,
                                                               str]) -> _Ended:
    """Runs the agent with the protected files read-only."""
    before = freeze.snapshot(root)
    stopped = None
    with freeze.read_only(root):
        try:
            exit_code = executor(invocation.argv, root, env, invocation.stdin)
        except run_record.AgentStoppedError as error:
            exit_code, stopped = error.exit_code, error.reason
    return _Ended(exit_code, freeze.changed_since(root, before), stopped)


def _what_the_agent_says(root: pathlib.Path, record: run_record.RunRecord,
                         backend: backends.Backend, headless: bool,
                         env: Mapping[str, str],
                         version_probe: VersionProbe) -> run_record.RunRecord:
    """Adds the agent's report, and its version, to a finished run's record.

    The version comes from the report, else from the row's ``version``
    arguments (module docstring, "What a run uses").
    """
    if headless and backend.report:
        record = _with_report(
            record,
            agent_reports.read(
                backend.report,
                root / paths.RUNS_DIR / record.run_id / run_record.EVENTS_NAME,
                env), backend)
    if record.backend_version is None and backend.version:
        record = dataclasses.replace(record,
                                     backend_version=version_probe(
                                         [backend.executable, *backend.version],
                                         root, env))
    return record


def child_environment(environ: Mapping[str, str],
                      options: run_record.RunOptions) -> dict[str, str]:
    """Returns the inherited environment with the run's mode handed down.

    Args:
        environ: The launcher's environment.
        options: The run's options.

    Returns:
        A copy of ``environ`` in which ``LOOPGT_HEADLESS``,
        ``LOOPGT_PERMISSION`` and ``LOOPGT_BOT`` describe this run, and in
        which no per-role permission override is left (module docstring,
        "Nested runs").
    """
    env = {
        name: value
        for name, value in environ.items()
        if not name.startswith(f'{run_record.PERMISSION_ENV}_') and name not in
        (run_record.HEADLESS_ENV, run_record.BOT_ENV)
    }
    env[run_record.PERMISSION_ENV] = options.permission
    if options.headless:
        env[run_record.HEADLESS_ENV] = '1'
    if options.bot:
        env[run_record.BOT_ENV] = '1'
    return env


def _parent_run(environ: Mapping[str, str]) -> str | None:
    """Returns the id of the run whose agent launches this one, or None."""
    run_dir = environ.get(run_record.RUN_DIR_ENV, '').strip().rstrip('/')
    return run_dir.rsplit('/', 1)[-1] if run_dir else None


def load_bot(root: pathlib.Path, environ: Mapping[str,
                                                  str]) -> github_app.AppConfig:
    """Loads the bot for a bot run.

    Args:
        root: Repository root.
        environ: The owner's environment.

    Returns:
        The bot's configuration.

    Raises:
        RunRefusedError: If the bot is not set up, not installed, or its key
            is unsafe.
    """
    try:
        config = github_app.load(github_app.bot_dir(environ), root)
    except github_app.BotError as error:
        raise run_record.RunRefusedError(
            f'cannot run as the bot: {error}') from error
    if not config.ready:
        raise run_record.RunRefusedError(
            'cannot run as the bot: it is not installed on a repository yet. '
            'Run `python -m loopgt bot install --repo <owner>/<name>`')
    return config


def check_bot_token(root: pathlib.Path, environ: Mapping[str, str]) -> None:
    """Refuses to act as the bot if GitHub issues it no token.

    A token is requested and dropped: whoever needs one asks for a fresh one
    (``github_app``).

    Args:
        root: Repository root.
        environ: The owner's environment.

    Raises:
        RunRefusedError: If the bot is not set up, or no token is issued.
    """
    config = load_bot(root, environ)
    try:
        github_app.installation_token(
            config,
            github_app.bot_dir(environ) / github_app.KEY_NAME)
    except github_app.BotError as error:
        raise run_record.RunRefusedError(
            f'cannot run as the bot: no token was issued: {error}') from error


def bot_environment(root: pathlib.Path, run_dir: pathlib.Path,
                    config: github_app.AppConfig,
                    environ: Mapping[str, str]) -> dict[str, str]:
    """Builds the environment of a bot run; see ``github_app``."""
    return github_app.prepare_environment(
        root, run_dir, github_app.bot_dir(environ), config, environ,
        sys.executable, shutil.which('gh', path=environ.get('PATH')))


def _check(
    root: pathlib.Path, role: str, options: run_record.RunOptions,
    environ: Mapping[str, str]
) -> tuple[str, run_record.RunOptions, github_app.AppConfig | None]:
    """Checks the preconditions that do not depend on the backend.

    Returns:
        The prompt, the options, with ``bot`` set in a nested bot run, and
        the bot of a bot run.
    """
    prompt = compose_prompt(root, role, options.task)
    check_permission(options.headless, options.permission)
    try:
        agent_env.extra_names(environ)
    except ValueError as error:
        raise run_record.RunRefusedError(str(error)) from error
    _require_intact(root, options)
    nested_bot = run_record.inherited_bot(environ)
    if nested_bot:
        options = dataclasses.replace(options, bot=True)
    bot = load_bot(root, environ) if options.bot else None
    if nested_bot:
        problems = github_app.inherited_problems(environ, root / paths.RUNS_DIR,
                                                 bot)
        if problems:
            raise run_record.RunRefusedError(
                f'{run_record.BOT_ENV}=1 is set, but this is not the '
                'environment of a bot run: ' + '; '.join(problems) +
                f'. Unset {run_record.BOT_ENV} and start '
                'the run with --bot instead')
    return prompt, options, bot


def _invocation(backend: backends.Backend, settings: backends.Settings,
                options: run_record.RunOptions,
                run_dir: str) -> command_line.Invocation:
    """Builds the agent command of a run."""
    return command_line.build(backend,
                              settings,
                              launch_line(run_dir),
                              headless=options.headless,
                              permission=options.permission,
                              extra_args=options.extra_args,
                              run_dir=run_dir)


def check_start(root: pathlib.Path, role: str, backend: backends.Backend,
                settings: backends.Settings, options: run_record.RunOptions,
                environ: Mapping[str, str]) -> None:
    """Refuses a run that could not start, and writes nothing.

    ``run`` checks the same before it starts the agent. A caller that
    changes something first, such as the branch, checks it before that.
    Whether the agent's executable is installed, and can be executed, shows
    only when it starts.

    Args:
        root: Repository root.
        role: The role to play.
        backend: The adapter row to use.
        settings: Model, endpoint and key for the run.
        options: Task text and run flags.
        environ: The environment to inherit.

    Raises:
        RunRefusedError: As ``run`` raises it.
        backends.BackendError: If the backend cannot serve the settings.
    """
    _, options, _ = _check(root, role, options, environ)
    _review_scope(root, role, options)
    _invocation(backend, settings, options, f'{paths.RUNS_DIR}/<run_id>')


def _under_review(record: run_record.RunRecord) -> str:
    """What the prompt of a review run says of the files under review."""
    if record.reviewed_files is None:
        return ''
    if record.review_kind == attestations.CALIBRATION_REVIEW:
        heading = (f'The calibration of `{record.reviewed_unit}`: the '
                   'challenge and its calibration are exactly these files:')
    else:
        heading = (f'`{record.reviewed_unit}`, which consists of exactly these '
                   'files:')
    return (f'\n# Unit under review\n\n{heading}\n\n' +
            ''.join(f'*   `{name}`\n' for name in record.reviewed_files) +
            '\nDo not modify any of them.\n')


def _start(
    root: pathlib.Path, role: str, backend: backends.Backend,
    settings: backends.Settings, options: run_record.RunOptions,
    environ: Mapping[str, str]
) -> tuple[run_record.RunRecord, command_line.Invocation, dict[str, str]]:
    """Checks the preconditions and writes the run directory.

    Returns:
        The ``running`` record, the agent command and its environment.
    """
    prompt, options, bot = _check(root, role, options, environ)
    record = dataclasses.replace(_new_record(root, role, backend, settings,
                                             options),
                                 parent_run=_parent_run(environ))
    if bot is not None:
        record = dataclasses.replace(record, identity=bot.login)
    prompt += _under_review(record)
    run_dir = f'{paths.RUNS_DIR}/{record.run_id}'
    invocation = _invocation(backend, settings, options, run_dir)
    env, passed = _agent_environment(
        environ, backend, options, bot is not None and
        run_record.inherited_bot(environ))
    record = dataclasses.replace(record,
                                 effort=invocation.effort,
                                 user_config_loaded=agent_env.not_kept_out(
                                     invocation.not_kept_out, passed),
                                 model=invocation.model)
    for name in invocation.unset:
        env.pop(name, None)
    env.update(invocation.env)
    env.update({run_record.RUN_DIR_ENV: run_dir, run_record.ROLE_ENV: role})
    if options.headless and backend.report:
        env[run_record.REPORT_ENV] = backend.report
    guard = agent_guard.encode(invocation)
    if guard is not None:
        env[agent_guard.ENV] = guard
    _save(root, record)
    (root / run_dir / run_record.PROMPT_NAME).write_text(prompt,
                                                         encoding='utf-8')
    if bot is not None and not run_record.inherited_bot(environ):
        env = bot_environment(root, root / run_dir, bot, env)
    return record, invocation, env


def _agent_environment(
        environ: Mapping[str, str], backend: backends.Backend,
        options: run_record.RunOptions,
        nested_bot: bool) -> tuple[dict[str, str], tuple[str, ...]]:
    """The agent's environment before the run's own variables.

    Returns:
        The allowlist of ``agent_env`` with the run's mode handed down, and
        what of it only ``LOOPGT_PASS_ENV`` let through.
    """
    allowed, passed = agent_env.allowed(environ, backend.sign_in_environment,
                                        nested_bot)
    return child_environment(allowed, options), passed


def _watch_owner(record: run_record.RunRecord, environ: Mapping[str, str],
                 probe: IdentityProbe) -> Callable[[], list[str]]:
    """Records the owner's credentials now; the result reports changes.

    Only the outermost bot run watches: a nested one cannot see the
    owner's credentials (module docstring, "Bot identity").
    """
    if record.identity is None or run_record.inherited_bot(environ):
        return list
    before = probe(environ)
    return lambda: identity.changed(before, probe(environ))


def run(root: pathlib.Path,
        role: str,
        backend: backends.Backend,
        settings: backends.Settings,
        options: run_record.RunOptions = run_record.RunOptions(),
        executor: Executor = run_subprocess,
        environ: Mapping[str, str] | None = None,
        on_start: Callable[[run_record.RunRecord], None] | None = None,
        identity_probe: IdentityProbe = identity.snapshot,
        version_probe: VersionProbe = probe_version) -> run_record.RunRecord:
    """Runs one role with one backend and records the outcome.

    Args:
        root: Repository root.
        role: The role to play.
        backend: The adapter row to use.
        settings: Model, endpoint and key for this run.
        options: Task text and run flags.
        executor: Replaces the subprocess call in tests.
        environ: The environment to inherit. Defaults to ``os.environ``.
        on_start: Called with the ``running`` record once it is saved and
            before the agent starts, for example to announce the run id.
        identity_probe: Records the owner's credentials in a bot run; tests
            replace it.
        version_probe: Asks the agent for its version when its report did
            not name it (module docstring, "What a run uses"); tests replace
            it.

    Returns:
        The final run record, which is also stored in the run directory.

    Raises:
        RunRefusedError: If the role is unknown, the run is headless at
            ``guarded``, the frozen files are not intact and
            ``options.allow_unlocked`` is false, a bot run has no usable
            bot, or ``LOOPGT_BOT=1`` is inherited from an environment that is
            not a bot run's.
        AgentNotFoundError: If the agent executable is missing, or cannot be
            executed.
        backends.BackendError: If the backend cannot serve the settings.
    """
    environ = os.environ if environ is None else environ
    record, invocation, env = _start(root, role, backend, settings, options,
                                     environ)
    owner_changes = _watch_owner(record, environ, identity_probe)
    if on_start is not None:
        on_start(record)

    try:
        ended = _execute(root, executor, invocation, env)
    except run_record.AgentNotFoundError:
        _save(
            root,
            dataclasses.replace(record,
                                status=run_record.FAILED,
                                finished=_now()))
        raise
    record = _close_run(record, ended.exit_code, ended.violations,
                        owner_changes())
    record = dataclasses.replace(record,
                                 review_sha256=_review_digest(root, record))
    if ended.stopped is not None:
        record = dataclasses.replace(
            record,
            status=run_record.VOIDED
            if record.status == run_record.VOIDED else run_record.FAILED,
            stopped_because=ended.stopped)
    record = _what_the_agent_says(root, record, backend, options.headless, env,
                                  version_probe)
    _save(root, record)
    return record
