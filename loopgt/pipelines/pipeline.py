"""Unattended pipelines: what they share.

The pipelines chain role runs and non-LLM checks without a human. They
decide nothing about the mathematics: they move files between roles, run
the verifiers, and stop where a verifier or ``seal`` refuses. Every agent
runs headless at the permission level ``auto`` unless the command line
(``--permission``) or the environment (``LOOPGT_PERMISSION``,
``LOOPGT_PERMISSION_<ROLE>``) says otherwise.

=================  ===================  =================================
Command            Module               Does
=================  ===================  =================================
``auto-paper``     ``paper``            every pipeline, for one paper
``auto-setup``     ``setup``            review, revise and seal a Setup
``auto-research``  ``research``         a research round per candidate
``calibrate``      ``calibration``      prove the open calibration targets
=================  ===================  =================================

``auto-research --survey`` (``survey``) is not a round: it rewrites a
domain's open questions. Each pipeline can deliver its work as commits, a
pushed branch or a pull request (``delivery``).

This module holds what they share: the context of a run, starting
roles, the checks before and between rounds, and handing agent work
over for delivery.

A pipeline commits the runs that it made itself (``keep_own_runs``): no
agent writes a record of runs (``AGENTS.md``), so an entry or a published
run that neither HEAD nor the pipeline put there was written by hand or by
an agent, and the pipeline leaves it out and says so.

Sessions
========

What a pipeline started itself it knows from its session (``Session``),
never from ``runs/`` or HEAD, which an agent can write as well: the record
of each run that it started, as the record was when the run ended. One run
of a command is one session, and so are all the attempts of a command that
``--wait-on-limit`` runs in one process (``limit_wait``). So a pipeline that
resumes seals only on a review run of its session (``setup.own_approval``),
and commits the runs of every attempt with its record of runs. The pipelines
that seal start their agents with ``run_in_place``: an agent run that moves
HEAD or the branch stops the session for good, and no later attempt runs.
"""

from collections.abc import Callable, Iterator, Mapping, Sequence
import contextlib
import dataclasses
import json
import os
import pathlib
import shutil
import sys
import tempfile

from loopgt.core import attestations
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.records import questions
from loopgt.records import run_files
from loopgt.records import unit_runs

PROVER_ROLE = 'prover'
DEFAULT_PERMISSION = backends.AUTO

FOREGROUND = ('The run can end with your turn, so never end your turn while a '
              'subagent or a background command is still running: wait for it '
              'in the foreground.')
UNATTENDED = ('Nobody is watching this run, so do not ask questions: decide, '
              f'and record the decision in notes/. {FOREGROUND}')

Log = Callable[[str], None]

# What the record of a review run says of what it reviewed, which a pipeline
# compares with the record that its session kept (``Session``).
REVIEWED = ('role', 'status', 'parent_run', 'reviewed_unit', 'review_kind',
            'reviewed_files', 'reviewed_imports', 'review_sha256')


class PipelineError(RuntimeError):
    """The pipeline stopped because a run failed or a check refused."""


# What stops a run in a work tree of its own before it has a record: the
# work tree cannot be made, no backend serves the role, the runner refuses
# the run, or the agent is not installed. A pipeline that can go on without
# the run, such as a round of Solvers without its planner, catches these.
NOT_RUN = (PipelineError, delivery.DeliveryError, OSError,
           backends.BackendError, run_record.RunRefusedError,
           run_record.AgentNotFoundError)


def log_to_stderr(message: str) -> None:
    """Default log: one line per event on standard error."""
    print(f'=== {message}', file=sys.stderr, flush=True)


@dataclasses.dataclass
class Session:
    """What the attempts of one command share in its process (module
    docstring, "Sessions").

    Attributes:
        records: The record of each agent run that a pipeline that runs in
            the session started itself (``run_role``), by its id, in the
            order they started, as the record was when the run ended. Of
            the pipelines of ``auto-paper``, ``auto-setup`` and
            ``auto-challenge`` run in its session.
        moved: Why the command stopped for good, because an agent run moved
            HEAD or the branch (``run_in_place``); '' while none did.
        paper_runs: The runs that a paper had recorded when the command's
            first attempt began, or None before: its budget counts the
            others (``paper``, ``budget``).
    """
    records: dict[str, dict] = dataclasses.field(default_factory=dict)
    moved: str = ''
    paper_runs: frozenset[str] | None = None

    @property
    def run_ids(self) -> list[str]:
        """The runs that the command's pipelines started, in order."""
        return list(self.records)

    def add(self, record: run_record.RunRecord) -> None:
        """Keeps a run that a pipeline started, as its record says now."""
        self.records[record.run_id] = json.loads(
            json.dumps(dataclasses.asdict(record)))


@dataclasses.dataclass(frozen=True)
class Context:
    """What every run of one pipeline invocation shares.

    Attributes:
        root: Repository root.
        table: The adapter table.
        environ: Environment with the ``LOOPGT_*`` settings.
        executor: Starts the agent; tests replace it.
        permission: Permission level for every role, or None to take it
            from the environment and fall back to ``DEFAULT_PERMISSION``.
        allow_unlocked: Start runs even if ``freeze.check`` reports
            problems.
        log: Receives one line per event.
        run_ids: The runs that this invocation started so far, in order.
            Appended to.
        bot: Every role acts on GitHub as the bot (``run_record.RunOptions``).
        session: The command's session, which holds the runs of every
            attempt of the command (module docstring, "Sessions").
    """
    root: pathlib.Path
    table: Mapping[str, backends.Backend]
    environ: Mapping[str, str]
    executor: runner.Executor
    permission: str | None
    allow_unlocked: bool
    log: Log
    run_ids: list[str]
    bot: bool = False
    session: Session = dataclasses.field(default_factory=Session)


def make_context(root: pathlib.Path,
                 permission: str | None,
                 allow_unlocked: bool,
                 environ: Mapping[str, str] | None = None,
                 executor: runner.Executor = runner.run_subprocess,
                 log: Log = log_to_stderr,
                 bot: bool = False,
                 roles: Sequence[str] = (),
                 session: Session | None = None) -> Context:
    """Creates the context of one pipeline invocation.

    Args:
        root: Repository root.
        permission: Permission level from the command line, or None.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        environ: Defaults to ``os.environ``.
        executor: Starts the agent; tests replace it.
        log: Receives progress lines.
        bot: Every role acts on GitHub as the bot.
        roles: The roles the pipeline starts itself. Each must resolve to a
            permission level that a headless run can work at. Runs that an
            agent starts inherit its level (``runner``, "Nested runs").
        session: The command's session; a new one if None, for a command
            that runs once.

    Returns:
        The context.

    Raises:
        PipelineError: If ``permission`` is not a known level.
        run_record.RunRefusedError: If ``bot`` is set and the bot is not set
            up, or a role in ``roles`` would run at ``guarded``. Both are
            checked here, so that no agent starts in vain.
    """
    if permission is not None and permission not in backends.PERMISSIONS:
        raise PipelineError(f'unknown permission level "{permission}"')
    environ = os.environ if environ is None else environ
    if bot:
        runner.load_bot(root, environ)
    context = Context(root=root,
                      table=backends.load(root),
                      environ=environ,
                      executor=executor,
                      permission=permission,
                      allow_unlocked=allow_unlocked,
                      log=log,
                      run_ids=[],
                      bot=bot,
                      session=Session() if session is None else session)
    for role in roles:
        level = permission_for(context,
                               backends.settings_from_environ(environ, role))
        try:
            runner.check_permission(True, level)
        except run_record.RunRefusedError as error:
            raise run_record.RunRefusedError(f'{role}: {error}') from error
    return context


def permission_for(context: Context, settings: backends.Settings) -> str:
    """Resolves the permission level: command line, environment, default."""
    return context.permission or settings.permission or DEFAULT_PERMISSION


def require_idle(root: pathlib.Path) -> None:
    """Refuses to start while a run record still says ``running``.

    Two pipelines in one work tree would see each other's changes. A record
    left at ``running`` by a run that crashed must be corrected by hand.

    Raises:
        PipelineError: If such a record exists.
    """
    busy = [
        record.parent.name
        for record in sorted((
            root / paths.RUNS_DIR).glob(f'*/{run_record.RECORD_NAME}'))
        if read_json(record).get('status') == run_record.RUNNING
    ]
    if busy:
        raise PipelineError(
            'these runs still say "running": ' + ', '.join(busy) +
            '. Wait for them, or set the status in their run.json if they '
            'crashed')


def read_record(root: pathlib.Path, run_id: str) -> dict:
    """Returns a run record, or {} if it is missing or unreadable."""
    return read_json(root / paths.RUNS_DIR / run_id / run_record.RECORD_NAME)


def keep_run(tree: pathlib.Path, root: pathlib.Path, run_id: str) -> None:
    """Copies the files of a run made in another work tree into the root's
    ``runs/``, before that work tree goes."""
    source = tree / paths.RUNS_DIR / run_id
    target = root / paths.RUNS_DIR / run_id
    if source.is_dir() and not target.exists():
        shutil.copytree(source, target)


def keep_runs(tree: pathlib.Path, root: pathlib.Path, run_id: str) -> None:
    """Copies a run made in another work tree, and the runs it started, into
    the root's ``runs/``, before that work tree goes."""
    for found in [run_id, *unit_runs.descendants(tree, [run_id])]:
        keep_run(tree, root, found)


def drop_seal(root: pathlib.Path, unit_name: str) -> bool:
    """Drops a unit's seal, and the records about the unit, from
    ``sealed.lock``.

    Only for a work tree in which a run works without the unit's files, such
    as a throwaway one: the runner then finds the protected files as they
    are (``freeze.check``), and the unit's files, its review file and its
    material are not protected there. A ``sealed.lock`` that cannot be read
    is left as it is, and the runner refuses to start on it.

    Args:
        root: The work tree.
        unit_name: The unit.

    Returns:
        Whether the file changed.
    """
    try:
        found = freeze.read_lock(root)
    except ValueError:
        return False
    records = {
        key: record
        for key, record in found.attestations.items()
        if record.get('unit') != unit_name
    }
    if unit_name not in found.units and len(records) == len(found.attestations):
        return False
    freeze.write_lock(
        root,
        freeze.Lock(found.schema, {
            name: entry
            for name, entry in found.units.items()
            if name != unit_name
        }, records))
    return True


def keep_own_runs(root: pathlib.Path, repository: delivery.Repository,
                  unit_dir: str, run_ids: Sequence[str], log: Log) -> None:
    """Leaves in a unit's record of runs, before a pipeline commits it, only
    what HEAD has and the runs of the command with the runs they started
    (``unit_runs.with_descendants``), and their published files (module
    docstring).

    Every other entry is taken out of ``runs.json``, and every other
    published run that HEAD does not hold is removed; its run stays in
    ``runs/``, from which ``record-runs`` records a run that a person made.

    Args:
        root: Repository root.
        repository: The work tree, whose HEAD tells what is committed.
        unit_dir: The unit's directory, ``domains/<d>`` or
            ``results/<id>``.
        run_ids: The runs that the command started, in every attempt
            (``Session.run_ids``).
        log: Receives what was left out.
    """
    keep = set(unit_runs.with_descendants(root, run_ids))
    try:
        keep |= unit_runs.ids(
            unit_runs.parse(
                repository.git('show',
                               f'HEAD:{unit_dir}/{unit_runs.FILE_NAME}')))
    except (delivery.DeliveryError, unit_runs.RunsError):
        pass
    left = []
    file = unit_runs.path(root, unit_dir)
    try:
        entries = unit_runs.load(file)
    except unit_runs.RunsError:
        entries = []
    kept = [entry for entry in entries if entry.get('run_id') in keep]
    if len(kept) != len(entries):
        left += [
            str(entry.get('run_id')) for entry in entries if entry not in kept
        ]
        file.write_text(unit_runs.dump(kept), encoding='utf-8')
    for run_id in run_files.published(root, unit_dir):
        folder = f'{run_files.directory(unit_dir)}/{run_id}'
        if run_id not in keep and not repository.git('ls-files', '--', folder):
            shutil.rmtree(root / folder)
            left.append(run_id)
    if left:
        log(f'{unit_dir}: left out of the record of runs, as neither HEAD nor '
            f'this command recorded them: {", ".join(sorted(set(left)))}. '
            'Record a run that a person made with `python -m loopgt '
            'record-runs <unit> <run>`')


def read_json(path: pathlib.Path) -> dict:
    """Returns a JSON object from a file, or {} if it is missing or not one."""
    try:
        value = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return value if isinstance(value, dict) else {}


def _resolve(
    context: Context,
    role: str,
    task: str = '',
    review_unit: str | None = None,
    review_kind: str = attestations.CONTENT_REVIEW
) -> tuple[backends.Backend, backends.Settings, run_record.RunOptions]:
    """Returns how the pipeline runs a role: backend, settings, options."""
    settings = backends.settings_from_environ(context.environ, role)
    return (backends.select(context.table, settings), settings,
            run_record.RunOptions(task=task,
                                  headless=True,
                                  permission=permission_for(context, settings),
                                  allow_unlocked=context.allow_unlocked,
                                  review_unit=review_unit,
                                  review_kind=review_kind,
                                  bot=context.bot))


def check_start(context: Context, *roles: str) -> None:
    """Refuses roles whose runs could not start, and changes nothing.

    A pipeline that creates a branch for a run checks this first, so that a
    refused run leaves the branches as they were. It checks every role it
    will start, so that no run is in vain because a later one is refused.

    Args:
        context: The pipeline context.
        *roles: The roles to play.

    Raises:
        backends.BackendError: If no backend can be chosen for a role, or
            it cannot serve the settings.
        run_record.RunRefusedError: If the runner would refuse a run, for
            example because the frozen files changed, or with the bot, if
            GitHub issues it no token.
    """
    for role in roles:
        backend, settings, options = _resolve(context, role)
        runner.check_start(context.root, role, backend, settings, options,
                           context.environ)
    if context.bot:
        runner.check_bot_token(context.root, context.environ)


def run_role(
        context: Context,
        role: str,
        task: str,
        review_unit: str | None = None,
        review_kind: str = attestations.CONTENT_REVIEW) -> run_record.RunRecord:
    """Runs one role headless and returns its record, whatever the outcome.

    Args:
        context: The pipeline context.
        role: The role to play.
        task: The task text.
        review_unit: For a review run, the unit under review.
        review_kind: For a review run, what it reviews: ``content``, the
            unit, or ``calibration``, a challenge's calibration alone
            (``run_record.RunOptions``).

    Returns:
        The final run record.
    """
    backend, settings, options = _resolve(context, role, task, review_unit,
                                          review_kind)
    record = runner.run(context.root,
                        role,
                        backend,
                        settings,
                        options,
                        executor=context.executor,
                        environ=context.environ,
                        on_start=lambda started: context.
                        log(f'{role}: run {started.run_id} started '
                            f'(permission: {started.permission}' +
                            (f', as {started.identity}'
                             if started.identity else '') + ')'))
    context.run_ids.append(record.run_id)
    context.session.add(record)
    context.log(f'{role}: run {record.run_id} {record.status}')
    return record


def position(repository: delivery.Repository) -> tuple[str, str] | None:
    """Returns the branch of HEAD, '' if it is detached, and its commit;
    None if git tells neither, as in a work tree that is no repository."""
    try:
        return repository.branch(), repository.git('rev-parse', 'HEAD')
    except delivery.DeliveryError:
        return None


def run_in_place(
        context: Context,
        repository: delivery.Repository,
        role: str,
        task: str,
        review_unit: str | None = None,
        review_kind: str = attestations.CONTENT_REVIEW) -> run_record.RunRecord:
    """Runs one role (``run_role``) that may not commit or switch branches.

    The pipelines that seal start their agents so (module docstring,
    "Sessions"): an agent that commits could put in HEAD what such a
    pipeline takes from it, as an entry of a record of runs. As
    ``claim_review`` does for its refuter, it compares HEAD and its branch
    before and after the run.

    Args:
        context: The pipeline context.
        repository: The work tree whose HEAD and branch must stay, also for
            a run in another work tree, which shares its branches.
        role: The role to play.
        task: The task text.
        review_unit: For a review run, the unit under review.
        review_kind: For a review run, what it reviews (``run_role``).

    Returns:
        The final run record.

    Raises:
        PipelineError: If HEAD or the branch moved (``stay_in_place``).
    """
    start = position(repository)
    record = run_role(context, role, task, review_unit, review_kind)
    stay_in_place(context, repository, start, record)
    return record


def stay_in_place(context: Context, repository: delivery.Repository,
                  start: tuple[str, str] | None,
                  record: run_record.RunRecord) -> None:
    """Refuses a run after which HEAD or the branch is not where it was
    (``run_in_place``).

    Args:
        context: The pipeline context.
        repository: The work tree.
        start: Where HEAD was when the run started (``position``).
        record: The run's record.

    Raises:
        PipelineError: If HEAD or the branch moved. The session stops for
            good (``Session.moved``): no later attempt of the command runs.
    """
    if position(repository) == start:
        return
    where = (f'{start[0] or "the detached HEAD"} at {start[1][:12]}'
             if start else 'where it was')
    context.session.moved = (
        f'HEAD moved while the {record.role} run {record.run_id} ran, and no '
        'agent of this pipeline may commit or switch branches, so it stopped. '
        f'See what the run did, go back to {where}, and run the command again '
        'there')
    raise PipelineError(context.session.moved)


def run_role_on_branch(context: Context, repository: delivery.Repository,
                       branch: str, role: str,
                       task: str) -> run_record.RunRecord:
    """Runs one role on a branch, which it creates unless HEAD is on it.

    If the agent does not start, the branch is deleted if it was created
    here, and HEAD returns to where it was, so that the pipeline can be run
    again. Once the agent has started, the branch stays.

    Args:
        context: The pipeline context.
        repository: The work tree. It must be clean if the branch is new.
        branch: The branch, from ``delivery.branch_for_agents``.
        role: The role to play.
        task: The task text.

    Returns:
        The final run record.
    """
    origin = repository.branch()
    if branch != origin:
        repository.switch_new(branch)
    started = False

    def executor(argv: Sequence[str], cwd: pathlib.Path, env: Mapping[str, str],
                 stdin: str | None) -> int:
        nonlocal started
        started = True
        try:
            return context.executor(argv, cwd, env, stdin)
        except run_record.AgentNotFoundError:
            started = False
            raise

    try:
        return run_role(dataclasses.replace(context, executor=executor), role,
                        task)
    finally:
        if not started and repository.drop_empty_branch(branch, origin):
            context.log(f'deleted {branch}, because no agent started on it')


@contextlib.contextmanager
def agent_delivery(
        context: Context,
        repository: delivery.Repository) -> Iterator[delivery.Repository]:
    """Yields the repository through which the agents' work is delivered.

    Without the bot, git and gh run as the owner. With the bot they run in a
    bot environment built for this delivery in a temporary directory, which
    is removed afterwards: the push and the pull request are the bot's
    (``delivery``, "Who pushes"), and no token is written anywhere. Use it
    only for the agents' own work, never for a seal.

    Args:
        context: The pipeline context.
        repository: The owner's work tree.

    Yields:
        The repository to push from and to open pull requests with.
    """
    if not context.bot:
        yield repository
        return
    with as_bot(context.root, context.environ, repository) as pusher:
        yield pusher


@contextlib.contextmanager
def as_bot(root: pathlib.Path, environ: Mapping[str, str],
           repository: delivery.Repository) -> Iterator[delivery.Repository]:
    """Yields the same work tree, with git and gh run as the bot.

    The bot environment is built in a temporary directory, which is removed
    afterwards, and holds no token: git's credential helper and the gh
    wrapper call this interpreter by its absolute path for a fresh one
    (``github_app``). Use it only for the agents' own work, never for a
    seal.

    Args:
        root: Repository root.
        environ: The owner's environment, with the bot directory.
        repository: The owner's work tree.

    Yields:
        The repository to run git and gh in as the bot.

    Raises:
        run_record.RunRefusedError: If the bot is not set up.
    """
    config = runner.load_bot(root, environ)
    with tempfile.TemporaryDirectory(prefix='loopgt-delivery-') as scratch:
        yield repository.with_environment(
            runner.bot_environment(root, pathlib.Path(scratch), config,
                                   environ))


def publish_agent_work(context: Context, repository: delivery.Repository,
                       level: str, branch: str, commits: list[str], title: str,
                       body: str) -> delivery.Delivered:
    """Delivers the agents' work: as the bot with ``--bot``, else as the owner.

    See ``agent_delivery`` and ``delivery.publish`` for the arguments.
    """
    with agent_delivery(context, repository) as pusher:
        return delivery.publish(pusher, level, branch, commits, title, body)


def check_later_round(context: Context, repository: delivery.Repository,
                      branch: str, level: str) -> None:
    """Refuses to continue a pull request that another identity opened.

    Runs before any agent starts, so that no work is done for a round that
    could not be delivered. Only ``pr`` delivery looks the pull request up.

    Raises:
        delivery.DeliveryError: If the branch's open pull request was opened
            by the bot and this round is delivered as the owner, or the
            other way round.
    """
    if not delivery.at_least(level, delivery.PR):
        return
    login = (runner.load_bot(context.root, context.environ).login
             if context.bot else None)
    with agent_delivery(context, repository) as pusher:
        delivery.check_author(pusher.find_pull_request(branch), login)


def require_ok(record: run_record.RunRecord) -> str:
    """Returns the run id of a completed run.

    Raises:
        PipelineError: If the run failed or was voided.
    """
    if not record.ok:
        raise PipelineError(f'{record.role} run {record.run_id} ended with '
                            f'status "{record.status}"')
    return record.run_id


def audit_results(
        root: pathlib.Path, domain: domains.Domain,
        build_runner: lean_audit.Runner) -> dict[str, lean_audit.TargetResult]:
    """Audits a domain and returns the result for each target's theorem.

    A target missing from the result, for example because the build
    failed, is not proved.

    Raises:
        PipelineError: If the frozen files changed or Lean is missing.
    """
    try:
        results = lean_audit.audit(root, domain, runner=build_runner)
    except (lean_audit.FrozenFilesChangedError,
            lean_audit.LeanNotFoundError) as error:
        raise PipelineError(f'the audit of {domain.name} did not run: '
                            f'{error}') from error
    return {result.theorem: result for result in results if result.theorem}


def proved_targets(root: pathlib.Path, domain_name: str,
                   build_runner: lean_audit.Runner) -> set[str]:
    """Returns the theorems of a domain that the audit reports as proved."""
    results = audit_results(root, domains.load(root, domain_name), build_runner)
    return {
        theorem for theorem, result in results.items()
        if result.status == lean_audit.PROVED
    }


def numbers_elsewhere(repository: delivery.Repository) -> int:
    """Returns the largest question number that another branch gives out.

    Those are ``origin/main`` and the branches of papers, local and on
    ``origin``: a paper's survey numbers its questions on its own branch,
    and two papers open at once must not give one number twice
    (``questions.update``). A register that cannot be read counts as none,
    and so does a work tree that is not a git repository.
    """
    try:
        refs = repository.git(
            'for-each-ref', '--format=%(refname)',
            f'refs/remotes/{delivery.REMOTE}/'
            f'{delivery.DEFAULT_BRANCH}', f'refs/remotes/{delivery.REMOTE}/'
            f'{delivery.PAPER_PREFIX}',
            f'refs/heads/{delivery.PAPER_PREFIX}').split()
    except delivery.DeliveryError:
        return 0
    largest = 0
    for ref in refs:
        listed = repository.git('ls-tree', '-r', '--name-only', ref, '--',
                                paths.DOMAINS_DIR).splitlines()
        for name in listed:
            if not questions.is_register(name):
                continue
            try:
                register = questions.parse(
                    repository.git('show', f'{ref}:{name}'))
            except (questions.QuestionsError, delivery.DeliveryError):
                continue
            largest = max([largest] + [
                record.get('number')
                for record in register.values()
                if isinstance(record.get('number'), int)
            ])
    return largest


def check_seal_branch(root: pathlib.Path, level: str,
                      git_runner: delivery.Runner) -> None:
    """Refuses a branch that could not take a seal, before any work.

    A seal is delivered on a ``seal/`` branch, which the pipeline makes
    when it starts on ``main``; a paper's stages are ``seal/`` branches too.
    The gate lints the agents' files strictly there (``docs/ci.md``, "Lean
    lint"); on any other branch the owner's pull request would carry them
    under the owner's rules.

    Raises:
        PipelineError: If ``level`` commits and HEAD is detached or on a
            branch other than ``main`` or ``seal/...``.
    """
    if not delivery.at_least(level, delivery.COMMIT):
        return
    branch = delivery.Repository(root, git_runner).branch()
    if branch == delivery.DEFAULT_BRANCH or branch.startswith(
            delivery.SEAL_PREFIX):
        return
    if not branch:
        why = 'a seal is committed on a branch'
    elif branch.startswith(delivery.AGENT_PREFIX):
        why = (f'a seal changes {freeze.SEAL_NAME}, which '
               f'{delivery.AGENT_PREFIX} branches may not change')
    else:
        why = ('the gate lints the agents\' files of a seal strictly only '
               f'on {delivery.SEAL_PREFIX} branches')
    raise PipelineError(
        f'cannot commit a seal on "{branch or "a detached HEAD"}": {why}. '
        f'Start from {delivery.DEFAULT_BRANCH} or from a '
        f'{delivery.SEAL_PREFIX} branch')
