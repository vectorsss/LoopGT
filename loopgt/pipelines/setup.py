"""The Setup pipeline: ``auto-setup`` models, reviews and seals a Setup.

``auto_setup`` is the autonomous counterpart of the human Setup review. It
resumes from the state of the repository instead of starting over:

*   No domain pack yet: the Modeler writes one.
*   A pack that does not load or whose checkers fail their fixtures: the
    Modeler answers that failure.
*   A pack whose files a completed Setup Reviewer run saw unchanged: with
    ``VERDICT: APPROVE`` it is sealed at once if this command started that
    run, in an earlier attempt (``own_approval``), and otherwise reviewed
    again, whoever made or committed the run; with any other verdict the
    Modeler answers that review. A run that another run started is no
    review of the pipeline (``review_records``).
*   Any other pack: it goes to the Setup Reviewer as it is. The Modeler is
    called on an existing pack only to answer a review or a failed check,
    so a calibrated Setup is never rewritten from scratch.

Every agent runs in place (``pipeline.run_in_place``): a run that commits
or switches branches stops the pipeline, for good.

Then, round by round:

1.  The Modeler revises the pack, if it has something to answer.
2.  The pack must load and its checkers must pass their fixtures.
3.  The audit runs again. A target that was proved before the first
    revision and is not any more goes to a Prover, which may change only
    proofs.
    If it is still not proved, the pipeline stops.
4.  The Setup Reviewer, in a fresh context and preferably on a different
    model (``LOOPGT_MODEL_SETUP_REVIEWER``), compares the Setup with the
    source and ends its review with a verdict.
5.  On ``APPROVE``, ``seal.seal`` runs its own checks and seals the Setup.
    On anything else, the objections go back to the Modeler.

A seal raises the review level of the Setup, and with it that of results in
the domain. After the seal the pipeline regenerates the index of the
results, ``results/README.md``, if it differs from what the records
generate, as it does when the seal changes a row (``ledger``), and commits
it with the seal.

After each round the pipeline adds the round's runs to the pack's record of
runs, ``domains/<d>/runs.json`` (``unit_runs``), which the revision commit
holds with the runs of the command alone, in all its attempts, besides
HEAD's (``pipeline.keep_own_runs``).

No human takes part, so the result is a Setup at review level ``agent``.
A human can later raise it to ``human`` by reviewing and freezing it
(``docs/review_modes.md``).

If the round limit is reached first, the outcome carries every review of
the Setup that ``runs/`` holds, so that the command line can print the
stall report of ``stall``: the required changes of each round, by kind.
"""

from collections.abc import Mapping
import dataclasses
import pathlib
import shutil

from loopgt.core import attestations
from loopgt.core import certificates
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import stall
from loopgt.records import ledger
from loopgt.records import unit_runs

MODELER_ROLE = 'modeler'
DEFAULT_MAX_ROUNDS = 3

_AUTONOMOUS_NOTE = (
    'Review mode: autonomous. No human will compare this Setup with the '
    'source before it is sealed. An independent Setup Reviewer and automatic '
    'checks will. The manifest must contain at least one target of kind '
    '"nonempty" (the standing assumptions are satisfiable) and at least one '
    'of kind "calibration" ({calibration}).')
# What a calibration target proves: for a paper, and for a statement, which
# has no theorems of its own.
_FROM_SOURCE = 'a known result from the source'
_FROM_STATEMENT = ('a known fact about these definitions, from the '
                   'literature, or the value of a small instance')
# What the Modeler and the Setup Reviewer are told when the source is a
# statement (``loopgt.records.statement``) and not a paper.
STATEMENT_NOTE = (
    'The source is not a paper: it is a question as its owner states it, '
    'with a report on its literature. Model the definitions that the '
    "question needs, and no more. The owner's definitions hold: where the "
    'report says that the literature defines a term otherwise, follow the '
    'statement, and name the difference in the checklist for the human '
    'review. The bounds and the theorems of the report are the '
    "literature's, not the statement's: use them for calibration targets, "
    'never as definitions.')
_LEAN_ROOT_FILE = f'{paths.LEAN_DIR}/LoopGT.lean'

# Where the Setup pipeline goes next.
_MODEL = 'model'
_REVIEW = 'review'
_SEAL = 'seal'


@dataclasses.dataclass(frozen=True)
class SetupOptions:
    """Options of the unattended Setup pipeline.

    Attributes:
        max_rounds: How many rounds to try. A round ends with a review or
            with a check that sends the pack back to the Modeler.
        permission: Permission level of every agent, or None for the
            environment's level and then ``DEFAULT_PERMISSION``.
        skip_build: Seal without requiring the Lean module to build, and
            skip the audit that protects proofs from a revision.
        allow_unlocked: Start runs even if ``freeze.check`` reports
            problems.
        deliver: One of ``delivery.LEVELS``. From ``commit`` on, a sealed
            Setup is committed as two commits, the revision and the seal,
            on a ``seal/`` branch if HEAD is on ``main``; any other branch
            but a ``seal/`` one is refused (``pipeline.check_seal_branch``).
        checkers: Ask the Modeler for certificate checkers and fixtures.
            Without it the Modeler writes none
            (``agents/prompts/modeler.md``).
        bot: The agents act on GitHub as the bot (``run_record.RunOptions``).
        statement: The source is a statement of a question and the report on
            its literature (``literature.source``), not a paper: the Modeler
            and the Setup Reviewer are told so (``STATEMENT_NOTE``).
    """
    max_rounds: int = DEFAULT_MAX_ROUNDS
    permission: str | None = None
    skip_build: bool = False
    allow_unlocked: bool = False
    deliver: str = delivery.NONE
    checkers: bool = False
    bot: bool = False
    statement: bool = False


@dataclasses.dataclass(frozen=True)
class SetupOutcome:
    """Result of the unattended Setup pipeline.

    Attributes:
        sealed: Whether the Setup was sealed.
        rounds: Number of rounds that were started.
        run_ids: The runs, in order.
        entry: The ``sealed.lock`` entry, or None.
        last_objection: Why the last round did not end in a seal, or ''.
        resumed_from: Where the pipeline started: ``model`` (a new pack
            or a review to answer), ``review`` or ``seal``.
        delivered: What delivery did.
        review_rounds: If the round limit was reached, every review of the
            Setup that ``runs/`` holds, oldest first; otherwise empty.
    """
    sealed: bool
    rounds: int
    run_ids: tuple[str, ...]
    entry: dict | None = None
    last_objection: str = ''
    resumed_from: str = _MODEL
    delivered: delivery.Delivered = delivery.Delivered()
    review_rounds: stall.Rounds = ()


def _modeler_task(domain: str, source: str, objection: str,
                  options: SetupOptions) -> str:
    parts = [
        f'Domain: {domain}', f'Source: {source}',
        _AUTONOMOUS_NOTE.format(
            calibration=_FROM_STATEMENT if options.statement else _FROM_SOURCE)
    ]
    if options.statement:
        parts.append(STATEMENT_NOTE)
    if options.checkers:
        parts.append('This task asks for certificate checkers: write '
                     f'domains/{domain}/checkers.py and its fixtures.')
    else:
        parts.append('This task does not ask for certificate checkers: do not '
                     'add checkers.py or fixtures to a pack that has none.')
    if objection:
        parts.append(
            'This is a revision round. Resolve the following, and say in '
            'your report how. Change a Lean file or domain.json only where '
            'the objection requires it, and run selftest before reporting:\n' +
            objection)
    parts.append(f'Do not commit. {pipeline.UNATTENDED}')
    return '\n\n'.join(parts)


def _review_objection(unit: seal.Unit) -> str:
    return ('The Setup Reviewer did not approve. Resolve every item under '
            f'"Required changes" in {seal.review_file(unit)}. Items under '
            '"Suggestions" are optional.')


def _precheck(root: pathlib.Path, domain: str) -> str:
    """Runs the non-LLM checks that need no review. Returns an objection."""
    try:
        problems = certificates.selftest(root, domains.load(root, domain))
    except domains.DomainError as error:
        return f'The domain pack does not load: {error}'
    if problems:
        return 'The checker self-test failed:\n' + '\n'.join(problems)
    return ''


def _is_review(record: Mapping, unit: seal.Unit, review_kind: str) -> bool:
    """Whether a run's record is a completed review run of a unit, of a
    kind, that no other run started."""
    return (record.get('role') == unit.reviewer_role and
            record.get('status') == run_record.COMPLETED and
            record.get('reviewed_unit') == unit.name and
            not record.get('parent_run') and
            (record.get('review_kind') or
             attestations.CONTENT_REVIEW) == review_kind)


def review_records(
        root: pathlib.Path,
        unit: seal.Unit,
        review_kind: str = attestations.CONTENT_REVIEW) -> list[dict]:
    """Returns the records of a unit's completed review runs, oldest first.

    A run that another run started, a nested run, is not one: only a
    pipeline's own review, or a person's, seals or records anything.

    Args:
        root: Repository root.
        unit: The unit.
        review_kind: What the runs reviewed: ``content``, the unit itself,
            or ``calibration``, a challenge's calibration alone. A run made
            before runs recorded it reviewed the content.
    """
    records = []
    for path in sorted(
        (root / paths.RUNS_DIR).glob(f'*/{run_record.RECORD_NAME}')):
        record = pipeline.read_json(path)
        if _is_review(record, unit, review_kind):
            records.append(record)
    return records


def own_approval(context: pipeline.Context,
                 unit: seal.Unit,
                 review_kind: str = attestations.CONTENT_REVIEW,
                 review_file: str | None = None) -> str | None:
    """Returns the review run that a pipeline that resumes seals a unit on,
    or None to review again.

    It is the last review run of the unit, of that kind, that the command
    started itself, in an earlier attempt (``pipeline.Session``), and only
    while it holds: its record in ``runs/`` says what it said when the run
    ended, it saw the files as they are (``reviewed_as_is``), and the review
    file is the one it left, which approves. A run that the command did not
    start backs nothing, whoever made or committed it: ``runs/`` holds what
    an agent wrote as well, and so can HEAD.

    Args:
        context: The pipeline context, with the command's session.
        unit: The unit under review.
        review_kind: What the run reviewed.
        review_file: The review file, from the root; by default the unit's
            own (``seal.review_file``).
    """
    root = context.root
    review_file = review_file or seal.review_file(unit)
    own = [
        record for record in context.session.records.values()
        if _is_review(record, unit, review_kind)
    ]
    if not own:
        return None
    kept = own[-1]
    found = pipeline.read_record(root, str(kept['run_id']))
    if (any(found.get(key) != kept.get(key) for key in pipeline.REVIEWED) or
            not reviewed_as_is(root, unit, kept, review_kind) or
            kept.get('review_sha256') != freeze.current_digest(
                root, review_file) or
            seal.verdict(root / review_file) != seal.APPROVE):
        return None
    return str(kept['run_id'])


def last_review_run(root: pathlib.Path, unit: seal.Unit) -> dict | None:
    """Returns the record of the latest completed review run of a unit's
    content."""
    latest = None
    for record in review_records(root, unit):
        latest = record
    return latest


def reviewed_as_is(root: pathlib.Path,
                   unit: seal.Unit,
                   record: dict,
                   review_kind: str = attestations.CONTENT_REVIEW) -> bool:
    """Whether a review run saw the files that it reviews as they are now.

    The run recorded, when it started, the files and what they import
    (``seal.review_scope``); ``seal`` compares the same. A run made before
    runs recorded what they import saw nothing that a seal can use.

    Args:
        root: Repository root.
        unit: The unit under review.
        record: The run's record.
        review_kind: What the run reviewed.
    """
    try:
        files, found = seal.review_scope(root, unit, review_kind)
    except (seal.SealError, domains.DomainError):
        return False
    return (record.get('reviewed_files') == files and
            record.get('reviewed_imports') == found)


def review_rounds(
        root: pathlib.Path,
        unit: seal.Unit,
        review_file: str | None = None,
        review_kind: str = attestations.CONTENT_REVIEW) -> stall.Rounds:
    """Returns every review of a unit that ``runs/`` holds, oldest first.

    Runs are ordered by their ids, which start with the start time to the
    second. The pipeline keeps a copy of each review in the review run's
    directory, under the name of the review file. A completed review run
    without that copy, for example one started by hand, gives a round with
    no verdict and no changes.

    Args:
        root: Repository root.
        unit: The unit.
        review_file: The review file that the runs wrote, from the root; by
            default the unit's own (``seal.review_file``). The review of a
            challenge's calibration is another file
            (``challenges.calibration_review_file``).
        review_kind: What the runs reviewed (``review_records``).

    Returns:
        One round per completed review run of the unit of that kind.
    """
    name = pathlib.PurePosixPath(review_file or seal.review_file(unit)).name
    rounds = []
    for record in review_records(root, unit, review_kind):
        run_id = str(record.get('run_id'))
        copy = root / paths.RUNS_DIR / run_id / name
        text = copy.read_text(encoding='utf-8') if copy.is_file() else None
        rounds.append(stall.read_round(run_id, text))
    return tuple(rounds)


@dataclasses.dataclass(frozen=True)
class _Setup:
    """The fixed inputs of one Setup pipeline invocation."""
    context: pipeline.Context
    unit: seal.Unit
    source: str
    options: SetupOptions
    build_runner: lean_audit.Runner
    git_runner: delivery.Runner

    def run(self,
            role: str,
            task: str,
            review_unit: str | None = None) -> run_record.RunRecord:
        """Runs a role in place (``pipeline.run_in_place``)."""
        return pipeline.run_in_place(
            self.context, delivery.Repository(self.context.root,
                                              self.git_runner), role, task,
            review_unit)


def _repair(setup: _Setup, before: set[str]) -> None:
    """Sends targets that a revision broke to a Prover.

    Args:
        setup: The pipeline inputs.
        before: The theorems proved before the revision.

    Raises:
        PipelineError: If the Prover fails, changes the Setup, or leaves a
            target unproved.
    """
    root, name = setup.context.root, setup.unit.domain
    lost = sorted(before -
                  pipeline.proved_targets(root, name, setup.build_runner))
    if not lost:
        return
    lean_dir = domains.load(root, name).lean_dir
    setup.context.log(f'proofs broken by the revision: {", ".join(lost)}')
    files = seal.hashes(root, setup.unit)
    pipeline.require_ok(
        setup.run(
            pipeline.PROVER_ROLE,
            f'The Setup of {name} was revised after a review; see `git diff`. '
            'These targets were proved before the revision and are not any '
            f'more: {", ".join(lost)}. Repair their proofs in '
            f'{lean_dir}/Proofs.lean and {lean_dir}/Lemmas/ until '
            f'`python -m loopgt audit {name}` reports them as '
            'proved. Do not change Setup.lean, Statements.lean or anything '
            f'under domains/. Do not commit. {pipeline.UNATTENDED}'))
    if seal.hashes(root, setup.unit) != files:
        raise pipeline.PipelineError(
            f'the Prover changed files of the Setup unit {name}; nothing was '
            'sealed')
    still = sorted(
        set(lost) - pipeline.proved_targets(root, name, setup.build_runner))
    if still:
        raise pipeline.PipelineError('still not proved after the repair: ' +
                                     ', '.join(still) + '; nothing was sealed')


def _review(setup: _Setup) -> str:
    """Runs the Setup Reviewer and keeps a copy of its review."""
    root = setup.context.root
    review_path = root / seal.review_file(setup.unit)
    # A stale verdict must not survive a review that writes nothing.
    review_path.unlink(missing_ok=True)
    parts = [f'Source: {setup.source}']
    if setup.options.statement:
        parts.append(STATEMENT_NOTE)
    run_id = pipeline.require_ok(
        setup.run(seal.SETUP_REVIEWER_ROLE,
                  '\n\n'.join(parts + [pipeline.UNATTENDED]), setup.unit.name))
    if review_path.is_file():
        shutil.copyfile(review_path,
                        root / paths.RUNS_DIR / run_id / review_path.name)
    return run_id


def _deliver(setup: _Setup, existed: bool, rounds: int) -> delivery.Delivered:
    """Commits the revision and the seal, then pushes as requested.

    Always as the owner, even when the agents acted as the bot: the seal
    changes a protected path.
    """
    level = setup.options.deliver
    if level == delivery.NONE:
        return delivery.Delivered()
    root, name = setup.context.root, setup.unit.domain
    repository = delivery.Repository(root, setup.git_runner)
    branch = repository.branch()
    if branch == delivery.DEFAULT_BRANCH:
        branch = (f'{delivery.SEAL_PREFIX}{delivery.slug(name)}-'
                  f'{delivery.stamp()}')
        repository.switch_new(branch)
    lean_dir = domains.load(root, name).lean_dir
    review = seal.review_file(setup.unit)
    verb = 'Revise' if existed else 'Write'
    pipeline.keep_own_runs(root, repository, f'{paths.DOMAINS_DIR}/{name}',
                           setup.context.session.run_ids, setup.context.log)
    commits = [
        commit for commit in (
            repository.commit(
                f'{verb} the {name} Setup as the agent review requires.', [
                    f'{paths.DOMAINS_DIR}/{name}', lean_dir, f'{lean_dir}.lean',
                    _LEAN_ROOT_FILE
                ],
                exclude=[review]),
            repository.commit(f'Seal the {name} Setup after the agent review.',
                              [review, freeze.SEAL_NAME, ledger.INDEX_PATH]),
        ) if commit
    ]
    body = (f'Sealed by `auto-setup` after {rounds} round(s). Review level: '
            f'`{seal.AGENT}`; no human has compared the Setup with its '
            f'source.\n\nRuns: {", ".join(setup.context.run_ids) or "none"}.')
    return delivery.publish(repository, level, branch, commits,
                            f'Seal the {name} Setup after the agent review',
                            body)


def _record_runs(setup: _Setup, round_number: int) -> None:
    """Adds the runs of a round, and those they started, to the pack's record.

    The record is committed with the revision (``unit_runs``).
    """
    root, domain = setup.context.root, setup.unit.domain
    if not _has_pack(root, domain):
        return
    try:
        unit_runs.record_runs(root, f'{paths.DOMAINS_DIR}/{domain}',
                              [(run_id, round_number)
                               for run_id in unit_runs.with_descendants(
                                   root, setup.context.run_ids)])
    except unit_runs.RunsError as error:
        setup.context.log(f'{domain}: {unit_runs.FILE_NAME} not updated: '
                          f'{error}')


@dataclasses.dataclass
class _State:
    """Where the Setup pipeline stands between rounds.

    Attributes:
        step: What comes next: ``model``, ``review`` or ``seal``.
        objection: What the Modeler must answer next, or ''.
        review_run: The approving review run, once there is one.
        entry: The ``sealed.lock`` entry, once sealed.
        proved: The targets proved before the first revision of this
            invocation, or None until then. It stays fixed, so that a proof
            broken in a round that failed a check is still repaired later.
    """
    step: str
    objection: str = ''
    review_run: str | None = None
    entry: dict | None = None
    proved: set[str] | None = None


def _has_pack(root: pathlib.Path, domain: str) -> bool:
    return (root / paths.DOMAINS_DIR / domain / domains.MANIFEST_NAME).is_file()


def _start(setup: _Setup) -> _State:
    """Decides where an existing pack starts.

    Raises:
        PipelineError: If the Setup is not a draft any more.
    """
    root, unit = setup.context.root, setup.unit
    current = seal.level(root, unit.name)
    if current != seal.DRAFT:
        raise pipeline.PipelineError(f'{unit.name} is already at review level '
                                     f'"{current}"')
    objection = _precheck(root, unit.domain)
    if objection:
        return _State(_MODEL, objection=objection)
    approved = own_approval(setup.context, unit)
    if approved is not None:
        return _State(_SEAL, review_run=approved)
    record = last_review_run(root, unit)
    if record is None or not reviewed_as_is(root, unit, record):
        return _State(_REVIEW)
    found = seal.verdict(root / seal.review_file(unit))
    if found == seal.APPROVE:
        setup.context.log(f'{unit.name}: review run {record["run_id"]} '
                          'approves, but this command did not start it: '
                          'review again')
        return _State(_REVIEW)
    if found is not None:
        return _State(_MODEL, objection=_review_objection(unit))
    return _State(_REVIEW)


def _baseline(setup: _Setup) -> set[str]:
    """Returns the targets proved now, before the Modeler revises the pack.

    A pack that does not exist or does not load has nothing proved, and
    ``skip_build`` skips the audit altogether.
    """
    root, domain = setup.context.root, setup.unit.domain
    if setup.options.skip_build or not _has_pack(root, domain):
        return set()
    try:
        return pipeline.proved_targets(root, domain, setup.build_runner)
    except domains.DomainError:
        return set()


def _round(setup: _Setup, state: _State) -> None:
    """Runs one round from ``state.step`` and updates ``state``."""
    root, domain = setup.context.root, setup.unit.domain
    if state.step == _MODEL:
        if state.proved is None:
            state.proved = _baseline(setup)
        pipeline.require_ok(
            setup.run(
                MODELER_ROLE,
                _modeler_task(domain, setup.source, state.objection,
                              setup.options)))
        state.objection = _precheck(root, domain)
        if state.objection:
            return
        if state.proved:
            _repair(setup, state.proved)
        state.step = _REVIEW
    if state.step == _REVIEW:
        state.objection = _precheck(root, domain)
        if state.objection:
            state.step = _MODEL
            return
        state.review_run = _review(setup)
        if seal.verdict(root / seal.review_file(setup.unit)) != seal.APPROVE:
            state.step = _MODEL
            state.objection = _review_objection(setup.unit)
            return
    try:
        state.entry = seal.seal(root,
                                domain,
                                state.review_run,
                                skip_build=setup.options.skip_build,
                                runner=setup.build_runner)
    except seal.SealError as error:
        state.step = _MODEL
        state.objection = f'Sealing was refused: {error}'


def auto_setup(root: pathlib.Path,
               domain: str,
               source: str,
               options: SetupOptions = SetupOptions(),
               environ: Mapping[str, str] | None = None,
               executor: runner.Executor = runner.run_subprocess,
               build_runner: lean_audit.Runner = lean_audit.run_subprocess,
               git_runner: delivery.Runner = delivery.run_subprocess,
               log: pipeline.Log = pipeline.log_to_stderr,
               session: pipeline.Session | None = None) -> SetupOutcome:
    """Reviews, revises and seals a Setup without a human.

    Args:
        root: Repository root.
        domain: Name of the domain pack to create or continue.
        source: What to formalise: a path to a paper or notes, or a short
            description. It is passed to the agents verbatim.
        options: Round limit, run flags and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        build_runner: Replaces Lean in tests: the audit and the build that
            ``seal`` requires.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.
        session: The session of the command, which every attempt of it
            shares (``pipeline.Session``); a new one if None.

    Returns:
        The outcome. ``sealed`` is False if the round limit was reached;
        the Setup is then left as a draft with the last review in place,
        and ``review_rounds`` holds its reviews for the stall report.

    Raises:
        PipelineError: If an agent run fails, changes protected files,
            commits or switches branches, a broken proof cannot be
            repaired, the Setup is not a draft, or the branch cannot take
            the requested delivery.
        backends.BackendError: If no backend can be chosen for a role.
        delivery.DeliveryError: If a git or gh command fails.
    """
    pipeline.require_idle(root)
    pipeline.check_seal_branch(root, options.deliver, git_runner)
    setup = _Setup(
        pipeline.make_context(root,
                              options.permission,
                              options.allow_unlocked,
                              environ,
                              executor,
                              log,
                              bot=options.bot,
                              roles=(MODELER_ROLE, seal.SETUP_REVIEWER_ROLE,
                                     pipeline.PROVER_ROLE),
                              session=session), seal.parse_unit(domain), source,
        options, build_runner, git_runner)
    existed = _has_pack(root, domain)
    state = _start(setup) if existed else _State(_MODEL)
    resumed_from = state.step
    log(f'{domain}: starting with {state.step}')
    for round_number in range(1, options.max_rounds + 1):
        log(f'{domain}: round {round_number} of {options.max_rounds}')
        try:
            _round(setup, state)
        finally:
            _record_runs(setup, round_number)
        if state.entry is not None:
            log(f'{domain}: sealed on review run {state.review_run}')
            if ledger.update_index(root):
                log(f'regenerated {ledger.INDEX_PATH}')
            return SetupOutcome(sealed=True,
                                rounds=round_number,
                                run_ids=tuple(setup.context.run_ids),
                                entry=state.entry,
                                resumed_from=resumed_from,
                                delivered=_deliver(setup, existed,
                                                   round_number))
    return SetupOutcome(sealed=False,
                        rounds=options.max_rounds,
                        run_ids=tuple(setup.context.run_ids),
                        last_objection=state.objection,
                        resumed_from=resumed_from,
                        review_rounds=review_rounds(root, setup.unit))
