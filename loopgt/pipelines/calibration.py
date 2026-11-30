"""Unattended calibration: prove the open targets that a Setup must meet.

``calibrate`` audits each domain, gives the ``nonempty`` and
``calibration`` targets that are not proved to one Prover run per domain,
in the order of the manifest, and finally writes a report. The Prover
commits each target the audit reports as proved, on an ``agent/`` branch.

The report is built from audit output and run records only, never from
what an agent said: per domain the status and axioms of every target and
the review level of the Setup, then one line per run of this invocation.
It is written to ``runs/calibration_report.md``, which is not committed.
What a reader should keep, the proof ideas, goes into
``domains/<d>/calibration.md``; the Prover writes that file.

The pipeline creates its branch when the first target turns out to be open,
after it has checked what can fail without the Prover
(``pipeline.check_start``), and deletes it again if the Prover does not
start. With every target proved it needs no backend and creates no branch.

A Prover run that committed is added, with the runs it started, to the
record of runs of its domain, ``domains/<d>/runs.json`` (``unit_runs``), in a
commit of the pipeline's after the Provers' commits.

A voided run stops everything: an agent changed protected files, so no
later run may build on its output.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import datetime
import json
import pathlib

from loopgt.core import domains
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import ledger
from loopgt.records import unit_runs

REPORT_NAME = 'calibration_report.md'
SETUP_KINDS = (domains.NONEMPTY, domains.CALIBRATION)

_RULES = (
    'Finish one before starting the next. After each one, run the audit for '
    'that target and commit only if it reports proved, with a commit message '
    'that is one subject line of at most 72 characters. If '
    'one resists, leave its sorry '
    'in place, write what you tried to notes/, and go on to the next one '
    'that does not depend on it.')


@dataclasses.dataclass(frozen=True)
class CalibrateOptions:
    """Options of the calibration pipeline.

    Attributes:
        permission: Permission level of the Provers, or None for the
            environment's level and then ``pipeline.DEFAULT_PERMISSION``.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        deliver: One of ``delivery.LEVELS``. The Provers commit in any
            case; ``push`` and ``pr`` push the branch and open its pull
            request.
        bot: The Provers act on GitHub as the bot, and delivery pushes and
            opens the pull request as the bot (``delivery``, "Who pushes").
    """
    permission: str | None = None
    allow_unlocked: bool = False
    deliver: str = delivery.NONE
    bot: bool = False


@dataclasses.dataclass(frozen=True)
class Report:
    """The calibration report.

    Attributes:
        text: The report in Markdown.
        proved: Setup targets proved, over all domains.
        total: Setup targets, over all domains.
    """
    text: str
    proved: int
    total: int


@dataclasses.dataclass(frozen=True)
class CalibrateOutcome:
    """What calibration achieved.

    Attributes:
        proved: Setup targets proved after the runs, over all domains.
        total: Setup targets, over all domains.
        run_ids: The Prover runs, in order.
        voided: Whether a run was voided, which stopped the pipeline.
        report: The report text.
        delivered: What delivery did.
    """
    proved: int
    total: int
    run_ids: tuple[str, ...]
    voided: bool
    report: str
    delivered: delivery.Delivered = delivery.Delivered()


def _short(theorem: str) -> str:
    return theorem.rsplit('.', 1)[-1]


def setup_targets(domain: domains.Domain) -> list[domains.Target]:
    """Returns the ``nonempty`` and ``calibration`` targets, in order."""
    return [target for target in domain.targets if target.kind in SETUP_KINDS]


def prover_task(domain: domains.Domain, open_targets: Sequence[str]) -> str:
    """Returns the Prover's task for the open targets of one domain."""
    return (f'Domain: {domain.name}. Prove the open targets in '
            f'{domain.lean_dir}/Proofs.lean, in this order: '
            f'{", ".join(_short(name) for name in open_targets)}. {_RULES} '
            f'Keep {paths.DOMAINS_DIR}/{domain.name}/{ledger.FINDINGS_NAME} '
            'up to date as agents/prompts/calibration.md, step 5, says, and '
            f'commit it with the proofs. {pipeline.UNATTENDED}')


def _status(results: Mapping[str, lean_audit.TargetResult],
            theorem: str) -> str:
    result = results.get(theorem)
    return result.status if result else 'not audited'


def _axioms(results: Mapping[str, lean_audit.TargetResult],
            theorem: str) -> str:
    result = results.get(theorem)
    return ', '.join(result.axioms) if result and result.axioms else 'none'


def _minutes(record: Mapping) -> str:
    try:
        span = (datetime.datetime.fromisoformat(record['finished']) -
                datetime.datetime.fromisoformat(record['started']))
    except (KeyError, TypeError, ValueError):
        return ''
    return f'{span.total_seconds() / 60:.1f}'


def render_report(root: pathlib.Path,
                  audits: Mapping[str,
                                  Mapping[str, lean_audit.TargetResult] | str],
                  run_ids: Sequence[str]) -> Report:
    """Renders the report from audit results and run records.

    Args:
        root: Repository root.
        audits: For each domain, the audit result of each theorem, or why
            the audit did not run.
        run_ids: The runs of this invocation.

    Returns:
        The report.
    """
    body = []
    proved_total = targets_total = 0
    for name, results in audits.items():
        targets = setup_targets(domains.load(root, name))
        targets_total += len(targets)
        if isinstance(results, str):
            body += [f'## {name}: not audited', '', results, '']
            continue
        proved = sum(
            _status(results, target.theorem) == lean_audit.PROVED
            for target in targets)
        proved_total += proved
        body += [
            f'## {name}: {proved} of {len(targets)} proved (review level: '
            f'{seal.level(root, name)})', '',
            '| Target | Kind | Status | Axioms |', '|---|---|---|---|'
        ]
        body += [
            f'| `{_short(target.theorem)}` | {target.kind} | '
            f'{_status(results, target.theorem)} | '
            f'{_axioms(results, target.theorem)} |' for target in targets
        ]
        body.append('')
    body += [
        '## Runs', '', '| Run | Role | Status | Minutes | Model |',
        '|---|---|---|---|---|'
    ]
    for run_id in run_ids:
        path = root / paths.RUNS_DIR / run_id / run_record.RECORD_NAME
        record = json.loads(path.read_text(encoding='utf-8'))
        body.append(f'| `{run_id}` | {record.get("role")} | '
                    f'{record.get("status")} | {_minutes(record)} | '
                    f'{record.get("model") or "default"} |')
    if not run_ids:
        body.append('| none | | | | |')
    now = datetime.datetime.now(datetime.timezone.utc)
    head = [
        '# Calibration report', '',
        f'Generated {now:%Y-%m-%d %H:%M} UTC from the audit and the run '
        'records.', '',
        f'**{proved_total} of {targets_total} targets proved.**', ''
    ]
    return Report('\n'.join(head + body) + '\n', proved_total, targets_total)


def _run_prover(context: pipeline.Context, repository: delivery.Repository,
                branch: str, task: str) -> run_record.RunRecord:
    """Runs a Prover; the first one gets the branch, if it can start.

    Raises:
        run_record.RunRefusedError, backends.BackendError: If the run could not
            start. No branch was created.
        run_record.AgentNotFoundError: If the agent did not start. The branch is
            gone if it was created for this run.
    """
    if context.run_ids:
        return pipeline.run_role(context, pipeline.PROVER_ROLE, task)
    pipeline.check_start(context, pipeline.PROVER_ROLE)
    return pipeline.run_role_on_branch(context, repository, branch,
                                       pipeline.PROVER_ROLE, task)


def _prove_open(context: pipeline.Context, repository: delivery.Repository,
                branch: str, loaded: Sequence[domains.Domain],
                build_runner: lean_audit.Runner) -> bool:
    """Starts one Prover per domain with open targets, on the branch.

    Unless a run was voided, the records of the runs that committed are
    committed last (``_record_runs``).

    Returns:
        Whether a run was voided, which stops the loop.
    """
    records = []
    for domain in loaded:
        results = pipeline.audit_results(context.root, domain, build_runner)
        open_targets = [
            target.theorem
            for target in setup_targets(domain)
            if _status(results, target.theorem) != lean_audit.PROVED
        ]
        if not open_targets:
            context.log(f'{domain.name}: every Setup target is proved')
            continue
        before = repository.git('rev-parse', 'HEAD')
        record = _run_prover(context, repository, branch,
                             prover_task(domain, open_targets))
        if record.status == run_record.VOIDED:
            context.log(
                f'{domain.name}: run {record.run_id} was voided; stopping')
            return True
        if repository.git('rev-parse', 'HEAD') != before:
            records += _record_runs(context.root, domain.name, record.run_id)
    _commit_records(context, repository, records)
    return False


def _record_runs(root: pathlib.Path, domain: str, run_id: str) -> list[str]:
    """Adds a Prover run that committed, and the runs it started, to the
    record of runs of its domain (``unit_runs``).

    Returns:
        The record, if it changed.
    """
    unit_dir = f'{paths.DOMAINS_DIR}/{domain}'
    added = unit_runs.record_runs(
        root, unit_dir,
        [(run, None) for run in unit_runs.with_descendants(root, [run_id])])
    return [f'{unit_dir}/{unit_runs.FILE_NAME}'] if added else []


def _commit_records(context: pipeline.Context, repository: delivery.Repository,
                    records: Sequence[str]) -> None:
    """Commits the records of runs, as the bot with ``--bot``."""
    if not records:
        return
    with pipeline.agent_delivery(context, repository) as committer:
        committer.commit(
            'Record the runs of the calibration\n\nThe calibration pipeline '
            'adds the Prover runs that committed to the records of runs.',
            list(dict.fromkeys(records)))


def _final_audits(
    root: pathlib.Path, loaded: Sequence[domains.Domain],
    build_runner: lean_audit.Runner
) -> dict[str, dict[str, lean_audit.TargetResult] | str]:
    """Audits every domain for the report, or says why it could not."""
    audits = {}
    for domain in loaded:
        try:
            audits[domain.name] = pipeline.audit_results(
                root, domain, build_runner)
        except pipeline.PipelineError as error:
            audits[domain.name] = str(error)
    return audits


def calibrate(root: pathlib.Path,
              names: Sequence[str] = (),
              options: CalibrateOptions = CalibrateOptions(),
              environ: Mapping[str, str] | None = None,
              executor: runner.Executor = runner.run_subprocess,
              build_runner: lean_audit.Runner = lean_audit.run_subprocess,
              git_runner: delivery.Runner = delivery.run_subprocess,
              log: pipeline.Log = pipeline.log_to_stderr) -> CalibrateOutcome:
    """Proves the open Setup targets of some domains without a human.

    Args:
        root: Repository root.
        names: The domains, in order; empty means all of them.
        options: Run flags and delivery.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome, with the report.

    Raises:
        PipelineError: If the audit cannot run.
        domains.DomainError: If a domain does not exist.
        delivery.DeliveryError: If the work tree is not clean, HEAD is on
            an unsuitable branch, the branch's pull request was opened by
            another identity than this delivery's, or a git or gh command
            fails.
        backends.BackendError: If a target is open and no backend can be
            chosen for the Prover, or it cannot serve the settings.
        run_record.RunRefusedError: If ``options.bot`` is set and the bot is
            not set up, or a target is open and the run would be refused,
            for example because the bot gets no token.
        run_record.AgentNotFoundError: If a target is open and the Prover's
            agent is not installed.
    """
    names = list(names) or domains.list_names(root)
    loaded = [domains.load(root, name) for name in names]
    pipeline.require_idle(root)
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(pipeline.PROVER_ROLE,))
    repository = delivery.Repository(root, git_runner)
    branch = delivery.branch_for_agents(
        repository, f'{delivery.AGENT_PREFIX}calibration-{delivery.stamp()}')
    pipeline.check_later_round(context, repository, branch, options.deliver)
    start = repository.git('rev-parse', 'HEAD')
    voided = _prove_open(context, repository, branch, loaded, build_runner)
    report = render_report(root, _final_audits(root, loaded, build_runner),
                           context.run_ids)
    (root / paths.RUNS_DIR).mkdir(exist_ok=True)
    (root / paths.RUNS_DIR / REPORT_NAME).write_text(report.text,
                                                     encoding='utf-8')
    return CalibrateOutcome(
        proved=report.proved,
        total=report.total,
        run_ids=tuple(context.run_ids),
        voided=voided,
        report=report.text,
        # Nothing from a voided run may leave the machine, and without a run
        # there is no branch.
        delivered=delivery.Delivered()
        if voided or not context.run_ids else pipeline.publish_agent_work(
            context, repository, options.deliver, branch,
            repository.commits_since(start),
            f'Calibrate {", ".join(names)}: {report.proved} of '
            f'{report.total} targets proved', report.text))
