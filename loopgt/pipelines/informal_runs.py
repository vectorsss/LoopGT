"""Running the checks of an informal proof, each in a work tree of its own.

``informal_checks`` says what each check of a draft is. This module runs
one (``run``, and ``run_round`` for the drafts of a round together):

1.  A fresh work tree of the draft's commit is made to hold, of the result,
    only what the check may see (``informal_checks.visible``): the reports
    of the checks before it are written there if it reads them, the proof
    is cut down to its part before the lemmas for a check of the statement,
    and everything else of the result is removed. The refuter's work tree
    does not hold the challenge's files either (``misreadings.hidden``),
    and its ``sealed.lock`` does not protect them there
    (``pipeline.drop_seal``).
2.  The check's role runs there, on the second Reviewer's model for a check
    that asks for it (``second_environ``).
3.  The report counts only if the run completed, committed nothing and
    changed nothing but its report. The numerical test may also add
    certificates to the result, and a review may add its other review
    files.
4.  The closing lines of the report are read (``informal_checks.read``),
    and the report is kept with the draft (``Draft.reports``), for the
    checks after it and for the delivery.

Nothing is written to the repository's own work tree but the files of the
runs, in ``runs/``.

A check that does not come about is no failure of the draft. Its finding is
``UNREAD`` with the reason, its report is not kept, and whoever schedules
the checks decides whether to run it again.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import fractions
import json
import pathlib

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import misreadings
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import second_review
from loopgt.records import informal
from loopgt.records import ledger

# The files of a result that a numerical test does not add as certificates.
_NOT_CERTIFICATES = (ledger.RECORD_NAME, 'sources.json', 'runs.json')
_LITERATURE_NAME = 'review_literature.md'


@dataclasses.dataclass
class Draft:
    """A draft of an informal result, and what its checks said so far.

    Attributes:
        result: Its id.
        commit: The commit that holds it, the prover's.
        domain: The domain of its challenge.
        question: The question of its challenge.
        side: The side that it proves.
        value: The value of a side of a bound; None for a conjecture.
        lemmas: The number of its lemmas.
        reports: What its checks wrote, by file name in the result's
            directory: their reports, the certificates of the numerical
            test and the notes of the review of record.
        findings: What each check that ran said, in order; those that did
            not come about included.
        runs: The runs of its checks, in order.
        run_of: The last run of each check, by the check's name.
    """
    result: str
    commit: str
    domain: str
    question: str
    side: str
    value: fractions.Fraction | None
    lemmas: int
    reports: dict[str, str] = dataclasses.field(default_factory=dict)
    findings: list[informal_checks.Finding] = dataclasses.field(
        default_factory=list)
    runs: list[str] = dataclasses.field(default_factory=list)
    run_of: dict[str, str] = dataclasses.field(default_factory=dict)


def load(repository: delivery.Repository, commit: str, result: str) -> Draft:
    """Reads a draft as a commit holds it.

    Raises:
        PipelineError: If the commit has no such result, or its record does
            not name a challenge under ``informal_of``.
    """
    folder = f'{paths.RESULTS_DIR}/{result}'
    try:
        record = json.loads(
            repository.git('show', f'{commit}:{folder}/{ledger.RECORD_NAME}'))
        proof = repository.git('show',
                               f'{commit}:{folder}/{informal.PROOF_NAME}')
        named = record[informal.KEY]
        unit = seal.parse_unit(named['challenge'])
        value = (None if named['value'] is None else fractions.Fraction(
            named['value']))
        side = str(named['side'])
    except (delivery.DeliveryError, ValueError, KeyError, TypeError,
            ZeroDivisionError, seal.SealError) as error:
        raise pipeline.PipelineError(
            f'{commit[:12]} holds no informal result "{result}" with its '
            f'record and its {informal.PROOF_NAME}: {error}') from error
    return Draft(result, commit, unit.domain, unit.question or '', side, value,
                 informal.lemma_count(proof))


def output(root: pathlib.Path, run_id: str) -> str:
    """Returns the last message of a run whose files the root's ``runs/``
    holds, or '' if there is none."""
    try:
        return (root / paths.RUNS_DIR / run_id /
                run_record.OUTPUT_NAME).read_text(encoding='utf-8',
                                                  errors='replace')
    except OSError:
        return ''


def second_environ(environ: Mapping[str, str]) -> dict[str, str]:
    """Returns the environment of a check that the second Reviewer's model
    runs, so that two readings of one proof do not share a model.

    Raises:
        PipelineError: If no backend is set for the second Reviewer, or it
            would run on the Reviewer's model.
        backends.BackendError: If the settings are not valid.
    """
    prefix, suffix = backends.ENV_PREFIX, second_review.SUFFIX
    if not environ.get(f'{prefix}BACKEND{suffix}', '').strip():
        raise pipeline.PipelineError(
            'an informal proof is read by two models, and nothing says which '
            f'the second is: set {prefix}BACKEND{suffix}, for example to '
            f'codex, and if needed {prefix}MODEL{suffix} and '
            f'{prefix}EFFORT{suffix} (docs/review_modes.md, "Informal '
            'results")')
    found = second_review.environ_for(environ)
    role = claim_review.REVIEWER_ROLE
    first = backends.settings_from_environ(environ, role)
    second = backends.settings_from_environ(found, role)
    if (first.backend, first.model) == (second.backend, second.model):
        raise pipeline.PipelineError(
            f'the second reading would run on {second.backend} with the '
            f'model {second.model or "the agent chooses"}, as the first: set '
            f'{prefix}BACKEND{suffix} or {prefix}MODEL{suffix} to another '
            'model')
    return found


def _prepare(tree: pathlib.Path, check: informal_checks.Check,
             drafts: Sequence[Draft]) -> None:
    """Makes a work tree hold what a check may see of each draft."""
    for draft in drafts:
        folder = tree / paths.RESULTS_DIR / draft.result
        for name, text in draft.reports.items():
            (folder / name).parent.mkdir(parents=True, exist_ok=True)
            (folder / name).write_text(text, encoding='utf-8')
        names = sorted(
            path.relative_to(folder).as_posix()
            for path in folder.rglob('*')
            if path.is_file())
        seen = set(informal_checks.visible(check, names))
        for name in names:
            path = folder / name
            if name not in seen:
                path.unlink()
            elif name == informal.PROOF_NAME:
                text = path.read_text(encoding='utf-8')
                if informal_checks.material(check, name, text) != text:
                    path.write_text(informal_checks.material(check, name, text),
                                    encoding='utf-8')
    if check.name == informal_checks.REFUTATION:
        unit = seal.parse_unit(f'{drafts[0].domain}@{drafts[0].question}')
        for name in misreadings.hidden(tree, unit, False):
            (tree / name).unlink()
        pipeline.drop_seal(tree, unit.name)


def _digest(path: pathlib.Path) -> str | None:
    return freeze.digest(path) if path.is_file() else None


def _may_write(check: informal_checks.Check, draft: Draft, path: str,
               before: Mapping[str, str | None]) -> bool:
    """Whether the run of a check may have changed a path."""
    folder = f'{paths.RESULTS_DIR}/{draft.result}/'
    if not path.startswith(folder):
        return False
    name = path[len(folder):]
    if name == check.writes:
        return True
    new = path not in before
    if check.name == informal_checks.NUMERIC:
        return (new and name.endswith('.json') and '/' not in name and
                name not in _NOT_CERTIFICATES)
    if check.name in (informal_checks.REVIEW, informal_checks.SECOND):
        return new and claim_review.is_review_file(draft.result, path)
    return False


def _start(context: pipeline.Context, tree: pathlib.Path,
           check: informal_checks.Check,
           text: str) -> run_record.RunRecord | str:
    """Runs the role of a check in its work tree and keeps the files of
    the run; returns why it did not start, if it did not."""
    environ = (second_environ(context.environ)
               if check.second_model else context.environ)
    try:
        record = pipeline.run_role(
            dataclasses.replace(context, root=tree, environ=environ),
            check.role, text)
    except (backends.BackendError, run_record.RunRefusedError,
            run_record.AgentNotFoundError) as error:
        return f'the run of the check "{check.name}" did not start: {error}'
    pipeline.keep_run(tree, context.root, record.run_id)
    if record.status == run_record.VOIDED:
        pipeline.require_ok(record)
    return record


def _touched(own: delivery.Repository,
             before: Mapping[str, str | None]) -> list[str]:
    """What a run changed in its work tree, which differed from its commit
    in the files of ``before`` when the run started."""
    return [
        path for path in sorted(set(own.changed_paths()) | set(before))
        if path not in before or _digest(own.root / path) != before[path]
    ]


def _refusal(tree: pathlib.Path, check: informal_checks.Check,
             drafts: Sequence[Draft], record: run_record.RunRecord,
             touched: Sequence[str], before: Mapping[str,
                                                     str | None]) -> str | None:
    """Says why a run left no report to read, or returns None."""
    said = f'the run {record.run_id} of the check "{check.name}"'
    other = [
        path for path in touched
        if not any(_may_write(check, draft, path, before) for draft in drafts)
    ]
    if other:
        return (f'{said} changed files that are not its report: '
                f'{", ".join(other)}')
    if not record.ok:
        return f'{said} ended with status "{record.status}"'
    written = f'{paths.RESULTS_DIR}/{drafts[0].result}/{check.writes}'
    if written not in touched or not (tree / written).is_file():
        return f'{said} wrote no {written}'
    return None


def _kept(tree: pathlib.Path, check: informal_checks.Check, draft: Draft,
          touched: Sequence[str]) -> dict[str, str]:
    """What a run added to a result besides its report, to keep with it:
    the certificates of the numerical test, and what the review of record
    searched."""
    folder = f'{paths.RESULTS_DIR}/{draft.result}/'
    wanted = (check.name == informal_checks.NUMERIC,
              check.name == informal_checks.REVIEW)
    return {
        path[len(folder):]: (tree / path).read_text(encoding='utf-8')
        for path in touched
        if path.startswith(folder) and path[len(folder):] != check.writes and
        (wanted[0] or (wanted[1] and path[len(folder):] == _LITERATURE_NAME))
    }


def _checked(context: pipeline.Context, repository: delivery.Repository,
             check: informal_checks.Check, drafts: Sequence[Draft],
             revision: str) -> tuple[str | None, str, dict[str, str]]:
    """Runs a check on drafts in a fresh work tree of a revision.

    Returns:
        Why no report can be read, or None; the report; and what else the
        run added to the first draft.
    """
    result = drafts[0].result
    with seal_solutions.fresh_tree(context.root, repository, revision) as tree:
        own = repository.in_tree(tree)
        head = own.git('rev-parse', 'HEAD')
        for draft in drafts:
            if draft.commit != revision:
                own.git('checkout', draft.commit, '--',
                        f'{paths.RESULTS_DIR}/{draft.result}')
        _prepare(tree, check, drafts)
        before = {path: _digest(tree / path) for path in own.changed_paths()}
        record = _start(
            context, tree, check,
            informal_checks.task(check, result,
                                 [draft.result for draft in drafts[1:]]))
        if isinstance(record, str):
            return record, '', {}
        for draft in drafts:
            draft.runs.append(record.run_id)
            draft.run_of[check.name] = record.run_id
        if own.git('rev-parse', 'HEAD') != head:
            return (f'the run {record.run_id} of the check "{check.name}" '
                    'committed in its work tree'), '', {}
        touched = _touched(own, before)
        refusal = _refusal(tree, check, drafts, record, touched, before)
        if refusal:
            return refusal, '', {}
        report = (tree / paths.RESULTS_DIR / result /
                  check.writes).read_text(encoding='utf-8')
        return None, report, _kept(tree, check, drafts[0], touched)


def run(context: pipeline.Context, repository: delivery.Repository,
        draft: Draft, check: informal_checks.Check) -> informal_checks.Finding:
    """Runs one check of a draft (module docstring).

    Args:
        context: The pipeline's context.
        repository: The repository.
        draft: The draft. Its findings and its runs grow, and its reports
            too if the report was read.
        check: The check; not the one of a round (``run_round``).

    Returns:
        What the report says, or ``UNREAD`` with the reason.

    Raises:
        PipelineError: If the run was voided, or the check asks for the
            second Reviewer's model and none is set (``second_environ``).
    """
    refusal, report, more = _checked(context, repository, check, [draft],
                                     draft.commit)
    finding = (informal_checks.Finding(check.name, informal_checks.UNREAD,
                                       refusal) if refusal else
               informal_checks.read(check, report, draft.lemmas))
    if finding.outcome != informal_checks.UNREAD:
        draft.reports[check.report] = report
        draft.reports.update(more)
    draft.findings.append(finding)
    context.log(f'{draft.result}: {check.name}: {finding.outcome}' +
                (f' ({finding.reason})' if finding.reason else ''))
    return finding


def run_round(context: pipeline.Context, repository: delivery.Repository,
              base: str,
              drafts: Sequence[Draft]) -> dict[str, informal_checks.Finding]:
    """Has the drafts of a round read together, in a work tree of the base
    that holds each of them (module docstring).

    Args:
        context: The pipeline's context.
        repository: The repository.
        base: The commit that the drafts were written on.
        drafts: Two drafts or more. Their findings and their runs grow, and
            their reports too if the report was read.

    Returns:
        What the report says of each draft, by result id.

    Raises:
        PipelineError: If the run was voided.
    """
    check = informal_checks.by_name(informal_checks.ROUND)
    refusal, report, _ = _checked(context, repository, check, drafts, base)
    if refusal:
        unread = informal_checks.Finding(check.name, informal_checks.UNREAD,
                                         refusal)
        found = {draft.result: unread for draft in drafts}
    else:
        found = informal_checks.read_round(
            report, {draft.result: draft.lemmas for draft in drafts})
    for draft in drafts:
        finding = found[draft.result]
        if finding.outcome != informal_checks.UNREAD:
            draft.reports[check.report] = report
        draft.findings.append(finding)
        context.log(f'{draft.result}: {check.name}: {finding.outcome}' +
                    (f' ({finding.reason})' if finding.reason else ''))
    return found
