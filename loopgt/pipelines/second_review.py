"""The second review of a claim graded ``SUBSTANTIVE``, by another model.

A claim graded ``SUBSTANTIVE`` becomes ``approved`` only once two Reviewers
on different models approve it with that grade (``docs/review_modes.md``,
"Second review"). ``seal_claim`` asks for the second one before the seal:

1.  The second Reviewer's settings are the variables
    ``LOOPGT_<NAME>_SECOND_REVIEWER``, for example
    ``LOOPGT_BACKEND_SECOND_REVIEWER=codex``, and nothing else: neither the
    general variables nor those of the Reviewer reach it, so that a model
    meant for the first one never runs the second. A backend is required,
    and the model must differ from that of the review run that the seal
    rests on (``unit_runs.same_model``), before the run and again in its
    record.
2.  It is a blind review at HEAD (``blind_review``): the Reviewer does not
    see the first review, nor the response to it, nor the record of runs.
3.  Its review is kept as ``results/<id>/review_second.md``
    (``ledger.SECOND_REVIEW_NAME``), and its run is added to the result's
    record of runs with its published files (``unit_runs``), whatever it
    says. It agrees if it approves with the grade ``SUBSTANTIVE``. If it
    approves with the grade ``INCREMENTAL``, ``seal_claim`` seals the claim
    at that grade; anything else leaves it unsealed (``seal_claim``).

A second review that still covers the claim is not asked for again
(``covering``): a blind review run of this machine on the claim, on
another model than the review run of the seal, whose record shows the
claim's files and imports as they are, and since whose commit nothing in
the claim's results folder and its proof changed but the record of runs and
the second review. So a seal that stopped can be made again without a run.
"""

from collections.abc import Mapping
import dataclasses
import json
import os
import pathlib
import shutil

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import review_runs
from loopgt.core import seal
from loopgt.core import units
from loopgt.launcher import backends
from loopgt.launcher import profiles
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import blind_review
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs

# The suffix of the second Reviewer's settings.
SUFFIX = '_SECOND_REVIEWER'
# The settings that choose an agent and its model (``backends``); the
# second Reviewer takes these from its own variables alone.
_AGENT_SETTINGS = ('BACKEND', 'MODEL', 'EFFORT', 'BASE_URL', 'API_KEY',
                   'PROTOCOL', 'AUTH')
_REVIEWER_SUFFIX = f'_{claim_review.REVIEWER_ROLE.upper()}'


@dataclasses.dataclass(frozen=True)
class Reviewer:
    """How the second Reviewer runs.

    Attributes:
        options: Its run flags; the commit is HEAD whatever they say.
        environ: Environment with the ``LOOPGT_*`` settings, or None for
            ``os.environ``.
        executor: Starts the agent; tests replace it.
    """
    options: blind_review.BlindReviewOptions = (
        blind_review.BlindReviewOptions())
    environ: Mapping[str, str] | None = None
    executor: runner.Executor = runner.run_subprocess


@dataclasses.dataclass(frozen=True)
class SecondReview:
    """A second review, kept with its result.

    Attributes:
        run_id: The second Reviewer's run.
        verdict: Its verdict.
        grade: Its grade.
        agrees: Whether it approves with the grade ``SUBSTANTIVE``.
        files: What it added to the repository, from the root.
        reused: Whether it is an earlier run's review (``covering``).
    """
    run_id: str
    verdict: str
    grade: str
    agrees: bool
    files: tuple[str, ...]
    reused: bool = False


def environ_for(environ: Mapping[str, str]) -> dict[str, str]:
    """Returns the environment of the second Reviewer's run.

    The Reviewer's settings, ``LOOPGT_<NAME>_REVIEWER``, are those of
    ``LOOPGT_<NAME>_SECOND_REVIEWER``, and the general ones,
    ``LOOPGT_<NAME>``, are left out, for each setting that chooses the agent
    or its model.

    Raises:
        PipelineError: If ``LOOPGT_BACKEND_SECOND_REVIEWER`` is not set.
    """
    prefix = backends.ENV_PREFIX
    if not environ.get(f'{prefix}BACKEND{SUFFIX}', '').strip():
        raise pipeline.PipelineError(
            f'a claim graded {ledger.SUBSTANTIVE} is approved only after a '
            'second review by another model, and nothing says which: set '
            f'{prefix}BACKEND{SUFFIX}, for example to codex, and if needed '
            f'{prefix}MODEL{SUFFIX} and {prefix}EFFORT{SUFFIX}, or name a '
            f'profile of {profiles.PROFILES_FILE} that sets them '
            '(docs/review_modes.md, "Second review")')
    found = {
        key: value
        for key, value in environ.items()
        if not key.endswith(SUFFIX) and not any(
            key in (f'{prefix}{name}', f'{prefix}{name}{_REVIEWER_SUFFIX}')
            for name in _AGENT_SETTINGS)
    }
    for name in _AGENT_SETTINGS:
        value = environ.get(f'{prefix}{name}{SUFFIX}', '').strip()
        if value:
            found[f'{prefix}{name}{_REVIEWER_SUFFIX}'] = value
    return found


def check_start(root: pathlib.Path,
                environ: Mapping[str, str],
                permission: str | None = None,
                allow_unlocked: bool = False) -> None:
    """Refuses, before a pipeline starts its first run, settings under which
    a claim graded ``SUBSTANTIVE`` could not have its second review, so that
    no run waits on them hours later.

    The model is checked against the Reviewer's settings, where both name
    one or neither does; ``check_settings`` checks it against the review
    run itself.

    Args:
        root: Repository root.
        environ: Environment with the ``LOOPGT_*`` settings.
        permission: Permission level from the command line, or None.
        allow_unlocked: Start runs even if ``freeze.check`` fails.

    Raises:
        PipelineError: If no backend is set for the second Reviewer
            (``environ_for``), or it is set to the Reviewer's model.
        backends.BackendError: If the settings are not valid.
        run_record.RunRefusedError: If its run would be refused.
    """
    second = environ_for(environ)
    pipeline.check_start(
        pipeline.make_context(root,
                              permission,
                              allow_unlocked,
                              second,
                              log=lambda line: None),
        claim_review.REVIEWER_ROLE)
    chosen = backends.settings_from_environ(second, claim_review.REVIEWER_ROLE)
    first = backends.settings_from_environ(environ, claim_review.REVIEWER_ROLE)
    same = (chosen.model == first.model
            if chosen.model and first.model else not chosen.model and
            not first.model and chosen.backend == first.backend)
    if same:
        raise pipeline.PipelineError(
            f'the second Reviewer is set to {chosen.backend} with the model '
            f'{chosen.model or "the agent chooses"}, as the Reviewer is, so '
            'it would give no second review: set '
            f'{backends.ENV_PREFIX}MODEL{SUFFIX} to another model')


def _read_run(root: pathlib.Path, run_id: str) -> dict:
    """Reads the record of a review run of this machine."""
    try:
        record = json.loads(
            (root / paths.RUNS_DIR / run_id /
             run_record.RECORD_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError) as error:
        raise pipeline.PipelineError(
            f'cannot read the record of review run {run_id}: {error}'
        ) from error
    if not isinstance(record, dict):
        raise pipeline.PipelineError(
            f'cannot read the record of review run {run_id}: not an object')
    return record


def check_settings(root: pathlib.Path, first_run: str,
                   environ: Mapping[str, str]) -> None:
    """Refuses settings that cannot give a second review, before any run.

    Raises:
        PipelineError: If no backend is set for the second Reviewer
            (``environ_for``), or it would run on the first review's model.
        backends.BackendError: If the settings are not valid.
    """
    settings = backends.settings_from_environ(environ_for(environ),
                                              claim_review.REVIEWER_ROLE)
    first = _read_run(root, first_run)
    if unit_runs.same_model(first, settings.backend, settings.model):
        raise pipeline.PipelineError(
            f'the second review would run on {settings.backend} with the '
            f'model {settings.model or "the agent chooses"}, and review run '
            f'{first_run} ran on {first.get("backend")} with '
            f'{unit_runs.model_of(first) or "a model it did not record"}: set '
            f'{backends.ENV_PREFIX}BACKEND{SUFFIX} or '
            f'{backends.ENV_PREFIX}MODEL{SUFFIX} to another model')


def _unchanged_since(root: pathlib.Path, repository: delivery.Repository,
                     commit: str, result_id: str, unit: seal.Unit) -> bool:
    """Whether the claim's results folder and its proof are as at ``commit``,
    but for the record of runs and the second review."""
    unit_dir = f'{paths.RESULTS_DIR}/{result_id}'
    proofs = [
        name.removesuffix('.lean')
        for name in units.unit_files(root, unit)
        if name.endswith('.lean')
    ]
    excluded = [
        f':(exclude){unit_dir}/{name}' for name in (ledger.SECOND_REVIEW_NAME,
                                                    unit_runs.FILE_NAME,
                                                    run_files.DIR_NAME)
    ]
    try:
        changed = repository.git('diff', '--name-only', commit, 'HEAD', '--',
                                 unit_dir, *proofs, *excluded)
    except delivery.DeliveryError:
        return False
    return not changed.strip()


def _covers(root: pathlib.Path, unit: seal.Unit, folder: pathlib.Path,
            first: dict, task: str) -> bool:
    """Whether the run in ``folder`` is a blind review that saw the unit's
    content as it is, on another model than ``first``, the first review."""
    review_path = folder / seal.CLAIM_REVIEW_FILE
    prompt = folder / run_record.PROMPT_NAME
    if (not review_path.is_file() or not prompt.is_file() or
            task not in prompt.read_text(encoding='utf-8', errors='replace')):
        return False
    try:
        run = _read_run(root, folder.name)
    except pipeline.PipelineError:
        return False
    return (run.get('reviewed_unit') == unit.name and
            not review_runs.content_review_problems(
                root, unit, folder.name, run, units.hashes(root, unit),
                units.imports(root, unit), freeze.digest(review_path)) and
            not unit_runs.same_model(first, str(run.get('backend')),
                                     unit_runs.model_of(run)))


def covering(root: pathlib.Path, result_id: str, first_run: str,
             git_runner: delivery.Runner) -> str | None:
    """Returns the latest second review of the claim that still covers it, or
    None (module docstring)."""
    record = json.loads((root / paths.RESULTS_DIR / result_id /
                         ledger.RECORD_NAME).read_text(encoding='utf-8'))
    unit = seal.parse_unit(f'{record.get("domain")}:{result_id}')
    first = _read_run(root, first_run)
    task = blind_review.reviewer_task(result_id).split(':', 1)[0]
    repository = delivery.Repository(root, git_runner)
    runs = root / paths.RUNS_DIR
    for folder in sorted(runs.iterdir() if runs.is_dir() else (), reverse=True):
        if folder.name == first_run or not _covers(root, unit, folder, first,
                                                   task):
            continue
        base = str(_read_run(root, folder.name).get('base_commit'))
        if _unchanged_since(root, repository, base, result_id, unit):
            return folder.name
    return None


def _new_review(root: pathlib.Path, result_id: str, first_run: str,
                reviewer: Reviewer, git_runner: delivery.Runner,
                log: pipeline.Log) -> blind_review.BlindReview:
    """Runs the second Reviewer, on another model than the first review."""
    environ = os.environ if reviewer.environ is None else reviewer.environ
    check_settings(root, first_run, environ)
    found = blind_review.blind_review(root,
                                      result_id,
                                      dataclasses.replace(reviewer.options,
                                                          commit='HEAD'),
                                      environ=environ_for(environ),
                                      executor=reviewer.executor,
                                      git_runner=git_runner,
                                      log=log)
    record = _read_run(root, found.run_id)
    if unit_runs.same_model(_read_run(root, first_run),
                            str(record.get('backend')),
                            unit_runs.model_of(record)):
        raise pipeline.PipelineError(
            f'the second review run {found.run_id} ran on the model of review '
            f'run {first_run}, so it is no second review; its files are in '
            f'{paths.RUNS_DIR}/{found.run_id}/')
    return found


def review(root: pathlib.Path,
           result_id: str,
           first_run: str,
           reviewer: Reviewer = Reviewer(),
           git_runner: delivery.Runner = delivery.run_subprocess,
           log: pipeline.Log = pipeline.log_to_stderr) -> SecondReview:
    """Has a claim reviewed again, blind, by another model, and keeps the
    review with the result (module docstring).

    Args:
        root: Repository root, at the commit that the seal will hold.
        result_id: The claim.
        first_run: The review run that the seal rests on.
        reviewer: How the second Reviewer runs.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The review.

    Raises:
        PipelineError: If the settings cannot give a second review, no review
            came about, or the run's record shows the first review's model.
        Whatever ``blind_review.blind_review`` raises.
    """
    run_id = covering(root, result_id, first_run, git_runner)
    reused = run_id is not None
    if reused:
        log(f'{result_id}: the second review {run_id} covers the claim as it '
            'is, so no second Reviewer runs')
    else:
        run_id = _new_review(root, result_id, first_run, reviewer, git_runner,
                             log).run_id
    source = root / paths.RUNS_DIR / run_id / seal.CLAIM_REVIEW_FILE
    verdict, grade = seal.verdict(source), ledger.significance(source)
    unit_dir = f'{paths.RESULTS_DIR}/{result_id}'
    files = [f'{unit_dir}/{ledger.SECOND_REVIEW_NAME}']
    shutil.copyfile(source, root / files[0])
    if unit_runs.record_runs(root, unit_dir, [(run_id, None)]):
        files += unit_runs.committed_paths(unit_dir)
    agrees = verdict == seal.APPROVE and grade == ledger.SUBSTANTIVE
    log(f'{result_id}: second review {run_id}: {grade}, {verdict}')
    return SecondReview(run_id=run_id,
                        verdict=str(verdict),
                        grade=str(grade),
                        agrees=agrees,
                        files=tuple(files),
                        reused=reused)
