"""Sealing an approved claim after its pull request was merged.

An agent pull request may not change ``sealed.lock``, and the ledger
refuses ``verified`` and ``approved`` for a draft claim. So an approved
claim reaches ``main`` with the status ``candidate``, and ``seal_claim``
runs after the merge, outside any agent run:

1.  It reads ``review_run`` from the claim's ``result.json`` and lets
    ``seal.seal`` check that run's record, the hashes of the claim's files
    and the verdict. The record lives in ``runs/`` on the machine that ran
    the review; elsewhere the claim needs a new review round. The grade in
    ``review.md`` must be the ``review_significance`` of the record.
2.  It audits the claim's theorem against the now sealed statement, and
    verifies its certificates.
3.  Only if they hold, and what the claim's statement rests on is not stale
    (``seal.result_stale``), it sets the status: ``approved`` for the grade
    ``SUBSTANTIVE``, ``verified`` for any other grade. The ledger refuses
    either status for a stale result.
4.  It regenerates the index of the results, ``results/README.md``: the
    claim's row is new on ``main`` or has a new review level and status.
5.  With delivery, it commits ``sealed.lock``, ``result.json`` and the
    index as one commit on a ``seal/`` branch, for the owner to merge.

A claim graded ``SUBSTANTIVE`` gets a second review first, blind and by
another model (``second_review``), whose file and run go into the same
commit. If it approves with the same grade, the claim is sealed as above.
If it approves with the grade ``INCREMENTAL``, the claim is sealed at the
lower grade, which both reviews grant: its status goes up to ``verified``
(``SealClaimOutcome.significance``). Otherwise, a revision or a rejection or
the grade ``KNOWN``, nothing is sealed and the commit holds the second
review alone (``docs/review_modes.md``, "Second review").
"""

import dataclasses
import json
import pathlib

from loopgt.core import certificates
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import second_review
from loopgt.records import ledger

# Statuses that seal_claim may raise, in ascending order.
_SEALED_STATUSES = ('candidate', 'verified', 'approved')


@dataclasses.dataclass(frozen=True)
class SealClaimOutcome:
    """What ``seal_claim`` did.

    Attributes:
        unit: The sealed claim unit, ``<domain>:<claim>``.
        review_run: The review run the seal rests on.
        entry: The ``sealed.lock`` entry.
        holds: Whether the audit and the certificates confirm the claim.
        reason: Why not, or ''.
        significance: The grade the claim is sealed at: the Reviewer's, or
            the lower one of an approving second review (``lower_grade``).
        status: The status of the result afterwards: ``approved`` for the
            grade ``SUBSTANTIVE``, ``verified`` for another grade, or the
            status before if the claim does not hold.
        delivered: What delivery did.
        second_review_run: The run of the second review, if there was one.
            If it does not agree, nothing is sealed and ``entry`` is empty.
    """
    unit: str
    review_run: str
    entry: dict
    holds: bool
    reason: str
    significance: str
    status: str
    delivered: delivery.Delivered = delivery.Delivered()
    second_review_run: str | None = None


def _claim_holds(root: pathlib.Path, domain: domains.Domain, unit: str,
                 record: dict, build_runner: lean_audit.Runner) -> str:
    """Audits and verifies a claim. Returns why it does not hold, or ''.

    The audit is of the theorem that the claim names. A record names the
    same one (``ledger.theorem_problem``, which ``seal_claim`` asks before
    it seals); only a result without such a claim is audited by the name in
    its record. The trust level changes nothing in this: a claim that its
    certificates alone decide names a ``certificate`` and no theorem in its
    own file, and is then no audit target (``loopgt.core.domains``).

    Args:
        root: Repository root.
        domain: The claim's domain.
        unit: The claim's unit, ``<domain>:<claim>``.
        record: The claim's record.
        build_runner: Replaces Lean in tests.
    """
    if record.get('trust_level') not in ('L1', 'L3', 'L4'):
        return (f'trust level {record.get("trust_level")} is not checked '
                'here')
    theorems = [
        target.theorem for target in domain.targets if target.unit == unit
    ]
    if not theorems and record.get('lean_theorem'):
        theorems = [record['lean_theorem']]
    for theorem in theorems:
        try:
            results = lean_audit.audit(root,
                                       domain,
                                       only=theorem,
                                       runner=build_runner)
        except (lean_audit.FrozenFilesChangedError,
                lean_audit.LeanNotFoundError) as error:
            return f'the audit did not run: {error}'
        if not lean_audit.all_proved(results):
            found = ', '.join(result.status for result in results) or 'none'
            return f'the audit of {theorem} reports: {found}'
    for name in record.get('certificates') or []:
        verdict = certificates.verify_file(root, root / name)
        if not verdict.valid:
            return f'certificate {name} does not verify'
    return ''


def _stale(root: pathlib.Path, domain: str, result_id: str) -> str:
    """Says why what a claim's statement rests on is stale, or ''."""
    reasons = seal.result_stale(root, domain, result_id)
    if not reasons:
        return ''
    return ('its specification is stale, so its status stays: ' +
            '; '.join(reasons))


def _approved_grade(root: pathlib.Path, result_id: str, record: dict) -> str:
    """Checks the verdict and returns the grade of an approved claim.

    Raises:
        PipelineError: If ``review.md`` or ``result.json`` does not approve,
            or they do not state the same grade.
    """
    review_file = root / paths.RESULTS_DIR / result_id / seal.CLAIM_REVIEW_FILE
    if (record.get('review_verdict') != seal.APPROVE or
            seal.verdict(review_file) != seal.APPROVE):
        raise pipeline.PipelineError(
            f'{result_id} is not approved: review_verdict is '
            f'{record.get("review_verdict")} and review.md says '
            f'{seal.verdict(review_file)}')
    grade = ledger.significance(review_file)
    if grade not in ledger.GRADES or record.get('review_significance') != grade:
        raise pipeline.PipelineError(
            f'{result_id}: review_significance is '
            f'{record.get("review_significance")} and review.md grades '
            f'{grade}. A review without a SIGNIFICANCE line was written under '
            'an earlier rubric: ask for a new review first (auto-research '
            '--re-review, docs/review_modes.md)')
    return grade


def _check_theorem(root: pathlib.Path, result_id: str, record: dict) -> None:
    """Checks that a record names the theorem of its claim, if it names one.

    Raises:
        PipelineError: If it names another one. A seal would then cover a
            review of a record that the audit does not bear out.
    """
    problem = ledger.theorem_problem(root, record.get('domain'), result_id,
                                     record.get('lean_theorem'))
    if problem:
        raise pipeline.PipelineError(
            f'{result_id}: {problem}. Correct result.json before the seal: '
            'the audit is of the theorem that the claim names')


def _raise_status(record: dict, grade: str) -> bool:
    """Sets the status a sealed claim that holds earns by its grade.

    ``approved`` for ``SUBSTANTIVE``, ``verified`` otherwise. A status only
    moves up; one that is already further stays.

    Returns:
        Whether the status changed.
    """
    target = 'approved' if grade == ledger.SUBSTANTIVE else 'verified'
    status = record.get('status')
    if (status not in _SEALED_STATUSES or
            _SEALED_STATUSES.index(status) >= _SEALED_STATUSES.index(target)):
        return False
    record['status'] = target
    return True


def _read_record(root: pathlib.Path, record_path: pathlib.Path,
                 result_id: str) -> dict:
    """Reads a merged claim's ``result.json``.

    Raises:
        PipelineError: If it is missing, probably because the claim's pull
            request is not merged yet, or unreadable.
    """
    if not record_path.exists():
        raise pipeline.PipelineError(
            f'{record_path.relative_to(root)} does not exist. The pull '
            f'request of the claim {result_id} is probably not merged yet: '
            'merge it, update main (git switch main && git pull --ff-only), '
            'and run seal-claim again')
    try:
        return json.loads(record_path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as error:
        raise pipeline.PipelineError(
            f'cannot read {record_path.relative_to(root)}: {error}') from error


def _review_run(root: pathlib.Path, result_id: str, record: dict) -> str:
    """Returns the review run that a record names, whose record is here.

    Raises:
        PipelineError: If it names none, or the run's record is not in
            ``runs/``.
    """
    review_run = record.get('review_run')
    if not review_run:
        raise pipeline.PipelineError(
            f'{result_id}: result.json names no review_run')
    if not (root / paths.RUNS_DIR / review_run /
            run_record.RECORD_NAME).is_file():
        raise pipeline.PipelineError(
            f'the record of review run {review_run} is not in '
            f'{paths.RUNS_DIR}/. It is on the machine that ran the review; '
            'without it the claim needs a new review round')
    return str(review_run)


def seal_claim(
    root: pathlib.Path,
    result_id: str,
    deliver: str = delivery.NONE,
    build_runner: lean_audit.Runner = lean_audit.run_subprocess,
    git_runner: delivery.Runner = delivery.run_subprocess,
    log: pipeline.Log = pipeline.log_to_stderr,
    second_reviewer: second_review.Reviewer = second_review.Reviewer()
) -> SealClaimOutcome:
    """Seals an approved claim after its pull request was merged.

    Args:
        root: Repository root.
        result_id: The result, which is also the claim's name.
        deliver: One of ``delivery.LEVELS``.
        build_runner: Replaces Lean in tests.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.
        second_reviewer: How the second Reviewer of a claim graded
            ``SUBSTANTIVE`` runs.

    Returns:
        The outcome.

    Raises:
        PipelineError: If ``result.json`` is missing (the claim's pull
            request is probably not merged yet) or unreadable, the result is
            not approved, its grade is missing or differs between
            ``review.md`` and ``result.json``, its record names another
            theorem than its claim, it names no review run, the run record
            is missing, HEAD cannot take a seal, or a claim graded
            ``SUBSTANTIVE`` gets no second review (``second_review``).
        seal.SealError: If ``seal`` refuses.
        delivery.DeliveryError: If a git or gh command fails.
    """
    record_path = root / paths.RESULTS_DIR / result_id / ledger.RECORD_NAME
    record = _read_record(root, record_path, result_id)
    unit = f'{record.get("domain")}:{result_id}'
    grade = _approved_grade(root, result_id, record)
    _check_theorem(root, result_id, record)
    review_run = _review_run(root, result_id, record)
    pipeline.check_seal_branch(root, deliver, git_runner)
    second = (second_review.review(root, result_id, review_run, second_reviewer,
                                   git_runner, log)
              if grade == ledger.SUBSTANTIVE else None)
    if second is not None and not second.agrees:
        if not lower_grade(second):
            return _disagreement(root, result_id, unit, record, grade, second,
                                 deliver, git_runner)
        log(f'{unit}: both reviews approve, the second with the grade '
            f'{second.grade}, at which the claim is sealed')
        grade = second.grade
    entry = seal.seal(root, unit, review_run, runner=build_runner)
    log(f'{unit}: sealed on review run {review_run}')
    reason = _claim_holds(root, domains.load(root, record['domain']), unit,
                          record, build_runner) or _stale(
                              root, record['domain'], result_id)
    if not reason and _raise_status(record, grade):
        record_path.write_text(
            json.dumps(record, indent=2, ensure_ascii=False) + '\n',
            encoding='utf-8')
    log(f'{unit}: status {record["status"]}' +
        (f' ({reason})' if reason else ''))
    if ledger.update_index(root):
        log(f'regenerated {ledger.INDEX_PATH}')
    return _deliver_seal(
        root,
        SealClaimOutcome(unit=unit,
                         review_run=review_run,
                         entry=entry,
                         holds=not reason,
                         reason=reason,
                         significance=grade,
                         status=record['status'],
                         second_review_run=second.run_id if second else None),
        second, deliver, git_runner)


def lower_grade(second: second_review.SecondReview) -> bool:
    """Whether a second review that does not agree still lets the claim be
    sealed, at its own grade: it approves with the grade ``INCREMENTAL``
    (module docstring)."""
    return second.verdict == seal.APPROVE and second.grade == ledger.INCREMENTAL


def _deliver_seal(root: pathlib.Path, outcome: SealClaimOutcome,
                  second: second_review.SecondReview | None, level: str,
                  git_runner: delivery.Runner) -> SealClaimOutcome:
    """Commits the seal, the status and the index, with the second review if
    there is one, in one commit; pushes."""
    result_id = outcome.unit.split(':', 1)[1]
    message = f'Seal the claim {result_id} after the agent review'
    body = (f'Seals `{outcome.unit}` on review run `{outcome.review_run}`' +
            (f', after the second review `{second.run_id}`' if second else '') +
            f'. Review level: `{seal.AGENT}`. Significance: '
            f'`{outcome.significance}`. Status: `{outcome.status}`' +
            (f' ({outcome.reason}).' if outcome.reason else '.') + '\n')
    files = [
        freeze.SEAL_NAME,
        f'{paths.RESULTS_DIR}/{result_id}/{ledger.RECORD_NAME}',
        ledger.INDEX_PATH, *(second.files if second else ())
    ]
    return dataclasses.replace(outcome,
                               delivered=_deliver(root, result_id, level,
                                                  git_runner, files,
                                                  (message, body)))


def _disagreement(root: pathlib.Path, result_id: str, unit: str, record: dict,
                  grade: str, second: second_review.SecondReview, level: str,
                  git_runner: delivery.Runner) -> SealClaimOutcome:
    """Keeps a second review that does not agree, and seals nothing."""
    reason = (f'the second review {second.run_id} says {second.grade}, '
              f'{second.verdict}, and the first {grade}, '
              f'{seal.APPROVE}: nothing is sealed (docs/review_modes.md, '
              '"Second review")')
    outcome = SealClaimOutcome(unit=unit,
                               review_run=str(record.get('review_run')),
                               entry={},
                               holds=False,
                               reason=reason,
                               significance=grade,
                               status=str(record.get('status')),
                               second_review_run=second.run_id)
    message = f'Keep the second review of the claim {result_id}'
    body = (f'The second review `{second.run_id}` of `{unit}` says '
            f'`{second.grade}`, `{second.verdict}`; the first one says '
            f'`{grade}`, `{seal.APPROVE}`. Nothing is sealed.\n')
    return dataclasses.replace(outcome,
                               delivered=_deliver(root, result_id,
                                                  level, git_runner,
                                                  list(second.files),
                                                  (message, body)))


def _deliver(root: pathlib.Path, result_id: str, level: str,
             git_runner: delivery.Runner, files: list[str],
             text: tuple[str, str]) -> delivery.Delivered:
    """Commits ``files`` in one commit, with the subject and the body of
    ``text``; pushes as asked."""
    if level == delivery.NONE:
        return delivery.Delivered()
    repository = delivery.Repository(root, git_runner)
    branch = repository.branch()
    if branch == delivery.DEFAULT_BRANCH:
        branch = (f'{delivery.SEAL_PREFIX}{delivery.slug(result_id)}-'
                  f'{delivery.stamp()}')
        repository.switch_new(branch)
    message, body = text
    commit = repository.commit(f'{message}.', files)
    return delivery.publish(repository, level, branch,
                            [commit] if commit else [], message, body)
