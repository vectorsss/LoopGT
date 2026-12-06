"""Correcting the prose of a sealed result after its recheck.

A recheck (``recheck``) can find that a sealed or frozen result says
something of a source that the source's text contradicts. When what is
wrong is prose alone, which no statement, baseline or grade rests on
(``FINDING: WORDING``), unsealing the result for a full round of research
and review would cost that round for a sentence. ``correct`` makes the
correction instead, and has it reviewed on its own:

```bash
python -m loopgt correct <id> --deliver pr
```

1.  **What it takes** (``_check``): the result's claim is sealed or frozen,
    and its recheck, ``results/<id>/review_recheck.md``, ends with
    ``RECHECK: INCONSISTENT`` and a finding other than ``CONTENT``. A
    recheck made before findings were asked for has none, and the review
    below judges what it found.
2.  **The correction**: the Researcher changes the prose of the result
    (``PROSE``: ``claim.md``, ``evidence.md`` and ``summary.md``) so that it
    says what the texts say: what the recheck found wrong, and what it
    settles, such as a sentence that says a source could not be read, and
    nothing else.
    A run that changes another file, or none, is refused.
3.  **Its review**: the Reviewer, in a fresh context, gets the recheck and
    the change, and checks that the change corrects what the recheck found,
    as the texts say, that it changes nothing else of substance, and that
    what was wrong is prose alone. It writes
    ``results/<id>/review_correction.md``, whose last line is
    ``VERDICT: APPROVE``, ``REVISE`` or ``REJECT``. ``REVISE`` sends its
    points back to the Researcher, once. ``REJECT``, or ``REVISE`` again,
    stops: the result is for the owner, who may unseal it and revise it in
    full.
4.  **Delivery**: two commits on a ``correct/<id>-<stamp>`` branch: the
    correction, then its review with the record of runs. The gate takes a
    change to the prose of a sealed result in this form alone
    (``ci/gate/review_gate.py``, rule 6). Nothing else changes: not the
    seal, not ``review.md``, not the claim's statement.
"""

import dataclasses
import json
import pathlib
from collections.abc import Mapping

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import recheck
from loopgt.pipelines import research
from loopgt.records import ledger
from loopgt.records import unit_runs

# The prose of a result, which a correction may change.
PROSE = ('claim.md', 'evidence.md', 'summary.md')
REVIEW_FILE = 'review_correction.md'
BRANCH_PREFIX = 'correct/'
REJECT = 'REJECT'
# How many times the Researcher corrects: once, and once after a REVISE.
ROUNDS = 2


class CorrectError(pipeline.PipelineError):
    """A correction cannot be made, or was not approved."""


@dataclasses.dataclass(frozen=True)
class CorrectOutcome:
    """What ``correct`` did.

    Attributes:
        result_id: The result.
        changed: The files of its prose that the correction changed.
        run_ids: The runs, in order: Researcher, Reviewer, and again after a
            ``REVISE``.
        verdict: The last review's verdict.
        delivered: What delivery did.
    """
    result_id: str
    changed: tuple[str, ...]
    run_ids: tuple[str, ...]
    verdict: str
    delivered: delivery.Delivered = delivery.Delivered()


def _folder(result_id: str) -> str:
    return f'{paths.RESULTS_DIR}/{result_id}'


def settled(root: pathlib.Path, result_id: str) -> bool:
    """Whether a result's claim is sealed or frozen."""
    record_path = root / _folder(result_id) / ledger.RECORD_NAME
    try:
        domain = json.loads(record_path.read_text(encoding='utf-8'))['domain']
    except (OSError, ValueError, KeyError, TypeError):
        return False
    claim = f'{paths.DOMAINS_DIR}/{domain}/claims/{result_id}.json'
    return (f'{domain}:{result_id}' in freeze.read_seals(root) or
            claim in freeze.frozen_locked(root))


def _check(root: pathlib.Path, result_id: str) -> str:
    """Says why a result cannot be corrected (step 1); returns its recheck.
    """
    if not settled(root, result_id):
        raise CorrectError(
            f'{result_id}: its claim is neither sealed nor frozen; a result '
            'under review is revised in its own rounds')
    out = f'{_folder(result_id)}/{recheck.RESULT_FILE}'
    if recheck.verdict(root / out) != recheck.INCONSISTENT:
        raise CorrectError(
            f'{result_id}: {out} does not end with "{recheck.PREFIX} '
            f'{recheck.INCONSISTENT}"; there is nothing to correct')
    if recheck.finding(root / out) == recheck.CONTENT:
        raise CorrectError(
            f'{result_id}: its recheck found more than prose wrong '
            f'("{recheck.FINDING} {recheck.CONTENT}"); the owner decides '
            'whether it is unsealed and revised (docs/review_modes.md)')
    return out


def correction_task(result_id: str, out: str, review: str | None) -> str:
    """The Researcher's task (step 2)."""
    folder = _folder(result_id)
    prose = ', '.join(f'{folder}/{name}' for name in PROSE)
    parts = [
        f'The result {folder} is sealed. A recheck against the full texts of '
        f'its sources, {out}, found that it says something of a source that '
        'the source\'s text contradicts. Correct its prose so that it says '
        f'what the texts say: change only {prose}, and in them only what the '
        'recheck found wrong, and what it settles: the texts are now read in '
        'full, so a sentence that says a source could not be read, or that '
        'what it contains is unknown, says what the recheck found instead, '
        'citing it, as far as the recheck settles it. Each sentence about a '
        'source names the text that says it, and the prose does not '
        'contradict itself. Change no other claim, no other wording, no '
        'statement and no other file. The texts are where the recheck names '
        'them, if you need them.',
    ]
    if review:
        parts.append(f'The review of your last correction, {review}, asks '
                     'for changes. Make them, within the same bounds.')
    parts.append('Nobody is watching this run, so do not ask questions. '
                 'Commit nothing and switch to no other branch. '
                 f'{pipeline.FOREGROUND}')
    return '\n\n'.join(parts)


def review_task(result_id: str, out: str, diff: str) -> str:
    """The Reviewer's task (step 3)."""
    review = f'{_folder(result_id)}/{REVIEW_FILE}'
    return '\n\n'.join([
        f'The result {_folder(result_id)} is sealed. A recheck against the '
        f'full texts of its sources, {out}, found that it says something of a '
        'source that the source\'s text contradicts. Its prose was corrected; '
        'this is the change:', f'```diff\n{diff}\n```',
        'Review this correction alone. Check three things: that it corrects '
        'what the recheck found, as the texts say (they are where the '
        'recheck names them), with each sentence about a source naming the '
        'text that says it, and with no sentence left that the recheck '
        'settles otherwise, such as one that says a source could not be '
        'read; that it changes nothing else of substance; and that what was '
        'wrong is prose alone, which no Lean statement or definition, no '
        'baseline or bound and not the grade rests on.',
        f'Write {review} and no other file: what changed, and what you '
        'found on each of the three. Its last line, with nothing after it, '
        f'is "VERDICT: {seal.APPROVE}" if all three hold; "VERDICT: '
        f'{seal.REVISE}" if the correction misses something or changes too '
        f'much, with what to change; "VERDICT: {REJECT}" if what was wrong '
        'is more than prose, so that the result needs a full review.',
        'Nobody is watching this run, so do not ask questions. Commit '
        f'nothing and switch to no other branch. {pipeline.FOREGROUND}'
    ])


def correct(root: pathlib.Path,
            result_id: str,
            deliver: str = delivery.NONE,
            permission: str | None = None,
            allow_unlocked: bool = False,
            bot: bool = False,
            environ: Mapping[str, str] | None = None,
            executor: runner.Executor = runner.run_subprocess,
            git_runner: delivery.Runner = delivery.run_subprocess,
            log: pipeline.Log = pipeline.log_to_stderr) -> CorrectOutcome:
    """Corrects the prose of a sealed result after its recheck (module
    docstring).

    Returns:
        The outcome, with ``APPROVE``.

    Raises:
        CorrectError: If the result cannot be corrected (step 1), a run
            changes another file or none, or the review does not approve.
        delivery.DeliveryError: If the work tree is not clean, or a git or
            gh command fails.
    """
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them')
    out = _check(root, result_id)
    run_ids, verdict = _rounds(
        pipeline.make_context(root,
                              permission,
                              allow_unlocked,
                              environ,
                              executor,
                              log,
                              bot=bot,
                              roles=(research.RESEARCHER_ROLE,
                                     claim_review.REVIEWER_ROLE)), repository,
        result_id, out)
    if verdict != seal.APPROVE:
        raise CorrectError(
            f'{result_id}: the review of the correction says {verdict} '
            f'({_folder(result_id)}/{REVIEW_FILE}); the owner decides '
            'whether the result is unsealed and revised. The work tree keeps '
            'the correction and its review.')
    changed = sorted(
        set(repository.changed_paths()) -
        {f'{_folder(result_id)}/{REVIEW_FILE}'})
    return CorrectOutcome(
        result_id, tuple(changed), tuple(run_ids), verdict,
        _deliver(root, result_id, changed, run_ids, deliver, git_runner))


def _rounds(context: pipeline.Context, repository: delivery.Repository,
            result_id: str, out: str) -> tuple[list[str], str | None]:
    """Runs the correction and its review, again after a ``REVISE`` (steps
    2 and 3); returns the runs and the last verdict."""
    folder = _folder(result_id)
    prose = {f'{folder}/{name}' for name in PROSE}
    review = f'{folder}/{REVIEW_FILE}'
    run_ids: list[str] = []
    verdict = None
    for round_number in range(1, ROUNDS + 1):
        record = pipeline.run_in_place(
            context, repository, research.RESEARCHER_ROLE,
            correction_task(result_id, out,
                            review if round_number > 1 else None))
        run_ids.append(record.run_id)
        changed = set(repository.changed_paths()) - {review}
        if record.status != 'completed' or not changed or not changed <= prose:
            raise CorrectError(
                f'{result_id}: the Researcher run {record.run_id} must change '
                f'some of {", ".join(sorted(prose))} and nothing else; it '
                f'changed {", ".join(sorted(changed)) or "nothing"} and ended '
                f'{record.status}')
        diff = repository.git('diff', 'HEAD', '--', *sorted(changed))
        # A review that the run does not write must not be read from the
        # round before.
        (context.root / review).unlink(missing_ok=True)
        record = pipeline.run_in_place(context, repository,
                                       claim_review.REVIEWER_ROLE,
                                       review_task(result_id, out, diff))
        run_ids.append(record.run_id)
        extra = set(repository.changed_paths()) - changed - {review}
        verdict = seal.verdict(context.root / review)
        if record.status != 'completed' or extra or verdict is None:
            raise CorrectError(
                f'{result_id}: the Reviewer run {record.run_id} must write '
                f'{review} alone, ending with a verdict, in this work tree' +
                (f'; it changed {", ".join(sorted(extra))}' if extra else ''))
        context.log(f'{result_id}: round {round_number}: {verdict}, by '
                    f'{record.run_id}')
        if verdict != seal.REVISE:
            break
    return run_ids, verdict


def _deliver(root: pathlib.Path, result_id: str, changed: list[str],
             run_ids: list[str], level: str,
             git_runner: delivery.Runner) -> delivery.Delivered:
    """Commits the correction, then its review and the record of runs
    (step 4), and pushes as asked."""
    if level == delivery.NONE:
        return delivery.Delivered()
    folder = _folder(result_id)
    repository = delivery.Repository(root, git_runner)
    branch = repository.branch()
    if branch == delivery.DEFAULT_BRANCH:
        branch = (f'{BRANCH_PREFIX}{delivery.slug(result_id)}-'
                  f'{delivery.stamp()}')
        repository.switch_new(branch)
    first = repository.commit(f'Correct what {result_id} says of its sources.',
                              changed)
    files = [f'{folder}/{REVIEW_FILE}']
    if unit_runs.record_runs(root, folder,
                             [(run_id, None) for run_id in run_ids]):
        files += unit_runs.committed_paths(folder)
    second = repository.commit(f'Review the correction of {result_id}.', files)
    title = f'Correct what {result_id} says of its sources'
    body = '\n'.join([
        f'The recheck of `{result_id}` (`{folder}/{recheck.RESULT_FILE}`) '
        'found that its prose says something of a source that the text '
        'contradicts, and nothing that a statement, a baseline or the grade '
        'rests on. This corrects the prose alone; the seal, `review.md` and '
        'the statement stay as they are (`docs/review_modes.md`, '
        '"Corrections").', '', '*   Changed: ' +
        ', '.join(f'`{path}`' for path in changed), f'*   Its review: '
        f'`{folder}/{REVIEW_FILE}`, **{seal.APPROVE}**',
        '*   Runs: ' + ', '.join(f'`{run_id}`' for run_id in run_ids)
    ]) + '\n'
    return delivery.publish(repository, level, branch,
                            [commit for commit in (first, second) if commit],
                            title, body)
