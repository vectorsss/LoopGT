"""Research rounds that end without a commit: interrupted, or with no claim.

A headless Researcher can end before its round is committed: the agent CLI
may end the run while subagents or background commands still work, or the
agent exits with an error. A run that made no commit but left uncommitted
changes, or a checkpoint (``notes/checkpoint_*.md``, written during the
run), interrupted its round; it did not fail. A voided run is never
interrupted: it changed protected files.

``detect`` decides this after a run, and ``save`` records the interruption
in ``runs/<run id>/interrupted.json``: the branch, HEAD, the uncommitted
paths, the checkpoints and the round's task. Run again on that branch with
HEAD unchanged, the research pipeline finds the latest such record
(``find``) and continues the round instead of refusing the uncommitted
work. It accepts a work tree whose changes are all among the recorded
paths (``require_only_its_changes``), so that nothing changed by hand ends
up in an agent's commit, and starts a Researcher on ``resume_task``: resume
from the checkpoint and finish the round's task. If that run is
interrupted too, its own record names both runs. Once a run of the round
commits, HEAD moves on and no record applies any more: a round whose research
is committed is not interrupted, but waits for its review (``claim_review``).

A round can also end without a commit on purpose: no candidate survived
the cheap tests or the literature search. The Researcher then writes its
reasons in ``no_claim_notes`` and ends its final message with
``NO_CLAIM_LINE``. A run that completed, left no uncommitted change and
ends that way found no claim (``found_no_claim``); it is not interrupted,
whatever checkpoints it wrote. ``notes/`` is not committed, so notes are
never uncommitted changes.
"""

import dataclasses
import datetime
import json
import pathlib

from loopgt.core import paths
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery

# The record of an interrupted round, in the run directory of the run that
# ended it.
RECORD_NAME = 'interrupted.json'
# The interrupted runs that a run resumed, in its own run directory.
RESUMED_NAME = 'resumed.json'
# The checkpoints that agents/prompts/research_loop.md, step 0, keeps.
_NOTES_DIR = 'notes'
_CHECKPOINTS = 'checkpoint_*.md'
# The last line of a Researcher's final message when no candidate survived
# (agents/prompts/research_loop.md, step 2).
NO_CLAIM_LINE = 'OUTCOME: no claim'


@dataclasses.dataclass(frozen=True)
class Interruption:
    """A round whose Researcher ended before its first commit, with work left.

    Attributes:
        runs: The Researcher runs of the round that ended this way, oldest
            first. The last one ended the round most recently.
        status: How the last one ended: ``completed`` or ``failed``.
        exit_code: The agent's exit code in the last one.
        branch: The round's branch.
        head: HEAD when the last run ended. The round continues only from
            this commit.
        changes: The uncommitted paths in the work tree, sorted.
        checkpoints: The checkpoints in ``notes/`` that the runs wrote.
        task: The round's task, which a resumed Researcher finishes.
        re_review: The claim, if the round is a new review under the
            current rubric.
        revise: The claim, if the round is a revision the operator asked for.
    """
    runs: tuple[str, ...]
    status: str
    exit_code: int | None
    branch: str
    head: str
    changes: tuple[str, ...]
    checkpoints: tuple[str, ...]
    task: str
    re_review: str | None = None
    revise: str | None = None


def _checkpoints(root: pathlib.Path, since: str) -> list[str]:
    """Lists the checkpoints in ``notes/`` written at or after an ISO time."""
    try:
        start = datetime.datetime.fromisoformat(since).timestamp()
    except (TypeError, ValueError):
        return []
    return sorted(f'{_NOTES_DIR}/{path.name}'
                  for path in (root / _NOTES_DIR).glob(_CHECKPOINTS)
                  if path.is_file() and path.stat().st_mtime >= start)


def no_claim_notes(run_id: str) -> str:
    """Returns the notes file in which a run that found no claim says why."""
    return f'{_NOTES_DIR}/no_claim_{run_id}.md'


def found_no_claim(root: pathlib.Path, repository: delivery.Repository,
                   record: run_record.RunRecord) -> bool:
    """Says whether a run that made no commit ended its round with no claim.

    Args:
        root: Repository root.
        repository: The work tree, on the round's branch.
        record: The run's final record.

    Returns:
        Whether the run completed, left no uncommitted change, and printed
        ``NO_CLAIM_LINE`` as the last line of its final message.
    """
    return (record.status == run_record.COMPLETED and
            runner.final_line(root, record.run_id) == NO_CLAIM_LINE and
            not repository.changed_paths())


def detect(root: pathlib.Path, repository: delivery.Repository,
           record: run_record.RunRecord, task: str, re_review: str | None,
           revise: str | None,
           resumed: Interruption | None) -> Interruption | None:
    """Says whether a run that made no commit interrupted its round.

    Args:
        root: Repository root.
        repository: The work tree, on the round's branch.
        record: The run's final record.
        task: The round's task.
        re_review: The claim of a new review, if the round is one.
        revise: The claim of a revision the operator asked for, if the round
            is one.
        resumed: The interruption this run continued, or None.

    Returns:
        The interruption if the run completed or failed and left
        uncommitted changes or a checkpoint; None otherwise, and always for
        a voided run.
    """
    if record.status not in (run_record.COMPLETED, run_record.FAILED):
        return None
    changes = repository.changed_paths()
    checkpoints = set(_checkpoints(root, record.started))
    if resumed:
        checkpoints.update(
            name for name in resumed.checkpoints if (root / name).is_file())
    if not changes and not checkpoints:
        return None
    earlier = resumed.runs if resumed else ()
    return Interruption(runs=earlier + (record.run_id,),
                        status=record.status,
                        exit_code=record.exit_code,
                        branch=repository.branch(),
                        head=repository.git('rev-parse', 'HEAD'),
                        changes=tuple(changes),
                        checkpoints=tuple(sorted(checkpoints)),
                        task=task,
                        re_review=re_review,
                        revise=revise)


def save(root: pathlib.Path, interruption: Interruption) -> None:
    """Records an interruption in the run directory of its last run."""
    path = root / paths.RUNS_DIR / interruption.runs[-1] / RECORD_NAME
    path.write_text(json.dumps(dataclasses.asdict(interruption), indent=2) +
                    '\n',
                    encoding='utf-8')


def save_resumption(root: pathlib.Path, run_id: str,
                    interruption: Interruption) -> None:
    """Records, in the run directory of ``run_id``, the runs it resumed.

    The interrupted runs contributed to the round, so its record of runs
    names them (``unit_runs``).
    """
    path = root / paths.RUNS_DIR / run_id / RESUMED_NAME
    path.write_text(json.dumps({'runs': list(interruption.runs)}, indent=2) +
                    '\n',
                    encoding='utf-8')


def resumed_runs(root: pathlib.Path, run_id: str) -> tuple[str, ...]:
    """Returns the interrupted runs that a run resumed, oldest first."""
    try:
        data = json.loads((root / paths.RUNS_DIR / run_id /
                           RESUMED_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return ()
    runs = data.get('runs') if isinstance(data, dict) else None
    if not isinstance(runs, list) or not all(
            isinstance(run, str) for run in runs):
        return ()
    return tuple(runs)


def _parse(data: dict) -> Interruption | None:
    """Reads a record, or returns None if it is malformed."""
    try:
        interruption = Interruption(runs=tuple(data['runs']),
                                    status=data['status'],
                                    exit_code=data.get('exit_code'),
                                    branch=data['branch'],
                                    head=data['head'],
                                    changes=tuple(data['changes']),
                                    checkpoints=tuple(data['checkpoints']),
                                    task=data['task'],
                                    re_review=data.get('re_review'),
                                    revise=data.get('revise'))
    except (KeyError, TypeError):
        return None
    texts = (interruption.branch, interruption.head, interruption.task,
             *interruption.runs, *interruption.changes,
             *interruption.checkpoints)
    if not interruption.runs or not all(
            isinstance(text, str) for text in texts):
        return None
    return interruption


def find(root: pathlib.Path,
         repository: delivery.Repository) -> Interruption | None:
    """Finds the interrupted round that HEAD can continue.

    Args:
        root: Repository root.
        repository: The work tree.

    Returns:
        The latest interruption recorded under ``runs/`` for the current
        branch at the current HEAD, or None. That is the one that names
        the most runs, since a resumed run that is interrupted too names
        the earlier ones.
    """
    branch = repository.branch()
    if not branch:
        return None
    head = repository.git('rev-parse', 'HEAD')
    found = []
    for path in (root / paths.RUNS_DIR).glob(f'*/{RECORD_NAME}'):
        try:
            data = json.loads(path.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        interruption = _parse(data) if isinstance(data, dict) else None
        if (interruption and interruption.branch == branch and
                interruption.head == head):
            found.append(interruption)
    # Run ids start with their start time, which breaks ties.
    return max(found,
               key=lambda entry: (len(entry.runs), entry.runs[-1]),
               default=None)


def require_only_its_changes(repository: delivery.Repository,
                             interruption: Interruption) -> None:
    """Refuses uncommitted changes that the interrupted round did not leave.

    Raises:
        delivery.DeliveryError: If the work tree changes a path that the
            interruption does not record.
    """
    extra = sorted(set(repository.changed_paths()) - set(interruption.changes))
    if extra:
        raise delivery.DeliveryError(
            f'the work tree has changes that the interrupted run '
            f'{interruption.runs[-1]} did not leave: {", ".join(extra)}. '
            'Stash or remove them, then continue the round')


def resume_task(domain: str, interruption: Interruption) -> str:
    """Returns the task of a Researcher that continues an interrupted round.

    Args:
        domain: The domain.
        interruption: The round's interruption.
    """
    run_id = interruption.runs[-1]
    ended = (f'exited with code {interruption.exit_code}'
             if interruption.status == run_record.FAILED else 'ended')
    run_dirs = ', '.join(
        f'{paths.RUNS_DIR}/{run}/' for run in interruption.runs)
    quoted = '\n'.join(
        f'> {line}' if line else '>' for line in interruption.task.splitlines())
    return '\n\n'.join([
        f'Domain: {domain}. Resume an interrupted round on this branch, '
        f'{interruption.branch}. The Researcher run {run_id} {ended} before '
        'the round\'s first commit, so the round\'s work is in the work tree, '
        'uncommitted. Continue it: do not start over, and do not discard or '
        'redo what is done.',
        '*   Uncommitted changes: ' +
        (', '.join(interruption.changes) or 'none') + '.\n'
        '*   Checkpoint: ' + (', '.join(interruption.checkpoints) or
                              'none, so work out the state from the files') +
        '. Read it first.\n'
        f'*   Run directories, with the output of the runs started from them: '
        f'{run_dirs}.',
        'Then finish the round\'s task, quoted below, as '
        'agents/prompts/research_loop.md says for an unattended round: commit '
        'the research and stop there. Start no Reviewer; auto-research starts '
        'it afterwards. Set research_run in result.json to your own run id, '
        'since the research commit is yours.',
        f'The round\'s task:\n\n{quoted}',
    ])
