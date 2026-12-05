"""Stage 5 of ``auto-paper``: the calibration of the sealed challenges.

Unless ``attest`` is off, ``auto-challenge`` (``challenge``) calibrates each
challenge of the paper's domain that is sealed and not calibrated, but not
stale and in the current layout (``attest.attestable``): one ``seal/``
branch and one stage per challenge, ``attest <domain>@<question>``, after
the challenges and before the Solvers, which start only on a calibrated
challenge. The pipeline records the calibration beside the seal and never
changes it, so whatever rests on the challenge, such as a verified claim
that imports it, keeps its level in every stage's tree.

A calibration that stops for a person (``attest.NeedsPerson``), fails, or
is not recorded in its rounds is committed on its branch as it is, with
the runs that its pipeline made (``pipeline.keep_own_runs``), and the
branch stays aside, with why; the paper goes on, and the report lists the
challenge under "Needs a person" (``paper_record``). The paper's record
notes the stage's runs in every case. Its question is noted in the paper's
state, ``unattested``, and later runs leave it aside. No calibration is
recorded with the build skipped.

The functions take the invocation of ``auto-paper`` (``paper._Paper``),
which imports this module.
"""

from collections.abc import Sequence
from typing import Any

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.pipelines import attest
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline

ATTEST = 'attest'


def _calibrate(paper: Any, question: str) -> tuple[str, tuple[str, ...]]:
    """Calibrates one sealed challenge on the stage's branch.

    Returns:
        Why its calibration was not recorded, or ''; and its runs.
    """
    options = paper.options
    try:
        outcome = challenge.auto_challenge(
            paper.root,
            paper.domain,
            question,
            challenge.ChallengeOptions(max_rounds=options.max_rounds,
                                       permission=options.permission,
                                       allow_unlocked=options.allow_unlocked,
                                       deliver=delivery.COMMIT,
                                       bot=options.bot),
            environ=paper.environ,
            executor=paper.executor,
            build_runner=paper.build_runner,
            git_runner=paper.git_runner,
            log=paper.log)
    except attest.NeedsPerson as stop:
        return f'it stops for a person: {stop}', stop.run_ids
    except pipeline.PipelineError as error:
        return f'it failed: {error}', error.run_ids
    if outcome.attested:
        return '', outcome.run_ids
    return (f'it is not recorded after {outcome.rounds} round(s): '
            f'{outcome.last_objection}', outcome.run_ids)


def keep(paper: Any, run_ids: Sequence[str], message: str) -> None:
    """Commits the work of a stage that stays aside, as it is, with the runs
    that its pipeline made, and no other run (``pipeline.keep_own_runs``).

    Args:
        paper: The invocation of ``auto-paper``.
        run_ids: The runs that the stage's pipeline started.
        message: The message of the commit.
    """
    pipeline.keep_own_runs(paper.root, paper.repository,
                           f'{paths.DOMAINS_DIR}/{paper.domain}', run_ids,
                           paper.log)
    paper.repository.commit(message, ['.'])


def attest_stage(paper: Any) -> None:
    """Stage 5 of ``paper`` (module docstring)."""
    name = paper.domain
    if not paper.options.attest:
        return
    if paper.options.skip_build:
        paper.log(f'{name}: no calibration of a sealed challenge is recorded '
                  'with the build skipped')
        return
    for question in challenges.ids(paper.root / paths.DOMAINS_DIR / name):
        unit = f'{name}@{question}'
        if (question in paper.state.unattested or
                not attest.attestable(paper.root, unit)):
            continue
        line = f'{ATTEST} {unit}'
        side = paper.side(line, f'{name}-{question}-calibration')
        why, run_ids = _calibrate(paper, question)
        paper.record_runs(line, run_ids)
        if not why:
            paper.merge(side, line, f'Merge the calibration of {question}')
            continue
        keep(
            paper, run_ids,
            f'Keep the calibration of the challenge {question}\n\nIt was not '
            'recorded; auto-paper leaves it on this branch.')
        paper.state.unattested.append(question)
        paper.leave(side,
                    f'the calibration of the sealed challenge {unit}: {why}',
                    unit=unit)
