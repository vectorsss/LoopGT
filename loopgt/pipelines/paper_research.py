"""Stage 6 of ``auto-paper``: research rounds, and the seals of their claims.

``auto-research`` takes one candidate at a time to a final verdict, round by
round on its ``agent/`` branch. An approved claim graded ``SUBSTANTIVE`` or
``INCREMENTAL`` is merged in a ``research`` stage, ``research <d>:<claim>``,
and ``seal-claim`` seals it at once in a ``seal`` stage, ``seal <d>:<claim>``,
so that the next candidate can build on it. A claim graded ``KNOWN`` or
``rejected`` stays on its branch, as does a round with no claim (the owner's
policy, ``docs/review_modes.md``); the next Researcher is told about them.
A round that is interrupted, waits for its review or has problems stops the
paper.

A merged claim whose seal stays aside, because its second review did not
agree, is revised when the operator names it with a review file
(``PaperOptions.revise``): before any new candidate, ``auto-research
--revise`` runs a round on a new ``agent/`` branch from the paper's tip, by
the required changes of that review, and later rounds until a final
verdict. If it approves the claim, graded ``SUBSTANTIVE`` or
``INCREMENTAL``, the branch is merged as a ``research`` stage of the claim,
and the claim is sealed again, with a new second review; otherwise the
branch stays aside. A review file is answered once, unless its revision had
problems.

The functions take the invocation of ``auto-paper`` (``paper._Paper``),
which imports this module.
"""

from collections.abc import Mapping
import os
import pathlib
from typing import Any

from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import blind_review
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import paper_record
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import revision
from loopgt.pipelines import seal_claim
from loopgt.pipelines import second_review
from loopgt.records import ledger

RESEARCH = 'research'


def _candidate(outcome: research_outcome.ResearchOutcome) -> dict:
    """What the state keeps of a candidate taken to an end."""
    return {
        'run_id': outcome.run_id,
        'branch': outcome.branch,
        'verdicts': dict(outcome.verdicts),
        'grades': dict(outcome.grades),
        'statuses': dict(outcome.statuses),
        'no_claim': outcome.no_claim,
        'merged': False,
        'status': None,
        'negative_example': None,
    }


def _earlier(
        state: paper_record.State) -> list[research_outcome.ResearchOutcome]:
    """The candidates that the next Researcher is told about: those that
    stayed aside (``research.researcher_task``)."""
    return [
        research_outcome.ResearchOutcome(run_id=entry['run_id'],
                                         branch=entry['branch'],
                                         commits=(),
                                         verdicts=entry['verdicts'],
                                         grades=entry['grades'],
                                         statuses=entry['statuses'],
                                         problems=(),
                                         next_steps=(),
                                         no_claim=entry['no_claim'])
        for entry in state.candidates
        if not entry['merged']
    ]


def _under_review(outcome: research_outcome.ResearchOutcome) -> bool:
    """Whether a round's claim goes to another round on its branch."""
    if (outcome.interrupted or outcome.waiting or outcome.problems or
            outcome.no_claim or len(outcome.verdicts) != 1):
        return False
    ((result_id, verdict),) = outcome.verdicts.items()
    return (verdict != seal.APPROVE and
            outcome.statuses.get(result_id) != claim_review.REJECTED)


def _research_round(paper: Any) -> research_outcome.ResearchOutcome:
    """Runs research rounds on one candidate until it has a final outcome,
    or the round stops."""
    options = paper.options
    line = f'{RESEARCH} {paper.domain}'
    while True:
        outcomes = research.auto_research(
            paper.root,
            paper.domain,
            research_outcome.ResearchOptions(
                permission=options.permission,
                allow_unlocked=options.allow_unlocked,
                deliver=delivery.COMMIT,
                candidates=1,
                bot=options.bot),
            environ=paper.environ,
            executor=paper.executor,
            git_runner=paper.git_runner,
            log=paper.log,
            earlier=_earlier(paper.state))
        outcome = outcomes[-1]
        # Under the line of the claim's stage, the one its merge has, so that
        # the record of the paper says whether the round was merged.
        claims = list(outcome.verdicts)
        paper.record_runs(f'{line}:{claims[0]}' if len(claims) == 1 else line, [
            run for run in (outcome.run_id, outcome.refutation_run,
                            outcome.review_run) if run
        ])
        if not _under_review(outcome):
            return outcome
        paper.state.in_progress = {'branch': outcome.branch, 'stage': line}
        paper.save()


def _seal_stage(paper: Any, claim: str) -> seal_claim.SealClaimOutcome:
    """Seals a merged claim in a stage of its own."""
    line = f'seal {paper.domain}:{claim}'
    side = paper.side(line, claim)
    options = paper.options
    outcome = seal_claim.seal_claim(
        paper.root,
        claim,
        delivery.COMMIT,
        build_runner=paper.build_runner,
        git_runner=paper.git_runner,
        log=paper.log,
        second_reviewer=second_review.Reviewer(
            options=blind_review.BlindReviewOptions(
                permission=options.permission,
                allow_unlocked=options.allow_unlocked,
                bot=options.bot),
            environ=paper.environ,
            executor=paper.executor))
    if outcome.second_review_run:
        paper.record_runs(line, [outcome.second_review_run])
    if not outcome.entry:
        # The second review does not agree: its branch holds that review
        # alone, and a human decides.
        paper.leave(side, outcome.reason, unit=outcome.unit)
        return outcome
    paper.merge(side, line, f'Merge the seal of {claim}')
    return outcome


def _seal_merged(paper: Any, claim: str) -> None:
    """Seals a merged claim and notes how its seal ended."""
    sealed = _seal_stage(paper, claim)
    for entry in paper.state.candidates:
        if claim in entry['verdicts']:
            entry['status'] = sealed.status
            if sealed.holds:
                # A seal that a revision made holds where the last did not.
                entry.pop('why', None)
            else:
                entry['why'] = sealed.reason
    paper.save()


def check_start(root: pathlib.Path, environ: Mapping[str, str] | None,
                options: Any) -> None:
    """Refuses, before a paper that may research starts, a second Reviewer
    that could not let a claim graded ``SUBSTANTIVE`` be sealed, so that no
    seal waits on it hours later (``second_review.check_start``).

    Args:
        root: Repository root.
        environ: The paper's environment, or None for ``os.environ``.
        options: The paper's options (``paper.PaperOptions``).
    """
    if options.until == RESEARCH and (options.candidates or options.revise):
        second_review.check_start(root,
                                  os.environ if environ is None else environ,
                                  options.permission, options.allow_unlocked)


def _revise(paper: Any, claim: str, review: str) -> None:
    """Revises a merged claim that is not sealed by the required changes of
    a review file, merges the round if it is approved and seals the claim
    again (module docstring).

    Raises:
        paper_record.Stop: If the paper merged no such claim, the claim is
            sealed, or the round is interrupted, waits or has problems.
        PipelineError: If the review file lists no required change.
    """
    name = paper.domain
    entry = next((found for found in paper.state.candidates
                  if found['merged'] and claim in found['verdicts']), None)
    if entry is None:
        raise paper_record.Stop(
            f'the paper merged no claim {claim}, so there is nothing to revise')
    if review in entry.get('revised', ()):
        return
    if seal.level(paper.root, f'{name}:{claim}') != seal.DRAFT:
        raise paper_record.Stop(
            f'{claim} is sealed: its owner unseals it before a revision')
    line = f'{RESEARCH} {name}:{claim}'
    # A revision that stopped goes on as a later round, without the review.
    asked = None if paper.resuming(line) else revision.read(
        paper.root, claim, paper.root / review)
    if asked:
        paper.home()
    options = paper.options
    while True:
        paper.check_budget()
        outcome = research.auto_research(
            paper.root,
            name,
            research_outcome.ResearchOptions(
                permission=options.permission,
                allow_unlocked=options.allow_unlocked,
                deliver=delivery.COMMIT,
                candidates=1,
                bot=options.bot,
                revise=asked),
            environ=paper.environ,
            executor=paper.executor,
            git_runner=paper.git_runner,
            log=paper.log)[-1]
        paper.record_runs(line, [
            run for run in (outcome.run_id, outcome.refutation_run,
                            outcome.review_run) if run
        ])
        asked = None
        paper.state.in_progress = {'branch': outcome.branch, 'stage': line}
        paper.save()
        if not _under_review(outcome):
            break
    if outcome.interrupted or outcome.waiting:
        raise paper_record.Stop(
            f'the revision of {claim} on {outcome.branch} did not end: ' +
            ' '.join(outcome.next_steps) + ' Run auto-paper again on that '
            'branch, with the same --revise, to continue it.')
    paper.state.in_progress = None
    if outcome.problems or set(outcome.verdicts) != {claim}:
        problems = outcome.problems or (
            'the round touches ' + (', '.join(outcome.verdicts) or 'no claim'),)
        paper.leave(outcome.branch,
                    f'the revision of {claim} has problems: ' +
                    '; '.join(problems),
                    unit=f'{name}:{claim}')
        raise paper_record.Stop(f'the revision of {claim} on {outcome.branch} '
                                'has problems, so it was not merged:\n  ' +
                                '\n  '.join(problems))
    entry.setdefault('revised', []).append(review)
    verdict, grade = outcome.verdicts[claim], outcome.grades.get(claim)
    entry['verdicts'][claim] = verdict
    entry['grades'][claim] = grade
    entry['statuses'].update(outcome.statuses)
    paper.save()
    if verdict == seal.APPROVE and grade in (ledger.SUBSTANTIVE,
                                             ledger.INCREMENTAL):
        paper.merge(outcome.branch, line, f'Merge the revision of {claim}')
        _seal_merged(paper, claim)
        return
    paper.leave(outcome.branch,
                f'the revision of {claim} ends at {verdict}' +
                (f', graded {grade}' if grade else ''),
                unit=f'{name}:{claim}')


def research_stage(paper: Any) -> None:
    """Stage 6 (module docstring).

    Raises:
        paper_record.Stop: If a round is interrupted, waits for its review,
            or has problems.
    """
    name = paper.domain
    line = f'{RESEARCH} {name}'
    found = paper.state.in_progress or {}
    stage = str(found.get('stage', ''))
    if (stage.startswith(f'seal {name}:') and
            solutions.find(paper.root,
                           stage.split(':', 1)[1]) is None):
        # A claim was merged, and its seal stopped halfway.
        _seal_merged(paper, stage.split(':', 1)[1])
    if paper.options.revise:
        _revise(paper, *paper.options.revise)
    elif stage.startswith(f'{RESEARCH} {name}:'):
        raise paper_record.Stop(
            f'the revision of {stage.split(":", 1)[1]} on {found["branch"]} '
            'did not end: run auto-paper again on that branch with the same '
            '--revise to continue it')
    while len(paper.state.candidates) < paper.options.candidates:
        paper.check_budget()
        found = paper.state.in_progress
        if found and found.get('stage') != line:
            paper.state.in_progress = None
        number = len(paper.state.candidates) + 1
        paper.log(f'{name}: research candidate {number} of '
                  f'{paper.options.candidates}')
        outcome = _research_round(paper)
        if outcome.interrupted or outcome.waiting:
            paper.state.in_progress = {'branch': outcome.branch, 'stage': line}
            paper.save()
            raise paper_record.Stop(
                f'the research round on {outcome.branch} did not end: ' +
                ' '.join(outcome.next_steps) +
                ' Run auto-paper again on that branch to continue it.')
        if outcome.problems or len(outcome.verdicts) > 1:
            problems = outcome.problems or (
                'the round touches more than one result: ' +
                ', '.join(outcome.verdicts),)
            paper.leave(outcome.branch,
                        'the research round has problems: ' +
                        '; '.join(problems),
                        unit=(f'{name}:{next(iter(outcome.verdicts))}'
                              if len(outcome.verdicts) == 1 else None))
            raise paper_record.Stop(f'the research round on {outcome.branch} '
                                    'has problems, so it was not merged:\n  ' +
                                    '\n  '.join(problems))
        entry = _candidate(outcome)
        paper.state.candidates.append(entry)
        paper.state.in_progress = None
        paper.save()
        if outcome.no_claim:
            paper.home()
            continue
        ((claim, verdict),) = outcome.verdicts.items()
        grade = outcome.grades.get(claim)
        if verdict == seal.APPROVE and grade in (ledger.SUBSTANTIVE,
                                                 ledger.INCREMENTAL):
            paper.merge(outcome.branch, f'{RESEARCH} {name}:{claim}',
                        f'Merge the claim {claim}')
            entry['merged'] = True
            paper.save()
            _seal_merged(paper, claim)
            continue
        if grade == ledger.KNOWN:
            entry['negative_example'] = outcome.negative_examples.get(claim)
            why = (f'{claim} is approved and graded KNOWN, so it is not merged '
                   '(docs/review_modes.md)')
        else:
            why = f'{claim} is rejected'
        paper.leave(outcome.branch, why, unit=f'{name}:{claim}')
