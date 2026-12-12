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

The second review of a claim graded ``SUBSTANTIVE`` ends the claim without
a person (``seal_claim``, ``docs/review_modes.md``, "Second review"):

*   It approves with the grade ``SUBSTANTIVE``, or with ``INCREMENTAL``:
    the claim is sealed at that grade.
*   It asks for changes: one revision answers them, at once (``_revise``),
    and the claim is sealed again, with a new second review. A claim gets
    one such revision: if the next second review does not approve either,
    the claim stays merged and unsealed, with status ``candidate``, and the
    report says why. The paper goes on in every case.

A revision runs ``auto-research --revise`` on a new ``agent/`` branch from
the paper's tip, by the required changes of a review file, and later rounds
until a final verdict. If it approves the claim, graded ``SUBSTANTIVE`` or
``INCREMENTAL``, the branch is merged as a ``research`` stage of the claim,
and the claim is sealed again; otherwise the branch stays aside. The
operator may ask for one by hand (``PaperOptions.revise``), which runs
before any new candidate. A review file is answered once, unless its
revision had problems. A merged claim whose seal stayed aside is sealed
again, before any revision, once a second review covers it as it is and
approves it (``second_review.covering``), as after a change of these rules:
no agent runs for it.

The functions take the invocation of ``auto-paper`` (``paper._Paper``),
which imports this module.
"""

from collections.abc import Mapping
import json
import os
import pathlib
from typing import Any

from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import blind_review
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import revision
from loopgt.pipelines import seal_claim
from loopgt.pipelines import second_review
from loopgt.records import ledger

RESEARCH = 'research'
# The status of a merged claim that is not sealed.
_CANDIDATE = 'candidate'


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
        # The second review does not let it be sealed: its branch holds that
        # review alone.
        paper.leave(side, outcome.reason, unit=outcome.unit)
        return outcome
    paper.merge(side, line, f'Merge the seal of {claim}')
    _supersede(paper, outcome.unit)
    return outcome


def _supersede(paper: Any, unit: str) -> None:
    """Deletes the seals of a claim that stayed aside, once a later one
    holds, so that the report no longer lists them."""
    for entry in list(paper.state.left):
        if (entry.get('unit') == unit and
                entry['branch'].startswith(delivery.SEAL_PREFIX)):
            paper.state.left.remove(entry)
            if paper.repository.git('branch', '--list', entry['branch']):
                paper.repository.git('branch', '-q', '-D', entry['branch'])
            paper.log(f'deleted {entry["branch"]}: a later seal of {unit} '
                      'holds')
    paper.save()


def _merged_entry(paper: Any, claim: str) -> dict | None:
    """Returns the candidate that merged a claim, or None."""
    return next((found for found in paper.state.candidates
                 if found['merged'] and claim in found['verdicts']), None)


def _seal_merged(paper: Any, claim: str) -> None:
    """Seals a merged claim and notes how its seal ended. A second review
    that asks for changes gets one revision (module docstring)."""
    sealed = _seal_stage(paper, claim)
    for found in paper.state.candidates:
        if claim in found['verdicts']:
            found['status'] = sealed.status
            if sealed.holds:
                # A seal that a revision made holds where the last did not.
                found.pop('why', None)
                found['grades'][claim] = sealed.significance
            else:
                found['why'] = sealed.reason
    paper.save()
    if not sealed.entry and sealed.second_review_run:
        _answer(paper, claim, sealed.second_review_run)


def _answer(paper: Any, claim: str, run_id: str) -> None:
    """Revises a merged claim once by the required changes of its second
    review, the run ``run_id``, if it asks for changes and the claim has
    had no revision (module docstring)."""
    entry = _merged_entry(paper, claim)
    review = f'{paths.RUNS_DIR}/{run_id}/{seal.CLAIM_REVIEW_FILE}'
    if (entry is None or entry.get('revised') or
            seal.verdict(paper.root / review) != seal.REVISE):
        return
    try:
        revision.read(paper.root, claim, paper.root / review)
    except pipeline.PipelineError:
        return
    paper.log(f'{claim}: its second review asks for changes, so one revision '
              'answers them')
    _revise(paper, claim, review, automatic=True)


def _finish_merged(paper: Any) -> None:
    """Takes each merged claim whose seal stayed aside one step on, from the
    second review that covers it as it is, if there is one: seals it again
    if that review approves it at a grade that seals it, or revises it if
    the review asks for changes that no revision answered yet, as after a
    paper that stopped before its revision (module docstring)."""
    for entry in list(paper.state.candidates):
        if not entry['merged'] or entry.get('status') != _CANDIDATE:
            continue
        for claim in list(entry['verdicts']):
            if seal.level(paper.root, f'{paper.domain}:{claim}') != seal.DRAFT:
                continue
            try:
                record = json.loads(
                    (paper.root / paths.RESULTS_DIR / claim /
                     ledger.RECORD_NAME).read_text(encoding='utf-8'))
                run = second_review.covering(paper.root, claim,
                                             str(record.get('review_run')),
                                             paper.git_runner)
            except (OSError, ValueError, pipeline.PipelineError):
                continue
            if not run:
                continue
            review = paper.root / paths.RUNS_DIR / run / seal.CLAIM_REVIEW_FILE
            if seal.verdict(review) == seal.APPROVE and (
                    ledger.significance(review)
                    in (ledger.SUBSTANTIVE, ledger.INCREMENTAL)):
                paper.log(f'{claim}: the second review {run} covers it as it '
                          'is and approves it, so it is sealed again')
                _seal_merged(paper, claim)
            else:
                _answer(paper, claim, run)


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


def _revise(paper: Any,
            claim: str,
            review: str,
            automatic: bool = False) -> None:
    """Revises a merged claim that is not sealed by the required changes of
    a review file, merges the round if it is approved and seals the claim
    again (module docstring).

    Args:
        paper: The invocation of ``auto-paper``.
        claim: The claim.
        review: The review file, from the root.
        automatic: Whether the pipeline asked for it, after a second review
            (``_seal_merged``), rather than the operator. A round with
            problems then stays aside and the paper goes on.

    Raises:
        paper_record.Stop: If the paper merged no such claim, the claim is
            sealed, or the round is interrupted or waits, or, asked by the
            operator, has problems.
        PipelineError: If the review file lists no required change.
    """
    name = paper.domain
    entry = _merged_entry(paper, claim)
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
        paper.state.in_progress = {
            'branch': outcome.branch,
            'stage': line,
            'review': review,
            'automatic': automatic
        }
        paper.save()
        if not _under_review(outcome):
            break
    if outcome.interrupted or outcome.waiting:
        raise paper_record.Stop(
            f'the revision of {claim} on {outcome.branch} did not end: ' +
            ' '.join(outcome.next_steps) + ' Run auto-paper again on that '
            'branch to continue it.')
    paper.state.in_progress = None
    if outcome.problems or set(outcome.verdicts) != {claim}:
        problems = outcome.problems or (
            'the round touches ' + (', '.join(outcome.verdicts) or 'no claim'),)
        paper.leave(outcome.branch,
                    f'the revision of {claim} has problems: ' +
                    '; '.join(problems),
                    unit=f'{name}:{claim}')
        if automatic:
            # The claim had its one revision.
            entry.setdefault('revised', []).append(review)
            paper.save()
            return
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
        # A revision stopped: it goes on.
        if not found.get('review'):
            raise paper_record.Stop(
                f'the revision of {stage.split(":", 1)[1]} on '
                f'{found["branch"]} did not end: run auto-paper again on that '
                'branch with the same --revise to continue it')
        _revise(paper,
                stage.split(':', 1)[1],
                str(found['review']),
                automatic=bool(found.get('automatic')))
    _finish_merged(paper)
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
