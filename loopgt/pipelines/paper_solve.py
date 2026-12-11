"""Stage 5 of ``auto-paper``: Solvers on the sealed challenges of a paper.

With ``auto_solve``, the scheduler (``loopgt.pipelines.solve``) runs on each
sealed challenge of the paper's domain, in turn, from the paper's tip. The
best verified attempt of each direction is merged in a ``solve`` stage,
``solve <d>:<claim>``, whose branch holds one commit: the solution's files,
taken from the attempt's commit, and what the solution carries of how it
was made, the record of its runs with their published files and what its
Solvers searched without success. ``solve_delivery`` writes them and says
which run goes with which solution, as for a solution that ``auto-solve``
delivers. They come with the solution: under the strict rules, which a
``solve`` stage gets, nothing of a solution changes once it is added.
``seal-solutions`` then seals that solution alone in a ``seal`` stage,
``seal <d>:<claim>``. If the sides of a challenge cross, the paper stops.

What the paper remembers of each challenge is in its state, ``solved``
(``paper_record.State``): the best attempts not delivered yet, each with
what it carries, so that a paper that stopped halfway delivers them when it
goes on, the solutions delivered, and what the Solvers said they searched
without success, which the record of the paper keeps too, with the entry of
every run of the stage (``loopgt.records.searched``, ``paper_runs``). A
stage that stopped halfway goes on, and one that fails the checks of the
gate stays on its branch (``_resume``). A challenge whose sides cross stops
the paper every time it runs with ``auto_solve``.
While a later stage is in progress, a research round or a claim's seal, no
Solver starts: the solutions would move the paper's tip from under it. That
happens when ``auto_solve`` is first given to a paper whose research has
begun; the Solvers start in a run after that stage has ended.

The functions take the invocation of ``auto-paper`` (``paper._Paper``),
which imports this module.
"""

from collections.abc import Sequence
from typing import Any

from loopgt.core import challenges
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.pipelines import delivery
from loopgt.pipelines import paper_record
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve
from loopgt.pipelines import solve_checks
from loopgt.pipelines import solve_delivery
from loopgt.records import searched

SOLVE = 'solve'
_SEAL = 'seal'
# The kind of a research stage, ``paper.RESEARCH``.
_RESEARCH = 'research'
# The longest subject of a commit that the gate takes.
_SUBJECT = 72
# What a best attempt not delivered yet carries, in the paper's state
# (``solve_delivery.Carried.dump``).
_CARRIED = 'carried'
_GO_ON = ('. Run auto-paper without --auto-solve to go on without the '
          'Solvers')
DEFAULT_SOLVERS = solve.DEFAULT_SOLVERS
DEFAULT_ROUNDS = solve.DEFAULT_ROUNDS


def _sealed_challenges(paper: Any) -> list[str]:
    """The questions of the domain whose challenge is sealed or frozen, and
    calibrated; for a paper of a statement, its question alone. Those that
    are sealed or frozen but not calibrated go into the paper's state, with
    the reason, for its report."""
    name = paper.domain
    found = []
    paper.state.uncalibrated = {}
    only = paper_record.statement_question(paper.state)
    for question in challenges.ids(paper.root / paths.DOMAINS_DIR / name):
        if only and question != only:
            continue
        unit = f'{name}@{question}'
        if seal.level(paper.root, unit) == seal.DRAFT:
            continue
        reason = seal.uncalibrated(paper.root, unit)
        if reason is None:
            found.append(question)
            continue
        paper.state.uncalibrated[question] = reason
        paper.log(f'{unit}: no Solver starts on it: {reason}')
    paper.save()
    return found


def solve_stage(paper: Any) -> None:
    """Stage 5 of ``paper`` (module docstring)."""
    if not paper.options.auto_solve:
        return
    name = paper.domain
    _resume(paper)
    later = _later_stage(paper)
    if later:
        paper.log(f'{name}: no Solver starts while the stage "{later}" is in '
                  'progress; run auto-paper with --auto-solve again once it '
                  'has ended')
        return
    for entry in paper.state.solved:
        _deliver_pending(paper, entry)
    for entry in paper.state.solved:
        if entry['crossing']:
            raise paper_record.Stop(entry['crossing'] + _GO_ON)
    done = {entry['question'] for entry in paper.state.solved}
    for question in _sealed_challenges(paper):
        if question in done:
            continue
        paper.check_budget()
        paper.home()
        options = paper.options
        outcome = solve.solve(
            paper.root,
            name,
            question,
            solve.SolveOptions(
                solvers=options.solvers,
                rounds=options.solve_rounds,
                permission=options.permission,
                allow_unlocked=options.allow_unlocked,
                bot=options.bot,
                planning=options.planning,
                advisor=options.advisor,
                orchestrator=options.orchestrator,
                budget=paper.budget_left() if options.orchestrator else None),
            environ=paper.environ,
            executor=paper.executor,
            runner_factory=paper.runner_factory,
            git_runner=paper.git_runner,
            log=paper.log)
        # While the rounds of this challenge are not over, which attempt
        # is delivered is open: the next run of the paper goes on with
        # them. So it is when the pause switch ended them, or what was left
        # of the paper's budget, which bounds the steps that an
        # Orchestrator decides.
        unfinished = outcome.paused or outcome.capped
        _record_attempts(paper, question, outcome, final=not unfinished)
        if unfinished:
            paper.save()
            raise paper_record.Stop(outcome.ended)
        said = searched.from_attempts(outcome.challenge, outcome.attempts)
        carried = solve_delivery.carried(
            paper.root, outcome,
            solve_delivery.delivered(paper.root, outcome.challenge))
        entry = {
            'question': question,
            'attempts': len(outcome.attempts),
            'crossing': outcome.crossing,
            'obstacles': {
                side: _last_obstacle(outcome.attempts, side)
                for side in solve.directions(
                    challenges.load(paper.root, name, question))
                if side not in outcome.best
            } if not outcome.crossing else {},
            'pending': [{
                **outcome.best[side], _CARRIED: carried[side].dump()
            } for side in sorted(outcome.best)],
            'solutions': [],
            'searched': said,
        }
        paper.state.solved.append(entry)
        paper.save()
        if outcome.crossing:
            raise paper_record.Stop(outcome.crossing + _GO_ON)
        _deliver_pending(paper, entry)


def _later_stage(paper: Any) -> str | None:
    """The stage in progress if it comes after this one: a research round
    or the seal of a claim that is not a solution."""
    stage = str((paper.state.in_progress or {}).get('stage', ''))
    kind, _, unit = stage.partition(' ')
    if kind == _RESEARCH:
        return stage
    if (kind == _SEAL and unit.startswith(f'{paper.domain}:') and
            solutions.find(paper.root,
                           unit.split(':', 1)[1]) is None):
        return stage
    return None


def _last_obstacle(attempts: Sequence[dict], side: str) -> str:
    """The obstacle that the last attempt in a direction named."""
    said = [
        attempt.get('obstacle') or ''
        for attempt in attempts
        if attempt['side'] == side
    ]
    return said[-1] if said else ''


def _record_attempts(paper: Any,
                     question: str,
                     outcome: solve.SolveOutcome,
                     final: bool = True) -> None:
    """Notes the Solvers' runs: a delivered solution's under the line of its
    stage, the others under the challenge's, with the planners' and the
    Advisors' runs.

    Args:
        paper: The paper.
        question: The question of the challenge.
        outcome: What the scheduler found.
        final: Whether the rounds on the challenge are over. While they are
            not, every run is noted under the challenge's line, since a
            later round may beat what holds now; the run of what is
            delivered moves to the line of its stage once they are.
    """
    name = paper.domain
    kept = {
        entry['run_id']: entry['claim'] for entry in outcome.best.values()
    } if final else {}
    seen = {run for runs in paper.state.runs.values() for run in runs}
    own = f'{SOLVE} {name}@{question}'
    for attempt in outcome.attempts:
        run_id = attempt.get('run_id')
        if not run_id:
            continue
        line = f'{SOLVE} {name}:{kept[run_id]}' if run_id in kept else own
        if run_id in seen:
            # Noted under the challenge's line when the rounds stopped.
            if line == own or run_id not in paper.state.runs.get(own, ()):
                continue
            paper.state.runs[own].remove(run_id)
        paper.record_runs(line, [run_id])
    # The planners', the Advisors' and the searches' runs, and the
    # Orchestrator's that decided the steps, are the challenge's, whatever
    # their rounds found.
    around = [
        entry['run_id']
        for entry in (*outcome.plans, *outcome.advice, *outcome.searches)
    ]
    for step in outcome.steps:
        around += step.get('runs') or ()
    for run_id in dict.fromkeys(around):
        if run_id not in seen:
            paper.record_runs(f'{SOLVE} {name}@{question}', [run_id])


def _resume(paper: Any) -> None:
    """Goes on with a solution's stage, or its seal's, that stopped halfway.

    It was merged if its line is a merged stage's, and only its note is
    missing. It stopped on its way if HEAD is still on its branch, and goes
    on there. Otherwise its merge failed the checks of the gate, which put
    HEAD back on the paper's branch: it stays on its branch, and the paper
    goes on without it.
    """
    found = paper.state.in_progress or {}
    stage = str(found.get('stage', ''))
    kind, _, unit = stage.partition(' ')
    if kind not in (SOLVE, _SEAL) or not unit.startswith(f'{paper.domain}:'):
        return
    claim = unit.split(':', 1)[1]
    if kind == _SEAL and solutions.find(paper.root, claim) is None:
        return  # A claim's seal, which the research stage goes on with.
    branch = found['branch']
    if stage in paper_record.merged_stages(paper.repository, paper.branch):
        paper.state.in_progress = None
        paper.save()
        if kind == SOLVE:
            _delivered(paper, claim)
            _seal_solution(paper, claim)
        else:
            _mark(paper, claim, sealed=True)
        return
    if paper.repository.branch() == branch:
        if kind == _SEAL:
            if paper.check_branch(branch):
                paper.merge(branch, stage, _seal_subject(claim))
                _mark(paper, claim, sealed=True)
            else:
                _seal_solution(paper, claim)
        return  # A solution goes on in _deliver_pending, on this branch.
    why = f'the {kind} stage of {claim} fails the checks of the gate'
    if kind == SOLVE:
        best = _delivered(paper, claim, keep=False)
        if best and _exists(paper, best['branch']):
            paper.repository.git('branch', '-q', '-D', best['branch'])
    else:
        _mark(paper, claim, why=why)
    paper.leave(branch, why, unit=unit)


def _exists(paper: Any, branch: str) -> bool:
    return bool(paper.repository.git('branch', '--list', branch))


def _delivered(paper: Any, claim: str, keep: bool = True) -> dict | None:
    """Takes a best attempt out of the ones still to deliver; notes it as a
    delivered solution if ``keep``, and the runs that went with it as
    delivered, so that no later solution takes them along. Returns it, or
    None."""
    for entry in paper.state.solved:
        for best in entry['pending']:
            if best['claim'] != claim:
                continue
            entry['pending'].remove(best)
            if keep:
                entry['solutions'].append({
                    'claim': best['claim'],
                    'side': best['side'],
                    'value': best['value'],
                    'sealed': False,
                    'why': None,
                })
                solve_delivery.note_delivered(
                    paper.root, f'{paper.domain}@{entry["question"]}',
                    solve_delivery.load(best.get(_CARRIED)).taken)
            paper.save()
            return best
    return None


def _deliver_pending(paper: Any, entry: dict) -> None:
    """Merges and seals each best attempt of a challenge not delivered yet."""
    while entry['pending']:
        best = entry['pending'][0]
        if not _exists(paper, best['branch']):
            paper.log(f'{best["branch"]} is gone, so {best["claim"]} is not '
                      'delivered')
            _delivered(paper, best['claim'], keep=False)
            continue
        _deliver_solution(paper, entry['question'], best)
        _delivered(paper, best['claim'])
        _seal_solution(paper, best['claim'])
        paper.repository.git('branch', '-q', '-D', best['branch'])


def _deliver_solution(paper: Any, question: str, best: dict) -> None:
    """Merges a verified attempt in a ``solve`` stage: its files, taken from
    its commit, and what it carries of how it was made (module docstring),
    in one commit on a branch from the paper's tip."""
    name = paper.domain
    claim = best['claim']
    line = f'{SOLVE} {name}:{claim}'
    side = paper.side(line, claim)
    repository = paper.repository
    files = [
        path for _, _, path in solve_checks.changes(repository, best['base'],
                                                    best['commit'])
    ]
    repository.git('checkout', best['commit'], '--', *files)
    carried = solve_delivery.load(best.get(_CARRIED))
    unit_dir = solve_delivery.write(paper.root, claim, carried)
    paper.log(f'{name}:{claim}: its result carries the records of '
              f'{len(carried.runs)} run(s) and {len(carried.searched)} line(s) '
              'of what was searched' +
              (f'; left out: {", ".join(sorted(carried.left_out))}' if carried.
               left_out else ''))
    subject = _subject(
        f'Solve {question}: {best["side"]} {best["value"] or ""}'.rstrip(),
        f'Solve {question}: {best["side"]}')
    repository.commit(
        f'{subject}\n\nSolver run {best["run_id"]} proved it, and auto-solve '
        'audited it again in a fresh work tree. The records of its runs are '
        'as its contributor reports them.', [*files, unit_dir])
    paper.merge(
        side, line,
        _subject(f'Merge the solution {claim}',
                 f'Merge a solution of {question}'))


def _seal_solution(paper: Any, claim: str) -> None:
    """Seals a merged solution in a stage of its own."""
    unit = f'{paper.domain}:{claim}'
    line = f'seal {unit}'
    side = paper.side(line, claim)
    outcome = seal_solutions.seal_solutions(paper.root,
                                            delivery.COMMIT,
                                            runner_factory=paper.runner_factory,
                                            git_runner=paper.git_runner,
                                            environ=paper.environ,
                                            log=paper.log,
                                            claims=[unit])
    if unit in outcome.sealed:
        paper.merge(side, line, _seal_subject(claim))
        _mark(paper, claim, sealed=True)
        return
    why = (outcome.failed.get(unit) or outcome.skipped.get(unit) or
           'seal-solutions did not find it')
    paper.drop(side)
    _mark(paper, claim, why=why)


def _subject(text: str, shorter: str) -> str:
    """A commit's subject: the text, or a shorter one past the limit."""
    return text if len(text) <= _SUBJECT else shorter[:_SUBJECT]


def _seal_subject(claim: str) -> str:
    return _subject(f'Merge the seal of {claim}',
                    'Merge the seal of a solution')


def _mark(paper: Any, claim: str, **fields) -> None:
    """Notes how a delivered solution's stages ended."""
    for entry in paper.state.solved:
        for found in entry['solutions']:
            if found['claim'] == claim:
                found.update(fields)
    paper.save()


def audit_problems(paper: Any, statuses: dict[str, str]) -> list[str]:
    """The problems of the final audit with the sealed solutions: each must
    still be proved."""
    problems = []
    for entry in paper.state.solved:
        for found in entry['solutions']:
            theorem = (f'{solutions.namespace(paper.domain, found["claim"])}.'
                       f'{solutions.THEOREM}')
            if found['sealed'] and theorem in statuses and statuses[
                    theorem] != lean_audit.PROVED:
                problems.append(f'{theorem}: the solution {found["claim"]} is '
                                f'sealed, but its theorem is '
                                f'{statuses[theorem]}')
    return problems
