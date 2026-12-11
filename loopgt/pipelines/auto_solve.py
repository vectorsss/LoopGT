"""``auto-solve``: Solvers on one challenge, delivered as solutions.

``python -m loopgt auto-solve <question>`` runs the scheduler of a paper's
solve stage (``solve``) on one sealed or frozen, calibrated challenge, from
``main``: Solvers in parallel, each in a work tree of its own, the
scheduler's own audit of every attempt, and the best verified attempt of
each direction. Anyone may run it, a contributor on a fork too, so it seals
nothing, writes no ``LoopGT-Stage:`` line and makes no merge commit. It
starts agents and writes records of runs, so it refuses to run inside an
agent's run.

Delivery
========

For each direction with a verified attempt, unless the sides cross, it
writes the branch of an ordinary solution, ``agent/solve-<claim>``, from the
base: one commit with the attempt's files, which ``new-solution`` wrote and
the Solver proved, and with what its contributor reports of how it was
made: the record of its runs, with their published files, and what the
Solvers searched without success. ``solve_delivery`` writes them and says
which run goes with which solution; the ``solve`` stage of a paper delivers
its solutions with the same (``paper_solve``). The outcome names each run
that a record leaves out, with why.

Nothing is delivered without a verified attempt, since a pull request of
failed attempts alone is not accepted: what the Solvers searched then stays
in the attempts' file, and the outcome lists it.

``deliver``: ``none`` leaves each verified attempt on its scheduler's
branch; ``commit`` writes the solutions' branches; ``push`` also pushes
each; ``pr`` also opens a pull request of each against ``main``.

``merge``: what becomes of such a pull request is the policy's on ``main``
(``ci/policy.json``): the workflow that merges takes one that needs no
person once its checks passed (``docs/ci.md``, "Merging without a
person"). ``wait`` opens each pull request with the label ``hold``, which
keeps it for a person; nothing that a start says can make one merge.
"""

from collections.abc import Mapping
import dataclasses
import json
import os
import pathlib
from typing import Any

from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import actions
from loopgt.pipelines import delivery
from loopgt.pipelines import executor as executor_lib
from loopgt.pipelines import orchestrator
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve
from loopgt.pipelines import solve_checks
from loopgt.pipelines import solve_delivery
from loopgt.records import searched as searched_lib
from loopgt.records import solution_records

# The longest subject of a commit that the gate takes.
_SUBJECT = 72


@dataclasses.dataclass(frozen=True)
class AutoSolveOptions:
    """Options of ``auto-solve``.

    Attributes:
        scheduler: The scheduler's options.
        deliver: How far delivery goes, one of ``delivery.LEVELS``.
        merge: ``delivery.MERGE_AUTO``, or ``delivery.MERGE_WAIT`` to keep
            each pull request it opens for a person (module docstring,
            "Delivery").
    """
    scheduler: solve.SolveOptions = solve.SolveOptions()
    deliver: str = delivery.COMMIT
    merge: str = delivery.MERGE_AUTO


@dataclasses.dataclass(frozen=True)
class SolutionDelivered:
    """One solution that ``auto-solve`` delivered.

    Attributes:
        side: Its direction.
        claim: Its claim.
        value: Its value, or None for a conjecture.
        branch: The branch that holds it.
        commit: Its commit.
        runs: The runs in its record, in order.
        left_out: Each run left out of its record, with why.
        searched: How many entries its ``searched.json`` has.
        delivered: What delivery did.
    """
    side: str
    claim: str
    value: str | None
    branch: str
    commit: str
    runs: tuple[str, ...] = ()
    left_out: dict[str, str] = dataclasses.field(default_factory=dict)
    searched: int = 0
    delivered: delivery.Delivered = delivery.Delivered()


@dataclasses.dataclass(frozen=True)
class AutoSolveOutcome:
    """What ``auto-solve`` did.

    Attributes:
        challenge: The challenge, ``<domain>@<question>``.
        attempts: How many attempts the scheduler has made on it.
        crossing: Why the sides cannot both hold, or ''.
        best: The best verified attempt of each direction (``solve``).
        solutions: Each solution delivered.
        not_delivered: What the Solvers searched without success that no
            solution took along (``searched``): it stays on this machine.
        run_ids: The runs of this invocation, the Solvers' and those
            before a round or a step, without the runs they started.
        ended: Why the rounds of this invocation ended.
        paused: Whether the pause switch ended them: they are not over.
        capped: Whether the cap ended them, with something left to start.
    """
    challenge: str
    attempts: int
    crossing: str
    best: dict[str, dict] = dataclasses.field(default_factory=dict)
    solutions: tuple[SolutionDelivered, ...] = ()
    not_delivered: tuple[dict, ...] = ()
    run_ids: tuple[str, ...] = ()
    ended: str = ''
    paused: bool = False
    capped: bool = False


def _subject(question: str, best: Mapping[str, str | None]) -> str:
    """The subject of a solution's commit, at most ``_SUBJECT`` long."""
    text = f'Solve {question}: {best["side"]} {best["value"] or ""}'.rstrip()
    return (text if len(text) <= _SUBJECT else
            f'Solve {question}: {best["side"]}'[:_SUBJECT])


@dataclasses.dataclass
class _Delivery:
    """The delivery of one invocation's verified attempts."""
    root: pathlib.Path
    repository: delivery.Repository
    unit: str
    question: str
    level: str
    log: pipeline.Log
    hold: bool = False

    def every(
            self, outcome: solve.SolveOutcome
    ) -> tuple[list[SolutionDelivered], list]:
        """Delivers the best attempt of each direction (module docstring).

        Returns:
            The solutions delivered, and every run delivered so far, by this
            invocation or before it.
        """
        delivered = solve_delivery.delivered(self.root, self.unit)
        found = []
        if self.level == delivery.NONE:
            return found, delivered
        for side, carried in solve_delivery.carried(self.root, outcome,
                                                    delivered).items():
            found.append(self.one(outcome.best[side], carried))
            delivered += carried.taken
            solve_delivery.note_delivered(self.root, self.unit, delivered)
        return found, delivered

    def one(self, best: dict,
            carried: solve_delivery.Carried) -> SolutionDelivered:
        """Writes one solution's branch, from the base, and delivers it."""
        claim = best['claim']
        repository = self.repository
        home = repository.branch() or repository.git('rev-parse', 'HEAD')
        branch = repository.free_name(f'{delivery.AGENT_PREFIX}solve-'
                                      f'{delivery.slug(claim)}')
        unit_dir = solution_records.result_dir(claim)
        files = [
            path for _, _, path in solve_checks.changes(
                repository, best['base'], best['commit'])
        ]
        repository.git('switch', '-q', '-c', branch, best['base'])
        try:
            repository.git('checkout', best['commit'], '--', *files)
            solve_delivery.write(self.root, claim, carried)
            commit = repository.commit(
                f'{_subject(self.question, best)}\n\nSolver run '
                f'{best["run_id"]} proved it, and auto-solve audited it again '
                'in a fresh work tree. The records of its runs are as its '
                'contributor reports them.', [*files, unit_dir])
        except BaseException:
            # The work tree was clean: leave it so, and HEAD where it was.
            repository.git('reset', '-q', '--hard')
            repository.git('clean', '-q', '-f', '-d', '--', *files, unit_dir)
            repository.git('checkout', '-q', home)
            repository.git('branch', '-q', '-D', branch)
            raise
        repository.git('checkout', '-q', home)
        repository.git('branch', '-q', '-D', best['branch'])
        found = SolutionDelivered(side=best['side'],
                                  claim=claim,
                                  value=best['value'],
                                  branch=branch,
                                  commit=commit or '',
                                  runs=carried.runs,
                                  left_out=dict(carried.left_out),
                                  searched=len(carried.searched))
        self.log(f'{self.unit}: {claim} is on {branch}, with '
                 f'{len(found.runs)} run(s) and {found.searched} line(s) of '
                 'what was searched' +
                 (f'; left out: {", ".join(sorted(found.left_out))}' if found.
                  left_out else ''))
        return dataclasses.replace(found,
                                   delivered=delivery.publish(
                                       repository,
                                       self.level,
                                       branch, [commit] if commit else [],
                                       _subject(self.question, best),
                                       self.body(found, best),
                                       hold=self.hold))

    def body(self, found: SolutionDelivered, best: Mapping[str, str]) -> str:
        """The description of a solution's pull request."""
        path = f'{solution_records.result_dir(found.claim)}/result.json'
        record = json.loads(
            self.repository.git('show', f'{found.commit}:{path}') or '{}')
        declared = record.get(solution_records.DECLARED) or {}
        title = record.get('title') or found.claim
        label = title.split(':', 1)[0]
        return '\n'.join([
            f'The solution `{found.claim}` of the challenge `{self.unit}`: '
            f'{found.side}' + (f' {found.value}' if found.value else '') + '.',
            '', f'`auto-solve` found it: Solver run `{best["run_id"]}` proved '
            'it, and the scheduler audited it again in a fresh work tree with '
            'no credentials. Its result carries the records of '
            f'{len(found.runs)} run(s), and {found.searched} line(s) of what '
            'the Solvers searched without success, as its contributor reports '
            'them: nothing checks them.', '', f'Question: {label}',
            f'Agent: {declared.get("agent") or "-"}',
            f'Model: {declared.get("model") or "-"}'
        ]) + '\n'


def _domain(root: pathlib.Path, question: str, environ: Mapping[str,
                                                                str]) -> str:
    """Returns the domain of a question, for a command that starts agents.

    Raises:
        PipelineError: If this runs inside an agent's run, or no register
            has the question.
    """
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'auto-solve starts agents and records their runs, which only the '
            'operator does, outside every agent run')
    try:
        return solution_records.find_domain(root, question)
    except solution_records.SolutionRecordsError as error:
        raise pipeline.PipelineError(str(error)) from error


def decide(root: pathlib.Path,
           question: str,
           options: solve.SolveOptions = solve.SolveOptions(),
           environ: Mapping[str, str] | None = None,
           executor: runner.Executor = runner.run_subprocess,
           git_runner: delivery.Runner = delivery.run_subprocess,
           log: pipeline.Log = pipeline.log_to_stderr) -> dict[str, Any]:
    """Asks the Orchestrator once what it would do next on a challenge, and
    carries nothing out: ``auto-solve --decide-only``.

    One run of the Orchestrator reads the digest and the menu of the
    challenge as it stands, from HEAD (``solve_steps``). Its decision is
    checked against the menu and returned beside the one of the default
    policy. No step is kept, no Solver starts and the file of the attempts
    is not written: the only trace is the record of the run. It shows what
    the Orchestrator would do, for the price of one short run.

    Args:
        root: Repository root, a clean work tree whose HEAD is the base.
        question: The question of the challenge.
        options: The options that the steps would have.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        ``challenge``; ``menu``, the names of the actions allowed now;
        ``default``, the decision of the default policy; ``run_id``, the
        Orchestrator's run, None if it did not start; ``orchestrator``, its
        decision, None if it gave none that could be read; and
        ``problems``, why that decision does not pass the menu, if it does
        not.

    Raises:
        PipelineError: If this runs inside an agent's run, no register has
            the question, or the steps could not start (``solve.solve``).
    """
    environ = os.environ if environ is None else environ
    if executor_lib.pause_file(root).exists():
        raise pipeline.PipelineError(
            f'{executor_lib.pause_file(root).relative_to(root)} exists, so '
            'no run starts; remove it to ask the Orchestrator')
    task, context = solve.start(root,
                                _domain(root, question, environ),
                                question,
                                dataclasses.replace(options, orchestrator=True),
                                environ=environ,
                                executor=executor,
                                git_runner=git_runner,
                                log=log,
                                attempts=False)
    scheduler = task.scheduler
    menu = task.menu()
    run_id, decision = None, None
    if actions.names(menu) == [actions.STOP.name]:
        log(f'{task.unit}: the menu holds stop alone, so there is nothing to '
            'decide and no run starts')
    else:
        run_id, decision = orchestrator.make(
            context, scheduler.repository, task.unit, scheduler.base,
            orchestrator.task(task.unit, task.digest(), menu, ()))
    return {
        'challenge':
            task.unit,
        'menu':
            actions.names(menu),
        'default':
            dataclasses.asdict(task.default(menu)),
        'run_id':
            run_id,
        'orchestrator':
            None if decision is None else dataclasses.asdict(decision),
        'problems': [] if decision is None else actions.problems(
            menu, decision),
    }


def auto_solve(root: pathlib.Path,
               question: str,
               options: AutoSolveOptions = AutoSolveOptions(),
               environ: Mapping[str, str] | None = None,
               executor: runner.Executor = runner.run_subprocess,
               runner_factory: seal_solutions.RunnerFactory = seal_solutions.
               subprocess_runner,
               git_runner: delivery.Runner = delivery.run_subprocess,
               log: pipeline.Log = pipeline.log_to_stderr,
               started: list[str] | None = None) -> AutoSolveOutcome:
    """Runs Solvers on a challenge and delivers its solutions.

    Args:
        root: Repository root, a clean work tree on ``main``.
        question: The question of the challenge.
        options: The scheduler's options, and how far delivery goes.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        runner_factory: Returns the runner of Lean for the environment of
            the audit; tests replace it.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.
        started: A list that takes each run of this invocation when it
            has ended (``solve.solve``).

    Returns:
        The outcome (module docstring).

    Raises:
        PipelineError: If this runs inside an agent's run, no register has
            the question, HEAD is not on ``main``, or the scheduler cannot
            start (``solve.solve``).
    """
    environ = os.environ if environ is None else environ
    if options.deliver not in delivery.LEVELS:
        raise pipeline.PipelineError(f'unknown delivery "{options.deliver}"')
    if options.merge not in delivery.MERGES:
        raise pipeline.PipelineError(f'unknown merge mode "{options.merge}"')
    domain = _domain(root, question, environ)
    repository = delivery.Repository(root, git_runner)
    if repository.branch() != delivery.DEFAULT_BRANCH:
        raise pipeline.PipelineError(
            f'start auto-solve on {delivery.DEFAULT_BRANCH}, up to date with '
            'the repository\'s: its solutions are pull requests against it')
    outcome = solve.solve(root,
                          domain,
                          question,
                          options.scheduler,
                          environ=environ,
                          executor=executor,
                          runner_factory=runner_factory,
                          git_runner=git_runner,
                          log=log,
                          started=started)
    found, delivered = _Delivery(
        root, repository, outcome.challenge, question, options.deliver, log,
        options.merge == delivery.MERGE_WAIT).every(outcome)
    left = [
        attempt for attempt in outcome.attempts
        if attempt.get('run_id') and attempt['run_id'] not in delivered
    ]
    return AutoSolveOutcome(
        challenge=outcome.challenge,
        attempts=len(outcome.attempts),
        crossing=outcome.crossing,
        best=outcome.best,
        solutions=tuple(found),
        not_delivered=tuple(searched_lib.from_attempts(outcome.challenge,
                                                       left)),
        run_ids=outcome.run_ids,
        ended=outcome.ended,
        paused=outcome.paused,
        capped=outcome.capped)
