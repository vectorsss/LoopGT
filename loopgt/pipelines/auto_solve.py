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
made:

*   the record of its runs, ``results/<claim>/runs.json``, with their
    published files, ``results/<claim>/runs/<run id>/``, which
    ``unit_runs.record_runs`` writes as for every pipeline, without paths of
    the machine or credentials (``run_files``);
*   what the Solvers searched without success,
    ``results/<claim>/searched.json`` (``loopgt.records.searched``).

Each run goes with one solution: the one of its direction, and a run in a
direction without one with the first solution delivered, ``lower`` before
``upper``. The runs they started come with them. The run of a round's
planner (``solve``, "Planning") goes with the first solution delivered that
has an attempt of its round. A run that was voided,
has not ended, or lacks a field that the gate asks of a new entry
(``unit_runs.REQUIRED``) is left out, with what it searched, and the
outcome says so. A run is delivered once: the attempts' file
(``solve.state_path``) names the runs delivered.

The gate takes these records only in the pull request that adds the
solution, as what its contributor reports: it checks their form, not that
the runs happened (``ci/gate/solution_rules.py``). Nothing is delivered
without a verified attempt, since a pull request of failed attempts alone
is not accepted: what the Solvers searched then stays in the attempts'
file, and the outcome lists it.

``deliver``: ``none`` leaves each verified attempt on its scheduler's
branch; ``commit`` writes the solutions' branches; ``push`` also pushes
each; ``pr`` also opens a pull request of each against ``main``.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import os
import pathlib

from loopgt.core import paths
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve
from loopgt.records import searched as searched_lib
from loopgt.records import solution_records
from loopgt.records import unit_runs

# The longest subject of a commit that the gate takes.
_SUBJECT = 72
# What the attempts' file adds to the scheduler's: the runs delivered.
_DELIVERED = 'delivered'
# The outcomes of a run that a record of runs keeps (``unit_runs.OUTCOMES``)
# without the voided one: nothing a voided run made may be used.
_KEPT = (run_record.COMPLETED, run_record.FAILED)


@dataclasses.dataclass(frozen=True)
class AutoSolveOptions:
    """Options of ``auto-solve``.

    Attributes:
        scheduler: The scheduler's options.
        deliver: How far delivery goes, one of ``delivery.LEVELS``.
    """
    scheduler: solve.SolveOptions = solve.SolveOptions()
    deliver: str = delivery.COMMIT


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
    """
    challenge: str
    attempts: int
    crossing: str
    best: dict[str, dict] = dataclasses.field(default_factory=dict)
    solutions: tuple[SolutionDelivered, ...] = ()
    not_delivered: tuple[dict, ...] = ()


def _subject(question: str, best: Mapping[str, str | None]) -> str:
    """The subject of a solution's commit, at most ``_SUBJECT`` long."""
    text = f'Solve {question}: {best["side"]} {best["value"] or ""}'.rstrip()
    return (text if len(text) <= _SUBJECT else
            f'Solve {question}: {best["side"]}'[:_SUBJECT])


def _left_out(record: Mapping[str, object]) -> str:
    """Why a run stays out of a record of runs, or ''."""
    if not record:
        return f'its record is not in {paths.RUNS_DIR}/'
    if record.get('status') not in _KEPT:
        return f'its status is {record.get("status")}'
    missing = unit_runs.missing(unit_runs.entry(record, None))
    if missing:
        return ('it was not recorded with ' + ', '.join(missing) +
                ', which the gate asks of a new entry')
    return ''


@dataclasses.dataclass
class _Delivery:
    """The delivery of one invocation's verified attempts."""
    root: pathlib.Path
    repository: delivery.Repository
    unit: str
    question: str
    level: str
    log: pipeline.Log

    def every(
            self, outcome: solve.SolveOutcome
    ) -> tuple[list[SolutionDelivered], list]:
        """Delivers the best attempt of each direction (module docstring).

        Returns:
            The solutions delivered, and every run delivered so far, by this
            invocation or before it.
        """
        delivered = list(_state(self.root, self.unit).get(_DELIVERED, []))
        found = []
        if self.level == delivery.NONE:
            return found, delivered
        for number, side in enumerate(sorted(outcome.best)):
            attempts = _assigned(outcome, delivered, side, number == 0)
            planners = _planners(outcome, attempts, delivered)
            found.append(self.one(outcome.best[side], attempts, planners))
            delivered += [attempt['run_id'] for attempt in attempts]
            delivered += planners
            _note_delivered(self.root, self.unit, delivered)
        return found, delivered

    def runs(self, attempts: Sequence[dict],
             planners: Sequence[str]) -> tuple[list[str], dict]:
        """The runs of some attempts and of the planners of their rounds,
        with the runs they started, that a record keeps; and each that it
        leaves out, with why."""
        kept, left = [], {}
        own = [*planners, *(attempt['run_id'] for attempt in attempts)]
        for run_id in unit_runs.with_descendants(self.root, own):
            why = _left_out(pipeline.read_record(self.root, run_id))
            if why:
                left[run_id] = why
            else:
                kept.append(run_id)
        return kept, left

    def one(self, best: dict, attempts: Sequence[dict],
            planners: Sequence[str]) -> SolutionDelivered:
        """Writes one solution's branch, from the base, and delivers it."""
        claim = best['claim']
        repository = self.repository
        home = repository.branch() or repository.git('rev-parse', 'HEAD')
        branch = repository.free_name(f'{delivery.AGENT_PREFIX}solve-'
                                      f'{delivery.slug(claim)}')
        kept, left = self.runs(attempts, planners)
        entries = [
            found for found in searched_lib.from_attempts(self.unit, attempts)
            if found['run_id'] in kept
        ]
        unit_dir = solution_records.result_dir(claim)
        files = [
            path for _, _, path in solve.changes(repository, best['base'],
                                                 best['commit'])
        ]
        repository.git('switch', '-q', '-c', branch, best['base'])
        try:
            repository.git('checkout', best['commit'], '--', *files)
            unit_runs.record_runs(self.root, unit_dir,
                                  [(run_id, None) for run_id in kept])
            if entries:
                (self.root / searched_lib.path(claim)).write_text(
                    searched_lib.dump(entries), encoding='utf-8')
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
                                  runs=tuple(kept),
                                  left_out=left,
                                  searched=len(entries))
        self.log(f'{self.unit}: {claim} is on {branch}, with {len(kept)} '
                 f'run(s) and {len(entries)} line(s) of what was searched' +
                 (f'; left out: {", ".join(sorted(left))}' if left else ''))
        return dataclasses.replace(found,
                                   delivered=delivery.publish(
                                       repository, self.level, branch,
                                       [commit] if commit else [],
                                       _subject(self.question, best),
                                       self.body(found, best)))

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


def _state(root: pathlib.Path, unit: str) -> dict:
    """The attempts' file of the scheduler, as it left it."""
    try:
        found = json.loads(
            solve.state_path(root, unit).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    return found if isinstance(found, dict) else {}


def _note_delivered(root: pathlib.Path, unit: str,
                    run_ids: Sequence[str]) -> None:
    """Adds runs to those that the attempts' file names as delivered."""
    state = _state(root, unit)
    if not state:
        return
    state[_DELIVERED] = list(
        dict.fromkeys([*state.get(_DELIVERED, []), *run_ids]))
    text = json.dumps(state, indent=2) + '\n'
    solve.state_path(root, unit).write_text(text, encoding='utf-8')


def _assigned(outcome: solve.SolveOutcome, delivered: Sequence[str], side: str,
              first: bool) -> list[dict]:
    """The attempts whose runs go with the solution of a direction (module
    docstring, "Delivery"); with the first, those of the directions without
    a solution."""
    sides = {side}
    if first:
        sides |= {attempt['side'] for attempt in outcome.attempts}
        sides -= set(outcome.best) - {side}
    found = []
    for attempt in outcome.attempts:
        run_id = attempt.get('run_id')
        if run_id and run_id not in delivered and attempt['side'] in sides:
            found.append(attempt)
    return found


def _planners(outcome: solve.SolveOutcome, attempts: Sequence[dict],
              delivered: Sequence[str]) -> list[str]:
    """The planners' runs that go with a solution: those of the rounds of
    its attempts that no solution carries yet (module docstring,
    "Delivery")."""
    rounds = {
        (attempt.get('base'), attempt.get('round')) for attempt in attempts
    }
    return [
        plan['run_id']
        for plan in outcome.plans
        if (plan.get('base'),
            plan.get('round')) in rounds and plan['run_id'] not in delivered
    ]


def auto_solve(root: pathlib.Path,
               question: str,
               options: AutoSolveOptions = AutoSolveOptions(),
               environ: Mapping[str, str] | None = None,
               executor: runner.Executor = runner.run_subprocess,
               runner_factory: seal_solutions.RunnerFactory = seal_solutions.
               subprocess_runner,
               git_runner: delivery.Runner = delivery.run_subprocess,
               log: pipeline.Log = pipeline.log_to_stderr) -> AutoSolveOutcome:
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

    Returns:
        The outcome (module docstring).

    Raises:
        PipelineError: If this runs inside an agent's run, no register has
            the question, HEAD is not on ``main``, or the scheduler cannot
            start (``solve.solve``).
    """
    environ = os.environ if environ is None else environ
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'auto-solve starts agents and records their runs, which only the '
            'operator does, outside every agent run')
    if options.deliver not in delivery.LEVELS:
        raise pipeline.PipelineError(f'unknown delivery "{options.deliver}"')
    try:
        domain = solution_records.find_domain(root, question)
    except solution_records.SolutionRecordsError as error:
        raise pipeline.PipelineError(str(error)) from error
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
                          log=log)
    found, delivered = _Delivery(root, repository, outcome.challenge, question,
                                 options.deliver, log).every(outcome)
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
                                                       left)))
