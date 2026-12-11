"""Solving a sealed challenge with Solvers in parallel: ``--auto-solve``.

The scheduler starts no model of its own and judges no mathematics. It
hands out work, checks what comes back and keeps the best; the Solvers
(``agents/roles/solver.md``) choose what to prove.

Directions
==========

A challenge of a bound has a direction per side it states, ``lower`` and
``upper``; a conjecture has two, ``proof`` and ``refutation``, and is
settled by the first of them that holds. A Solver chooses the value it
proves.

Steps
=====

The work on a challenge is a task of the executor (``executor``), and what
it does is a row of steps, each one an action: an Advisor's run, a
planner's, a search of the literature, a round of Solvers, or the stop.
Which of them are allowed before a step, what the fixed order chooses, and
what an Orchestrator may choose in its place with ``orchestrator``, is in
``solve_steps``; this module carries the steps out. Every step is kept in
the file of the attempts, and a step that was carried out is not repeated:
run again, the task goes on after it.

Rounds
======

A round as the scheduler deals it gives every open direction one Solver,
and the places left of ``solvers`` to the open directions in turn
(``runs_a_round``); at most ``solvers`` run at once. A decision may name
another split (``sides``): any number of Solvers from one to that many,
each in a direction of the challenge.

Each Solver works in a work tree of its own, on an ``agent/`` branch that
leaves the base, the paper's tip (``seal_solutions.fresh_tree``). Freeze
protection records and restores the modes of the protected files of the
tree it guards, and two runs in one tree would undo it for each other. The
run's files are copied into the root's ``runs/`` before the tree goes, where
the record of the paper looks for them.

The brief
=========

A Solver's task (``solve_briefs``) names the challenge and its direction,
the best value that a solution on the base or an earlier attempt proves on
each side, and the method, the obstacle and what was searched without
success of each earlier attempt in that direction, from the lines that end
its run. A verified attempt's branch stays, so that a later Solver can read
its proof with ``git show``. The runs that a Solver started are kept with
its own. Where an informal result stands in its direction, the brief names
its proof, for the Solver to prove its lemmas in Lean, and the planner
reads the same line. With notes of an Advisor in force, the brief has them
(below, "Advice").

Planning
========

With ``planning``, a round that is worth a plan starts with one planner's
run, which gives each Solver of the round a route: a method family and its
first step (``solve_planning``). A Solver's brief then has its route and
the families of the other Solvers of the round. A route is advice: the
Solver may leave it, and the checks below are the same. The planner may
split the Solvers between the directions otherwise than the scheduler
deals them. Its run is recorded with the round (``plans`` in the file of
the attempts) and counts for the budget; without a plan that passes its
check the round runs with plain briefs. A plan stays in force for its
round: started again, the scheduler uses it and asks no second planner.

Advice
======

With ``advisor``, a round that follows an attempt that ran and did not
hold, and that no Advisor has read, starts with one Advisor's run, before
the planner's: it reads how those attempts went and is asked for a few
notes on the process, none on the mathematics (``solve_advice``). The
notes replace the notes of the challenge, which are kept beside the file
of the attempts, and every later brief has them. Its run is recorded with
the round (``advice`` in the file of the attempts) and counts for the
budget. Without an advice that passes its check the notes in force stay,
and the next round asks again; the round runs either way. The notes in
force are in every brief whatever ``advisor`` says: the option decides
only whether an Advisor runs.

Checking
========

No Solver's word counts. An attempt holds only if (``solve_checks``)

1.  its branch adds exactly one solution, of this challenge, in this
    direction and without a hypothesis, and changes no other file;
2.  ``solutions.check`` passes on it, and a proof that comes with the
    data of a certificate checked in Lean is what ``certificate-proof``
    writes from it (``lean_certificates.problems``);
3.  a proof: the audit, in a fresh work tree of its commit and with an
    environment that holds no credentials, proves its theorem from the
    standard axioms alone, as ``seal-solutions`` will; a certificate: the
    domain's checker accepts it;
4.  its value beats the best of its side strictly, as the gate's race asks
    (``ci/gate/solution_rules.py``).

The best of each direction is kept. If the best lower value exceeds the
best upper one, or equals it where the lower side is strict, the challenge
cannot mean what it says: nothing is kept, and the outcome says so.

Every attempt is recorded in ``runs/solve/<domain>@<question>.json``, which
is not committed; run again on the same challenge, the scheduler goes on
from the rounds it ran. What an attempt says it searched without success
is kept with it as ``searched``; the pipelines that deliver the attempts
keep it in the repository, as reported (``loopgt.records.searched``).
"""

from collections.abc import Mapping, Sequence
import concurrent.futures
import contextlib
import dataclasses
import fractions
import pathlib

from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import settled
from loopgt.core import solutions
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import delivery
from loopgt.pipelines import executor as executor_lib
from loopgt.pipelines import inbox
from loopgt.pipelines import orchestrator
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_briefs
from loopgt.pipelines import solve_checks
from loopgt.pipelines import solve_literature
from loopgt.pipelines import solve_planning
from loopgt.pipelines import solve_state
from loopgt.pipelines import solve_steps
from loopgt.records import lean_certificates

SOLVER_ROLE = 'solver'
DEFAULT_SOLVERS = 2
DEFAULT_ROUNDS = 2


@dataclasses.dataclass(frozen=True)
class SolveOptions:
    """Options of the scheduler.

    Attributes:
        solvers: How many Solvers run at once, at most.
        rounds: How many rounds to run.
        permission: Permission level of every Solver, or None for the
            environment's.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        bot: The Solvers act on GitHub as the bot.
        budget: The weighted tokens that the runs of this invocation may
            use (``budget``), or None for no limit. Past it, no further
            round starts.
        planning: Start a planner before each round that is worth a plan
            (module docstring, "Planning").
        advisor: Start an Advisor before each round that follows an attempt
            that did not hold (module docstring, "Advice").
        orchestrator: The Orchestrator decides each step in place of the
            default policy (module docstring, "Steps"). ``planning`` and
            ``advisor`` then say only what the default policy does where
            the Orchestrator gives no decision.
    """
    solvers: int = DEFAULT_SOLVERS
    rounds: int = DEFAULT_ROUNDS
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    budget: int | None = None
    planning: bool = True
    advisor: bool = False
    orchestrator: bool = False


@dataclasses.dataclass(frozen=True)
class SolveOutcome:
    """What the scheduler found on one challenge.

    Attributes:
        challenge: The challenge, ``<domain>@<question>``.
        best: The best verified attempt of each direction that beats the
            base: its ``side``, ``claim``, ``value``, ``branch``, ``commit``
            and ``run_id``. Empty if the sides cross.
        attempts: Every attempt, in the order they ran (module docstring).
        crossing: Why the sides cannot both hold, or ''.
        run_ids: The runs of this invocation: the Solvers', the planners'
            and the Advisors'.
        plans: The plan of each round that had a planner's run: its
            ``base`` and ``round``, its ``run_id`` and its ``routes``, none
            if the plan was not used.
        advice: The advice of each round that had an Advisor's run: its
            ``base`` and ``round``, its ``run_id`` and its ``notes``, None
            if the advice was not used.
        steps: Every step of the task (module docstring, "Steps"): its
            ``base`` and the ``round`` it came before or was, its
            ``action`` and ``arguments``, who decided it (``by``) and
            ``why``, the ``runs`` of the decision and its ``result``.
        searches: Each literature search: its ``base`` and ``round``, its
            ``run_id``, and its ``conclusion``, ``summary`` and
            ``findings``, None and none if what it wrote was not used.
        ended: Why this invocation ended, as its last step says.
        paused: Whether the pause switch ended it (``executor``): its
            rounds are then not over.
        capped: Whether the cap ended it, with something left to start.
    """
    challenge: str
    best: dict[str, dict]
    attempts: tuple[dict, ...]
    crossing: str
    run_ids: tuple[str, ...]
    plans: tuple[dict, ...] = ()
    advice: tuple[dict, ...] = ()
    steps: tuple[dict, ...] = ()
    searches: tuple[dict, ...] = ()
    ended: str = ''
    paused: bool = False
    capped: bool = False


@dataclasses.dataclass(frozen=True)
class _Job:
    """One Solver's run: its direction, its branch, its task, and the
    family of its route if the round has a plan."""
    number: int
    side: str
    branch: str
    task: str
    family: str = ''


STATE_DIR = solve_state.STATE_DIR
VERIFIED = solve_state.VERIFIED
NOT_VERIFIED = solve_state.NOT_VERIFIED
CLOSING_KEYS = solve_state.CLOSING_KEYS
# What other modules read of the record and of the values (``solve_state``).
directions = solve_state.directions
runs_a_round = solve_state.runs_a_round
state_path = solve_state.state_path
dealt = solve_state.dealt
rounds_planned = solve_state.rounds_planned
rounds_advised = solve_state.rounds_advised
rounds_run = solve_state.rounds_run
standing = solve_state.standing
beats = solve_state.beats
crossing = solve_state.crossing
closing_lines = solve_state.closing_lines


@contextlib.contextmanager
def _trees(root: pathlib.Path, repository: delivery.Repository, base: str,
           jobs: Sequence[_Job]):
    """Yields a fresh work tree for each job, on its branch from base."""
    with contextlib.ExitStack() as stack:
        yield [
            stack.enter_context(
                seal_solutions.fresh_tree(root, repository, base, job.branch))
            for job in jobs
        ]


def _output(root: pathlib.Path, run_id: str) -> str:
    try:
        return (root / paths.RUNS_DIR / run_id /
                run_record.OUTPUT_NAME).read_text(encoding='utf-8',
                                                  errors='replace')
    except OSError:
        return ''


@dataclasses.dataclass
class _Scheduler:
    """One invocation of ``solve``."""
    root: pathlib.Path
    challenge: challenges.Challenge
    base: str
    options: SolveOptions
    environ: Mapping[str, str] | None
    executor: runner.Executor
    runner_factory: seal_solutions.RunnerFactory
    repository: delivery.Repository
    git_runner: delivery.Runner
    log: pipeline.Log
    state: dict
    run_ids: list[str] = dataclasses.field(default_factory=list)
    # Why nothing but ``stop`` is on the menu for the rest of this
    # invocation, or ''.
    halted: str = ''

    @property
    def domain(self) -> str:
        """The challenge's domain."""
        return self.challenge.domain

    @property
    def unit(self) -> str:
        """The challenge, ``<domain>@<question>``."""
        return self.challenge.unit

    def best(self) -> dict[str, dict]:
        """The best of each direction, from the base or a verified attempt
        whose branch is still there."""
        found = {}
        here = standing(self.root, self.domain, self.challenge.question)
        for side in directions(self.challenge):
            entries = [*here.get(side, [])]
            entries += [
                attempt for attempt in self.state['attempts']
                if attempt['side'] == side and
                attempt['outcome'] == VERIFIED and attempt.get(
                    'base') == self.base and self._exists(attempt['branch'])
            ]
            value = solve_state.best_value(
                side, [entry['value'] for entry in entries])
            for entry in entries:
                if entry['value'] == value:
                    found[side] = entry
                    break
        return found

    def _exists(self, branch: str) -> bool:
        return bool(
            self.repository.git('branch', '--list', '--format=%(refname:short)',
                                branch))

    def settled(self, best: Mapping[str, dict]) -> str:
        """Why the challenge leaves nothing to prove, or '': a conjecture
        that is proved or refuted, or a bound whose sides meet
        (``loopgt.core.settled``)."""
        if self.challenge.kind == challenges.CONJECTURE:
            return ('the conjecture is settled' if solutions.PROOF in best or
                    solutions.REFUTATION in best else '')
        pack = domains.load(self.root, self.domain)
        lean_text = (self.root / challenges.lean_file(
            pack, self.challenge.question)).read_text(encoding='utf-8')
        point = settled.meeting(
            self.challenge, lean_text, {
                side: [fractions.Fraction(entry['value'])]
                for side, entry in best.items()
                if entry['value'] is not None
            })
        return '' if point is None else f'the bounds meet, at {point}'

    def sides(self) -> list[str]:
        """The direction of each Solver of the next round, as the scheduler
        deals them (``dealt``)."""
        return dealt(self.challenge, self.options.solvers)

    def _context(self) -> pipeline.Context:
        """The context of a run that the scheduler starts at the root."""
        return pipeline.make_context(self.root,
                                     self.options.permission,
                                     self.options.allow_unlocked,
                                     environ=self.environ,
                                     executor=self.executor,
                                     log=self.log,
                                     bot=self.options.bot)

    def _notes_file(self) -> pathlib.Path:
        return solve_advice.path(state_path(self.root, self.challenge.unit))

    def advise(self) -> str:
        """Asks an Advisor for notes on the process before the next round
        (module docstring, "Advice"), and puts its notes in force.

        Returns:
            What came of it, in a line.
        """
        attempts = self.state['attempts']
        seen = int(self.state.get('advised') or 0)
        file = self._notes_file()
        text = solve_advice.task(self.challenge,
                                 solve_advice.unread(attempts, seen),
                                 solve_advice.notes(file))
        run_id, advice = solve_advice.make(self._context(), self.repository,
                                           self.challenge, self.base, text)
        if not run_id:
            return 'the Advisor did not run'
        self.run_ids.append(run_id)
        # The run is recorded before its advice is put in force, so that
        # nothing that follows loses it. ``notes`` stays None for an advice
        # that is not in force.
        entry = {
            'base': self.base,
            'round': self.state['rounds'] + 1,
            'run_id': run_id,
            'notes': None
        }
        self.state.setdefault('advice', []).append(entry)
        solve_state.save(self.root, self.state)
        if advice is None:
            return f'the advice of run {run_id} is not used'
        try:
            solve_advice.write(file, self.challenge.unit, run_id, advice.notes)
        except OSError as error:
            self.log(f'{self.challenge.unit}: the advice of run {run_id} is '
                     f'not used, since its notes could not be kept: {error}')
            return f'the advice of run {run_id} is not used'
        # It read what its task listed: the attempts so far.
        entry['notes'] = list(advice.notes)
        self.state['advised'] = len(attempts)
        solve_state.save(self.root, self.state)
        try:
            solve_advice.suggest(self.root, self.challenge.unit, run_id,
                                 advice.suggestions)
        except OSError as error:
            self.log(f'{self.challenge.unit}: the suggestions of run {run_id} '
                     f'could not be kept: {error}')
        self.log(f'{self.challenge.unit}: the Advisor\'s run {run_id} left '
                 f'{len(advice.notes)} note(s) on the process and '
                 f'{len(advice.suggestions)} suggestion(s) for the owner')
        return (f'run {run_id} left {len(advice.notes)} note(s) on the '
                'process, now in force')

    def plan(self, best: Mapping[str, dict],
             sides: Sequence[str]) -> list[solve_planning.Route]:
        """Asks a planner for the routes of the next round (module
        docstring, "Planning").

        Args:
            best: The best of each direction.
            sides: The direction of each Solver of the round, as the plan
                is asked for; the planner may split them otherwise between
                the directions that ``sides`` names.

        Returns:
            A route for each Solver of the round, or none: without a plan,
            or with one that cannot be used.
        """
        attempts = self.state['attempts']
        context = self._context()
        text = solve_planning.task(self.challenge, sides, [
            *solve_briefs.standing_lines(best), *solve_briefs.informal_lines(
                solve_briefs.informal_proofs(self.root, self.challenge))
        ], [
            solve_briefs.earlier_line(attempt, with_side=True)
            for attempt in attempts
        ])
        run_id, routes = solve_planning.make(
            context, self.repository, self.challenge, self.base, text,
            [side for side in directions(self.challenge) if side in sides],
            len(sides))
        if run_id:
            self.run_ids.append(run_id)
            self.state.setdefault('plans', []).append({
                'base': self.base,
                'round': self.state['rounds'] + 1,
                'run_id': run_id,
                'routes': [dataclasses.asdict(route) for route in routes]
            })
            solve_state.save(self.root, self.state)
        return routes

    def routes(self) -> list[solve_planning.Route]:
        """The plan in force for the next round: the routes of the last
        plan that was made for it, none if it has none that can be used."""
        for entry in reversed(self.state.get('plans') or []):
            if (entry.get('base') == self.base and
                    entry.get('round') == self.state['rounds'] + 1):
                try:
                    return [
                        solve_planning.Route(**route)
                        for route in entry.get('routes') or []
                    ]
                except TypeError:
                    return []
        return []

    def searches(self) -> list[dict]:
        """The literature searches on the challenge whose findings are in
        force: those that wrote what passed the check."""
        return [
            entry for entry in self.state.get('searches') or []
            if entry.get('conclusion')
        ]

    def search(self, digest: str) -> str:
        """Runs a literature search and keeps what it found
        (``solve_literature``); on a conclusion that a person has to read,
        ends the rounds of this invocation and says so in the inbox.

        Args:
            digest: The digest of the task, which the search reads.

        Returns:
            What came of it, in a line.
        """
        text = solve_literature.task(self.challenge, digest)
        run_id, found = solve_literature.make(self._context(), self.repository,
                                              self.challenge, self.base, text)
        if not run_id:
            return 'the search did not run'
        self.run_ids.append(run_id)
        entry = {
            'base': self.base,
            'round': self.state['rounds'] + 1,
            'run_id': run_id,
            'attempts': len(self.state['attempts']),
            'conclusion': None,
            'summary': None,
            'findings': []
        }
        self.state.setdefault('searches', []).append(entry)
        solve_state.save(self.root, self.state)
        if found is None:
            return f'what the search of run {run_id} wrote is not used'
        entry.update(conclusion=found.conclusion,
                     summary=found.summary,
                     findings=list(found.findings))
        solve_state.save(self.root, self.state)
        if found.conclusion in solve_literature.STOPPING:
            self.halted = (
                f'the literature search of run {run_id} concludes '
                f'"{found.conclusion}", which a person reads before further '
                'rounds')
            try:
                inbox.add(
                    self.root, self.unit,
                    f'A literature search (run {run_id}) concludes '
                    f'"{found.conclusion}": {found.summary}',
                    'Read the sources it names, and decide whether the '
                    'baseline of the challenge, or the question, has to '
                    'change. Nobody checked what the search says of them.',
                    'The rounds of Solvers on the challenge are stopped. '
                    'Running the command again goes on with them.')
            except OSError as error:
                self.log(f'{self.unit}: the inbox could not be written: '
                         f'{error}')
        return (f'run {run_id}: {found.conclusion}, {len(found.findings)} '
                f'finding(s). {found.summary}')

    def jobs(self, best: Mapping[str, dict], sides: Sequence[str],
             routes: Sequence[solve_planning.Route]) -> list[_Job]:
        """The runs of the next round: a Solver for each of ``sides``, the
        first with the first of ``routes`` and so on, if the round has a
        plan."""
        found = []
        number = len(self.state['attempts'])
        proofs = solve_briefs.informal_proofs(self.root, self.challenge)
        noted = solve_advice.notes(self._notes_file())
        found_in_print = solve_literature.finding_lines(self.searches())
        for index, side in enumerate(sides):
            number += 1
            earlier = [
                attempt for attempt in self.state['attempts']
                if attempt['side'] == side
            ]
            branch = self.repository.free_name(
                f'{delivery.AGENT_PREFIX}solve-'
                f'{delivery.slug(self.challenge.question)}-{side}-'
                f'{delivery.stamp()}-{number}')
            route = routes[index] if routes else None
            others = [
                other for place, other in enumerate(routes) if place != index
            ]
            found.append(
                _Job(
                    number, side, branch,
                    solve_briefs.brief(self.challenge, side, best, earlier,
                                       route, others, proofs, noted,
                                       found_in_print),
                    route.family if route else ''))
        return found

    def run(self, job: _Job, tree: pathlib.Path) -> run_record.RunRecord:
        """Runs one Solver in its work tree."""
        context = pipeline.make_context(tree,
                                        self.options.permission,
                                        self.options.allow_unlocked,
                                        environ=self.environ,
                                        executor=self.executor,
                                        log=self.log,
                                        bot=self.options.bot)
        return pipeline.run_role(context, SOLVER_ROLE, job.task)

    def check(self, job: _Job, record: run_record.RunRecord,
              best: Mapping[str, dict]) -> dict:
        """Checks an attempt (module docstring, "Checking") and returns its
        entry."""
        lines = closing_lines(_output(self.root, record.run_id))
        attempt = {
            'number': job.number,
            'base': self.base,
            'side': job.side,
            'branch': job.branch,
            'run_id': record.run_id,
            'outcome': NOT_VERIFIED,
            'claim': None,
            'value': None,
            'commit': None,
            'problems': [],
            'method': lines.get('METHOD', ''),
            'obstacle': lines.get('OBSTACLE', ''),
            'said': lines.get('ATTEMPT', ''),
            'searched': lines.get('SEARCHED', ''),
        }
        if not record.ok:
            attempt['problems'] = [f'the run is {record.status}']
            return attempt
        commit = self.repository.git('rev-parse', job.branch)
        found = solve_checks.changes(self.repository, self.base, commit)
        if not found:
            attempt['problems'] = ['it commits nothing']
            return attempt
        attempt['commit'] = commit
        problems = solve_checks.change_problems(found)
        if problems:
            attempt['problems'] = problems
            return attempt
        with seal_solutions.sandbox(self.environ) as env, \
                seal_solutions.fresh_tree(self.root, self.repository,
                                          commit) as tree:
            solution, problems = solve_checks.found_solution(
                tree, self.domain, [path for _, _, path in found])
            if not problems:
                problems += solve_checks.lint_problems(tree, self.base, commit,
                                                       job.branch, env)
            if solution is not None:
                attempt['claim'] = solution.claim
                attempt['value'] = (None if solution.value is None else str(
                    solution.value))
                problems += self._kind_problems(job, solution)
                if not problems:
                    problems += solutions.check(tree, self.domain,
                                                solution.claim)
                    problems += lean_certificates.problems(tree, solution)
                if not problems:
                    problems += self._holds(tree, solution, env)
        if not problems:
            others = [best[job.side]['value']] if job.side in best else []
            if job.side in best and not beats(job.side, attempt['value'],
                                              others):
                problems.append(
                    f'it does not beat the best {job.side}, '
                    f'{best[job.side].get("value") or "a settlement"}')
        attempt['problems'] = problems
        if not problems:
            attempt['outcome'] = VERIFIED
        return attempt

    def _kind_problems(self, job: _Job,
                       solution: solutions.Solution) -> list[str]:
        problems = []
        if solution.question != self.challenge.question:
            problems.append(f'it solves {solution.challenge}, not '
                            f'{self.challenge.unit}')
        if solution.side != job.side:
            problems.append(f'its side is {solution.side}, not {job.side}')
        if solution.assuming:
            problems.append('it is a reduction, which auto-solve does not take')
        return problems

    def _holds(self, tree: pathlib.Path, solution: solutions.Solution,
               env: Mapping[str, str]) -> list[str]:
        """Step 3 of "Checking": the proof or the certificate."""
        if solution.certificate:
            problems = solutions.certificate_problems(tree, solution)
            if problems:
                return problems
            verdict = certificates.verify_file(tree,
                                               tree / solution.certificate)
            return [] if verdict.valid else [
                f'the checker rejects its certificate: {verdict.reason}'
            ]
        return solve_checks.proof_problems(tree, solution,
                                           self.runner_factory(env))

    def round(self, sides: Sequence[str],
              routes: Sequence[solve_planning.Route]) -> str:
        """Runs one round and records its attempts.

        Args:
            sides: The direction of each Solver of the round.
            routes: The route of each, in the same order, if the round has
                a plan.

        Returns:
            What came of it, in a line.
        """
        jobs = self.jobs(self.best(), sides, routes)
        self.log(f'{self.challenge.unit}: round {self.state["rounds"] + 1}, '
                 f'{len(jobs)} Solver(s): ' +
                 ', '.join(job.side + (f' ({job.family})' if job.family else '')
                           for job in jobs))
        try:
            with _trees(self.root, self.repository, self.base, jobs) as trees:
                with concurrent.futures.ThreadPoolExecutor(
                        max_workers=self.options.solvers) as pool:
                    records = list(pool.map(self._run_one, jobs, trees))
                for tree, record in zip(trees, records):
                    if isinstance(record, run_record.RunRecord):
                        self.run_ids.append(record.run_id)
                        pipeline.keep_runs(tree, self.root, record.run_id)
        except BaseException:
            self._drop(jobs)
            raise
        errors = [record for record in records if isinstance(record, Exception)]
        if len(errors) == len(records):
            # Nothing started: a problem of the set-up, not of a Solver.
            self._drop(jobs)
            raise errors[0]
        tampered = solve_checks.packages_problems(self.root, self.git_runner)
        came = []
        for job, record in zip(jobs, records):
            attempt = self._check_one(job, record, tampered)
            attempt.update(round=self.state['rounds'] + 1, family=job.family)
            self.state['attempts'].append(attempt)
            solve_state.save(self.root, self.state)
            came.append(f'{job.side}: {attempt["outcome"]}' +
                        (f', {attempt["value"]}' if attempt['value'] else ''))
            self.log(f'{self.challenge.unit}: {job.side}: run '
                     f'{attempt["run_id"] or "-"}: {attempt["outcome"]}' +
                     (f', {attempt["value"]}' if attempt['value'] else '') +
                     (f' ({"; ".join(attempt["problems"])})'
                      if attempt['problems'] else ''))
            if attempt['outcome'] != VERIFIED and self._exists(job.branch):
                self.repository.git('branch', '-q', '-D', job.branch)
        self.state['rounds'] += 1
        solve_state.save(self.root, self.state)
        self.prune()
        if tampered:
            raise pipeline.PipelineError(
                'the Lean packages that the work trees share changed during a '
                'round of Solvers, so none of its attempts counts: ' +
                '; '.join(tampered) + '. Restore them (lake) before going on')
        return f'round {self.state["rounds"]}: ' + '; '.join(came)

    def _run_one(self, job: _Job,
                 tree: pathlib.Path) -> run_record.RunRecord | Exception:
        """Runs one Solver; a failure to start is its own, not the round's."""
        try:
            return self.run(job, tree)
        except Exception as error:  # pylint: disable=broad-exception-caught
            return error

    def _check_one(self, job: _Job, record: run_record.RunRecord | Exception,
                   tampered: Sequence[str]) -> dict:
        """Checks one attempt; a check that fails is the attempt's."""
        if isinstance(record, Exception):
            return self._failed(job, None,
                                [f'the Solver did not start: {record}'])
        if tampered:
            return self._failed(job, record.run_id, list(tampered))
        try:
            return self.check(job, record, self.best())
        except Exception as error:  # pylint: disable=broad-exception-caught
            return self._failed(job, record.run_id,
                                [f'the check did not end: {error}'])

    def _failed(self, job: _Job, run_id: str | None,
                problems: list[str]) -> dict:
        """The entry of an attempt that cannot count."""
        return {
            'number': job.number,
            'base': self.base,
            'side': job.side,
            'branch': job.branch,
            'run_id': run_id,
            'outcome': NOT_VERIFIED,
            'claim': None,
            'value': None,
            'commit': None,
            'problems': problems,
            'method': '',
            'obstacle': '',
            'said': '',
            'searched': '',
        }

    def _drop(self, jobs: Sequence[_Job]) -> None:
        """Deletes the branches of jobs."""
        for job in jobs:
            if self._exists(job.branch):
                self.repository.git('branch', '-q', '-D', job.branch)

    def outcome(self) -> SolveOutcome:
        """The outcome of the rounds run: the best verified attempt of each
        direction, unless the directions cross."""
        best = self.best()
        found = crossing(self.challenge, best)
        if found:
            self.log(found)
        kept = {} if found else {
            side: {
                key: entry[key] for key in ('side', 'claim', 'value', 'branch',
                                           'commit', 'run_id', 'base')
            } for side, entry in best.items() if entry.get('branch')
        }
        return SolveOutcome(challenge=self.challenge.unit,
                            best=kept,
                            attempts=tuple(self.state['attempts']),
                            crossing=found,
                            run_ids=tuple(self.run_ids),
                            plans=tuple(self.state.get('plans') or ()),
                            advice=tuple(self.state.get('advice') or ()),
                            steps=tuple(self.state.get('steps') or ()),
                            searches=tuple(self.state.get('searches') or ()))

    def prune(self) -> None:
        """Deletes the branches of verified attempts that a better one
        beats, so that only the best of each direction stays."""
        kept = {entry.get('branch') for entry in self.best().values()}
        for attempt in self.state['attempts']:
            branch = attempt['branch']
            if (attempt['outcome'] == VERIFIED and branch not in kept and
                    self._exists(branch)):
                self.repository.git('branch', '-q', '-D', branch)


def roles(options: SolveOptions) -> tuple[str, ...]:
    """The roles that the scheduler starts with these options: with an
    Orchestrator, every role that an action of the menu starts."""
    found = [SOLVER_ROLE]
    if options.planning or options.orchestrator:
        found.append(solve_planning.PLANNER_ROLE)
    if ((options.advisor or options.orchestrator) and
            solve_advice.ADVISOR_ROLE not in found):
        found.append(solve_advice.ADVISOR_ROLE)
    if options.orchestrator:
        found += [solve_literature.ROLE, orchestrator.ROLE]
    return tuple(found)


def _calibrated(root: pathlib.Path, domain: str,
                question: str) -> challenges.Challenge:
    """Loads a challenge that Solvers may start on.

    Raises:
        PipelineError: If it cannot be read or is not calibrated.
    """
    try:
        challenge = challenges.load(root, domain, question)
    except challenges.ChallengeError as error:
        raise pipeline.PipelineError(str(error)) from error
    if seal.uncalibrated(root, challenge.unit) is not None:
        raise pipeline.PipelineError(
            f'{challenge.unit}: Solvers start only on a sealed or frozen, '
            f'calibrated challenge, since no solution of another is sealed: '
            f'{seal.uncalibrated(root, challenge.unit)}')
    return challenge


def _require_packages(root: pathlib.Path, git_runner: delivery.Runner) -> None:
    """Refuses to start where the Lean packages are not as the manifest
    says: no attempt could be checked against them."""
    found = solve_checks.packages_problems(root, git_runner)
    if found:
        raise pipeline.PipelineError(
            'the Lean packages are not as lake-manifest.json says, so no '
            'attempt could be checked against them: ' + '; '.join(found))


def start(
    root: pathlib.Path,
    domain: str,
    question: str,
    options: SolveOptions,
    environ: Mapping[str, str] | None = None,
    executor: runner.Executor = runner.run_subprocess,
    runner_factory: seal_solutions.RunnerFactory = seal_solutions.
    subprocess_runner,
    git_runner: delivery.Runner = delivery.run_subprocess,
    log: pipeline.Log = pipeline.log_to_stderr,
    attempts: bool = True,
    started: list[str] | None = None
) -> tuple[solve_steps.Task, pipeline.Context]:
    """Checks that the steps on a challenge can start, and returns their
    task with the context of its runs; the arguments and what is raised are
    those of ``solve``. Nothing has started when it returns. Without
    ``attempts``, for a caller that checks no attempt, the Lean packages
    are not looked at."""
    if options.solvers < 1 or options.rounds < 0:
        raise pipeline.PipelineError(
            'solvers is a number from 1, and rounds a number from 0')
    if options.budget is not None and options.budget <= 0:
        raise pipeline.PipelineError('a budget is above 0')
    challenge = _calibrated(root, domain, question)
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    # The permission of each role, checked before any tree is made.
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ=environ,
                                    executor=executor,
                                    log=log,
                                    bot=options.bot,
                                    roles=roles(options))
    if attempts:
        _require_packages(root, git_runner)
    base = repository.git('rev-parse', 'HEAD')
    return solve_steps.Task(
        _Scheduler(root,
                   challenge,
                   base,
                   options,
                   environ,
                   executor,
                   runner_factory,
                   repository,
                   git_runner,
                   log,
                   solve_state.load(root, challenge.unit, base),
                   run_ids=[] if started is None else started)), context


def solve(root: pathlib.Path,
          domain: str,
          question: str,
          options: SolveOptions = SolveOptions(),
          environ: Mapping[str, str] | None = None,
          executor: runner.Executor = runner.run_subprocess,
          runner_factory: seal_solutions.RunnerFactory = seal_solutions.
          subprocess_runner,
          git_runner: delivery.Runner = delivery.run_subprocess,
          log: pipeline.Log = pipeline.log_to_stderr,
          started: list[str] | None = None) -> SolveOutcome:
    """Runs the steps of the Solvers on a sealed challenge, from HEAD.

    Args:
        root: Repository root, a clean work tree whose HEAD is the base.
        domain: The domain.
        question: The question of the challenge.
        options: How many Solvers, how many rounds, who decides the steps,
            and the flags of the runs.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        runner_factory: Returns the runner of Lean for the environment of
            the audit; tests replace it.
        git_runner: Replaces git in tests.
        log: Receives progress lines.
        started: A list that takes each run of this invocation when it
            has ended, for a caller that must know of them even if this
            raises.

    Returns:
        The outcome (module docstring).

    Raises:
        PipelineError: If the challenge cannot be read or is not
            calibrated (``seal.uncalibrated``), the options do not fit, the
            work tree has changes, or a Solver cannot start.
        run_record.RunRefusedError: If a role would run at a permission
            level that a headless run cannot work at.
    """
    task, context = start(root,
                          domain,
                          question,
                          options,
                          environ,
                          executor,
                          runner_factory,
                          git_runner,
                          log,
                          started=started)
    scheduler = task.scheduler
    ended = executor_lib.run(
        task,
        root,
        cap=options.budget,
        orchestrator=orchestrator.asker(context, scheduler.repository,
                                        scheduler.unit, scheduler.base)
        if options.orchestrator else None,
        log=log)
    return dataclasses.replace(scheduler.outcome(),
                               ended=ended.why,
                               paused=ended.paused,
                               capped=ended.by == executor_lib.CAP)
