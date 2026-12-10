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

Rounds
======

Each round gives every open direction one Solver, and the places left of
``solvers`` to the open directions in turn (``runs_a_round``); at most
``solvers`` run at once. After ``rounds`` rounds, or once a conjecture is
settled, it stops. With a budget it also stops before the round that
follows the one whose runs spent it (``budget``): a round that started runs
to its end.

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
check the round runs with plain briefs.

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
import json
import pathlib
import re

from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_briefs
from loopgt.pipelines import solve_checks
from loopgt.pipelines import solve_planning
from loopgt.records import lean_certificates
from loopgt.records import unit_runs

SOLVER_ROLE = 'solver'
DEFAULT_SOLVERS = 2
DEFAULT_ROUNDS = 2
STATE_DIR = 'solve'
# What an attempt came to: its solution holds, it does not, or the run did
# not complete.
VERIFIED = 'verified'
NOT_VERIFIED = 'not verified'
# The lines that end a Solver's run (agents/prompts/solver.md).
CLOSING_KEYS = ('ATTEMPT', 'METHOD', 'OBSTACLE', 'SEARCHED')
_CLOSING = re.compile(
    r'^\s*\**(ATTEMPT|METHOD|OBSTACLE|SEARCHED)\**:\**[ \t]*(.*)$', re.M)
_STRICT_LOWER = 'RaisesLowerBound'
_LONGEST_LINE = 400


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
    """
    solvers: int = DEFAULT_SOLVERS
    rounds: int = DEFAULT_ROUNDS
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    budget: int | None = None
    planning: bool = True
    advisor: bool = False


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
    """
    challenge: str
    best: dict[str, dict]
    attempts: tuple[dict, ...]
    crossing: str
    run_ids: tuple[str, ...]
    plans: tuple[dict, ...] = ()
    advice: tuple[dict, ...] = ()


@dataclasses.dataclass(frozen=True)
class _Job:
    """One Solver's run: its direction, its branch, its task, and the
    family of its route if the round has a plan."""
    number: int
    side: str
    branch: str
    task: str
    family: str = ''


def directions(challenge: challenges.Challenge) -> tuple[str, ...]:
    """Returns the directions of a challenge (module docstring)."""
    if challenge.kind == challenges.CONJECTURE:
        return (solutions.PROOF, solutions.REFUTATION)
    return tuple(side for side in challenges.SIDES if side in challenge.sides)


def runs_a_round(challenge: challenges.Challenge, solvers: int) -> int:
    """Returns how many Solvers a round starts on a challenge (module
    docstring, "Rounds")."""
    return max(solvers, len(directions(challenge)))


def state_path(root: pathlib.Path, challenge: str) -> pathlib.Path:
    """Returns where the attempts on a challenge are recorded."""
    return root / paths.RUNS_DIR / STATE_DIR / f'{challenge}.json'


def dealt(challenge: challenges.Challenge, solvers: int) -> list[str]:
    """The direction of each Solver of a round, as the scheduler deals them
    (module docstring, "Rounds")."""
    open_sides = list(directions(challenge))
    return [
        open_sides[i % len(open_sides)]
        for i in range(runs_a_round(challenge, solvers))
    ]


def rounds_planned(root: pathlib.Path, challenge: challenges.Challenge,
                   base: str, solvers: int, rounds: int) -> int:
    """How many of the rounds that a challenge still has from a commit
    start with a planner (module docstring, "Planning"): every one but, at
    most, the first, which has one only if it is worth a plan.

    Args:
        root: Repository root.
        challenge: The challenge.
        base: The commit.
        solvers: How many Solvers run at once.
        rounds: How many rounds the challenge gets from the commit, counting
            those run before.
    """
    state = _load_state(root, challenge.unit, base)
    left = max(rounds - int(state.get('rounds') or 0), 0)
    first = solve_planning.wanted(dealt(challenge, solvers), state['attempts'])
    return left if first else max(left - 1, 0)


def rounds_advised(root: pathlib.Path, challenge: challenges.Challenge,
                   base: str, rounds: int) -> int:
    """How many of the rounds that a challenge still has from a commit may
    start with an Advisor (module docstring, "Advice"): every one but the
    first, which has one only if an attempt that ran and did not hold
    waits for one. A later round has none if every attempt before it held,
    so this is the most.

    Args:
        root: Repository root.
        challenge: The challenge.
        base: The commit.
        rounds: How many rounds the challenge gets from the commit, counting
            those run before.
    """
    state = _load_state(root, challenge.unit, base)
    left = max(rounds - int(state.get('rounds') or 0), 0)
    first = solve_advice.wanted(state['attempts'],
                                int(state.get('advised') or 0))
    return left if first else max(left - 1, 0)


def rounds_run(root: pathlib.Path, challenge: str, base: str) -> int:
    """Returns how many rounds a challenge has had from a base commit."""
    return int(_load_state(root, challenge, base).get('rounds') or 0)


def _load_state(root: pathlib.Path, challenge: str, base: str) -> dict:
    """Reads the attempts on a challenge. From another base, the rounds
    start again, and the earlier attempts stay for the briefs."""
    path = state_path(root, challenge)
    try:
        found = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    if not isinstance(found, dict) or not isinstance(found.get('attempts'),
                                                     list):
        found = {'challenge': challenge, 'attempts': []}
    if found.get('base') != base:
        found.update(base=base, rounds=0)
    return found


def _save_state(root: pathlib.Path, state: dict) -> None:
    path = state_path(root, state['challenge'])
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(state, indent=2) + '\n', encoding='utf-8')


def standing(root: pathlib.Path, domain: str,
             question: str) -> dict[str, list[dict]]:
    """Returns the solutions of a challenge in the work tree at root, by
    direction: each one's ``claim`` and ``value``, the value as text. A
    reduction and a rejected solution do not count, as in the gate's race."""
    found: dict[str, list[dict]] = {}
    pack = root / paths.DOMAINS_DIR / domain
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, domain, claim)
        except solutions.SolutionError:
            continue
        if (solution is None or solution.question != question or
                solution.assuming or _status(root, claim) == 'rejected'):
            continue
        found.setdefault(solution.side, []).append({
            'claim': claim,
            'value': None if solution.value is None else str(solution.value)
        })
    return found


def _status(root: pathlib.Path, claim: str) -> str | None:
    path = root / paths.RESULTS_DIR / claim / 'result.json'
    try:
        found = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return None
    return found.get('status') if isinstance(found, dict) else None


def _best_value(side: str, values: Sequence[str | None]) -> str | None:
    """Returns the best of the values of one side: the highest lower bound,
    the lowest upper bound; for a conjecture, any."""
    known = [fractions.Fraction(value) for value in values if value is not None]
    if side == challenges.LOWER and known:
        return str(max(known))
    if side == challenges.UPPER and known:
        return str(min(known))
    return values[0] if values else None


def beats(side: str, value: str | None, others: Sequence[str | None]) -> bool:
    """Whether a value beats every other of its side strictly; a proof or a
    refutation beats nothing that settles the conjecture already."""
    if not others:
        return True
    if side in (solutions.PROOF, solutions.REFUTATION) or value is None:
        return False
    best = fractions.Fraction(_best_value(side, others))
    new = fractions.Fraction(value)
    return new > best if side == challenges.LOWER else new < best


def crossing(challenge: challenges.Challenge, best: Mapping[str, dict]) -> str:
    """Says why the best of two directions cannot both hold, or ''."""
    if challenge.kind == challenges.CONJECTURE:
        if solutions.PROOF in best and solutions.REFUTATION in best:
            return (f'{challenge.unit}: the conjecture is both proved and '
                    'refuted, so the Setup or the challenge is inconsistent. A '
                    'person reads it before anything of it is merged')
        return ''
    lower, upper = (
        best.get(side, {}).get('value') for side in challenges.SIDES)
    if lower is None or upper is None:
        return ''
    low, high = fractions.Fraction(lower), fractions.Fraction(upper)
    strict = challenge.sides[challenges.LOWER].predicate == _STRICT_LOWER
    if low > high or (low == high and strict):
        return (
            f'{challenge.unit}: the lower bound {lower} and the upper bound '
            f'{upper} are both proved, and they cannot both hold: the '
            'challenge cannot mean what its question asks. A person '
            'reads it before anything of it is merged')
    return ''


def closing_lines(text: str) -> dict[str, str]:
    """Returns the last ``ATTEMPT``, ``METHOD``, ``OBSTACLE`` and
    ``SEARCHED`` lines of a run's output, each cut to a few hundred
    characters."""
    found = {}
    for key, value in _CLOSING.findall(text):
        found[key] = value.strip()[:_LONGEST_LINE]
    return found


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

    @property
    def domain(self) -> str:
        """The challenge's domain."""
        return self.challenge.domain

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
            value = _best_value(side, [entry['value'] for entry in entries])
            for entry in entries:
                if entry['value'] == value:
                    found[side] = entry
                    break
        return found

    def _exists(self, branch: str) -> bool:
        return bool(
            self.repository.git('branch', '--list', '--format=%(refname:short)',
                                branch))

    def settled(self, best: Mapping[str, dict]) -> bool:
        """Whether a conjecture is proved or refuted."""
        return (self.challenge.kind == challenges.CONJECTURE and any(
            side in best for side in (solutions.PROOF, solutions.REFUTATION)))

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

    def advise(self) -> None:
        """Asks an Advisor for notes on the process before the next round,
        if an attempt that did not hold waits for one (module docstring,
        "Advice"), and puts its notes in force."""
        attempts = self.state['attempts']
        seen = int(self.state.get('advised') or 0)
        if not (self.options.advisor and solve_advice.wanted(attempts, seen)):
            return
        file = self._notes_file()
        text = solve_advice.task(self.challenge,
                                 solve_advice.unread(attempts, seen),
                                 solve_advice.notes(file))
        run_id, advice = solve_advice.make(self._context(), self.repository,
                                           self.challenge, self.base, text)
        if not run_id:
            return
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
        _save_state(self.root, self.state)
        if advice is None:
            return
        try:
            solve_advice.write(file, self.challenge.unit, run_id, advice.notes)
        except OSError as error:
            self.log(f'{self.challenge.unit}: the advice of run {run_id} is '
                     f'not used, since its notes could not be kept: {error}')
            return
        # It read what its task listed: the attempts so far.
        entry['notes'] = list(advice.notes)
        self.state['advised'] = len(attempts)
        _save_state(self.root, self.state)
        try:
            solve_advice.suggest(self.root, self.challenge.unit, run_id,
                                 advice.suggestions)
        except OSError as error:
            self.log(f'{self.challenge.unit}: the suggestions of run {run_id} '
                     f'could not be kept: {error}')
        self.log(f'{self.challenge.unit}: the Advisor\'s run {run_id} left '
                 f'{len(advice.notes)} note(s) on the process and '
                 f'{len(advice.suggestions)} suggestion(s) for the owner')

    def plan(self, best: Mapping[str, dict],
             sides: Sequence[str]) -> list[solve_planning.Route]:
        """Asks a planner for the routes of the next round, if the round is
        worth a plan (module docstring, "Planning").

        Returns:
            A route for each Solver of the round, or none: without a plan,
            or with one that cannot be used.
        """
        attempts = self.state['attempts']
        if not (self.options.planning and
                solve_planning.wanted(sides, attempts)):
            return []
        context = self._context()
        text = solve_planning.task(self.challenge, sides, [
            *solve_briefs.standing_lines(best), *solve_briefs.informal_lines(
                solve_briefs.informal_proofs(self.root, self.challenge))
        ], [
            solve_briefs.earlier_line(attempt, with_side=True)
            for attempt in attempts
        ])
        run_id, routes = solve_planning.make(context, self.repository,
                                             self.challenge, self.base, text,
                                             directions(self.challenge),
                                             len(sides))
        if run_id:
            self.run_ids.append(run_id)
            self.state.setdefault('plans', []).append({
                'base': self.base,
                'round': self.state['rounds'] + 1,
                'run_id': run_id,
                'routes': [dataclasses.asdict(route) for route in routes]
            })
            _save_state(self.root, self.state)
        return routes

    def jobs(self, best: Mapping[str, dict], sides: Sequence[str],
             routes: Sequence[solve_planning.Route]) -> list[_Job]:
        """The runs of the next round: a Solver for each of ``sides``, the
        first with the first of ``routes`` and so on, if the round has a
        plan."""
        found = []
        number = len(self.state['attempts'])
        proofs = solve_briefs.informal_proofs(self.root, self.challenge)
        noted = solve_advice.notes(self._notes_file())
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
                                       route, others, proofs, noted),
                    route.family if route else ''))
        return found

    def spent(self) -> bool:
        """Whether the runs of this invocation, with the runs they started,
        have spent its budget; logs how much they used."""
        limit = self.options.budget
        if limit is None:
            return False
        used = budget.spent(
            self.root,
            [*self.run_ids, *unit_runs.descendants(self.root, self.run_ids)])
        if used < limit:
            self.log(f'{self.challenge.unit}: {budget.show(used)} of a budget '
                     f'of {budget.show(limit)} tokens spent')
            return False
        self.log(f'{self.challenge.unit}: the budget of {budget.show(limit)} '
                 f'tokens is spent: the runs of this command used '
                 f'{budget.show(used)}, weighted, so no further round starts. '
                 'Run it again to go on, with a budget for the next rounds')
        return True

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

    def round(self) -> None:
        """Runs one round and records its attempts."""
        best = self.best()
        sides = self.sides()
        self.advise()
        routes = self.plan(best, sides)
        if routes:
            sides = [route.side for route in routes]
        jobs = self.jobs(best, sides, routes)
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
        for job, record in zip(jobs, records):
            attempt = self._check_one(job, record, tampered)
            attempt.update(round=self.state['rounds'] + 1, family=job.family)
            self.state['attempts'].append(attempt)
            _save_state(self.root, self.state)
            self.log(f'{self.challenge.unit}: {job.side}: run '
                     f'{attempt["run_id"] or "-"}: {attempt["outcome"]}' +
                     (f', {attempt["value"]}' if attempt['value'] else '') +
                     (f' ({"; ".join(attempt["problems"])})'
                      if attempt['problems'] else ''))
            if attempt['outcome'] != VERIFIED and self._exists(job.branch):
                self.repository.git('branch', '-q', '-D', job.branch)
        self.state['rounds'] += 1
        _save_state(self.root, self.state)
        self.prune()
        if tampered:
            raise pipeline.PipelineError(
                'the Lean packages that the work trees share changed during a '
                'round of Solvers, so none of its attempts counts: ' +
                '; '.join(tampered) + '. Restore them (lake) before going on')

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
                            advice=tuple(self.state.get('advice') or ()))

    def prune(self) -> None:
        """Deletes the branches of verified attempts that a better one
        beats, so that only the best of each direction stays."""
        kept = {entry.get('branch') for entry in self.best().values()}
        for attempt in self.state['attempts']:
            branch = attempt['branch']
            if (attempt['outcome'] == VERIFIED and branch not in kept and
                    self._exists(branch)):
                self.repository.git('branch', '-q', '-D', branch)


def _roles(options: SolveOptions) -> tuple[str, ...]:
    """The roles that the scheduler starts with these options."""
    roles = [SOLVER_ROLE]
    if options.planning:
        roles.append(solve_planning.PLANNER_ROLE)
    if options.advisor and solve_advice.ADVISOR_ROLE not in roles:
        roles.append(solve_advice.ADVISOR_ROLE)
    return tuple(roles)


def solve(root: pathlib.Path,
          domain: str,
          question: str,
          options: SolveOptions = SolveOptions(),
          environ: Mapping[str, str] | None = None,
          executor: runner.Executor = runner.run_subprocess,
          runner_factory: seal_solutions.RunnerFactory = seal_solutions.
          subprocess_runner,
          git_runner: delivery.Runner = delivery.run_subprocess,
          log: pipeline.Log = pipeline.log_to_stderr) -> SolveOutcome:
    """Runs the Solvers on a sealed challenge, from HEAD.

    Args:
        root: Repository root, a clean work tree whose HEAD is the base.
        domain: The domain.
        question: The question of the challenge.
        options: How many Solvers, how many rounds, and their run flags.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        runner_factory: Returns the runner of Lean for the environment of
            the audit; tests replace it.
        git_runner: Replaces git in tests.
        log: Receives progress lines.

    Returns:
        The outcome (module docstring).

    Raises:
        PipelineError: If the challenge cannot be read or is not
            calibrated (``seal.uncalibrated``), the options do not fit, the
            work tree has changes, or a Solver cannot start.
        run_record.RunRefusedError: If the Solver would run at a permission
            level that a headless run cannot work at.
    """
    if options.solvers < 1 or options.rounds < 0:
        raise pipeline.PipelineError(
            'solvers is a number from 1, and rounds a number from 0')
    if options.budget is not None and options.budget <= 0:
        raise pipeline.PipelineError('a budget is above 0')
    try:
        challenge = challenges.load(root, domain, question)
    except challenges.ChallengeError as error:
        raise pipeline.PipelineError(str(error)) from error
    if seal.uncalibrated(root, challenge.unit) is not None:
        raise pipeline.PipelineError(
            f'{challenge.unit}: Solvers start only on a sealed or frozen, '
            f'calibrated challenge, since no solution of another is sealed: '
            f'{seal.uncalibrated(root, challenge.unit)}')
    repository = delivery.Repository(root, git_runner)
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    # The permission of the Solver, checked before any tree is made.
    pipeline.make_context(root,
                          options.permission,
                          options.allow_unlocked,
                          environ=environ,
                          executor=executor,
                          log=log,
                          bot=options.bot,
                          roles=_roles(options))
    found = solve_checks.packages_problems(root, git_runner)
    if found:
        raise pipeline.PipelineError(
            'the Lean packages are not as lake-manifest.json says, so no '
            'attempt could be checked against them: ' + '; '.join(found))
    base = repository.git('rev-parse', 'HEAD')
    scheduler = _Scheduler(root, challenge, base, options, environ, executor,
                           runner_factory, repository, git_runner, log,
                           _load_state(root, challenge.unit, base))
    while (scheduler.state['rounds'] < options.rounds and
           not scheduler.settled(scheduler.best()) and not scheduler.spent()):
        scheduler.round()
    return scheduler.outcome()
