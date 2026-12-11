"""A batch: a queue of questions, worked on one after another.

One level above the rounds on a challenge (``solve_steps``), the work is a
task of the executor too (``executor``): a batch of questions that a person
approved, each of which is a whole task of its own.

The batch
=========

A batch is what the command line of ``auto-batch`` names: the questions,
one cap for all of them, in weighted tokens (``budget``), and what becomes
of the pull requests (``delivery.MERGES``). That command line is the go:
nothing in the batch asks again, and nothing outside it starts. The cap
bounds the batch over every start of the command, since the runs of each
start are kept with its record.

The menu
========

*   ``solve``: the whole work on one question of the batch that has not
    been worked on: the rounds of Solvers on its challenge, with the
    Orchestrator if the batch has one, and the delivery of what holds
    (``auto_solve``). It gets what is left of the cap. Its argument
    ``question`` names the question.
*   ``seal``, if the batch seals: brings ``main`` up to date and seals the
    solutions of the batch that are merged and that the audit proves, with
    no agent (``seal_solutions``). It is on the menu while a solution of
    the batch is delivered and not sealed, once after each ``solve`` and
    once for each start of the command.
*   ``stop``.

The default policy takes the questions in the order of the batch, seals
once at the end, and stops. With an Orchestrator, one run decides before
each step which question is next, or that the batch ends here
(``orchestrator``).

What does not stop the batch
============================

A question whose work cannot start or fails is set aside with the reason,
and the batch goes on with the next; so is a seal that cannot be made.
What waits for a person gets an entry in the inbox (``inbox``): a pull
request that the batch keeps for a person, a solution that could not be
sealed yet because its pull request is not merged, sides that cross. The
runs of a question count toward the cap whatever became of it: each is
kept with the record when it has ended, also if the work then fails.

The record of the batch is ``runs/batch/<name>.json``, which is not
committed: started again with the same questions, the batch goes on after
what is done, and seals what was merged since. Not done, and so taken up
again by a new start, is a question that the pause switch stopped, one
whose rounds the cap ended with something left to start, and one that was
set aside: its rounds go on where they were, and what holds is delivered.
A seal that the batch left on a branch is not made a second time; if its
pull request is closed, ``seal-solutions`` makes it by hand.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import hashlib
import json
import os
import pathlib
from typing import Any

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import actions
from loopgt.pipelines import auto_solve
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import executor as executor_lib
from loopgt.pipelines import inbox
from loopgt.pipelines import orchestrator
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import solve
from loopgt.pipelines import solve_state
from loopgt.records import solution_records
from loopgt.records import unit_runs

STATE_DIR = 'batch'
SOLVE = actions.Action(
    'solve', actions.TASK,
    'The whole work on one question of the batch: rounds of Solvers on its '
    'challenge, each attempt checked by Lean and the checkers, and the best '
    'verified solution of each direction delivered. It gets what is left '
    'of the cap, and its own steps are decided inside it.')
SEAL = actions.Action(
    'seal', actions.NONE,
    'Brings main up to date and seals the solutions of the batch that are '
    'merged and that the audit proves. No agent runs. A solution whose pull '
    'request is not merged yet stays as it is.')
QUESTION = 'question'
# The errors that set one question aside and let the batch go on. A run
# that the permission level refuses would be refused for every question, so
# it ends the batch.
_SET_ASIDE = (pipeline.PipelineError, delivery.DeliveryError, OSError)
# What marks the entry of a question whose work is not done: the pause
# switch stopped it, the cap ended its rounds, or it was set aside.
_UNFINISHED = ('paused', 'capped', 'failed')


@dataclasses.dataclass(frozen=True)
class BatchOptions:
    """A batch (module docstring).

    Attributes:
        questions: The questions, in the order of the default policy.
        solving: How each question is worked on and delivered. The budget
            of its scheduler is not read: the cap of the batch bounds it.
        cap: The cap of the batch, in weighted tokens, or None.
        orchestrator: Whether an Orchestrator chooses the next question.
        seal: Whether the batch seals its merged solutions.
        name: The name of the batch's record; '' for one made from its
            questions.
    """
    questions: tuple[str, ...]
    solving: auto_solve.AutoSolveOptions = auto_solve.AutoSolveOptions()
    cap: float | None = None
    orchestrator: bool = False
    seal: bool = False
    name: str = ''


@dataclasses.dataclass(frozen=True)
class BatchOutcome:
    """What ``auto-batch`` did.

    Attributes:
        name: The name of the batch's record.
        tasks: What came of each question that was worked on, by question
            (``_Batch.solve``).
        left: The questions whose work is not done: not started, stopped
            by the pause switch, cut short by the cap, or set aside.
        sealed: The solutions sealed, as claim units.
        waiting: The solutions delivered and not sealed, as claim units.
        steps: Every step of the batch.
        used: The weighted tokens that the batch has used.
        ended: Why this invocation ended.
        paused: Whether the pause switch ended it.
    """
    name: str
    tasks: dict[str, dict]
    left: tuple[str, ...]
    sealed: tuple[str, ...]
    waiting: tuple[str, ...]
    steps: tuple[dict, ...]
    used: float
    ended: str
    paused: bool = False


def _cut(text: str, longest: int = 300) -> str:
    """A text on one line, cut to a length that a digest can carry."""
    line = ' '.join(text.split())
    return line if len(line) <= longest else line[:longest - 3] + '...'


def batch_name(questions: Sequence[str]) -> str:
    """Returns the name of the record of a batch that was given none: the
    same for the same questions, whatever their order."""
    digest = hashlib.sha256('\n'.join(
        sorted(questions)).encode('utf-8')).hexdigest()
    return f'batch-{digest[:10]}'


def state_path(root: pathlib.Path, name: str) -> pathlib.Path:
    """Returns the file that keeps the record of a batch."""
    return root / paths.RUNS_DIR / STATE_DIR / f'{name}.json'


def _load(root: pathlib.Path, name: str) -> dict:
    try:
        found = json.loads(state_path(root, name).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    if not isinstance(found, dict) or not isinstance(found.get('tasks'), dict):
        found = {}
    found.setdefault('name', name)
    for key, empty in (('tasks', {}), ('steps', []), ('run_ids', []), ('sealed',
                                                                       [])):
        if not isinstance(found.get(key), type(empty)):
            found[key] = empty
    return found


@dataclasses.dataclass
class _Batch:
    """A batch, as a task of the executor.

    Attributes:
        root: Repository root.
        options: The batch.
        state: Its record.
        environ: Environment with the ``LOOPGT_*`` settings.
        doubles: What replaces the agents, Lean and git in tests, as the
            arguments of ``auto_solve.auto_solve`` name them.
        log: Receives progress lines.
        started: How many steps the record had when this invocation
            started.
        tried: The questions that this invocation worked on and left
            unfinished, set aside or cut short by the cap: a new start
            takes them up again, this one does not.
    """
    root: pathlib.Path
    options: BatchOptions
    state: dict
    environ: Mapping[str, str]
    doubles: dict[str, Any]
    log: pipeline.Log
    started: int = 0
    tried: set[str] = dataclasses.field(default_factory=set)

    def __post_init__(self):
        self.started = len(self.state['steps'])

    @property
    def unit(self) -> str:
        """The batch, as the log and the Orchestrator name it."""
        return f'batch {self.state["name"]}'

    def _save(self) -> None:
        path = state_path(self.root, self.state['name'])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(self.state, indent=2) + '\n',
                        encoding='utf-8')

    def left(self) -> list[str]:
        """The questions whose work has not ended, in the batch's order:
        those not started, those that the pause switch stopped, and those
        that an earlier start set aside or the cap cut short (module
        docstring)."""
        tasks = self.state['tasks']
        return [
            question for question in self.unfinished()
            if question not in self.tried or question not in tasks or
            tasks[question].get('paused')
        ]

    def unfinished(self) -> list[str]:
        """The questions whose work is not done, in the batch's order:
        those of ``left``, and those that this invocation set aside or
        that the cap cut short in it."""
        tasks = self.state['tasks']
        return [
            question for question in self.options.questions
            if question not in tasks or any(
                tasks[question].get(key) for key in _UNFINISHED)
        ]

    def waiting(self) -> list[str]:
        """The solutions that the batch delivered and that are not
        sealed, by the batch or by anyone else, as claim units."""
        sealed = set(self.state['sealed'])
        found = dict.fromkeys(solution['unit']
                              for task in self.state['tasks'].values()
                              for solution in task.get('solutions') or []
                              if solution['unit'] not in sealed)
        return [
            unit for unit in found if seal.level(self.root, unit) == seal.DRAFT
        ]

    def used(self) -> float:
        """The weighted tokens that the runs of the batch used, with the
        runs they started, over every start of the command."""
        runs = self.state['run_ids']
        return budget.spent(self.root,
                            [*runs, *unit_runs.descendants(self.root, runs)])

    def count(self, run_id: str) -> None:
        """Takes a run that was made to decide a step."""
        self._count([run_id])

    def _count(self, runs: Sequence[str]) -> None:
        """Keeps runs of the batch with its record: they count toward the
        cap."""
        self.state['run_ids'] += [
            run for run in dict.fromkeys(runs)
            if run not in self.state['run_ids']
        ]
        self._save()

    def _sealed_since_solve(self) -> bool:
        """Whether this invocation carried out ``seal`` after its last
        ``solve``: started again, a batch seals what was merged since."""
        for step in reversed(self.state['steps'][self.started:]):
            if step.get('action') == SOLVE.name:
                return False
            if step.get('action') == SEAL.name:
                return True
        return False

    def menu(self) -> list[actions.Offer]:
        """The actions allowed now (module docstring, "The menu")."""
        offers = []
        left = self.left()
        if left:
            offers.append(
                actions.Offer(
                    SOLVE, (actions.Argument(
                        QUESTION,
                        actions.CHOICE,
                        'The question of the batch to work on next.',
                        choices=tuple(left),
                        required=True),),
                    now=f'{len(left)} question(s) of the batch wait.'))
        waiting = self.waiting()
        if self.options.seal and waiting and not self._sealed_since_solve():
            offers.append(
                actions.Offer(SEAL,
                              now=f'{len(waiting)} solution(s) of the batch '
                              'are delivered and not sealed.'))
        return [*offers, actions.Offer(actions.STOP)]

    def default(self, menu: Sequence[actions.Offer]) -> actions.Decision:
        """The order of the batch, a seal at the end, and the stop."""
        offer = actions.offered(menu, SOLVE.name)
        if offer is not None:
            question = offer.arguments[0].choices[0]
            return actions.Decision(
                SOLVE.name, {QUESTION: question},
                'the next question in the order of the '
                'batch')
        if actions.offered(menu, SEAL.name) is not None:
            return actions.Decision(
                SEAL.name, {}, 'every question of the batch was worked on, '
                'and solutions of it wait to be sealed')
        if self.left():
            return actions.Decision(
                actions.STOP.name, {},
                'nothing that costs tokens can start, and '
                f'{len(self.left())} question(s) of the batch are left')
        return actions.Decision(actions.STOP.name, {},
                                'every question of the batch was worked on')

    def perform(self, decision: actions.Decision) -> str:
        """Carries out a step that passed the menu; returns what came of
        it, in a line."""
        if decision.action == SOLVE.name:
            return self.solve(str(decision.arguments[QUESTION]))
        if decision.action == SEAL.name:
            return self.seal()
        raise pipeline.PipelineError(
            f'{self.unit}: no action "{decision.action}"')

    def keep(self, step: dict) -> None:
        """Records a step."""
        steps = self.state['steps']
        steps.append({'number': len(steps) + 1, **step})
        self._save()

    def _solving(self) -> auto_solve.AutoSolveOptions:
        """The options of the next question: what is left of the cap is
        its budget."""
        solving = self.options.solving
        cap = self.options.cap
        return dataclasses.replace(
            solving,
            scheduler=dataclasses.replace(
                solving.scheduler,
                orchestrator=self.options.orchestrator,
                budget=None if cap is None else max(cap - self.used(), 1.0)))

    def solve(self, question: str) -> str:
        """Works on one question (``auto_solve``) and keeps what came of
        it: its ``challenge``, how many ``attempts`` it has, why its rounds
        ``ended``, its ``solutions`` (each one's ``unit``, ``side``,
        ``value``, ``branch`` and ``pull_request``), and ``crossing`` or
        ``failed`` with the reason, if the sides cross or it was set aside.

        Returns:
            What came of it, in a line.
        """
        # What an earlier start that did not finish the question left.
        before = dict(self.state['tasks'].get(question) or {})
        for key in _UNFINISHED:
            before.pop(key, None)
        runs: list[str] = []
        try:
            outcome = auto_solve.auto_solve(self.root,
                                            question,
                                            self._solving(),
                                            environ=self.environ,
                                            log=self.log,
                                            started=runs,
                                            **self.doubles)
        except _SET_ASIDE as error:
            self.tried.add(question)
            self.state['tasks'][question] = {**before, 'failed': str(error)}
            self._save()
            self.log(f'{self.unit}: {question} is set aside: {error}')
            inbox.add(
                self.root, self.unit,
                f'The work on the question {question} did not start or '
                f'failed: {error}', 'Whether to start it again, alone or in '
                'another batch.', 'The batch went on without it. Started '
                'again, it takes the question up once more.')
            return f'{question}: set aside: {_cut(str(error))}'
        finally:
            # Whatever became of the question, its runs were paid for.
            self._count(runs)
        domain = outcome.challenge.split('@', 1)[0]
        solutions = [{
            'unit': f'{domain}:{found.claim}',
            'side': found.side,
            'value': found.value,
            'branch': found.branch,
            'pull_request': found.delivered.pull_request,
        } for found in outcome.solutions]
        if outcome.capped:
            self.tried.add(question)
        self.state['tasks'][question] = {
            'challenge': outcome.challenge,
            'attempts': outcome.attempts,
            'ended': outcome.ended,
            'crossing': outcome.crossing,
            # With what an earlier start of the question had delivered.
            'solutions': [*(before.get('solutions') or ()), *solutions],
            **({
                'paused': True
            } if outcome.paused else {}),
            **({
                'capped': True
            } if outcome.capped else {}),
        }
        self._count(outcome.run_ids)
        self._say(question, outcome.challenge, outcome.crossing, solutions)
        if outcome.paused:
            return f'{question}: paused, its rounds are not over'
        if outcome.capped and not solutions:
            return (f'{question}: the cap ended its rounds after '
                    f'{outcome.attempts} attempt(s), with more to start')
        if outcome.crossing:
            return f'{question}: not delivered: {outcome.crossing}'
        if not solutions:
            return (f'{question}: no solution after {outcome.attempts} '
                    'attempt(s)')
        return f'{question}: ' + '; '.join(
            f'{found["side"]}' +
            (f' {found["value"]}' if found['value'] else '') +
            f' on {found["pull_request"] or found["branch"]}'
            for found in solutions)

    def _say(self, question: str, challenge: str, crossing: str,
             solutions: Sequence[Mapping[str, Any]]) -> None:
        """Leaves in the inbox what of a question waits for a person."""
        if crossing:
            inbox.add(
                self.root, challenge,
                f'The verified attempts on {question} cannot both hold: '
                f'{crossing}', 'Which side is wrong: the challenge, a '
                'checker or a proof.', 'Nothing of it was delivered, and the '
                'attempts stay on their branches.')
        held = [
            found['pull_request']
            for found in solutions
            if found['pull_request']
        ]
        if held and self.options.solving.merge == delivery.MERGE_WAIT:
            inbox.add(
                self.root, challenge,
                f'The batch delivered {len(held)} solution(s) of {question} '
                'and keeps each pull request for you: ' + ', '.join(held),
                f'The merge of each. Take the label {delivery.HOLD_LABEL} '
                'off one, and the workflow that merges takes it once its '
                'checks passed.', 'They stay open, and their solutions are '
                'not sealed.')

    def seal(self) -> str:
        """Seals the merged solutions of the batch (``seal_solutions``).

        Returns:
            What came of it, in a line.
        """
        waiting = self.waiting()
        doubles = self.doubles
        git_runner = doubles.get('git_runner', delivery.run_subprocess)
        repository = delivery.Repository(self.root, git_runner)
        level = self.options.solving.deliver
        try:
            if delivery.at_least(level, delivery.PUSH):
                # What was merged is on the repository's main, not here yet.
                repository.git('pull', '-q', '--ff-only', 'origin',
                               delivery.DEFAULT_BRANCH)
                waiting = self.waiting()
            outcome = seal_solutions.seal_solutions(
                self.root,
                deliver=level,
                environ=self.environ,
                log=self.log,
                claims=waiting,
                **{
                    name: double
                    for name, double in doubles.items()
                    if name in ('runner_factory', 'git_runner')
                })
        except _SET_ASIDE as error:
            self._back_to_main(repository, str(error))
            self.log(f'{self.unit}: the seal was not made: {error}')
            inbox.add(
                self.root, self.unit,
                f'The batch could not seal {len(waiting)} solution(s): '
                f'{error}', 'What keeps main from being brought up to date '
                'or the seal from being made; `python -m loopgt '
                'seal-solutions` seals them by hand.',
                'They are delivered and not sealed.')
            return f'not sealed: {_cut(str(error))}'
        self._back_to_main(repository)
        self.state['sealed'] += list(outcome.sealed)
        self._save()
        merged = set(outcome.sealed) | set(outcome.failed) | set(
            outcome.skipped)
        apart = [unit for unit in waiting if unit not in merged]
        for unit, reason in outcome.failed.items():
            inbox.add(
                self.root, unit,
                f'The solution is merged, and it could not be sealed: '
                f'{reason}', 'What is wrong with it.',
                'It stays a draft with the status candidate.')
        if apart:
            inbox.add(
                self.root, self.unit,
                f'{len(apart)} solution(s) of the batch are not on main, so '
                'they were not sealed: ' + ', '.join(apart),
                'Nothing, if their pull requests merge by themselves: start '
                'the command of the batch again then, and it seals them. A '
                'pull request that is behind main needs `python -m loopgt '
                'redeliver <branch>`.', 'They are delivered and not sealed.')
        where = outcome.delivered.pull_request or outcome.delivered.branch
        if outcome.sealed and where:
            inbox.add(
                self.root, self.unit,
                f'The seal of {len(outcome.sealed)} solution(s) of the batch '
                f'is on {where}: ' + ', '.join(outcome.sealed),
                'Its merge. The gate gives a seal that is no stage of a '
                'paper to a person, since no check holds it to a review.',
                'The solutions are merged with the status candidate, and '
                'sealed on that branch only.')
        words = [f'sealed {len(outcome.sealed)}']
        if outcome.failed:
            words.append(f'{len(outcome.failed)} did not pass')
        if apart:
            words.append(f'{len(apart)} not merged yet')
        if outcome.delivered.pull_request:
            words.append(f'the seal is {outcome.delivered.pull_request}')
        elif outcome.delivered.branch:
            words.append(f'the seal is on {outcome.delivered.branch}')
        return ', '.join(words)

    def _back_to_main(self,
                      repository: delivery.Repository,
                      failed: str = '') -> None:
        """Returns to main after a seal, which is committed on a branch of
        its own: the next question starts on main again.

        Args:
            repository: The repository.
            failed: Why the seal failed, if it did.

        Raises:
            PipelineError: If the seal left changes that are not committed.
                They touch what seals protect, so a person looks at them,
                and the batch ends here.
        """
        if not repository.is_clean():
            raise pipeline.PipelineError(
                f'{self.unit}: the seal left changes that are not committed, '
                f'on {repository.branch()}' +
                (f', when it failed: {failed}' if failed else '') +
                '. Look at them and bring the work tree back to a clean '
                f'{delivery.DEFAULT_BRANCH}, then start the batch again')
        if repository.branch() != delivery.DEFAULT_BRANCH:
            repository.git('checkout', '-q', delivery.DEFAULT_BRANCH)

    def digest(self) -> str:
        """The state of the batch, for whoever decides."""
        cap = self.options.cap
        used = self.used()
        scheduler = self.options.solving.scheduler
        lines = [
            '## The task', '',
            'A batch of questions that a person approved is worked on, one '
            'question after another. The work on a question is a task of '
            f'its own: at most {scheduler.rounds} round(s) of at most '
            f'{scheduler.solvers} Solver(s) on its sealed challenge, whose '
            'steps are decided inside it, and the delivery of what Lean and '
            'the checkers verified. You decide which question is next, or '
            'that the batch ends here.', '', '## What is left', '',
            f'*   Questions: {len(self.left())} of '
            f'{len(self.options.questions)} wait.'
        ]
        if cap is None:
            lines.append(f'*   Tokens: {budget.show(used)} used, weighted. The '
                         'batch has no cap.')
        else:
            lines.append(
                f'*   Tokens: {budget.show(used)} of a cap of '
                f'{budget.show(cap)} used, weighted. A question gets what is '
                'left when it starts; once the cap is spent, no question '
                'starts.')
        lines += ['', '## The questions', '']
        for question in self.options.questions:
            lines += self._question_lines(question)
        lines += ['', '## Steps so far', '']
        if not self.state['steps']:
            lines.append('This is the first step of the batch.')
        for step in self.state['steps']:
            lines.append(f'*   Step {step["number"]}: `{step["action"]}`' +
                         (f' {json.dumps(step["arguments"])}' if step.
                          get('arguments') else '') +
                         f', by the {step["by"]}. Why: '
                         f'{_cut(str(step["why"]))} Result: '
                         f'{_cut(str(step["result"]))}')
        return '\n'.join(lines) + '\n'

    def _question_lines(self, question: str) -> list[str]:
        """What the digest says of one question."""
        task = self.state['tasks'].get(question)
        if task is not None and question not in self.left():
            if 'failed' in task:
                return [f'*   `{question}`: set aside: {_cut(task["failed"])}']
            found = '; '.join(
                f'{solution["side"]}' +
                (f' {solution["value"]}' if solution['value'] else '')
                for solution in task['solutions']) or 'no solution'
            return [
                f'*   `{question}`: worked on in this batch, '
                f'{task["attempts"]} attempt(s) on record: {found}.'
            ]
        try:
            domain = solution_records.find_domain(self.root, question)
            challenge = challenges.load(self.root, domain, question)
        except (solution_records.SolutionRecordsError,
                challenges.ChallengeError) as error:
            return [f'*   `{question}`: waits. It cannot be read: {error}']
        lines = [
            f'*   `{question}`: waits. `{challenge.unit}`, a '
            f'{challenge.kind}, with the direction(s) ' + ', '.join(
                f'`{side}`' for side in solve_state.directions(challenge)) + '.'
        ]
        standing = solve_state.standing(self.root, domain, question)
        for side, found in sorted(standing.items()):
            best = solve_state.best_value(
                side, [solution['value'] for solution in found])
            lines.append(f'    *   `{side}`: {len(found)} solution(s) on '
                         'this commit' +
                         (f', the best {best}' if best else '') + '.')
        attempts = solve_state.load(self.root, challenge.unit,
                                    '').get('attempts') or []
        if attempts:
            verified = sum(1 for attempt in attempts
                           if attempt.get('outcome') == solve_state.VERIFIED)
            lines.append(f'    *   {len(attempts)} attempt(s) on record on '
                         f'this machine, {verified} verified.')
            last = attempts[-1]
            obstacle = last.get('obstacle')
            if obstacle:
                lines.append(f'    *   The last attempt names this '
                             f'obstacle, unchecked: {obstacle}')
        else:
            lines.append('    *   No attempt on record on this machine.')
        return lines


def auto_batch(root: pathlib.Path,
               options: BatchOptions,
               environ: Mapping[str, str] | None = None,
               executor: runner.Executor = runner.run_subprocess,
               runner_factory: seal_solutions.RunnerFactory = seal_solutions.
               subprocess_runner,
               git_runner: delivery.Runner = delivery.run_subprocess,
               log: pipeline.Log = pipeline.log_to_stderr) -> BatchOutcome:
    """Works on a batch of questions, one after another (module docstring).

    Args:
        root: Repository root, a clean work tree on ``main``.
        options: The batch.
        environ: Environment with the ``LOOPGT_*`` settings. Defaults to
            ``os.environ``.
        executor: Replaces the agent subprocess in tests.
        runner_factory: Returns the runner of Lean for the environment of
            the audit; tests replace it.
        git_runner: Replaces git and gh in tests.
        log: Receives progress lines.

    Returns:
        The outcome.

    Raises:
        PipelineError: If this runs inside an agent's run, the batch names
            no question or one twice, its cap is not above 0, or HEAD is
            not on ``main``.
        run_record.RunRefusedError: If a role would run at a permission
            level that a headless run cannot work at.
    """
    environ = os.environ if environ is None else environ
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise pipeline.PipelineError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'auto-batch starts agents and writes records of runs, so the '
            'operator runs it, never an agent from inside its run')
    questions = options.questions
    if not questions or len(set(questions)) != len(questions):
        raise pipeline.PipelineError(
            'a batch names at least one question, and each one once')
    if options.cap is not None and options.cap <= 0:
        raise pipeline.PipelineError('a cap is above 0')
    if options.solving.merge not in delivery.MERGES:
        raise pipeline.PipelineError(
            f'unknown merge mode "{options.solving.merge}"')
    repository = delivery.Repository(root, git_runner)
    if repository.branch() != delivery.DEFAULT_BRANCH:
        raise pipeline.PipelineError(
            f'start auto-batch on {delivery.DEFAULT_BRANCH}, up to date with '
            'the repository\'s: its solutions are pull requests against it')
    if not repository.is_clean():
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them first')
    name = options.name or batch_name(questions)
    batch = _Batch(
        root, options, _load(root, name), environ, {
            'executor': executor,
            'runner_factory': runner_factory,
            'git_runner': git_runner
        }, log)
    asker = None
    if options.orchestrator:
        scheduler = options.solving.scheduler
        context = pipeline.make_context(
            root,
            scheduler.permission,
            scheduler.allow_unlocked,
            environ=environ,
            executor=executor,
            log=log,
            bot=scheduler.bot,
            roles=solve.roles(dataclasses.replace(scheduler,
                                                  orchestrator=True)))
        asker = orchestrator.asker(context, repository, batch.unit,
                                   repository.git('rev-parse', 'HEAD'))
    ended = executor_lib.run(batch,
                             root,
                             cap=options.cap,
                             orchestrator=asker,
                             log=log)
    return BatchOutcome(name=name,
                        tasks=dict(batch.state['tasks']),
                        left=tuple(batch.unfinished()),
                        sealed=tuple(batch.state['sealed']),
                        waiting=tuple(batch.waiting()),
                        steps=tuple(batch.state['steps']),
                        used=batch.used(),
                        ended=ended.why,
                        paused=ended.paused)
