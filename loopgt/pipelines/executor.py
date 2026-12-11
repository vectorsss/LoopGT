"""The executor: it carries out the actions of a task, one after another.

A task (``Task``) is work on one unit that goes on until something says
stop: the rounds of Solvers on one challenge (``solve``) is the first. The
executor is written once for every task (``actions``, module docstring).
Before each step it

1.  reads the switch that stops everything (below, "Pausing");
2.  asks the task for its menu, the actions allowed now;
3.  takes from the menu what the cap does not pay for (below, "The cap");
4.  gets a decision: from the Orchestrator if the task runs with one, else
    from the task's default policy (below, "Who decides");
5.  carries the decision out, and has the task keep the step: the action,
    its arguments, who decided and why, the runs of the decision, and what
    came of it.

It refuses whatever is not on the menu. It reads no reason and judges no
mathematics: nothing here can make a result count, and a wrong decision
costs tokens, which the cap bounds.

The cap
=======

A task may have a cap, in weighted tokens (``budget``), which the owner
gave with the go at its start. The runs of the task count toward it with
the runs they started, the Orchestrator's among them. Once they have spent
it, no action with a cost is on the menu, so the task stops, and what is
left on the menu is the default policy's to decide: no run of the
Orchestrator starts above the cap. It is read before every step, not only
before a round of several. An action that has started runs to its end: the
cap bounds what starts.

Who decides
===========

With an Orchestrator, each decision is one short run that reads the task's
digest and the menu and writes ``decision.json`` (``orchestrator``). A
decision that does not pass the menu is asked for once more, with what was
wrong; after ``TRIES`` tries the default policy decides that step. After
``GIVE_UP`` steps in a row that the Orchestrator did not decide, the
default policy decides the rest of the task: a backend that is down then
costs nothing more. A menu that holds ``stop`` alone needs no decision.

The default policy is the task's own (``Task.default``): the fixed order
that the pipelines had before, as rules in code. It is what runs without
an Orchestrator, what the Orchestrator falls back on, and what it has to
beat.

Pausing
=======

``runs/PAUSED`` is the switch (``pause_file``): while that file exists, no
executor starts an action. A task that finds it ends as it is, with its
record kept, and goes on when it is started again without the file. A
person makes the file and removes it, by hand; an action that is running
when it appears runs to its end. The switch is read before each step, and
once more after a decision that a run made, since that run takes minutes:
such a decision is then not carried out and not kept, and its run counts.
"""

from collections.abc import Callable, Sequence
import dataclasses
import pathlib
from typing import Protocol

from loopgt.core import paths
from loopgt.pipelines import actions
from loopgt.pipelines import budget
from loopgt.pipelines import pipeline

# Who decided a step.
ORCHESTRATOR = 'orchestrator'
DEFAULT = 'default policy'
CAP = 'cap'
# How often the Orchestrator is asked for one decision, and after how many
# steps in a row without a decision of its own it is no longer asked.
TRIES = 2
GIVE_UP = 2
PAUSE_NAME = 'PAUSED'
# The most steps of one invocation. A task's menu ends it long before; this
# keeps a mistake in a menu from running for ever.
MOST_STEPS = 200


class Task(Protocol):
    """What the executor needs of a task."""

    unit: str

    def menu(self) -> Sequence[actions.Offer]:
        """The actions allowed now, ``stop`` among them."""

    def default(self, menu: Sequence[actions.Offer]) -> actions.Decision:
        """What the default policy does next, out of a menu."""

    def perform(self, decision: actions.Decision) -> str:
        """Carries out a decision that passed the menu; returns what came
        of it, in a line."""

    def digest(self) -> str:
        """The state of the task, for whoever decides."""

    def keep(self, step: dict) -> None:
        """Records a step."""

    def count(self, run_id: str) -> None:
        """Takes a run that was made to decide: it counts toward the cap,
        and is recorded with the task's."""

    def used(self) -> float:
        """The weighted tokens that the task's runs of this invocation
        used."""


# Asks for one decision: it gets the digest, the menu and what was wrong
# with the try before, and returns its run, None if none started, and the
# decision, None if the run gave none that could be read.
Orchestrator = Callable[[str, Sequence[actions.Offer], Sequence[str]],
                        tuple[str | None, actions.Decision | None]]


@dataclasses.dataclass(frozen=True)
class Ended:
    """How an invocation of a task ended.

    Attributes:
        why: The reason of the last decision, or why nothing was decided.
        by: Who ended it: ``ORCHESTRATOR``, ``DEFAULT``, ``CAP``, or '' for
            a paused task.
        steps: How many steps this invocation carried out, the last one
            among them.
        paused: Whether the switch ended it.
    """
    why: str
    by: str
    steps: int
    paused: bool = False


def pause_file(root: pathlib.Path) -> pathlib.Path:
    """Returns the file whose presence stops every executor (module
    docstring, "Pausing")."""
    return root / paths.RUNS_DIR / PAUSE_NAME


def _afford(task: Task, menu: Sequence[actions.Offer], cap: int | None,
            log: pipeline.Log) -> tuple[list[actions.Offer], str]:
    """Takes from a menu what the cap does not pay for (module docstring,
    "The cap").

    Returns:
        The menu that is left, and why it is shorter, or '' if the cap took
        nothing from it.
    """
    if cap is None:
        return list(menu), ''
    used = task.used()
    if used < cap:
        log(f'{task.unit}: {budget.show(used)} of a budget of '
            f'{budget.show(cap)} tokens spent')
        return list(menu), ''
    why = (f'the budget of {budget.show(cap)} tokens is spent: the runs of '
           f'this command used {budget.show(used)}, weighted, so nothing '
           'further starts. Run it again to go on, with a budget for what '
           'follows')
    left = [offer for offer in menu if offer.action.cost == actions.NONE]
    return left, why if len(left) < len(menu) else ''


def _ask(task: Task, menu: Sequence[actions.Offer], orchestrator: Orchestrator,
         log: pipeline.Log) -> tuple[actions.Decision | None, list[str]]:
    """Asks the Orchestrator for a decision on the menu, ``TRIES`` times at
    most.

    Returns:
        The decision, None if no try gave one that passes the menu, and the
        runs of the tries.
    """
    runs: list[str] = []
    wrong: list[str] = []
    digest = task.digest()
    for _ in range(TRIES):
        run_id, decision = orchestrator(digest, menu, wrong)
        if run_id:
            runs.append(run_id)
            task.count(run_id)
        if decision is None:
            wrong = ['the run before wrote no decision that could be read']
            continue
        wrong = actions.problems(menu, decision)
        if not wrong:
            return decision, runs
        log(f'{task.unit}: the decision of run {run_id} is not carried out: ' +
            '; '.join(wrong))
    return None, runs


def _decide(task: Task, menu: Sequence[actions.Offer], spent: str,
            orchestrator: Orchestrator | None, log: pipeline.Log) -> dict:
    """Gets the decision of one step (module docstring, "Who decides").

    Args:
        task: The task.
        menu: The actions allowed now, without what the cap does not pay
            for.
        spent: Why the cap shortened the menu, or ''.
        orchestrator: Asks the Orchestrator; None if it is not asked for
            this step.
        log: Receives progress lines.

    Returns:
        The step, without its result: its ``action``, ``arguments`` and
        ``why``, who decided it (``by``), and the ``runs`` that were made
        to decide it.

    Raises:
        PipelineError: If the default policy chose what is not on the menu.
    """
    runs: list[str] = []
    decision, by = None, DEFAULT
    if spent and actions.names(menu) == [actions.STOP.name]:
        decision, by = actions.Decision(actions.STOP.name, {}, spent), CAP
    elif orchestrator is not None:
        decision, runs = _ask(task, menu, orchestrator, log)
        if decision is not None:
            by = ORCHESTRATOR
    if decision is None:
        decision = task.default(menu)
        wrong = actions.problems(menu, decision)
        if wrong:
            raise pipeline.PipelineError(
                f'{task.unit}: the default policy chose what is not on the '
                'menu: ' + '; '.join(wrong))
    return {
        'action': decision.action,
        'arguments': dict(decision.arguments),
        'why': decision.why,
        'by': by,
        'runs': runs,
    }


def _paused(task: Task, root: pathlib.Path, steps: int,
            log: pipeline.Log) -> Ended:
    """Ends an invocation that found the switch (module docstring,
    "Pausing")."""
    why = (f'{pause_file(root).relative_to(root)} exists, so nothing starts; '
           'remove it and run the command again to go on')
    log(f'{task.unit}: paused: {why}')
    return Ended(why, '', steps, paused=True)


def run(task: Task,
        root: pathlib.Path,
        cap: int | None = None,
        orchestrator: Orchestrator | None = None,
        log: pipeline.Log = pipeline.log_to_stderr) -> Ended:
    """Carries out the actions of a task until something says stop (module
    docstring).

    Args:
        task: The task.
        root: Repository root, whose ``runs/`` holds the switch.
        cap: The weighted tokens that the task's runs of this invocation
            may use, or None for no cap.
        orchestrator: Asks the Orchestrator for a decision; None for the
            default policy alone.
        log: Receives progress lines.

    Returns:
        How it ended.

    Raises:
        PipelineError: If an action fails in a way that ends the task, or
            the task does not end within ``MOST_STEPS`` steps.
    """
    missed = 0
    for number in range(1, MOST_STEPS + 1):
        if pause_file(root).exists():
            return _paused(task, root, number - 1, log)
        menu, spent = _afford(task, task.menu(), cap, log)
        asked = (orchestrator is not None and missed < GIVE_UP and not spent and
                 actions.names(menu) != [actions.STOP.name])
        step = _decide(task, menu, spent, orchestrator if asked else None, log)
        if asked:
            missed = 0 if step['by'] == ORCHESTRATOR else missed + 1
            if step['by'] != ORCHESTRATOR:
                log(f'{task.unit}: the Orchestrator gave no decision on the '
                    'menu, so the default policy decides this step' +
                    ('' if missed < GIVE_UP else ' and the rest of the task'))
        log(f'{task.unit}: step {number}: {step["action"]}' +
            (f' {step["arguments"]}' if step['arguments'] else '') +
            f', by the {step["by"]}: {step["why"]}')
        if step['action'] == actions.STOP.name:
            task.keep({**step, 'result': 'stopped'})
            return Ended(step['why'], step['by'], number)
        if step['runs'] and pause_file(root).exists():
            # A decision is a run, which takes minutes: the switch may have
            # appeared since.
            return _paused(task, root, number - 1, log)
        result = task.perform(
            actions.Decision(step['action'], step['arguments'], step['why']))
        task.keep({**step, 'result': result})
    raise pipeline.PipelineError(
        f'{task.unit}: the task did not end within {MOST_STEPS} steps, which '
        'its menu should have kept it from')
