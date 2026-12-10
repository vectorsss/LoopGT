"""The Orchestrator: one short run that decides what a task does next.

The executor (``executor``) asks for a decision before each step of a task
that runs with an Orchestrator. One run of the role
(``agents/roles/orchestrator.md``, ``agents/prompts/orchestrator.md``)
reads

*   the digest that the task writes of itself: the unit, what stands, the
    attempts with their outcomes and closing lines, the notes in force, the
    steps so far with their reasons, and what is left of the rounds and of
    the cap;
*   the menu: the actions that are allowed now, with their arguments
    (``actions``);

and writes ``decision.json`` (``NAME``) in its run's directory and nothing
else: the next action, its arguments, and why.

What it cannot do
=================

The run has no effect of its own. It works in a fresh work tree of the
task's base, which goes when the run ends, as a planner's does
(``solve_planning``). It starts nothing, merges nothing and seals nothing:
the executor carries out a decision, and only one that passes the menu.
Its form is checked here (``actions.parse``), and nothing of its reason.

So a bad decision costs runs and proves nothing wrong: what holds is
decided on each attempt, by Lean and the checkers. A run that does not
start or fails, or a decision that cannot be read, is logged; the executor
asks once more and then lets the default policy decide.

Every decision is a run as any other, recorded with its prompt and its
output, and delivered with the runs of the unit: a reader sees why the
system did what it did.
"""

from collections.abc import Sequence
import dataclasses
import json
import pathlib

from loopgt.core import paths
from loopgt.pipelines import actions
from loopgt.pipelines import delivery
from loopgt.pipelines import executor
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions

ROLE = 'orchestrator'
PROMPT = 'agents/prompts/orchestrator.md'
# What the Orchestrator writes in its run's directory.
NAME = 'decision.json'


def task(unit: str, digest: str, menu: Sequence[actions.Offer],
         wrong: Sequence[str]) -> str:
    """Returns the task of one decision.

    Args:
        unit: The unit of the task that asks.
        digest: The state of that task, as it writes it.
        menu: The actions allowed now.
        wrong: What was wrong with the decision of the try before, if this
            is a second try.
    """
    lines = [
        f'Decide what happens next on `{unit}`.', '',
        'Change no file of this work tree, start no run and prove nothing: '
        'you choose one action from the menu below, and code carries it '
        'out.', '',
        digest.strip(), '', '## The menu', '',
        'These actions are allowed now, and no other. An argument that is '
        'not listed for an action cannot be given.', '', *actions.render(menu)
    ]
    if wrong:
        lines += [
            '', '## The decision before', '',
            'A run before this one decided what could not be carried out:', '',
            *(f'*   {problem}' for problem in wrong)
        ]
    lines += [
        '', f'Write your decision to {NAME} in your run directory '
        '(`LOOPGT_RUN_DIR`), in the form that '
        f'`{PROMPT}` gives, and end your run.'
    ]
    return '\n'.join(lines) + '\n'


def read(root: pathlib.Path, run_id: str) -> object:
    """Returns the decision that an Orchestrator's run wrote, or None."""
    try:
        return json.loads(
            (root / paths.RUNS_DIR / run_id / NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError, RecursionError):
        return None


def make(context: pipeline.Context, repository: delivery.Repository, unit: str,
         base: str, text: str) -> tuple[str | None, actions.Decision | None]:
    """Runs the Orchestrator once and reads its decision.

    Args:
        context: The pipeline's context.
        repository: The repository.
        unit: The unit of the task that asks.
        base: The commit of the task: the run reads a work tree of it.
        text: The task of the decision (``task``).

    Returns:
        The run, None if it did not start, and the decision, None if the
        run failed or its decision does not have the form.
    """
    root = context.root
    try:
        with seal_solutions.fresh_tree(root, repository, base) as tree:
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       ROLE, text)
            pipeline.keep_runs(tree, root, record.run_id)
    except pipeline.NOT_RUN as error:
        context.log(f'{unit}: no decision, since the Orchestrator did not '
                    f'run: {error}')
        return None, None
    if not record.ok:
        context.log(f'{unit}: no decision, since the Orchestrator\'s run '
                    f'{record.run_id} ended with status "{record.status}"')
        return record.run_id, None
    decision, found = actions.parse(read(root, record.run_id))
    if found:
        context.log(f'{unit}: the decision of run {record.run_id} cannot be '
                    'read: ' + '; '.join(found))
    return record.run_id, decision


def asker(context: pipeline.Context, repository: delivery.Repository, unit: str,
          base: str) -> executor.Orchestrator:
    """Returns what the executor calls for a decision on a task (module
    docstring).

    Args:
        context: The pipeline's context.
        repository: The repository.
        unit: The unit of the task.
        base: The commit of the task.
    """

    def ask(digest: str, menu: Sequence[actions.Offer],
            wrong: Sequence[str]) -> tuple[str | None, actions.Decision | None]:
        return make(context, repository, unit, base,
                    task(unit, digest, menu, wrong))

    return ask
