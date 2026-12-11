"""The stages of a paper, as a task of the executor.

``auto-paper`` runs its stages one after another (``paper``). Each stage is
an action here, and the executor carries them out (``executor``), as it
does the steps on a challenge: it reads the pause switch before each stage,
so that ``runs/PAUSED`` stops a paper between two stages, and it logs each
step with who decided it.

The menu holds the next stage of the paper's order, and ``stop``. A stage
needs what the stages before it merged, so nothing chooses another order.
The default policy takes each stage in turn, up to the one that the command
names (``until``). No Orchestrator is asked at this level: inside the solve
stage one decides the steps on each challenge, if the paper has one
(``solve_steps``).
"""

from collections.abc import Callable, Sequence
import dataclasses
from typing import Any

from loopgt.pipelines import actions
from loopgt.pipelines import pipeline

# The stage of a paper that starts from a statement, before its Setup.
LITERATURE = 'literature'
_DOES = 'The stage of the paper with this name, which goes on from its record.'


@dataclasses.dataclass
class Stages:
    """The stages of one paper, in their order.

    Attributes:
        paper: The paper, as its stages take it (``paper``).
        stages: The name and the function of each stage that this
            invocation runs, in order.
        done: How many of them ended.
        steps: The steps of this invocation.
    """
    paper: Any
    stages: Sequence[tuple[str, Callable[[Any], None]]]
    done: int = 0
    steps: list[dict] = dataclasses.field(default_factory=list)

    @property
    def unit(self) -> str:
        """The paper's domain."""
        return self.paper.domain

    def menu(self) -> list[actions.Offer]:
        """The next stage, and the stop."""
        stop = actions.Offer(actions.STOP)
        if self.done >= len(self.stages):
            return [stop]
        name = self.stages[self.done][0]
        return [
            actions.Offer(actions.Action(name, actions.TASK, _DOES),
                          now=f'stage {self.done + 1} of {len(self.stages)} '
                          'that this command runs.'), stop
        ]

    def default(self, menu: Sequence[actions.Offer]) -> actions.Decision:
        """The next stage while one is left."""
        if len(menu) == 1:
            return actions.Decision(actions.STOP.name, {},
                                    'the stages that the command names ended')
        return actions.Decision(menu[0].action.name, {},
                                'the next stage of the paper')

    def perform(self, decision: actions.Decision) -> str:
        """Runs a stage; what stops the paper is raised as the stage
        raises it."""
        name, stage = self.stages[self.done]
        if decision.action != name:
            raise pipeline.PipelineError(
                f'{self.unit}: no stage "{decision.action}" now')
        if name != LITERATURE:
            self.paper.check_budget()
        stage(self.paper)
        self.done += 1
        return 'the stage ended'

    def keep(self, step: dict) -> None:
        """Notes a step. The record of the paper names its stages itself."""
        self.steps.append(step)

    def count(self, run_id: str) -> None:
        """No run decides a stage."""

    def used(self) -> float:
        """Nothing: the paper checks its own budget before each stage."""
        return 0.0

    def digest(self) -> str:
        """Where the paper is, in a line."""
        return (f'## The task\n\nThe stages of the paper of {self.unit}: '
                f'{self.done} of {len(self.stages)} ended.\n')
