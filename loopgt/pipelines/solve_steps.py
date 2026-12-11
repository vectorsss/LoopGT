"""The steps on one challenge: the rounds of Solvers as a task of the
executor, with its menu and its default policy.

The work on a challenge is a task (``executor.Task``), and what it does is
a row of steps, each one an action (``actions``):

*   ``advise``: an Advisor's run (``solve``, "Advice");
*   ``plan``: a planner's run (``solve``, "Planning");
*   ``literature``: a search of the literature (``solve_literature``);
*   ``solve_round``: a round of Solvers and the checks of their attempts
    (``solve``, "Rounds" and "Checking");
*   ``stop``: the end of the task.

The scheduler (``solve``) carries each of them out. This module says which
are allowed, and what the fixed order chooses.

The menu
========

Before each step the task says which actions are allowed (``Task.menu``):

*   no round after ``rounds`` rounds, once a conjecture is settled, or
    after a search whose conclusion a person has to read: then ``stop``
    alone;
*   an Advisor where an attempt ran and did not hold that no Advisor has
    read, a planner where the round has no plan yet, a search where the
    attempts stall (``solve_literature.wanted``): each at most once before
    a round;
*   a round always. A plan in force fixes its Solvers; without one a
    decision may name its split (``sides``): any number of Solvers from
    one to the most that a round has, each in a direction of the
    challenge. A plan may be asked for such a split too.

Whoever decides, the executor carries out nothing else, and it takes from
the menu what the budget no longer pays for (``executor``, "The cap").

The default policy
==================

``Task.default`` is the fixed order that the scheduler always had: before
a round an Advisor, if ``advisor`` is set and one is on the menu; then a
planner, if ``planning`` is set and the round is worth a plan
(``solve_planning.wanted``); then the round, as the scheduler deals it;
until the rounds are run. It never starts a search.

With ``orchestrator`` the Orchestrator decides in its place
(``orchestrator``): which of the runs before a round are worth their cost,
how the Solvers of a round are split between the directions, and when to
stop. It reads the digest of the task (``solve_digest``) and chooses from
the same menu, so the options ``planning`` and ``advisor`` do not bind it.
The default policy decides whenever it gives no decision that passes.

The record
==========

Every step is kept in the file of the attempts, under ``steps``
(``Task.keep``): its number, the commit of the task and the round that it
came before or was, the action and its arguments, who decided it and why,
the runs of the decision, and what came of it. A step that was carried out
is not repeated: started again, the task goes on after it.
"""

from collections.abc import Sequence
import dataclasses
from typing import Any

from loopgt.pipelines import actions
from loopgt.pipelines import budget
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve_advice
from loopgt.pipelines import solve_briefs
from loopgt.pipelines import solve_digest
from loopgt.pipelines import solve_literature
from loopgt.pipelines import solve_planning
from loopgt.pipelines import solve_state
from loopgt.records import unit_runs

ADVISE = actions.Action(
    'advise', actions.RUN,
    'One Advisor reads how the attempts since the last advice went and '
    'writes a few notes on the process, which every later Solver gets. It '
    'says nothing on the mathematics.')
PLAN = actions.Action(
    'plan', actions.RUN,
    'One planner reads the challenge and the attempts and gives each Solver '
    'of the next round a route: a method family and its first step, so '
    'that the Solvers of a round do not repeat one another or an earlier '
    'attempt. The round that follows uses the plan.')
LITERATURE = actions.Action(
    'literature', actions.RUN,
    'One Reviewer searches the literature for what the Solvers did not '
    'know: a technique, a better bound in print, or an answer. Its '
    'findings go into every later brief, as found and not checked. If it '
    'finds the baseline beaten or the question answered, the task stops '
    'for a person to read.')
ROUND = actions.Action(
    'solve_round', actions.ROUND,
    'A round of Solvers in parallel, each in one direction, and the checks '
    'of their attempts. This is the only action that can verify anything.')
SIDES = 'sides'


@dataclasses.dataclass
class Task:
    """The rounds on one challenge, as a task of the executor.

    Attributes:
        scheduler: The scheduler of ``solve`` that carries the steps out.
            It is typed loosely, since ``solve`` imports this module.
        at: The round that the next step comes before, or is.
    """
    scheduler: Any
    at: int = 1

    @property
    def unit(self) -> str:
        """The challenge, ``<domain>@<question>``."""
        return self.scheduler.unit

    def used(self) -> float:
        """The weighted tokens that the runs of this invocation used, with
        the runs they started."""
        scheduler = self.scheduler
        return budget.spent(scheduler.root, [
            *scheduler.run_ids,
            *unit_runs.descendants(scheduler.root, scheduler.run_ids)
        ])

    def count(self, run_id: str) -> None:
        """Takes a run that was made to decide a step."""
        self.scheduler.run_ids.append(run_id)

    def _tried(self) -> set[str]:
        """The actions that were carried out before the next round."""
        scheduler = self.scheduler
        return {
            step.get('action')
            for step in scheduler.state.get('steps') or []
            if step.get('base') == scheduler.base and
            step.get('round') == scheduler.state['rounds'] + 1
        }

    def menu(self) -> list[actions.Offer]:
        """The actions allowed now (module docstring, "The menu")."""
        scheduler = self.scheduler
        state, options = scheduler.state, scheduler.options
        self.at = state['rounds'] + 1
        stop = actions.Offer(actions.STOP)
        if (scheduler.halted or state['rounds'] >= options.rounds or
                scheduler.settled(scheduler.best())):
            return [stop]
        tried = self._tried()
        attempts = state['attempts']
        offers = []
        seen = int(state.get('advised') or 0)
        if ADVISE.name not in tried and solve_advice.wanted(attempts, seen):
            unread = len(solve_advice.unread(attempts, seen))
            offers.append(
                actions.Offer(
                    ADVISE,
                    now=f'{unread} attempt(s) since the last advice wait to '
                    'be read, at least one of which ran and did not hold.'))
        if (LITERATURE.name not in tried and
                solve_literature.wanted(attempts, scheduler.searches())):
            offers.append(
                actions.Offer(
                    LITERATURE,
                    now='the last round verified nothing, and no search has '
                    'run since the last verified attempt.'))
        routes = scheduler.routes()
        if routes:
            offers.append(
                actions.Offer(
                    ROUND,
                    now='the round has a plan, which fixes its '
                    'Solvers: ' + '; '.join(
                        f'{route.side}, {route.family}' for route in routes) +
                    '.'))
            return [*offers, stop]
        split = (f'Left out, the scheduler\'s split: '
                 f'{", ".join(scheduler.sides())}.')
        choice = {
            'choices':
                solve_state.directions(scheduler.challenge),
            'most':
                solve_state.runs_a_round(scheduler.challenge, options.solvers)
        }
        if PLAN.name not in tried:
            offers.append(
                actions.Offer(PLAN, (actions.Argument(
                    SIDES, actions.CHOICES,
                    'The direction of each Solver of the round that the plan '
                    f'is for. {split}', **choice),)))
        offers.append(
            actions.Offer(ROUND, (actions.Argument(
                SIDES, actions.CHOICES,
                'The direction of each Solver of the round, one Solver for '
                f'each entry. {split}', **choice),),
                          now='the round has no plan, so each Solver chooses '
                          'its own method.'))
        return [*offers, stop]

    def default(self, menu: Sequence[actions.Offer]) -> actions.Decision:
        """What the fixed order does next (module docstring, "The default
        policy")."""
        scheduler = self.scheduler
        options = scheduler.options
        number = scheduler.state['rounds'] + 1
        if actions.offered(menu, ROUND.name) is None:
            if scheduler.halted:
                why = scheduler.halted
            elif scheduler.settled(scheduler.best()):
                why = 'the conjecture is settled'
            else:
                why = (f'the {options.rounds} round(s) that the command gives '
                       'the challenge from this commit are run')
            return actions.Decision(actions.STOP.name, {}, why)
        if options.advisor and actions.offered(menu, ADVISE.name):
            return actions.Decision(
                ADVISE.name, {},
                'an attempt ran and did not hold, and no Advisor has read it')
        if (options.planning and
                actions.offered(menu, PLAN.name) and solve_planning.wanted(
                    scheduler.sides(), scheduler.state['attempts'])):
            return actions.Decision(
                PLAN.name, {},
                f'round {number} is worth a plan: a direction gets two '
                'Solvers, or the challenge has attempts on record')
        return actions.Decision(
            ROUND.name, {}, f'round {number} of {options.rounds}, as the '
            'scheduler deals it')

    def perform(self, decision: actions.Decision) -> str:
        """Carries out a step that passed the menu; returns what came of
        it, in a line."""
        scheduler = self.scheduler
        given = decision.arguments.get(SIDES)
        if decision.action == ADVISE.name:
            return scheduler.advise()
        if decision.action == LITERATURE.name:
            return scheduler.search(self.digest())
        if decision.action == PLAN.name:
            routes = scheduler.plan(scheduler.best(),
                                    list(given or scheduler.sides()))
            if not routes:
                return 'no plan that can be used: the round runs without one'
            return 'a plan for the round: ' + '; '.join(
                f'{route.side}, {route.family}' for route in routes)
        if decision.action == ROUND.name:
            routes = scheduler.routes()
            sides = ([route.side for route in routes]
                     if routes else list(given or scheduler.sides()))
            return scheduler.round(sides, routes)
        raise pipeline.PipelineError(
            f'{self.unit}: no action "{decision.action}"')

    def keep(self, step: dict) -> None:
        """Records a step (module docstring, "The record")."""
        scheduler = self.scheduler
        steps = scheduler.state.setdefault('steps', [])
        steps.append({
            'number': len(steps) + 1,
            'base': scheduler.base,
            'round': self.at,
            **step
        })
        solve_state.save(scheduler.root, scheduler.state)

    def digest(self) -> str:
        """The state of the task, for whoever decides (``solve_digest``)."""
        scheduler = self.scheduler
        state, challenge = scheduler.state, scheduler.challenge
        return solve_digest.digest(
            solve_digest.View(
                challenge=challenge,
                directions=solve_state.directions(challenge),
                best=scheduler.best(),
                proofs=solve_briefs.informal_proofs(scheduler.root, challenge),
                attempts=state['attempts'],
                steps=[
                    step for step in state.get('steps') or []
                    if step.get('base') == scheduler.base
                ],
                notes=solve_advice.notes(
                    solve_advice.path(
                        solve_state.state_path(scheduler.root,
                                               challenge.unit))),
                findings=solve_literature.finding_lines(scheduler.searches()),
                rounds=state['rounds'],
                most_rounds=scheduler.options.rounds,
                solvers=scheduler.options.solvers,
                used=self.used(),
                cap=scheduler.options.budget))
