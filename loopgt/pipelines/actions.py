"""Actions, the menu and a decision: what a task can do next, and how what
it does next is named.

The control side of the pipelines has three layers (``docs/agents.md``,
"Actions, the executor and the Orchestrator"):

*   an **action** is a registered unit of work with a fixed contract: its
    name, its arguments, and what it costs. It starts one role with one
    prompt, a round of them, or runs code alone. It can be started again
    without harm, and it never starts another action;
*   the **executor** (``executor``) carries actions out, one after another,
    for a task: it asks what comes next, refuses what is not on the menu,
    and keeps the record;
*   what comes next is chosen by the **default policy** of the task, rules
    in code, or by the **Orchestrator** (``orchestrator``), a role that a
    model plays in one short run for each decision.

This module is the contract between them and holds no behaviour of any
task.

The menu
========

A task offers the actions that are allowed now (``Offer``), each with the
arguments that it takes now (``Argument``). An argument is a text of a
bounded length, or a list of values out of a few. The menu is how code
bounds a decision: whoever decides, a decision that names an action
outside the menu, an argument that the offer does not have, or a value
that the argument does not take, is refused before anything starts
(``problems``). The menu reads no reason and judges no mathematics.

``stop`` is on every menu. It ends the task and takes no argument: the
reason is the decision's own.

A decision
==========

``decision.json``, as the Orchestrator writes it (``parse``)::

    {"action": "solve_round",
     "arguments": {"sides": ["upper", "upper"]},
     "why": "Two attempts on the lower side failed at the same ..."}

``why`` is a few sentences for a reader: it is recorded with the step, and
no code acts on it. What is published with the runs of the unit is the
Orchestrator's run, as any run: its record, its task and its closing lines,
where its prompt has it say the decision once more.
"""

from collections.abc import Mapping, Sequence
import dataclasses

# What an action costs, which is what a cap counts: nothing, one run of an
# agent, a round of runs, or a whole task with rounds of its own.
NONE = 'none'
RUN = 'run'
ROUND = 'round'
TASK = 'task'
COSTS = (NONE, RUN, ROUND, TASK)
_COST_WORDS = {
    NONE: 'costs nothing',
    RUN: 'costs one run',
    ROUND: 'costs a round of runs',
    TASK: 'costs a task of its own, with its rounds of runs',
}
# The kinds of an argument.
TEXT = 'text'
CHOICE = 'choice'
CHOICES = 'choices'
# The longest reason that a decision may give, in characters.
LONGEST_WHY = 1200


@dataclasses.dataclass(frozen=True)
class Action:
    """A registered unit of work.

    Attributes:
        name: Its name, as a decision names it.
        cost: What it costs: one of ``COSTS``.
        does: What it does, in a sentence or two, for whoever decides.
    """
    name: str
    cost: str
    does: str


STOP = Action(
    'stop', NONE,
    'End the task here. What is verified so far is kept and delivered; '
    'the task can be started again later and goes on from its record.')


@dataclasses.dataclass(frozen=True)
class Argument:
    """One argument of an action, as an offer takes it now.

    Attributes:
        name: Its name.
        kind: ``TEXT``, a text; ``CHOICE``, one value out of ``choices``;
            or ``CHOICES``, a list of values out of ``choices``, where a
            value may repeat.
        meaning: What it says, and what holds if it is left out.
        choices: For ``CHOICE`` and ``CHOICES``, the values.
        least: For ``CHOICES``, the fewest values of the list.
        most: For ``CHOICES``, the most values of the list.
        longest: For ``TEXT``, the most characters.
        required: Whether a decision must give it.
    """
    name: str
    kind: str
    meaning: str
    choices: tuple[str, ...] = ()
    least: int = 1
    most: int = 1
    longest: int = 400
    required: bool = False

    def problems(self, value: object) -> list[str]:
        """Says what is wrong with a value for this argument, if anything."""
        if self.kind == TEXT:
            if not isinstance(value, str) or not value.strip():
                return [f'"{self.name}" is no text']
            if len(value.strip()) > self.longest:
                return [
                    f'"{self.name}" is longer than {self.longest} characters'
                ]
            return []
        if self.kind == CHOICE:
            if not isinstance(value, str) or value not in self.choices:
                return [
                    f'"{self.name}" takes one of ' + ', '.join(self.choices)
                ]
            return []
        if not isinstance(value, list) or not all(
                isinstance(item, str) for item in value):
            return [f'"{self.name}" is no list of texts']
        found = []
        if not self.least <= len(value) <= self.most:
            found.append(f'"{self.name}" has {len(value)} value(s), and takes '
                         f'{self.least} to {self.most}')
        others = sorted({item for item in value if item not in self.choices})
        if others:
            found.append(f'"{self.name}" takes ' + ', '.join(self.choices) +
                         ', not ' + ', '.join(others))
        return found

    def line(self) -> str:
        """The argument, as the menu shows it."""
        if self.kind == TEXT:
            form = f'a text of at most {self.longest} characters'
        elif self.kind == CHOICE:
            form = 'one of ' + ', '.join(
                f'"{choice}"' for choice in self.choices)
        else:
            form = (f'a list of {self.least} to {self.most} of ' +
                    ', '.join(f'"{choice}"' for choice in self.choices))
        need = 'required' if self.required else 'optional'
        return f'`{self.name}` ({need}): {form}. {self.meaning}'


@dataclasses.dataclass(frozen=True)
class Offer:
    """An action on the menu.

    Attributes:
        action: The action.
        arguments: The arguments that it takes now.
        now: What it would do now, in a line, or ''.
    """
    action: Action
    arguments: tuple[Argument, ...] = ()
    now: str = ''


@dataclasses.dataclass(frozen=True)
class Decision:
    """What to do next.

    Attributes:
        action: The name of the action.
        arguments: Its arguments, by name.
        why: The reason, for a reader.
    """
    action: str
    arguments: Mapping[str, object] = dataclasses.field(default_factory=dict)
    why: str = ''


def names(menu: Sequence[Offer]) -> list[str]:
    """Returns the names of the actions on a menu, in its order."""
    return [offer.action.name for offer in menu]


def offered(menu: Sequence[Offer], name: str) -> Offer | None:
    """Returns the offer of an action on a menu, or None."""
    for offer in menu:
        if offer.action.name == name:
            return offer
    return None


def problems(menu: Sequence[Offer], decision: Decision) -> list[str]:
    """Says why a decision is not on the menu (module docstring).

    Args:
        menu: The actions allowed now.
        decision: The decision.

    Returns:
        One message per violation; empty for a decision that the executor
        may carry out.
    """
    offer = offered(menu, decision.action)
    if offer is None:
        return [
            f'the action "{decision.action}" is not on the menu (' +
            ', '.join(names(menu)) + ')'
        ]
    found = []
    known = {argument.name: argument for argument in offer.arguments}
    for name in sorted(set(decision.arguments) - set(known)):
        found.append(f'"{decision.action}" takes no argument "{name}" now')
    for name, argument in known.items():
        if name not in decision.arguments:
            if argument.required:
                found.append(f'"{decision.action}" needs its argument '
                             f'"{name}"')
            continue
        found += argument.problems(decision.arguments[name])
    return found


def parse(found: object) -> tuple[Decision | None, list[str]]:
    """Reads a decision and checks its form (module docstring, "A
    decision").

    Args:
        found: What ``decision.json`` holds.

    Returns:
        The decision, None if its form is wrong, and one message per
        violation: no object, no name of an action, arguments that are no
        object, or no reason of at most ``LONGEST_WHY`` characters.
    """
    if not isinstance(found, dict):
        return None, ['the decision is no object']
    wrong = []
    action = found.get('action')
    if not isinstance(action, str) or not action.strip():
        wrong.append('the decision names no "action"')
    arguments = found.get('arguments', {})
    if arguments is None:
        arguments = {}
    if not isinstance(arguments, dict):
        wrong.append('"arguments" is no object')
    why = found.get('why')
    if not isinstance(why, str) or not why.strip():
        wrong.append('the decision gives no reason, "why"')
    elif len(why.strip()) > LONGEST_WHY:
        wrong.append(f'"why" is longer than {LONGEST_WHY} characters')
    others = sorted(set(found) - {'action', 'arguments', 'why'})
    if others:
        wrong.append('the decision has other fields: ' + ', '.join(others))
    if wrong:
        return None, wrong
    return Decision(action.strip(), dict(arguments), why.strip()), []


def render(menu: Sequence[Offer]) -> list[str]:
    """Returns the menu as lines of Markdown, for whoever decides."""
    lines = []
    for offer in menu:
        action = offer.action
        lines.append(f'*   `{action.name}` ({_COST_WORDS[action.cost]}). '
                     f'{action.does}' +
                     (f' Now: {offer.now}' if offer.now else ''))
        for argument in offer.arguments:
            lines.append(f'    *   {argument.line()}')
    return lines
