"""What a delivered solution carries of how it was made.

The scheduler (``solve``) leaves the best verified attempt of each direction
on a branch. Two pipelines deliver it as a solution: ``auto-solve``, on a
branch of its own for a pull request, and the ``solve`` stage of a paper
(``paper_solve``). Both write, in the commit that adds the solution, what
its contributor reports of how it was made:

*   the record of its runs, ``results/<claim>/runs.json``, with their
    published files, ``results/<claim>/runs/<run id>/``, which
    ``unit_runs.record_runs`` writes as for every pipeline, without paths of
    the machine or credentials (``run_files``);
*   what the Solvers searched without success,
    ``results/<claim>/searched.json`` (``loopgt.records.searched``).

They are written with the solution: the gate takes them where the solution
is added, as what its contributor reports, and under the strict rules
nothing of a solution changes after that (``ci/gate/solution_rules.py``).
It checks their form, not that the runs happened.

Each run goes with one solution: the one of its direction, and a run in a
direction without one with the first solution delivered, ``lower`` before
``upper``. The runs they started come with them. The run of a round's
planner (``solve``, "Planning"), the one of its Advisor ("Advice"), the one
of a literature search before it (``solve_literature``) and the
Orchestrator's runs that decided its steps (``solve``, "Steps") go with the
first solution delivered that has an attempt of its round. What ended the
task after the last round goes with the first solution delivered: the
Orchestrator's runs that decided a step there, the one that stopped the
task among them, and a search whose conclusion stopped it
(``solve_literature.STOPPING``). So a reader of a solution sees why the
system did what it did. The run of an Advisor, a planner or another search
whose round never started is not delivered: the round may still come, on a
later start, and it goes with that round then. A run
that was voided, has not ended, or lacks a field that the gate asks of a
new entry (``unit_runs.REQUIRED``) is left out, with what it searched. A
run is delivered once: the attempts' file (``solve.state_path``) names the
runs delivered.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib

from loopgt.core import paths
from loopgt.launcher import run_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.pipelines import solve_literature
from loopgt.records import searched as searched_lib
from loopgt.records import solution_records
from loopgt.records import unit_runs

# What the attempts' file adds to the scheduler's: the runs delivered.
_DELIVERED = 'delivered'
# The outcomes of a run that a record of runs keeps (``unit_runs.OUTCOMES``)
# without the voided one: nothing a voided run made may be used.
_KEPT = (run_record.COMPLETED, run_record.FAILED)


@dataclasses.dataclass(frozen=True)
class Carried:
    """What one solution carries of how it was made.

    Attributes:
        runs: The runs in its record, in order.
        left_out: Each run left out of its record, with why.
        searched: The entries of its ``searched.json``.
        taken: The Solvers' runs and the runs around them (module
            docstring), the planners' and the Advisors' among them, that go
            with it, kept or left out: they are delivered once the solution
            is.
    """
    runs: tuple[str, ...] = ()
    left_out: dict[str, str] = dataclasses.field(default_factory=dict)
    searched: tuple[dict, ...] = ()
    taken: tuple[str, ...] = ()

    def dump(self) -> dict:
        """Returns it as JSON data, for the state of a pipeline that
        delivers the solution in a later run."""
        return {
            'runs': list(self.runs),
            'left_out': dict(self.left_out),
            'searched': [dict(entry) for entry in self.searched],
            'taken': list(self.taken),
        }


def load(found: object) -> Carried:
    """Reads what ``Carried.dump`` wrote. Anything else carries nothing: a
    state written before solutions carried their records has none."""
    if not isinstance(found, Mapping):
        return Carried()
    return Carried(runs=tuple(found.get('runs') or ()),
                   left_out=dict(found.get('left_out') or {}),
                   searched=tuple(found.get('searched') or ()),
                   taken=tuple(found.get('taken') or ()))


def left_out(record: Mapping[str, object]) -> str:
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


def _state(root: pathlib.Path, unit: str) -> dict:
    """The attempts' file of the scheduler, as it left it."""
    try:
        found = json.loads(
            solve.state_path(root, unit).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        found = None
    return found if isinstance(found, dict) else {}


def delivered(root: pathlib.Path, unit: str) -> list[str]:
    """Returns the runs on a challenge that a solution has taken along."""
    return list(_state(root, unit).get(_DELIVERED, []))


def note_delivered(root: pathlib.Path, unit: str,
                   run_ids: Sequence[str]) -> None:
    """Adds runs to those that the attempts' file names as delivered."""
    state = _state(root, unit)
    if not state:
        return
    state[_DELIVERED] = list(
        dict.fromkeys([*state.get(_DELIVERED, []), *run_ids]))
    text = json.dumps(state, indent=2) + '\n'
    solve.state_path(root, unit).write_text(text, encoding='utf-8')


def _assigned(outcome: solve.SolveOutcome, taken: Sequence[str], side: str,
              first: bool) -> list[dict]:
    """The attempts whose runs go with the solution of a direction (module
    docstring); with the first, those of the directions without a
    solution."""
    sides = {side}
    if first:
        sides |= {attempt['side'] for attempt in outcome.attempts}
        sides -= set(outcome.best) - {side}
    found = []
    for attempt in outcome.attempts:
        run_id = attempt.get('run_id')
        if run_id and run_id not in taken and attempt['side'] in sides:
            found.append(attempt)
    return found


def _planners(outcome: solve.SolveOutcome, attempts: Sequence[dict],
              taken: Sequence[str], first: bool) -> list[str]:
    """The runs around the Solvers' that go with a solution: the
    Advisors', the planners', the searches' and the Orchestrator's of the
    rounds of its attempts, which no solution carries yet (module
    docstring), in that order; with the first solution, what ended the
    task after the last round too: a search whose conclusion stopped it,
    and the Orchestrator's of the steps there."""
    rounds = {
        (attempt.get('base'), attempt.get('round')) for attempt in attempts
    }
    last: dict[object, int] = {}
    for attempt in outcome.attempts:
        base, number = attempt.get('base'), attempt.get('round') or 0
        last[base] = max(last.get(base, 0), number)

    def later(entry: Mapping[str, object]) -> bool:
        base, number = entry.get('base'), entry.get('round') or 0
        return first and base in last and number > last[base]

    found = [
        entry['run_id']
        for entry in (*outcome.advice, *outcome.plans, *outcome.searches)
        if (entry.get('base'),
            entry.get('round')) in rounds and entry['run_id'] not in taken
    ]
    found += [
        search['run_id']
        for search in outcome.searches
        if later(search) and search.get('conclusion') in
        solve_literature.STOPPING and search['run_id'] not in (*taken, *found)
    ]
    for step in outcome.steps:
        if (step.get('base'), step.get('round') or 0) in rounds or later(step):
            found += [
                run_id for run_id in step.get('runs') or ()
                if run_id not in taken and run_id not in found
            ]
    return found


def carried(root: pathlib.Path, outcome: solve.SolveOutcome,
            before: Sequence[str]) -> dict[str, Carried]:
    """Deals the runs of an outcome to the solutions that it delivers.

    Args:
        root: Repository root, whose ``runs/`` holds the runs' records.
        outcome: What the scheduler found.
        before: The runs on the challenge that a solution took along before
            (``delivered``).

    Returns:
        What the best attempt of each direction carries, by direction, in
        the order in which the solutions are delivered (module docstring).
    """
    taken = list(before)
    found = {}
    for number, side in enumerate(sorted(outcome.best)):
        attempts = _assigned(outcome, taken, side, number == 0)
        planners = _planners(outcome, attempts, taken, number == 0)
        own = [*planners, *(attempt['run_id'] for attempt in attempts)]
        kept, left = [], {}
        for run_id in unit_runs.with_descendants(root, own):
            why = left_out(pipeline.read_record(root, run_id))
            if why:
                left[run_id] = why
            else:
                kept.append(run_id)
        mine = [*(attempt['run_id'] for attempt in attempts), *planners]
        found[side] = Carried(
            runs=tuple(kept),
            left_out=left,
            searched=tuple(entry for entry in searched_lib.from_attempts(
                outcome.challenge, attempts) if entry['run_id'] in kept),
            taken=tuple(mine))
        taken += mine
    return found


def write(root: pathlib.Path, claim: str, found: Carried) -> str:
    """Writes what a solution carries beside its result, for the commit that
    adds the solution.

    A run whose record ``runs/`` no longer has gets no entry, as in every
    record of runs, and what it searched is then left out with it: the gate
    takes what was searched only from the runs of the solution's record.

    Args:
        root: Repository root, with the solution's files in its work tree.
        claim: The solution's claim.
        found: What it carries.

    Returns:
        The directory of the solution's result, from the root, which holds
        what was written.

    Raises:
        unit_runs.RunsError: If the record of runs cannot be read.
    """
    unit_dir = solution_records.result_dir(claim)
    unit_runs.record_runs(root, unit_dir,
                          [(run_id, None) for run_id in found.runs])
    recorded = unit_runs.ids(unit_runs.load(unit_runs.path(root, unit_dir)))
    entries = [entry for entry in found.searched if entry['run_id'] in recorded]
    if entries:
        (root / searched_lib.path(claim)).write_text(searched_lib.dump(entries),
                                                     encoding='utf-8')
    return unit_dir
