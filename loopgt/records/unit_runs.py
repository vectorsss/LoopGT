"""Run records of a unit: which runs made a result or a model, and with what.

``runs/`` stays on the machine that ran the agents, so a unit keeps a record
of its own in the repository, ``results/<id>/runs.json`` and
``domains/<d>/runs.json``, with one entry per run that contributed to it::

    {
      "runs": [
        {
          "run_id": "20261127T101500Z-researcher-claude-code-1a2b",
          "role": "researcher",
          "round": 1,
          "backend": "claude-code",
          "backend_version": "2.1.332",
          "model": "claude-fable-5-2",
          "model_source": "recorded",
          "effort": "high",
          "user_config_not_kept_out": ["environment"],
          "base_commit": "<40 hex digits>",
          "started": "2026-11-27T10:15:00+00:00",
          "finished": "2026-11-27T10:58:12+00:00",
          "tokens": {"input_tokens": 1200, "output_tokens": 5400},
          "outcome": "completed"
        }
      ]
    }

The fields come from the run's record (``run_record.RunRecord``):

* ``round``: the review round of a claim, the round of ``auto-setup`` or
  ``auto-challenge``, or null where a run belongs to no round.
* ``model`` and ``model_source``, one of ``MODEL_SOURCES``:

  * ``recorded``: the model that the agent reported (``agent_reports``);
  * ``requested``: the agent reported none, and this is the model that the
    launcher passed to it;
  * ``stated``: neither, and the owner filled it in afterwards.

  Both are null while nothing is known. The pipelines and ``record-runs``
  write only ``recorded`` and ``requested``.
* ``user_config_not_kept_out``: what of the user's own configuration the
  run may have loaded, out of ``backends.USER_CONFIG``; an empty list if
  nothing, null if not recorded.
* ``tokens``: the agent's own counters, null if it reported none.
* ``outcome``: the run's status: ``completed``, ``failed`` or ``voided``.

Every other field that was not recorded is null. The record holds no
endpoint, no identity, no path of a machine, no prompt and no output: the form
check (``problems``) admits only these keys, with values of a fixed shape.
The prompt and the final message of each run in the record are published
next to it, in ``<unit>/runs/<run id>/`` (``run_files``).

Who writes it
=============

The pipelines, without an LLM, from the run records:

* a research round: in its review commit, the Researcher runs of the round
  (with the interrupted runs it resumed), the runs they started, and the
  Reviewer (``claim_review``);
* ``auto-setup`` and ``auto-challenge``: every run, after each round, in
  ``domains/<d>/``;
* ``calibrate`` and ``auto-research --survey``: the runs whose work they
  deliver, in a commit of their own after the agents' commits;
* ``record-runs``, run by the operator, never by an agent: the runs of work
  done by hand (``record_by_hand``). It writes the record and leaves the
  commit to the operator.

Whoever adds an entry publishes the files of its run (``record_runs``,
``run_files.publish``) and commits them with the record. No agent may change
either. The gate checks that every run named in a result's
``result.json`` has an entry, that entries are only added, and that a new
entry has a backend, a version, a model and an effort
(``ci/gate/run_records.py``).
"""

from collections.abc import Iterable, Mapping, Sequence
import dataclasses
import json
import os
import pathlib
import re
from typing import Any

from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.pipelines import interruption
from loopgt.records import run_files

FILE_NAME = 'runs.json'
RECORDED = 'recorded'
REQUESTED = 'requested'
STATED = 'stated'
MODEL_SOURCES = (RECORDED, REQUESTED, STATED)
OUTCOMES = (run_record.COMPLETED, run_record.FAILED, run_record.VOIDED)
KEYS = ('run_id', 'role', 'round', 'backend', 'backend_version', 'model',
        'model_source', 'effort', 'user_config_not_kept_out', 'base_commit',
        'started', 'finished', 'tokens', 'outcome')
# The fields that a new entry must have (ci/gate/run_records.py).
REQUIRED = ('backend', 'backend_version', 'model', 'effort')

_RUN_ID = re.compile(
    r'(\d{8}T\d{6}Z)-([a-z][a-z_]*)-([a-z0-9][a-z0-9-]*)-[0-9a-f]{4}')
_PATTERNS = {
    'role':
        re.compile(r'[a-z][a-z_]{0,39}'),
    'backend':
        re.compile(r'[a-z0-9][a-z0-9-]{0,39}'),
    'backend_version':
        re.compile(r'[0-9][0-9A-Za-z.+-]{0,39}'),
    # A provider prefix may add one slash; a path would need more, or start
    # with one.
    'model':
        re.compile(r'[A-Za-z0-9][A-Za-z0-9._:@-]{0,79}'
                   r'(?:/[A-Za-z0-9][A-Za-z0-9._:@-]{0,79})?'),
    'effort':
        re.compile(r'[a-z][a-z0-9-]{0,19}'),
    'base_commit':
        re.compile(r'[0-9a-f]{40}'),
    'started':
        re.compile(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}'
                   r'(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})'),
}
_PATTERNS['finished'] = _PATTERNS['started']
_COUNTER = re.compile(r'[a-z][a-z0-9_]{0,63}')
_MAX_ROUND = 99


class RunsError(ValueError):
    """A record of runs cannot be read."""


def path(root: pathlib.Path, unit_dir: str) -> pathlib.Path:
    """Returns the record of a unit, given its directory from the root."""
    return root / unit_dir / FILE_NAME


def parse(text: str) -> list[dict]:
    """Reads the entries of a record.

    Raises:
        RunsError: If it is not an object with a list ``runs`` of objects.
    """
    try:
        data = json.loads(text)
    except ValueError as error:
        raise RunsError(f'not JSON: {error}') from error
    runs = data.get('runs') if isinstance(data, dict) else None
    if (not isinstance(data, dict) or set(data) != {'runs'} or
            not isinstance(runs, list) or
            not all(isinstance(entry, dict) for entry in runs)):
        raise RunsError('must be an object whose only key "runs" holds a list '
                        'of objects')
    return runs


def load(file: pathlib.Path) -> list[dict]:
    """Returns the entries of a record, or [] if there is none.

    Raises:
        RunsError: If the record cannot be read.
    """
    if not file.is_file():
        return []
    return parse(file.read_text(encoding='utf-8'))


def readable(file: pathlib.Path) -> tuple[dict, ...]:
    """Returns the entries of a record; none if it is missing or unreadable.

    ``status`` reports a record that cannot be read (``record_problems``).
    """
    try:
        return tuple(load(file))
    except (RunsError, OSError):
        return ()


def dump(entries: Sequence[Mapping[str, Any]]) -> str:
    """Returns the text of a record."""
    return json.dumps({'runs': [dict(entry) for entry in entries]},
                      indent=2,
                      ensure_ascii=False) + '\n'


def _string(value: Any) -> str | None:
    return value if isinstance(value, str) and value else None


def entry(record: Mapping[str, Any], round_number: int | None) -> dict:
    """Builds the entry of a run from its record (module docstring)."""
    reported = _string(record.get('reported_model'))
    requested = _string(record.get('model'))
    loaded = record.get('user_config_loaded')
    tokens = record.get('token_usage')
    return {
        'run_id':
            record.get('run_id'),
        'role':
            record.get('role'),
        'round':
            round_number,
        'backend':
            _string(record.get('backend')),
        'backend_version':
            _string(record.get('backend_version')),
        'model':
            reported or requested,
        'model_source':
            (RECORDED if reported else REQUESTED if requested else None),
        'effort':
            _string(record.get('effort')),
        'user_config_not_kept_out':
            list(loaded) if isinstance(loaded, (list, tuple)) else None,
        'base_commit':
            _string(record.get('base_commit')),
        'started':
            _string(record.get('started')),
        'finished':
            _string(record.get('finished')),
        'tokens':
            dict(tokens) if isinstance(tokens, dict) and tokens else None,
        'outcome':
            record.get('status'),
    }


def _record(root: pathlib.Path, run_id: str) -> dict:
    """Returns a run's record, or {} if it is missing or unreadable."""
    try:
        data = json.loads((root / paths.RUNS_DIR / run_id /
                           run_record.RECORD_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def _started(record: Mapping[str, Any]) -> bool:
    """Whether a run's agent got as far as reporting what it runs."""
    return bool(record.get('reported_model') or record.get('backend_version'))


def descendants(root: pathlib.Path, run_ids: Iterable[str]) -> list[str]:
    """Returns the runs started from inside some runs, at any depth.

    Only runs whose agent started (it reported its model or version) count:
    one that never started contributed nothing.

    Args:
        root: Repository root.
        run_ids: The runs whose descendants to find.

    Returns:
        Their ids, oldest first.
    """
    children: dict[str, list[str]] = {}
    for file in (root / paths.RUNS_DIR).glob(f'*/{run_record.RECORD_NAME}'):
        record = _record(root, file.parent.name)
        if record.get('parent_run') and _started(record):
            children.setdefault(record['parent_run'],
                                []).append(file.parent.name)
    found: set[str] = set()
    todo = list(run_ids)
    while todo:
        for child in children.get(todo.pop(), ()):
            if child not in found:
                found.add(child)
                todo.append(child)
    return sorted(found)


def with_descendants(root: pathlib.Path, run_ids: Sequence[str]) -> list[str]:
    """Returns runs followed by the runs they started, in that order."""
    own = list(dict.fromkeys(run_ids))
    return own + [run for run in descendants(root, own) if run not in own]


def research_runs(root: pathlib.Path, research_run: str) -> list[str]:
    """Returns the runs of a round's research, oldest first.

    They are the interrupted runs that the Researcher resumed, the Researcher
    and the runs that any of them started.
    """
    return with_descendants(
        root, [*interruption.resumed_runs(root, research_run), research_run])


def record_runs(root: pathlib.Path, unit_dir: str,
                runs: Sequence[tuple[str, int | None]]) -> list[str]:
    """Adds the entries of runs that a unit's record does not have yet.

    Args:
        root: Repository root.
        unit_dir: The unit's directory from the root, which must exist.
        runs: Each run's id and round, in the order to record them.

    Returns:
        The ids of the runs added. Their files are published in
        ``run_files.directory(unit_dir)`` (``run_files``).

    Raises:
        RunsError: If the record cannot be read.
    """
    file = path(root, unit_dir)
    entries = load(file)
    known = {existing.get('run_id') for existing in entries}
    added = []
    for run_id, round_number in runs:
        record = _record(root, run_id)
        if run_id in known or not record:
            continue
        entries.append(entry(record, round_number))
        known.add(run_id)
        added.append(run_id)
    if added:
        file.write_text(dump(entries), encoding='utf-8')
    for run_id in added:
        run_files.publish(root, unit_dir, run_id)
    return added


def model_of(record: Mapping[str, Any]) -> str | None:
    """The model of a run: the one it was set to, else the one the agent
    reported."""
    for key in ('model', 'reported_model'):
        value = record.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return None


def same_model(first: Mapping[str, Any], backend: str | None,
               model: str | None) -> bool:
    """Whether a run on ``backend`` and ``model`` could be on the model of
    the run ``first``. If both name their model, the models decide, whatever
    the backends: the same model through another agent is still the same
    model. If one does not, the backends decide. A second review is by
    another model (``loopgt.pipelines.second_review``)."""
    known = model_of(first)
    if model is not None and known is not None:
        return model == known
    return backend == first.get('backend')


def committed_paths(unit_dir: str) -> list[str]:
    """What a pipeline commits after ``record_runs``: the record and the
    published files of its runs."""
    return [f'{unit_dir}/{FILE_NAME}', run_files.directory(unit_dir)]


def _is_count(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


# The shape of each value that is not null, and what to say if it is wrong.
_SHAPES = {
    'round': (lambda value: _is_count(value) and 1 <= value <= _MAX_ROUND,
              f'"round" must be a number from 1 to {_MAX_ROUND}'),
    'model_source': (lambda value: value in MODEL_SOURCES,
                     f'"model_source" must be one of {list(MODEL_SOURCES)}'),
    'user_config_not_kept_out':
        (lambda value: isinstance(value, list) and len(set(map(str, value))) ==
         len(value) and set(value) <= set(backends.USER_CONFIG),
         '"user_config_not_kept_out" must list items out of '
         f'{list(backends.USER_CONFIG)}, each once'),
    'tokens': (lambda value: isinstance(value, dict) and bool(value) and all(
        isinstance(name, str) and _COUNTER.fullmatch(name) and _is_count(count)
        for name, count in value.items()),
               '"tokens" must map counter names to non-negative whole numbers'),
    'outcome': (lambda value: value in OUTCOMES,
                f'"outcome" must be one of {list(OUTCOMES)}'),
}


def _shape(key: str, value: Any) -> str | None:
    """Says what is wrong with one value, or returns None."""
    if value is None:
        return None
    if key in _PATTERNS:
        fits = isinstance(value, str) and _PATTERNS[key].fullmatch(value)
        return None if fits else f'"{key}" has an unexpected form'
    if key in _SHAPES:
        fits, message = _SHAPES[key]
        return None if fits(value) else message
    return None


def entry_problems(found: Mapping[str, Any]) -> list[str]:
    """Checks the form of one entry (module docstring)."""
    if set(found) != set(KEYS):
        lacking = sorted(set(KEYS) - set(found))
        extra = sorted(set(found) - set(KEYS))
        return [
            f'its keys must be exactly {list(KEYS)} (missing: {lacking}, '
            f'not allowed: {extra})'
        ]
    wrong = []
    match = _RUN_ID.fullmatch(found['run_id']) if isinstance(
        found['run_id'], str) else None
    if match is None:
        wrong.append('"run_id" is not the id of a run')
    elif (match.group(2), match.group(3)) != (found['role'], found['backend']):
        wrong.append('"role" and "backend" differ from those in "run_id"')
    if found['role'] is None or found['outcome'] is None:
        wrong.append('"role" and "outcome" must not be null')
    wrong += filter(None, (_shape(key, found[key]) for key in KEYS))
    if (found['model'] is None) != (found['model_source'] is None):
        wrong.append('"model_source" is null exactly when "model" is')
    return wrong


def problems(entries: Sequence[Mapping[str, Any]]) -> list[str]:
    """Checks the form of every entry, and that no run appears twice."""
    found = []
    seen = set()
    for index, item in enumerate(entries):
        name = item.get('run_id') if isinstance(item.get('run_id'),
                                                str) else f'entry {index + 1}'
        found += [f'{name}: {problem}' for problem in entry_problems(item)]
        if name in seen:
            found.append(f'{name}: appears more than once')
        seen.add(name)
    return found


def missing(entry_: Mapping[str, Any]) -> list[str]:
    """Returns the fields of ``REQUIRED`` that an entry leaves null."""
    return [key for key in REQUIRED if entry_.get(key) is None]


def ids(entries: Iterable[Mapping[str, Any]]) -> set[str]:
    """Returns the run ids of some entries."""
    return {str(item.get('run_id')) for item in entries}


def record_problems(root: pathlib.Path) -> list[str]:
    """Checks every record of runs in the tree.

    Each must have its form (``problems``). A result's record must also have
    an entry for each run that its ``result.json`` names. A result without a
    record is not reported here; the gate requires one of every result that a
    pull request touches (``ci/gate/run_records.py``).

    Returns:
        One message per problem, prefixed with the record's path.
    """
    found = []
    files = sorted([
        *(root / paths.RESULTS_DIR).glob(f'*/{FILE_NAME}'),
        *(root / paths.DOMAINS_DIR).glob(f'*/{FILE_NAME}')
    ])
    for file in files:
        name = file.relative_to(root).as_posix()
        try:
            entries = load(file)
        except RunsError as error:
            found.append(f'{name}: {error}')
            continue
        found += [f'{name}: {problem}' for problem in problems(entries)]
        if file.parent.parent.name != paths.RESULTS_DIR:
            continue
        try:
            record = json.loads(
                (file.parent / 'result.json').read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        named = [
            record.get(key)
            for key in ('research_run', 'review_run')
            if isinstance(record, dict) and isinstance(record.get(key), str)
        ]
        lacking = [run for run in named if run not in ids(entries)]
        if lacking:
            found.append(f'{name}: no entry for {", ".join(lacking)}, which '
                         'result.json names')
    return found + run_files.tree_problems(root, _known_runs(root, files))


def _known_runs(root: pathlib.Path,
                files: Sequence[pathlib.Path]) -> dict[str, set[str]]:
    """The runs of each record of runs that can be read, by its unit."""
    known = {}
    for file in files:
        try:
            known[file.parent.relative_to(root).as_posix()] = set(
                ids(load(file)))
        except RunsError:
            continue
    return known


@dataclasses.dataclass(frozen=True)
class HandRecord:
    """What ``record_by_hand`` wrote.

    Attributes:
        file: The record, from the repository root.
        added: The runs it added, in order. A run that the record already
            had is not added again.
        incomplete: For each added run that leaves a field of ``REQUIRED``
            null, those fields. The gate refuses such a new entry, unless a
            maintainer adds it to a unit that is already sealed or frozen.
        unnamed: Runs that the result's ``result.json`` names and the record
            still lacks; the gate refuses the pull request for them.
    """
    file: str
    added: tuple[str, ...]
    incomplete: Mapping[str, tuple[str, ...]]
    unnamed: tuple[str, ...] = ()


def _unit_dir(root: pathlib.Path, unit: seal.Unit) -> str:
    """Returns the directory of a unit's record, which must exist."""
    if unit.claim is None:
        unit_dir = f'{paths.DOMAINS_DIR}/{unit.domain}'
    else:
        unit_dir = f'{paths.RESULTS_DIR}/{unit.claim}'
    if not (root / unit_dir).is_dir():
        raise RunsError(f'{unit_dir} does not exist')
    if unit.claim is not None:
        result = _named(root, unit_dir)
        if result.get('domain') != unit.domain:
            raise RunsError(f'{unit_dir}/result.json does not name the domain '
                            f'{unit.domain}')
    return unit_dir


def _named(root: pathlib.Path, unit_dir: str) -> dict:
    """Returns a result's ``result.json``, or {} if it cannot be read."""
    try:
        record = json.loads(
            (root / unit_dir / 'result.json').read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return record if isinstance(record, dict) else {}


def _hand_runs(root: pathlib.Path, run_ids: Sequence[str]) -> list[str]:
    """Returns the runs to record for some runs started by hand.

    Raises:
        RunsError: If a run has no record, still runs or was voided.
    """
    found: list[str] = []
    for run_id in run_ids:
        status = _record(root, run_id).get('status')
        if status is None:
            raise RunsError(f'{run_id}: no record in {paths.RUNS_DIR}/ on this '
                            'machine')
        if status not in OUTCOMES:
            raise RunsError(f'{run_id} has the status "{status}": record it '
                            'once it has ended')
        if status == run_record.VOIDED:
            raise RunsError(f'{run_id} was voided: nothing it made may be '
                            'used, so it is not recorded')
        found += [
            run for run in research_runs(root, run_id) if run not in found
        ]
    return found


def record_by_hand(root: pathlib.Path,
                   unit_name: str,
                   run_ids: Sequence[str],
                   round_number: int | None = None,
                   environ: Mapping[str, str] | None = None) -> HandRecord:
    """Adds runs started by hand to the record of a unit, without an LLM.

    For work that no pipeline recorded, such as a research round run outside
    ``auto-research``. Each run comes with the interrupted runs it resumed and
    the runs it started (``research_runs``), as in a pipeline, and its entry
    is built from its record in ``runs/`` (``entry``). Nothing is committed.

    Args:
        root: Repository root.
        unit_name: ``<domain>`` for a model, ``<domain>:<claim>`` for a
            result.
        run_ids: The runs, by their ids in ``runs/``.
        round_number: The review round or ``auto-setup`` round they belong
            to, or None.
        environ: The environment. Defaults to ``os.environ``.

    Returns:
        What was written.

    Raises:
        RunsError: If this runs inside an agent run (only the operator
            records runs), the unit or a run is unknown, a run has not ended
            or was voided, the round is out of range, or the record cannot be
            read.
    """
    environ = os.environ if environ is None else environ
    if environ.get(run_record.RUN_DIR_ENV, '').strip():
        raise RunsError(
            f'{run_record.RUN_DIR_ENV} is set, so this is an agent\'s run: '
            'only the operator records runs, outside every agent run')
    if round_number is not None and not 1 <= round_number <= _MAX_ROUND:
        raise RunsError(f'the round must be a number from 1 to {_MAX_ROUND}')
    if not run_ids:
        raise RunsError('name at least one run')
    try:
        unit = seal.parse_unit(unit_name)
    except seal.SealError as error:
        raise RunsError(str(error)) from error
    unit_dir = _unit_dir(root, unit)
    added = record_runs(
        root, unit_dir,
        [(run_id, round_number) for run_id in _hand_runs(root, run_ids)])
    entries = {item.get('run_id'): item for item in load(path(root, unit_dir))}
    named = _named(root, unit_dir) if unit.claim is not None else {}
    return HandRecord(file=f'{unit_dir}/{FILE_NAME}',
                      added=tuple(added),
                      incomplete={
                          run_id: tuple(missing(entries[run_id]))
                          for run_id in added
                          if missing(entries[run_id])
                      },
                      unnamed=tuple(named[key]
                                    for key in ('research_run', 'review_run')
                                    if isinstance(named.get(key), str) and
                                    named[key] and named[key] not in entries))
