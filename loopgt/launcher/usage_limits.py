"""Whether an agent run stopped on its account's usage limit, and until when.

A subscription that a backend signs in with allows so much use in a window
of hours or days. A headless run that reaches it fails, and the run record
says only that it failed. This module reads the run's directory afterwards,
``runs/<run_id>/``, and decides whether the failure was the limit, and when
the limit resets. It changes no record: ``--wait-on-limit`` reads it
(``loopgt.pipelines.limit_wait``).

Only a run whose record says ``failed`` can have stopped on a limit. The
evidence, in this order:

*   **Claude Code** (``events.jsonl``, ``claude-stream-json``). Its events
    include ``rate_limit_event``, whose ``rate_limit_info`` gives the
    ``status`` of the account's limit and ``resetsAt``, when it resets, in
    Unix time, also per window in ``unifiedWindows``. A status other than
    ``allowed`` or ``allowed_warning`` in the last such event is the limit,
    until the latest ``resetsAt`` of a window in that status, else of the
    event. A ``result`` event marked ``is_error`` whose text speaks of a
    usage limit is the limit too; its reset is the Unix time that follows a
    ``|`` in the text, if one does, else that of the last
    ``rate_limit_event``. Runs that reached the limit have not been seen:
    only the status ``allowed`` has.
*   **Antigravity** (``agent.log``). ``agy`` logs ``RESOURCE_EXHAUSTED``
    (HTTP 429) with ``quota reached`` and ``Resets in 4h9m25s``, counted from
    the end of the run (seen with ``agy`` 1.5.23, for Claude and Gemini
    models).
*   **Any other backend** (the end of ``output.txt`` and of
    ``events.jsonl``). A message that a usage or rate limit or a quota was
    reached, hit or exceeded, or ``RESOURCE_EXHAUSTED``, is the limit. Its
    reset is read from ``Resets in ...`` or ``try again in ...`` where such a
    phrase follows; otherwise it is unknown. Codex's message has not been
    seen.

A reset that cannot be read is ``None``: the caller decides how long to wait.
"""

from collections.abc import Callable, Iterable
import dataclasses
import datetime
import json
import pathlib
import re

from loopgt.core import paths
from loopgt.launcher import agent_reports
from loopgt.launcher import run_record

LOG_NAME = 'agent.log'
OUTPUT_NAME = 'output.txt'
# How much of the end of a file holds an agent's last error.
_TAIL = 8000
_ALLOWED = frozenset({'allowed', 'allowed_warning'})
_LIMIT_TEXT = re.compile(
    r'usage limit|rate limit|limit reached|hit your limit|quota (?:reached|'
    r'exceeded|exhausted)|RESOURCE_EXHAUSTED', re.IGNORECASE)
_RESETS_IN = re.compile(
    r'(?:resets|try again) in\s+((?:\d+\s*(?:days?|d|hours?|h|minutes?|m|'
    r'seconds?|s)\s*,?\s*(?:and\s+)?)+)', re.IGNORECASE)
_PART = re.compile(
    r'(\d+)\s*(days?|d|hours?|h|minutes?|m|seconds?|s)(?![A-Za-z])',
    re.IGNORECASE)
_UNIX_AFTER_BAR = re.compile(r'\|\s*(\d{10})\b')


@dataclasses.dataclass(frozen=True)
class Limit:
    """A run that stopped on its account's usage limit.

    Attributes:
        run_id: The run.
        backend: Its backend.
        until: When the limit resets, in UTC, or None if no evidence says.
        evidence: What showed the limit, in a few words, for the log.
    """
    run_id: str
    backend: str
    until: datetime.datetime | None
    evidence: str


def _tail(path: pathlib.Path) -> str:
    try:
        with path.open('rb') as file:
            file.seek(0, 2)
            size = file.tell()
            file.seek(max(0, size - _TAIL))
            return file.read().decode('utf-8', errors='replace')
    except OSError:
        return ''


def _events(path: pathlib.Path) -> list[dict]:
    try:
        text = path.read_text(encoding='utf-8', errors='replace')
    except OSError:
        return []
    found = []
    for line in text.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if isinstance(event, dict):
            found.append(event)
    return found


def _unix(value: object) -> datetime.datetime | None:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    try:
        return datetime.datetime.fromtimestamp(value, datetime.timezone.utc)
    except (OverflowError, OSError, ValueError):
        return None


def _duration(text: str) -> datetime.timedelta | None:
    """The time that ``Resets in 4h9m25s`` or ``try again in 2 hours 5
    minutes`` names, or None."""
    found = _RESETS_IN.search(text)
    if found is None:
        return None
    seconds = 0
    for number, unit in _PART.findall(found.group(1)):
        unit = unit.lower()
        scale = (86400 if unit.startswith('d') else 3600
                 if unit.startswith('h') else 60 if unit.startswith('m') else 1)
        seconds += int(number) * scale
    return datetime.timedelta(seconds=seconds) if seconds else None


def _claude(
        events: Iterable[dict]) -> tuple[bool, datetime.datetime | None, str]:
    """Reads Claude Code's events (module docstring)."""
    last_info, failed_text = None, ''
    for event in events:
        if event.get('type') == 'rate_limit_event' and isinstance(
                event.get('rate_limit_info'), dict):
            last_info = event['rate_limit_info']
        elif (event.get('type') == 'result' and event.get('is_error') and
              isinstance(event.get('result'), str)):
            failed_text = event['result']
    reset = None
    if last_info is not None:
        reset = _unix(last_info.get('resetsAt'))
        status = last_info.get('status')
        if isinstance(status, str) and status not in _ALLOWED:
            windows = last_info.get('unifiedWindows')
            resets = [
                _unix(window.get('resetsAt'))
                for window in (
                    windows.values() if isinstance(windows, dict) else ())
                if isinstance(window, dict) and window.get('status') == status
            ]
            resets = [moment for moment in resets if moment is not None]
            return True, max(resets) if resets else reset, (
                f'rate_limit_event status "{status}"')
    if failed_text and _LIMIT_TEXT.search(failed_text):
        stamp = _UNIX_AFTER_BAR.search(failed_text)
        return True, (_unix(int(stamp.group(1))) if stamp else
                      reset), (f'result: {failed_text.strip()[:120]}')
    return False, None, ''


def _finished(record: dict) -> datetime.datetime:
    """When a run ended, as its record says, else now."""
    try:
        found = datetime.datetime.fromisoformat(str(record.get('finished')))
    except ValueError:
        return datetime.datetime.now(datetime.timezone.utc)
    if found.tzinfo is None:
        found = found.replace(tzinfo=datetime.timezone.utc)
    return found


def _text_limit(text: str, ended: datetime.datetime,
                where: str) -> tuple[bool, datetime.datetime | None, str]:
    """Reads a limit from an agent's own words (module docstring)."""
    found = _LIMIT_TEXT.search(text)
    if found is None:
        return False, None, ''
    after = text[found.start():]
    duration = _duration(after) or _duration(text)
    return True, (ended + duration if duration else
                  None), (f'{where}: {" ".join(after[:160].split())}')


def find(root: pathlib.Path, run_id: str) -> Limit | None:
    """Returns the limit that a run stopped on, or None (module docstring).

    Args:
        root: Repository root.
        run_id: The run's directory under ``runs/``.
    """
    folder = root / paths.RUNS_DIR / run_id
    record = _read_record(folder)
    if record.get('status') != run_record.FAILED:
        return None
    backend = str(record.get('backend') or '')
    ended = _finished(record)
    events = _events(folder / agent_reports.EVENTS_NAME)
    hit, until, evidence = _claude(events)
    sources = [(folder / LOG_NAME, LOG_NAME),
               (folder / OUTPUT_NAME, OUTPUT_NAME)]
    if not any(event.get('type') == 'rate_limit_event' for event in events):
        # Claude Code's events also hold what its tools read, which may speak
        # of limits; its own events say enough.
        sources.append(
            (folder / agent_reports.EVENTS_NAME, agent_reports.EVENTS_NAME))
    for path, where in sources:
        if hit:
            break
        hit, until, evidence = _text_limit(_tail(path), ended, where)
    if not hit:
        return None
    return Limit(run_id, backend, until, evidence)


def _read_record(folder: pathlib.Path) -> dict:
    try:
        found = json.loads(
            (folder / run_record.RECORD_NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}
    return found if isinstance(found, dict) else {}


def run_ids(root: pathlib.Path) -> frozenset[str]:
    """Returns the runs that ``runs/`` holds, by their ids."""
    return frozenset(
        path.parent.name
        for path in (root / paths.RUNS_DIR).glob(f'*/{run_record.RECORD_NAME}'))


def last_of(
        root: pathlib.Path,
        before: frozenset[str],
        read: Callable[[pathlib.Path, str],
                       Limit | None] = find) -> Limit | None:
    """Returns the limit that the last runs of a command stopped on, if one
    did; else None.

    The command's runs are those that ``runs/`` holds now and did not hold
    before it started. The last are those that ended last, to the second;
    runs in parallel may end together.

    Args:
        root: Repository root.
        before: The runs that ``runs/`` held before the command started
            (``run_ids``).
        read: Reads one run; tests replace it.
    """
    ends = {}
    for run_id in sorted(run_ids(root) - before):
        record = _read_record(root / paths.RUNS_DIR / run_id)
        if not record.get('started') and not record.get('finished'):
            continue
        ends[run_id] = _finished(record) if record.get('finished') else (
            datetime.datetime.now(datetime.timezone.utc))
    if not ends:
        return None
    last = max(ends.values())
    limits = [
        found for found in (read(root, run_id)
                            for run_id, ended in ends.items()
                            if ended == last) if found is not None
    ]
    if not limits:
        return None
    return max(limits,
               key=lambda found: found.until or datetime.datetime.min.replace(
                   tzinfo=datetime.timezone.utc))
