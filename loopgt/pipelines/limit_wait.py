"""``--wait-on-limit``: wait out a backend's usage limit and run again.

The unattended commands (``auto-paper``, ``auto-setup``, ``auto-challenge``,
``auto-research``, ``calibrate``) go on from the state of the repository
when they are run again. When an agent run stops on its account's usage
limit, the command stops, and running it again once the limit has reset
goes on where it stopped. With ``--wait-on-limit``, the command does that
itself:

1.  It runs once.
2.  If the last agent run to end among those it started (the runs that
    ``runs/`` did not hold before) stopped on a usage limit
    (``loopgt.launcher.usage_limits``), it waits until the limit
    resets, and two minutes more, or for ``UNKNOWN_WAIT`` if no evidence
    says when, then runs again. Whatever the command printed, returned or
    raised is set aside.
3.  Otherwise, or once the next wait would take the waits past the hours
    the flag allows (``DEFAULT_HOURS`` by default, so that a limit of days
    does not hold a terminal for days), it ends as that run ended.

A command that stopped for another reason, after a run that had hit no
limit, ends as it would without the flag.

The attempts run in one process and share one session
(``pipeline.Session``): what an earlier attempt started counts as the
command's own, so a pipeline commits those runs with its record of runs,
and may seal on its own review. An attempt stopped because an agent run
moved HEAD or the branch (``pipeline.run_in_place``) is the last, whatever
the run's directory says of a limit: an agent writes that directory too.
"""

from collections.abc import Callable
import datetime
import time
from typing import TypeVar

from loopgt.launcher import usage_limits
from loopgt.pipelines import pipeline

DEFAULT_HOURS = 12.0
# How long to wait for a limit whose reset no evidence gives.
UNKNOWN_WAIT = datetime.timedelta(minutes=30)
# What is added to a reset, so that the next run does not start before it.
MARGIN = datetime.timedelta(minutes=2)

_T = TypeVar('_T')
Clock = Callable[[], datetime.datetime]


def _utc_now() -> datetime.datetime:
    return datetime.datetime.now(datetime.timezone.utc)


def run(
    attempt: Callable[[pipeline.Session], _T],
    root,
    hours: float | None,
    log: pipeline.Log = pipeline.log_to_stderr,
    sleep: Callable[[float], None] = time.sleep,
    clock: Clock = _utc_now,
    find: Callable[...,
                   usage_limits.Limit | None] = usage_limits.last_of) -> _T:
    """Runs a command, and again after each usage limit (module docstring).

    Args:
        attempt: Runs the command once, in the session that all its
            attempts share, and returns its result or raises.
        root: Repository root, whose ``runs/`` the command writes.
        hours: The most hours to wait in all; None runs the command once.
        log: Receives progress lines.
        sleep: Waits so many seconds; tests replace it.
        clock: Returns the time in UTC; tests replace it.
        find: Returns the limit of the last runs that ``runs/`` did not
            hold before (``usage_limits.last_of``); tests replace it.

    Returns:
        What the last run of the command returned.

    Raises:
        Whatever the last run of the command raised.
    """
    session = pipeline.Session()
    if hours is None:
        return attempt(session)
    allowed = datetime.timedelta(hours=hours)
    waited = datetime.timedelta(0)
    while True:
        before = usage_limits.run_ids(root)
        result, error = _once(lambda: attempt(session))
        limit = None if session.moved else find(root, before)
        if limit is None:
            return _end(result, error)
        wait = _wait(limit, clock())
        if waited + wait > allowed:
            log(f'{_stopped(limit)}, and waiting {_hours(wait)} more would '
                f'pass the {_hours(allowed)} that --wait-on-limit allows: '
                'stopping')
            return _end(result, error)
        log(f'{_stopped(limit)}; waiting until '
            f'{(clock() + wait).astimezone():%Y-%m-%d %H:%M %Z}' +
            ('' if limit.until else ', as no evidence says when it resets') +
            ', then running the command again')
        sleep(wait.total_seconds())
        waited += wait


def _once(attempt: Callable[[], _T]) -> tuple[_T | None, Exception | None]:
    """Runs the command once; returns its result, or what it raised."""
    try:
        return attempt(), None
    except Exception as raised:  # pylint: disable=broad-exception-caught
        return None, raised


def _wait(limit: usage_limits.Limit,
          now: datetime.datetime) -> datetime.timedelta:
    """How long to wait for a limit to reset, at least ``MARGIN``."""
    until = (limit.until - now) if limit.until else UNKNOWN_WAIT
    return max(until + MARGIN, MARGIN)


def _stopped(limit: usage_limits.Limit) -> str:
    return (f'{limit.run_id}: {limit.backend} stopped on its usage limit '
            f'({limit.evidence})')


def _end(result, error: Exception | None):
    if error is not None:
        raise error
    return result


def _hours(span: datetime.timedelta) -> str:
    return f'{span.total_seconds() / 3600:.1f} h'
