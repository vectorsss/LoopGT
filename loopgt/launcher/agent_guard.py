"""What stops a headless agent while it runs.

A backend row can name checks of a headless run, for an agent that may run
in another mode than the one asked for (``backends``):

* ``stop_if_printed``: texts. A line of the agent's standard error that
  contains one of them stops the agent at once. Standard error is still
  shown.
* ``stop_unless_logged``: a ``flag`` that makes the agent write its log to
  ``agent.log`` in the run directory, the ``line`` that the agent logs when
  it settles its mode, and the ``text`` that line must contain. The
  launcher reads the log while the agent runs. The first such line decides:
  without the text, the agent is stopped at once. If no such line has been
  logged by the agent's first step of its own, an answer or a tool call
  (``agent_reports.Shown.acts``), the agent is stopped then; a run whose
  report shows no such step is checked when it ends. A log that cannot be
  read shows no line.

The launcher hands the checks to the executor in ``ENV``, and
``runner.run_subprocess`` applies them. A stopped run is recorded as failed,
with the reason in ``stopped_because``. Nothing here checks what the agent
does once it has passed these checks.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib
import subprocess
import sys
import threading
import time
from typing import Any, TYPE_CHECKING

if TYPE_CHECKING:
    from loopgt.launcher import backends
    from loopgt.launcher import command_line

# The checks of a run, as JSON, from the launcher to the executor; the
# executor removes it, so that the agent never sees it.
ENV = 'LOOPGT_GUARD'
# The agent's own log in its run directory.
LOG_NAME = 'agent.log'
_POLL_SECONDS = 0.05
_LOG_KEYS = ('flag', 'line', 'text')


class StoppedError(RuntimeError):
    """The launcher stopped the agent.

    Attributes:
        reason: Why, as the run record keeps it.
        exit_code: The agent's exit code once stopped.
    """

    def __init__(self, reason: str, exit_code: int):
        super().__init__(f'stopped the agent: {reason}')
        self.reason = reason
        self.exit_code = exit_code


def parse(
    raw: Mapping[str,
                 Any]) -> tuple[tuple[str, ...], tuple[str, str, str] | None]:
    """Reads the checks of a backend rule.

    Returns:
        Its ``stop_if_printed`` texts and its ``stop_unless_logged`` flag,
        line and text, or None.

    Raises:
        ValueError: If either is malformed.
    """
    texts = raw.get('stop_if_printed', [])
    if not (isinstance(texts, list) and
            all(isinstance(text, str) and text for text in texts)):
        raise ValueError('stop_if_printed must be a list of non-empty texts')
    logged = raw.get('stop_unless_logged')
    if logged is None:
        return tuple(texts), None
    if not (isinstance(logged, dict) and set(logged) == set(_LOG_KEYS) and all(
            isinstance(logged[key], str) and logged[key]
            for key in _LOG_KEYS) and logged['flag'].startswith('-')):
        raise ValueError(
            'stop_unless_logged must be an object with a "flag", such as '
            '"--log-file", and a non-empty "line" and "text"')
    return tuple(texts), tuple(logged[key] for key in _LOG_KEYS)


def command(rules: Sequence['backends.Rule'], headless: bool,
            run_dir: str | None) -> tuple[list[str], dict[str, Any]]:
    """Returns what the checks of a run add to its command and invocation.

    Only a headless run is checked. Of several rules with a log check, the
    last one counts.

    Args:
        rules: The rules that the run matches.
        headless: Whether the run is headless.
        run_dir: The run directory, relative to the repository root.

    Returns:
        The arguments that set the agent's log file, and the fields of
        ``command_line.Invocation`` that hold the checks.
    """
    if not headless:
        return [], {}
    fields: dict[str, Any] = {
        'stop_if_printed':
            tuple(text for rule in rules for text in rule.stop_if_printed)
    }
    logged = [
        rule.stop_unless_logged for rule in rules if rule.stop_unless_logged
    ]
    if not logged:
        return [], fields
    flag, line, text = logged[-1]
    fields.update(log_file=f'{run_dir}/{LOG_NAME}',
                  log_line=line,
                  log_must_show=text)
    return [flag, fields['log_file']], fields


def encode(invocation: 'command_line.Invocation') -> str | None:
    """Returns the checks of a run for ``ENV``, or None if it has none."""
    if not (invocation.stop_if_printed or invocation.log_line):
        return None
    return json.dumps({
        'texts': list(invocation.stop_if_printed),
        'log': invocation.log_file,
        'line': invocation.log_line,
        'text': invocation.log_must_show,
    })


@dataclasses.dataclass
class Guard:
    """The checks of one headless run, and whether they stopped it.

    Attributes:
        texts: Texts that stop the agent when it prints them on standard
            error.
        log: The agent's log file, or None.
        line: What the line contains that the agent logs when it settles its
            mode, or None for no log check.
        text: What that line must contain.
        stopped: Why the agent was stopped; empty while it was not.
    """
    texts: tuple[str, ...] = ()
    log: pathlib.Path | None = None
    line: str | None = None
    text: str | None = None
    stopped: list[str] = dataclasses.field(default_factory=list)
    _settled: bool = False
    _lock: threading.Lock = dataclasses.field(default_factory=threading.Lock)

    @classmethod
    def take(cls, env: dict[str, str], cwd: pathlib.Path) -> 'Guard | None':
        """Removes ``ENV`` from ``env``; returns its checks, or None."""
        raw = env.pop(ENV, None)
        if raw is None:
            return None
        value = json.loads(raw)
        return cls(texts=tuple(value.get('texts') or ()),
                   log=cwd / value['log'] if value.get('log') else None,
                   line=value.get('line'),
                   text=value.get('text'))

    def start(self, process: subprocess.Popen) -> list[threading.Thread]:
        """Starts watching the agent; returns the threads to join."""
        threads = []
        if self.texts:
            threads.append(
                threading.Thread(target=self._watch_errors,
                                 args=(process,),
                                 daemon=True))
        if self.line:
            threads.append(
                threading.Thread(target=self._watch_log,
                                 args=(process,),
                                 daemon=True))
        for thread in threads:
            thread.start()
        return threads

    def stop(self, process: subprocess.Popen, reason: str) -> None:
        """Stops the agent, once, for the given reason."""
        with self._lock:
            if self.stopped:
                return
            self.stopped.append(reason)
        process.kill()

    def reason(self) -> str | None:
        """Why the agent was stopped, or None."""
        return self.stopped[0] if self.stopped else None

    def first_step(self, process: subprocess.Popen) -> None:
        """At the agent's first step, or its end: the mode must be settled.

        The log is read once more, for a line written since the last look.
        """
        if self.line is None or self._settled or self.stopped:
            return
        try:
            logged = self.log.read_text(encoding='utf-8', errors='replace')
        except OSError:
            logged = ''
        found = next(
            (line for line in logged.splitlines() if self.line in line), None)
        if found is not None:
            self._settle(process, found)
        else:
            self.stop(
                process, f'its log, {self.log.name}, had no line with '
                f'"{self.line}" before its first step')

    def _settle(self, process: subprocess.Popen, line: str) -> None:
        """Decides on the first line that settles the mode."""
        if self._settled:
            return
        self._settled = True
        if self.text not in line:
            self.stop(
                process, f'its log, {self.log.name}, shows another mode than '
                f'"{self.text}": {line.strip()}')

    def _watch_errors(self, process: subprocess.Popen) -> None:
        """Copies the agent's standard error here; stops it on a text."""
        for line in process.stderr:
            sys.stderr.write(line)
            sys.stderr.flush()
            if any(text in line for text in self.texts):
                self.stop(process, f'it printed: {line.strip()}')

    def _watch_log(self, process: subprocess.Popen) -> None:
        """Reads the log as it grows, until the line that settles the mode."""
        offset, pending = 0, ''
        while not (self._settled or self.stopped):
            ended = process.poll() is not None
            try:
                with self.log.open(encoding='utf-8', errors='replace') as log:
                    log.seek(offset)
                    pending += log.read()
                    offset = log.tell()
            except OSError:
                pass
            *lines, pending = pending.split('\n')
            found = next((line for line in lines if self.line in line), None)
            if found is not None:
                self._settle(process, found)
            elif ended:
                return
            else:
                time.sleep(_POLL_SECONDS)
