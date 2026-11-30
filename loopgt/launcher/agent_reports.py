"""What a headless agent run reports about itself: model, version, tokens.

A headless run of a backend with a ``report`` format prints machine-readable
events on standard output instead of plain text (``agents/backends.json``).
The launcher keeps them in ``runs/<run_id>/events.jsonl`` and shows only the
agent's messages, on the terminal and in ``output.txt``, as a plain-text run
would (``runner``). After the run it reads the events again for the record:

*   the model that the agent used, as the agent names it;
*   the agent's version;
*   the token usage, as counters with the agent's own names;
*   parts of the user's own configuration that the run turned out to load
    after all (``backends.USER_CONFIG``), where the agent says so.

Formats
=======

``claude-stream-json``
    ``claude --print --output-format stream-json --verbose``. The first event,
    ``system``/``init``, names the model, the version, the plugins and the
    MCP servers of the session and the directory of its automatic memory. Each
    ``result`` event carries the final message of a turn and the usage of the
    session so far, per model (``modelUsage``).

``codex-json``
    ``codex exec --json``. ``thread.started`` names the session,
    ``item.completed`` of type ``agent_message`` carries a message and
    ``turn.completed`` the usage of a turn. The events do not name the model or
    the version: Codex keeps them in its own record of the session,
    ``$CODEX_HOME/sessions/**/rollout-*-<thread id>.jsonl`` (``CODEX_HOME``
    defaults to ``~/.codex``), whose ``session_meta`` holds the version and
    whose ``turn_context`` holds the model.

``antigravity-stream-json``
    ``agy --output-format stream-json --print <prompt>``. The ``init`` event
    names the model when ``--model`` sets one, which the launcher always
    does for this row. Each ``step_update`` of type ``agent_response``
    carries text, in fragments while it is ``ACTIVE``, and the ``result``
    event the usage of the run. The events do not name the version: the
    launcher asks ``agy --version`` (``backends``, ``version``).

Nothing here is written to the repository. A run record takes the model, the
version, the counters and the names of ``USER_CONFIG`` items, never a path, a
prompt or an output.
"""

from collections.abc import Iterable, Mapping
import dataclasses
import json
import pathlib
import re
from typing import Any

# The events of a headless run, in its run directory.
EVENTS_NAME = 'events.jsonl'

_CAMEL = re.compile(r'(?<!^)(?=[A-Z])')
# Claude Code's usage counters, per model, that a record keeps.
_CLAUDE_COUNTERS = ('inputTokens', 'outputTokens', 'cacheReadInputTokens',
                    'cacheCreationInputTokens')
_BUILTIN_PLUGIN = '@builtin'


@dataclasses.dataclass(frozen=True)
class Report:
    """What an agent reported about a run.

    Attributes:
        model: The model the agent used, or None if it did not say.
        version: The agent's version, or None.
        tokens: Token counters with the agent's names, summed over the run,
            or None if the agent reported none.
        loaded: Items of ``backends.USER_CONFIG`` that the run loaded
            although the launcher tried to keep them out.
    """
    model: str | None = None
    version: str | None = None
    tokens: Mapping[str, int] | None = None
    loaded: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class Shown:
    """What one event shows while the run goes on.

    Attributes:
        message: A message of the agent, for standard output and
            ``output.txt``, or None.
        notice: A note for standard error, or None.
        acts: Whether the event shows a step of the agent's own, such as an
            answer or a tool call, which a run's checks may wait for
            (``agent_guard``). Only readers that can tell set it.
    """
    message: str | None = None
    notice: str | None = None
    acts: bool = False


def _event(line: str) -> dict | None:
    try:
        value = json.loads(line)
    except ValueError:
        return None
    return value if isinstance(value, dict) else None


def _text(value: Any) -> str | None:
    return value.strip() if isinstance(value, str) and value.strip() else None


def _add(total: dict[str, int], name: str, value: Any) -> None:
    if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
        total[name] = total.get(name, 0) + value


class ClaudeStreamJson:
    """Reads ``claude --output-format stream-json`` (module docstring)."""

    def __init__(self):
        self._model = None
        self._version = None
        self._usage: Mapping[str, Any] = {}
        self._loaded: set[str] = set()

    def feed(self, line: str) -> Shown:
        """Takes one line of standard output; returns what it shows."""
        event = _event(line)
        if event is None:
            return Shown(message=line.rstrip('\n') or None)
        kind = event.get('type')
        if kind == 'system' and event.get('subtype') == 'init':
            self._model = _text(event.get('model'))
            self._version = _text(event.get('claude_code_version'))
            plugins = event.get('plugins') or []
            if any(not str(plugin.get('source', '')).endswith(_BUILTIN_PLUGIN)
                   for plugin in plugins
                   if isinstance(plugin, dict)):
                self._loaded.add('plugins')
            if event.get('mcp_servers'):
                self._loaded.add('mcp-servers')
            if event.get('memory_paths'):
                self._loaded.add('memory')
        elif kind == 'result':
            if isinstance(event.get('modelUsage'), dict):
                self._usage = event['modelUsage']
            text = _text(event.get('result'))
            if event.get('is_error') and text:
                return Shown(notice=text)
            return Shown(message=text)
        return Shown()

    def report(self, environ: Mapping[str, str]) -> Report:
        """Returns what the events said, once they are all fed."""
        del environ  # Unused: everything is in the events.
        tokens: dict[str, int] = {}
        for usage in self._usage.values():
            if isinstance(usage, dict):
                for counter in _CLAUDE_COUNTERS:
                    _add(tokens,
                         _CAMEL.sub('_', counter).lower(), usage.get(counter))
        return Report(model=self._model,
                      version=self._version,
                      tokens=tokens or None,
                      loaded=tuple(sorted(self._loaded)))


class CodexJson:
    """Reads ``codex exec --json`` (module docstring)."""

    def __init__(self):
        self._thread = None
        self._tokens: dict[str, int] = {}

    def feed(self, line: str) -> Shown:
        """Takes one line of standard output; returns what it shows."""
        event = _event(line)
        if event is None:
            return Shown(message=line.rstrip('\n') or None)
        kind = event.get('type')
        item = event.get('item') if isinstance(event.get('item'), dict) else {}
        if kind == 'thread.started':
            self._thread = _text(event.get('thread_id'))
        elif kind == 'item.completed' and item.get('type') == 'agent_message':
            return Shown(message=_text(item.get('text')))
        elif kind == 'turn.completed' and isinstance(event.get('usage'), dict):
            for name, value in event['usage'].items():
                _add(self._tokens, str(name), value)
        elif kind in ('error', 'turn.failed'):
            error = event.get('error')
            message = (error.get('message')
                       if isinstance(error, dict) else event.get('message'))
            return Shown(notice=_text(message))
        return Shown()

    def report(self, environ: Mapping[str, str]) -> Report:
        """Returns what the events and Codex's record of the session said."""
        model, version = None, None
        session = _codex_session(environ, self._thread)
        for event in _lines(session):
            payload = event.get('payload')
            if not isinstance(payload, dict):
                continue
            if event.get('type') == 'session_meta':
                version = _text(payload.get('cli_version')) or version
            elif event.get('type') == 'turn_context':
                model = _text(payload.get('model')) or model
        return Report(model=model, version=version, tokens=self._tokens or None)


def _codex_session(environ: Mapping[str, str],
                   thread: str | None) -> pathlib.Path | None:
    """Finds Codex's record of a session by its thread id."""
    if not thread or not re.fullmatch(r'[0-9A-Za-z-]+', thread):
        return None
    home = environ.get('CODEX_HOME') or str(
        pathlib.Path(environ.get('HOME') or pathlib.Path.home()) / '.codex')
    found = sorted(
        (pathlib.Path(home) / 'sessions').glob(f'**/rollout-*-{thread}.jsonl'))
    return found[-1] if found else None


def _lines(path: pathlib.Path | None) -> Iterable[dict]:
    if path is None:
        return
    try:
        text = path.read_text(encoding='utf-8', errors='replace')
    except OSError:
        return
    for line in text.splitlines():
        event = _event(line)
        if event is not None:
            yield event


class AntigravityStreamJson:
    """Reads ``agy --output-format stream-json`` (module docstring)."""

    def __init__(self):
        self._model = None
        self._tokens: dict[str, int] = {}
        self._texts: dict[object, str] = {}

    def feed(self, line: str) -> Shown:
        """Takes one line of standard output; returns what it shows."""
        event = _event(line)
        if event is None:
            return Shown(message=line.rstrip('\n') or None)
        kind = event.get('event')
        if kind == 'init' and isinstance(event.get('init'), dict):
            self._model = _text(event['init'].get('model'))
        elif kind == 'step_update' and isinstance(event.get('step_update'),
                                                  dict):
            return self._step(event['step_update'])
        elif kind == 'result' and isinstance(event.get('result'), dict):
            result = event['result']
            tokens: dict[str, int] = {}
            for name, value in (result.get('usage') or {}).items():
                _add(tokens, str(name), value)
            self._tokens = tokens
            if result.get('status') not in (None, 'SUCCESS'):
                return Shown(notice=_text(result.get('error')) or
                             f'agy: {result.get("status")}')
        return Shown()

    def _step(self, step: Mapping) -> Shown:
        """A step: an answer of the agent is shown once it is done.

        Every step but the user's input is the agent's own. Its first event,
        an answer or a tool call ``ACTIVE``, comes before the first tool
        runs.
        """
        acts = step.get('step_type') not in (None, 'user_input')
        if step.get('step_type') != 'agent_response':
            return Shown(acts=acts)
        key = (step.get('conversation_id'), step.get('step_index'))
        delta = step.get('text_delta')
        text = self._texts.get(key,
                               '') + (delta if isinstance(delta, str) else '')
        if step.get('state') != 'DONE':
            self._texts[key] = text
            return Shown(acts=True)
        self._texts.pop(key, None)
        return Shown(message=_text(text), acts=True)

    def report(self, environ: Mapping[str, str]) -> Report:
        """Returns what the events said, once they are all fed."""
        del environ  # Unused: everything is in the events.
        return Report(model=self._model, tokens=self._tokens or None)


READERS = {
    'claude-stream-json': ClaudeStreamJson,
    'codex-json': CodexJson,
    'antigravity-stream-json': AntigravityStreamJson,
}


def reader(
        report_format: str
) -> ClaudeStreamJson | CodexJson | AntigravityStreamJson:
    """Returns a fresh reader for a format, a key of ``READERS``."""
    return READERS[report_format]()


def read(report_format: str, events: pathlib.Path,
         environ: Mapping[str, str]) -> Report:
    """Reads the events a run kept, and returns its report.

    Args:
        report_format: A key of ``READERS``.
        events: The run's ``events.jsonl``. A missing file reports nothing.
        environ: The agent's environment, which says where the agent keeps
            its own records.

    Returns:
        The report; empty if the run kept no events.
    """
    try:
        text = events.read_text(encoding='utf-8', errors='replace')
    except OSError:
        return Report()
    found = reader(report_format)
    for line in text.splitlines():
        found.feed(line)
    return found.report(environ)
