"""Agent backends: how to start a coding agent CLI.

This project does not talk to a model itself. It launches an existing coding
agent CLI and tells it which role to play. A *backend* is one row of the
adapter table ``agents/backends.json``. Adding an agent means adding a row,
not writing code.

Design
======

**Protocol first.** An endpoint is a base URL, a key and the wire protocol it
speaks. A backend declares the protocols it can speak. The launcher refuses a
mismatch instead of letting the agent fail with an opaque HTTP error, and
when no backend is named it picks an installed one that speaks the
endpoint's protocol.

**Rules, not flag strings.** A row is a list of rules. Each rule names a
condition and contributes any of three things:

* ``settings``: a nested object in the agent's own, documented configuration
  keys. The launcher merges the settings of all matching rules and
  serialises the result with the row's ``settings_format``: one JSON object
  behind a flag, or one ``key=value`` override per leaf with TOML values.
* ``arguments``: literal command-line arguments.
* ``environment``: environment variables for the agent process. A null
  value removes the variable from the environment the agent inherits.

A rule may also say what of the user's own configuration it keeps out of the
run (``isolates``, below).

**Secrets stay in the environment.** ``{api_key}`` is accepted only inside
``environment``. A row that would put the key on the command line is
rejected when the table is loaded.

Effort, isolation and the agent's report
========================================

Three keys of a row describe what a run uses, so that its record can say it:

* ``effort``: the reasoning effort levels the agent accepts and the
  ``default`` the launcher passes when ``LOOPGT_EFFORT`` does not name one. The
  launcher always passes an effort, through a rule that contains
  ``{effort}``, so that a run never takes the effort of the user's own
  configuration. A row without such a rule is refused.

  Where the effort is part of the model's name, as in
  ``gemini-4-hydrogen-high``, ``effort`` also names the ``separator``, and
  the row a ``default_model`` without one. The launcher then passes the
  model as ``<model><separator><effort>`` through ``{model}`` and records
  the model and the effort apart (``command_line.model_and_effort``):
  ``LOOPGT_MODEL`` may name the model with or without its effort, and a model
  whose effort differs from ``LOOPGT_EFFORT`` is refused.
* ``user_config``: what the agent can load from the user's own
  configuration, out of ``USER_CONFIG``. The rules that keep an item out of
  the run name it in ``isolates``. What is left is recorded as not kept out
  (``command_line.Invocation.not_kept_out``): the record never claims more
  isolation than the matching rules provide. Each item was checked with a
  real run of the agent (``docs/agents.md``). The launcher keeps
  ``environment`` out for every row (``agent_env``).
* ``sign_in_environment``: the variables that the agent's sign-in needs,
  which the launcher passes on although they are not on its allowlist
  (``agent_env``).
* ``report``: the format of the machine-readable output of a headless run, a
  key of ``agent_reports.READERS``. The launcher reads the model, the
  agent's version and the token usage from it.
* ``version``: arguments that make the executable print its version. The
  launcher runs it after a run whose report did not name the version, for
  example an interactive one.


Configuration
=============

The user describes the endpoint once, with agent-neutral variables:

    LOOPGT_BACKEND    backend to use; optional when the protocol decides it
    LOOPGT_MODEL      model identifier, passed through unchanged
    LOOPGT_EFFORT     reasoning effort, one of the row's levels; unset means
                   the row's default
    LOOPGT_BASE_URL   API base URL; unset means "use the agent's own login"
    LOOPGT_API_KEY    API key
    LOOPGT_PROTOCOL   protocol of the endpoint: anthropic-messages or
                   openai-responses
    LOOPGT_AUTH       how the key is sent where the protocol allows a choice:
                   x-api-key (default) or bearer
    LOOPGT_PERMISSION permission level of the agent: guarded, auto or
                   unrestricted (see below)

Every variable has a per-role form with the suffix ``_<ROLE>``, for example
``LOOPGT_MODEL_REVIEWER``, which takes precedence. A Reviewer can therefore run
on a different model, or a different provider, than the Researcher.

Permission levels
=================

How much the agent may do without asking, from least to most:

    guarded        the agent's own permission checks stay on: it asks
                   before anything but file edits (default of an
                   interactive ``run``; a headless run refuses it)
    auto           the agent decides without asking, but its own
                   automatic review still refuses risky actions (default
                   of a headless ``run`` and of every pipeline, which
                   nobody watches)
    unrestricted   permission checks are off; sandboxed machines only

Each level is also a condition. A row must have a rule for every level
above ``guarded`` that it is run at; otherwise the launcher refuses the
run instead of starting an agent that would silently fall back to asking.

Conditions
==========

    always         every run
    interactive    the agent runs attached to the terminal
    headless       non-interactive run
    guarded        permission level guarded
    auto           permission level auto
    unrestricted   permission level unrestricted
    model          a model is configured
    endpoint       a base URL is configured
    key            an API key is configured
    key-only       an API key is configured without a base URL
    key:x-api-key  a key is configured and LOOPGT_AUTH is x-api-key
    key:bearer     a key is configured and LOOPGT_AUTH is bearer

A rule's ``when`` is one condition or a list of conditions that must all
hold. Rules apply in table order, and later settings override earlier ones.

Placeholders: ``{model}``, ``{base_url}``, ``{effort}``, ``{home}`` (the
user's home directory) and, in ``environment`` only, ``{api_key}``.

A rule may also name a ``prompt_flag``: the flag that must stand right before
the prompt, for an agent whose flag takes the prompt as its value (the last
matching rule's counts). It may also name checks of a headless run,
``stop_if_printed`` and ``stop_unless_logged`` (``agent_guard``).
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import json
import pathlib
import re
import shutil
from typing import Any

from loopgt.launcher import agent_guard
from loopgt.launcher import agent_reports

ENV_PREFIX = 'LOOPGT_'
REDACTED = '<redacted>'
# The backend table.
BACKENDS_FILE = 'agents/backends.json'

PROTOCOLS = ('anthropic-messages', 'openai-responses', 'gemini')
AUTH_SCHEMES = ('x-api-key', 'bearer')
GUARDED = 'guarded'
AUTO = 'auto'
UNRESTRICTED = 'unrestricted'
PERMISSIONS = (GUARDED, AUTO, UNRESTRICTED)  # From least to most autonomy.
CONDITIONS = ('always', 'interactive', 'headless', *PERMISSIONS, 'model',
              'endpoint', 'key', 'key-only', 'key:x-api-key', 'key:bearer')

# What a coding agent can load from the user's own configuration
# (docs/agents.md, "Isolation").
USER_CONFIG = ('settings', 'instructions', 'memory', 'plugins', 'mcp-servers',
               'skills', 'hooks', 'rules', 'environment')

_SETTINGS_STYLES = ('json-object', 'toml-overrides')
_PROMPT_MODES = ('argument', 'stdin')
_ROW_KEYS = frozenset({
    'description', 'executable', 'protocols', 'settings_format', 'prompt',
    'effort', 'default_model', 'report', 'version', 'user_config',
    'sign_in_environment', 'rules'
})
_RULE_KEYS = frozenset({
    'when', 'settings', 'arguments', 'environment', 'isolates', 'prompt_flag',
    'stop_if_printed', 'stop_unless_logged'
})
KEY_PLACEHOLDER = '{api_key}'
_LEVEL = re.compile(r'[a-z][a-z0-9-]*')


class BackendError(ValueError):
    """The adapter table is malformed or no backend can serve a request."""


@dataclasses.dataclass(frozen=True)
class Rule:
    """One rule of a backend row.

    Attributes:
        when: Conditions that must all hold for the rule to apply.
        settings: Nested configuration in the agent's own keys.
        arguments: Literal command-line arguments.
        environment: Environment variables for the agent process; None
            removes a variable.
        isolates: What of the user's own configuration the rule keeps out
            of the run, out of ``USER_CONFIG``.
        prompt_flag: The flag that stands right before the prompt, or None.
        stop_if_printed: Texts that stop a headless run (``agent_guard``).
        stop_unless_logged: Flag, line and text of a log check of a
            headless run (``agent_guard``), or None.
    """
    when: tuple[str, ...]
    settings: Mapping[str, Any]
    arguments: tuple[str, ...]
    environment: Mapping[str, str | None]
    isolates: tuple[str, ...] = ()
    prompt_flag: str | None = None
    stop_if_printed: tuple[str, ...] = ()
    stop_unless_logged: tuple[str, str, str] | None = None


@dataclasses.dataclass(frozen=True)
class Backend:
    """One row of the adapter table.

    Attributes:
        name: Key of the row.
        description: One line for humans.
        executable: The agent's command.
        protocols: Wire protocols the agent can speak.
        settings_style: ``json-object`` or ``toml-overrides``.
        settings_flag: Flag that carries the serialised settings.
        prompt: ``argument`` or ``stdin``.
        rules: The rules, in table order.
        efforts: The reasoning effort levels the agent accepts.
        default_effort: The level passed when none is configured.
        effort_separator: Where the effort is part of the model's name, what
            joins them; None otherwise.
        default_model: The model passed when none is configured, for a row
            whose effort is part of the model's name; None otherwise.
        report: Format of the machine-readable output of a headless run,
            or None if the agent has none.
        version: Arguments that make the executable print its version,
            for runs whose report does not name it; empty if there are
            none.
        user_config: What the agent can load from the user's own
            configuration, out of ``USER_CONFIG``.
        sign_in_environment: The variables that the agent's sign-in needs.
    """
    name: str
    description: str
    executable: str
    protocols: tuple[str, ...]
    settings_style: str | None = None
    settings_flag: str | None = None
    prompt: str = 'argument'
    rules: tuple[Rule, ...] = ()
    efforts: tuple[str, ...] = ()
    default_effort: str | None = None
    effort_separator: str | None = None
    default_model: str | None = None
    report: str | None = None
    version: tuple[str, ...] = ()
    user_config: tuple[str, ...] = ()
    sign_in_environment: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class Settings:
    """The agent-neutral configuration for one run.

    Attributes:
        backend: Name of the backend, or None to let the protocol decide.
        model: Model identifier, or None for the agent's default.
        effort: Reasoning effort, or None for the row's default.
        base_url: API base URL, or None to use the agent's own login.
        api_key: API key, or None.
        protocol: Protocol of the endpoint, or None if not stated.
        auth: How the key is sent where the protocol allows a choice.
        permission: Permission level from the environment, or None if it
            does not set one; the command then picks its own default.
    """
    backend: str | None = None
    model: str | None = None
    effort: str | None = None
    base_url: str | None = None
    api_key: str | None = None
    protocol: str | None = None
    auth: str = AUTH_SCHEMES[0]
    permission: str | None = None


def _setting(environ: Mapping[str, str], name: str, role: str) -> str | None:
    """Reads ``LOOPGT_<NAME>_<ROLE>``, falling back to ``LOOPGT_<NAME>``."""
    for key in (f'{ENV_PREFIX}{name}_{role.upper()}', f'{ENV_PREFIX}{name}'):
        value = environ.get(key, '').strip()
        if value:
            return value
    return None


def settings_from_environ(environ: Mapping[str, str], role: str) -> Settings:
    """Resolves the configuration for a role from environment variables.

    Args:
        environ: The process environment.
        role: The role about to run; selects per-role overrides.

    Returns:
        The settings, with role-specific variables taking precedence.

    Raises:
        BackendError: If the protocol, the auth scheme or the permission
            level is not a known one.
    """
    protocol = _setting(environ, 'PROTOCOL', role)
    if protocol is not None and protocol not in PROTOCOLS:
        raise BackendError(
            f'{ENV_PREFIX}PROTOCOL is "{protocol}"; expected one '
            f'of: {", ".join(PROTOCOLS)}')
    auth = _setting(environ, 'AUTH', role) or AUTH_SCHEMES[0]
    if auth not in AUTH_SCHEMES:
        raise BackendError(f'{ENV_PREFIX}AUTH is "{auth}"; expected one of: '
                           f'{", ".join(AUTH_SCHEMES)}')
    permission = _setting(environ, 'PERMISSION', role)
    if permission is not None and permission not in PERMISSIONS:
        raise BackendError(
            f'{ENV_PREFIX}PERMISSION is "{permission}"; expected one of: '
            f'{", ".join(PERMISSIONS)}')
    return Settings(backend=_setting(environ, 'BACKEND', role),
                    model=_setting(environ, 'MODEL', role),
                    effort=_setting(environ, 'EFFORT', role),
                    base_url=_setting(environ, 'BASE_URL', role),
                    api_key=_setting(environ, 'API_KEY', role),
                    protocol=protocol,
                    auth=auth,
                    permission=permission)


def _contains_secret(value: Any) -> bool:
    """Returns whether a JSON value mentions the key placeholder anywhere."""
    if isinstance(value, str):
        return KEY_PLACEHOLDER in value
    if isinstance(value, dict):
        return any(
            _contains_secret(k) or _contains_secret(v)
            for k, v in value.items())
    if isinstance(value, list):
        return any(_contains_secret(item) for item in value)
    return False


def _is_string_list(value: Any) -> bool:
    return isinstance(value, list) and all(isinstance(v, str) for v in value)


def _parse_rule(backend: str, raw: Any) -> Rule:
    if not isinstance(raw, dict) or set(raw) - _RULE_KEYS or 'when' not in raw:
        raise BackendError(
            f'backend "{backend}": a rule needs "when" and may only have '
            f'{sorted(_RULE_KEYS)}')
    when = raw['when']
    if isinstance(when, str):
        when = [when]
    when = tuple(when) if _is_string_list(when) else ()
    unknown = [condition for condition in when if condition not in CONDITIONS]
    if not when or unknown:
        raise BackendError(
            f'backend "{backend}": unknown condition(s) {unknown or when}; '
            f'known: {", ".join(CONDITIONS)}')
    settings = raw.get('settings', {})
    arguments = raw.get('arguments', [])
    environment = raw.get('environment', {})
    isolates = raw.get('isolates', [])
    if not isinstance(settings, dict):
        raise BackendError(f'backend "{backend}": settings must be an object')
    if not _is_string_list(arguments):
        raise BackendError(
            f'backend "{backend}": arguments must be a string list')
    if not isinstance(environment, dict) or not _is_string_list(
        [value for value in environment.values() if value is not None]):
        raise BackendError(f'backend "{backend}": environment must map names '
                           'to strings, or to null to remove a variable')
    if not _is_string_list(isolates) or set(isolates) - set(USER_CONFIG):
        raise BackendError(
            f'backend "{backend}": isolates must be a list out of '
            f'{list(USER_CONFIG)}')
    if _contains_secret(settings) or _contains_secret(arguments):
        raise BackendError(
            f'backend "{backend}" would put the API key on the command line: '
            f'{KEY_PLACEHOLDER} is only allowed inside "environment"')
    prompt_flag = raw.get('prompt_flag')
    if prompt_flag is not None and not (isinstance(prompt_flag, str) and
                                        prompt_flag.startswith('-')):
        raise BackendError(
            f'backend "{backend}": prompt_flag must be a flag, such as '
            '"--print"')
    try:
        stop_if_printed, logged = agent_guard.parse(raw)
    except ValueError as error:
        raise BackendError(f'backend "{backend}": {error}') from error
    return Rule(when=when,
                settings=settings,
                arguments=tuple(arguments),
                environment=dict(environment),
                isolates=tuple(isolates),
                prompt_flag=prompt_flag,
                stop_if_printed=stop_if_printed,
                stop_unless_logged=logged)


def _is_level_list(value: Any) -> bool:
    """Whether a value is a non-empty list of effort level names."""
    return (_is_string_list(value) and bool(value) and
            all(_LEVEL.fullmatch(level) for level in value))


def _parse_effort(name: str,
                  raw: Any) -> tuple[tuple[str, ...], str | None, str | None]:
    """Reads a row's ``effort``: its levels, its default and its separator."""
    if raw is None:
        return (), None, None
    levels = raw.get('levels') if isinstance(raw, dict) else None
    default = raw.get('default') if isinstance(raw, dict) else None
    separator = raw.get('separator') if isinstance(raw, dict) else None
    if (not isinstance(raw, dict) or
            set(raw) - {'levels', 'default', 'separator'} or
            not _is_level_list(levels) or default not in levels or
            not (separator is None or
                 isinstance(separator, str) and separator)):
        raise BackendError(
            f'backend "{name}": effort must be an object with "levels", a '
            'non-empty list of lower-case names, a "default" among them and, '
            'where the effort is part of the model\'s name, a "separator"')
    return tuple(levels), default, separator


def _parse_user_config(name: str, raw: Any,
                       rules: Sequence[Rule]) -> tuple[str, ...]:
    """Reads a row's ``user_config``, in the order of ``USER_CONFIG``.

    Raises:
        BackendError: If it names an unknown item, or a rule isolates an
            item it does not name.
    """
    if not _is_string_list(raw) or set(raw) - set(USER_CONFIG):
        raise BackendError(
            f'backend "{name}": user_config must be a list out of '
            f'{list(USER_CONFIG)}')
    unlisted = {item for rule in rules for item in rule.isolates} - set(raw)
    if unlisted:
        raise BackendError(
            f'backend "{name}": rules isolate {sorted(unlisted)}, which '
            'user_config does not list')
    return tuple(item for item in USER_CONFIG if item in raw)


def _parse(name: str, raw: Any) -> Backend:
    if not isinstance(raw, dict):
        raise BackendError(f'backend "{name}" must be a JSON object')
    if set(raw) - _ROW_KEYS:
        raise BackendError(
            f'backend "{name}": unknown keys {sorted(set(raw) - _ROW_KEYS)}')
    executable = raw.get('executable')
    if not isinstance(executable, str) or not executable:
        raise BackendError(f'backend "{name}": executable is missing')
    protocols = raw.get('protocols')
    if (not _is_string_list(protocols) or not protocols or
            set(protocols) - set(PROTOCOLS)):
        raise BackendError(
            f'backend "{name}": protocols must be a non-empty subset of '
            f'{list(PROTOCOLS)}')
    style, flag = None, None
    if 'settings_format' in raw:
        settings_format = raw['settings_format']
        if not isinstance(settings_format, dict):
            raise BackendError(
                f'backend "{name}": settings_format must be an object')
        style, flag = settings_format.get('style'), settings_format.get('flag')
        if style not in _SETTINGS_STYLES or not isinstance(flag, str):
            raise BackendError(
                f'backend "{name}": settings_format needs a "flag" and a '
                f'"style" in {list(_SETTINGS_STYLES)}')
    prompt = raw.get('prompt', 'argument')
    if prompt not in _PROMPT_MODES:
        raise BackendError(
            f'backend "{name}": prompt must be one of {list(_PROMPT_MODES)}')
    rules = raw.get('rules', [])
    if not isinstance(rules, list):
        raise BackendError(f'backend "{name}": rules must be a list')
    parsed = tuple(_parse_rule(name, rule) for rule in rules)
    if style is None and any(rule.settings for rule in parsed):
        raise BackendError(
            f'backend "{name}": rules use settings but the row has no '
            'settings_format')
    return Backend(name=name,
                   description=str(raw.get('description', '')),
                   executable=executable,
                   protocols=tuple(protocols),
                   settings_style=style,
                   settings_flag=flag,
                   prompt=prompt,
                   rules=parsed,
                   **_parse_run_keys(name, raw, parsed))


def _parse_run_keys(name: str, raw: dict, rules: Sequence[Rule]) -> dict:
    """Reads the keys of a row that say what a run uses.

    Returns:
        ``efforts``, ``default_effort``, ``effort_separator``,
        ``default_model``, ``report``, ``version``, ``user_config`` and
        ``sign_in_environment``.
    """
    efforts, default_effort, separator = _parse_effort(name, raw.get('effort'))
    default_model = raw.get('default_model')
    if (separator is None) != (default_model
                               is None) or not (default_model is None or
                                                isinstance(default_model, str)):
        raise BackendError(
            f'backend "{name}": a row whose effort is part of the model\'s '
            'name has a "separator" in "effort" and a "default_model", and '
            'no other row has either')
    report = raw.get('report')
    if report is not None and report not in agent_reports.READERS:
        raise BackendError(f'backend "{name}": report must be one of '
                           f'{sorted(agent_reports.READERS)}')
    version = raw.get('version', [])
    if not _is_string_list(version):
        raise BackendError(
            f'backend "{name}": version must be a list of arguments')
    sign_in = raw.get('sign_in_environment', [])
    if not (_is_string_list(sign_in) and all(
            re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', item) for item in sign_in)):
        raise BackendError(f'backend "{name}": sign_in_environment must be a '
                           'list of variable names')
    return {
        'efforts':
            efforts,
        'default_effort':
            default_effort,
        'effort_separator':
            separator,
        'default_model':
            default_model,
        'report':
            report,
        'version':
            tuple(version),
        'user_config':
            _parse_user_config(name, raw.get('user_config', []), rules),
        'sign_in_environment':
            tuple(sign_in),
    }


def load(root: pathlib.Path) -> dict[str, Backend]:
    """Loads the adapter table ``agents/backends.json``.

    Args:
        root: Repository root.

    Returns:
        The backends by name, in table order.

    Raises:
        BackendError: If the file is missing or malformed.
    """
    table = root / BACKENDS_FILE
    try:
        raw = json.loads(table.read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        raise BackendError(f'{table}: {error}') from error
    rows = raw.get('backends') if isinstance(raw, dict) else None
    if not isinstance(rows, dict) or not rows:
        raise BackendError(f'{table}: needs a non-empty "backends" object')
    return {name: _parse(name, row) for name, row in rows.items()}


def on_path(executable: str) -> bool:
    """Returns whether an executable can be found on ``PATH``."""
    return shutil.which(executable) is not None


def select(table: Mapping[str, Backend],
           settings: Settings,
           requested: str | None = None,
           is_installed: Callable[[str], bool] = on_path) -> Backend:
    """Chooses the backend for a run and checks it fits the endpoint.

    Args:
        table: The adapter table.
        settings: The configuration for the run.
        requested: A backend named on the command line; overrides
            ``settings.backend``.
        is_installed: Tells whether an executable is available. Defaults to
            a ``PATH`` lookup.

    Returns:
        The named backend, or, when none is named, the first installed
        backend that speaks the endpoint's protocol.

    Raises:
        BackendError: If the name is unknown, the backend does not speak
            the endpoint's protocol, or nothing suitable is installed.
    """
    name = requested or settings.backend
    if name:
        if name not in table:
            raise BackendError(
                f'unknown backend "{name}"; available: {", ".join(table)}')
        backend = table[name]
        if (settings.base_url and settings.protocol and
                settings.protocol not in backend.protocols):
            speakers = [
                b.name
                for b in table.values()
                if settings.protocol in b.protocols
            ]
            raise BackendError(
                f'the endpoint speaks {settings.protocol} but backend '
                f'"{name}" speaks {", ".join(backend.protocols)}. Backends '
                f'for {settings.protocol}: {", ".join(speakers) or "none"}')
        return backend
    if not settings.base_url:
        raise BackendError(
            f'no backend selected: pass --backend or set {ENV_PREFIX}BACKEND')
    if not settings.protocol:
        raise BackendError(
            f'set {ENV_PREFIX}PROTOCOL to the protocol your endpoint speaks '
            f'({", ".join(PROTOCOLS)}) so that a backend can be chosen, or '
            'name a backend')
    speakers = [b for b in table.values() if settings.protocol in b.protocols]
    for backend in speakers:
        if is_installed(backend.executable):
            return backend
    if speakers:
        raise BackendError(
            f'no installed agent speaks {settings.protocol}. Install one of: ' +
            ', '.join(b.executable for b in speakers))
    raise BackendError(
        f'no backend in the adapter table speaks {settings.protocol}')
