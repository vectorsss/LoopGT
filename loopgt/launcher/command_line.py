"""The command of one run, built from a row of the backend table.

``build`` takes a backend (``backends``), the settings, the permission
level and the run's mode, and returns an ``Invocation``: the command line,
the environment to add or remove, the model and effort it asks for, what
of the user's own configuration it does not keep out, and what the launcher
watches while it runs (``agent_guard``). It applies the matching rules in
their order and fills in ``{model}``, ``{effort}`` and ``{api_key}``; the
key only ever goes into the environment.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib
import re
from typing import Any

from loopgt.launcher import agent_guard
from loopgt.launcher import backends

_MODEL = '{model}'

_EFFORT = '{effort}'

_BARE_KEY = re.compile(r'[A-Za-z0-9_-]+')


@dataclasses.dataclass(frozen=True)
class Invocation:
    """A fully resolved agent command.

    Attributes:
        argv: The command line. It never contains the API key.
        env: Environment variables to set on top of the inherited ones.
        stdin: Text to send on standard input, or None.
        secret_names: Names of the variables in ``env`` that hold the key.
        unset: Inherited variables to remove before ``env`` is applied.
        effort: The reasoning effort passed to the agent.
        not_kept_out: What of the user's own configuration the agent may
            still load, in the order of ``USER_CONFIG``.
        model: The model the run asks for, without its effort; None for the
            agent's default.
        stop_if_printed: Texts that stop a headless run (``agent_guard``).
        log_file: The agent's log, relative to the repository root, for a
            log check of a headless run; None for none.
        log_line: The line of that log that settles the agent's mode.
        log_must_show: What that line must contain.
    """
    argv: tuple[str, ...]
    env: Mapping[str, str]
    stdin: str | None
    secret_names: frozenset[str]
    unset: frozenset[str] = frozenset()
    effort: str | None = None
    not_kept_out: tuple[str, ...] = ()
    model: str | None = None
    stop_if_printed: tuple[str, ...] = ()
    log_file: str | None = None
    log_line: str | None = None
    log_must_show: str | None = None

    def describe(self) -> dict:
        """Returns a printable form with every secret value redacted."""
        return {
            'argv': list(self.argv),
            'env': {
                name: backends.REDACTED if name in self.secret_names else value
                for name, value in sorted(self.env.items())
            },
            'unset': sorted(self.unset),
            'stdin': self.stdin,
            'model': self.model,
            'effort': self.effort,
            'stop_if_printed': list(self.stop_if_printed),
            'log_file': self.log_file,
            'log_line': self.log_line,
            'log_must_show': self.log_must_show,
            'user_config_not_kept_out': list(self.not_kept_out),
        }


def active_conditions(settings: backends.Settings, headless: bool,
                      permission: str) -> frozenset[str]:
    """Returns the conditions that hold for a run."""
    conditions = {
        'always',
        'headless' if headless else 'interactive',
        permission,
    }
    if settings.model:
        conditions.add('model')
    if settings.base_url:
        conditions.add('endpoint')
    if settings.api_key:
        conditions.update(('key', f'key:{settings.auth}'))
        if not settings.base_url:
            conditions.add('key-only')
    return frozenset(conditions)


def _fill(value: Any, values: Mapping[str, str]) -> Any:
    """Substitutes placeholders in every string of a JSON value."""
    if isinstance(value, str):
        for placeholder, text in values.items():
            value = value.replace(placeholder, text)
        return value
    if isinstance(value, dict):
        return {key: _fill(item, values) for key, item in value.items()}
    if isinstance(value, list):
        return [_fill(item, values) for item in value]
    return value


def _contains(value: Any, placeholder: str) -> bool:
    """Returns whether a JSON value mentions a placeholder anywhere."""
    if isinstance(value, str):
        return placeholder in value
    if isinstance(value, dict):
        return any(_contains(item, placeholder) for item in value.values())
    if isinstance(value, (list, tuple)):
        return any(_contains(item, placeholder) for item in value)
    return False


def model_and_effort(backend: backends.Backend,
                     settings: backends.Settings) -> tuple[str | None, str]:
    """Returns the model a run asks for and its reasoning effort.

    For a row whose effort is part of the model's name, the model comes
    without its effort: the configured one or the row's default, from which
    a known effort at its end is split off. That effort must agree with a
    configured one, and stands in for it when none is configured.

    Returns:
        The model, or None for the agent's default, and the effort.

    Raises:
        BackendError: If the row declares no effort, the effort is not
            among its levels, or the model names another effort than the
            configured one.
    """
    separator = backend.effort_separator
    if separator is None:
        return settings.model, effort_for(backend, settings)
    model = settings.model or backend.default_model
    named = next((level for level in backend.efforts
                  if model.endswith(f'{separator}{level}')), None)
    if named is None:
        return model, effort_for(backend, settings)
    if settings.effort and settings.effort != named:
        raise backends.BackendError(
            f'the model "{model}" has the effort "{named}", but '
            f'{backends.ENV_PREFIX}EFFORT is "{settings.effort}": they '
            'disagree. Name the model without its effort, or the same effort '
            'in both')
    return model[:-len(f'{separator}{named}')], named


def effort_for(backend: backends.Backend, settings: backends.Settings) -> str:
    """Returns the reasoning effort of a run: configured, else the default.

    Raises:
        BackendError: If the row declares no effort, or the configured one
            is not among its levels.
    """
    if not backend.efforts:
        raise backends.BackendError(
            f'backend "{backend.name}" declares no reasoning effort: add an '
            '"effort" object with its levels and a default to its row')
    effort = settings.effort or backend.default_effort
    if effort not in backend.efforts:
        raise backends.BackendError(
            f'{backends.ENV_PREFIX}EFFORT is "{effort}", which backend '
            f'"{backend.name}" does not accept; expected one of: '
            f'{", ".join(backend.efforts)}')
    return effort


def _merge(base: dict, extra: Mapping[str, Any]) -> None:
    """Deep-merges ``extra`` into ``base``; later values win."""
    for key, value in extra.items():
        if isinstance(value, dict) and isinstance(base.get(key), dict):
            _merge(base[key], value)
        else:
            base[key] = json.loads(json.dumps(value))


def _toml_value(value: Any) -> str:
    if isinstance(value, bool):
        return 'true' if value else 'false'
    if isinstance(value, (int, float)):
        return repr(value)
    if isinstance(value, str):
        # A JSON string literal is also a valid TOML basic string.
        return json.dumps(value)
    if isinstance(value, list):
        return '[' + ', '.join(_toml_value(item) for item in value) + ']'
    raise backends.BackendError(f'cannot write {value!r} as a TOML value')


def _toml_overrides(settings: Mapping[str, Any], prefix: str = '') -> list[str]:
    """Flattens nested settings into ``dotted.key=<TOML value>`` strings."""
    overrides = []
    for key, value in settings.items():
        if not _BARE_KEY.fullmatch(key):
            raise backends.BackendError(f'"{key}" is not a bare TOML key')
        if isinstance(value, dict):
            overrides += _toml_overrides(value, f'{prefix}{key}.')
        else:
            overrides.append(f'{prefix}{key}={_toml_value(value)}')
    return overrides


def serialise_settings(backend: backends.Backend,
                       settings: Mapping[str, Any]) -> list[str]:
    """Turns merged settings into command-line arguments.

    Args:
        backend: The row whose ``settings_format`` to use.
        settings: The merged settings of all matching rules.

    Returns:
        The arguments: nothing for empty settings, ``[flag, json]`` for the
        ``json-object`` style, or ``[flag, override]`` pairs for
        ``toml-overrides``.
    """
    if not settings or backend.settings_flag is None:
        return []
    if backend.settings_style == 'json-object':
        return [backend.settings_flag, json.dumps(settings, sort_keys=True)]
    arguments = []
    for override in _toml_overrides(settings):
        arguments += [backend.settings_flag, override]
    return arguments


@dataclasses.dataclass
class _Applied:
    """The combined contributions of the matching rules."""
    settings: dict[str, Any] = dataclasses.field(default_factory=dict)
    arguments: list[str] = dataclasses.field(default_factory=list)
    env: dict[str, str] = dataclasses.field(default_factory=dict)
    unset: set[str] = dataclasses.field(default_factory=set)
    secret_names: set[str] = dataclasses.field(default_factory=set)


def _apply(rules: Sequence[backends.Rule], values: Mapping[str,
                                                           str]) -> _Applied:
    """Combines the contributions of the matching rules, in order."""
    applied = _Applied()
    for rule in rules:
        _merge(applied.settings, _fill(rule.settings, values))
        applied.arguments += _fill(list(rule.arguments), values)
        for name, template in rule.environment.items():
            if template is None:
                applied.env.pop(name, None)
                applied.secret_names.discard(name)
                applied.unset.add(name)
                continue
            applied.env[name] = _fill(template, values)
            applied.unset.discard(name)
            if backends.KEY_PLACEHOLDER in template:
                applied.secret_names.add(name)
    return applied


def _matching(backend: backends.Backend, settings: backends.Settings,
              headless: bool, permission: str) -> list[backends.Rule]:
    """Returns the rules of a row that a run matches, in table order."""
    conditions = active_conditions(settings, headless, permission)
    return [
        rule for rule in backend.rules
        if all(condition in conditions for condition in rule.when)
    ]


def build(backend: backends.Backend,
          settings: backends.Settings,
          prompt: str,
          headless: bool = False,
          permission: str = backends.GUARDED,
          extra_args: Sequence[str] = (),
          home: str | None = None,
          run_dir: str | None = None) -> Invocation:
    """Builds the command line and environment for one agent run.

    The command line is: the executable, the serialised settings, the
    arguments of the matching rules in table order, the log flag of a
    ``stop_unless_logged`` check with ``<run_dir>/agent.log``,
    ``extra_args``, and the prompt (unless the backend reads it from
    standard input), after a ``prompt_flag`` if a rule names one.

    Args:
        backend: The adapter row to use.
        settings: Model, effort, endpoint and key for this run.
        prompt: The text handed to the agent.
        headless: Run non-interactively and exit when the agent is done.
        permission: One of ``PERMISSIONS``.
        extra_args: Arguments passed to the agent unchanged.
        home: The user's home directory, for ``{home}``. Defaults to this
            process's.
        run_dir: The run directory, relative to the repository root, where
            the agent writes its log for a ``stop_unless_logged`` check.

    Returns:
        The invocation. Its argv never contains the API key.

    Raises:
        BackendError: If the permission level is unknown, or the backend
            has no rule for it although it is above ``guarded``, or a base
            URL is configured but no rule handles the ``endpoint``
            condition, or the row declares no effort, does not accept the
            configured one, or has no matching rule that passes it, or a
            headless run has a log check but no run directory.
    """
    if permission not in backends.PERMISSIONS:
        raise backends.BackendError(
            f'unknown permission level "{permission}"; '
            f'expected one of: {", ".join(backends.PERMISSIONS)}')
    matching = _matching(backend, settings, headless, permission)
    if permission != backends.GUARDED and not any(permission in rule.when
                                                  for rule in matching):
        raise backends.BackendError(
            f'backend "{backend.name}" has no rule for the permission level '
            f'"{permission}": add a rule with "when": "{permission}" to its '
            'row, or run at another level')
    if settings.base_url and not any('endpoint' in rule.when
                                     for rule in matching):
        raise backends.BackendError(
            f'backend "{backend.name}" has no rule for a custom base URL: '
            'add a rule with "when": "endpoint" to its row')
    model, effort = model_and_effort(backend, settings)
    if backend.effort_separator is not None:
        # The effort travels in the model's name, and a model always goes.
        settings = dataclasses.replace(
            settings, model=f'{model}{backend.effort_separator}{effort}')
        matching = _matching(backend, settings, headless, permission)
    _require_effort_rule(backend, matching)
    if headless and run_dir is None and any(
            rule.stop_unless_logged for rule in matching):
        raise backends.BackendError(
            f'backend "{backend.name}" checks the agent\'s log, which needs '
            'the run directory')
    log_args, checks = agent_guard.command(matching, headless, run_dir)
    applied = _apply(
        matching, {
            _MODEL: settings.model or '',
            '{base_url}': settings.base_url or '',
            _EFFORT: effort,
            '{home}': str(pathlib.Path.home()) if home is None else home,
            backends.KEY_PLACEHOLDER: settings.api_key or '',
        })
    argv = [backend.executable]
    argv += serialise_settings(backend, applied.settings)
    argv += applied.arguments
    argv += log_args
    argv += extra_args
    if backend.prompt == 'argument':
        argv += [rule.prompt_flag for rule in matching if rule.prompt_flag][-1:]
        argv.append(prompt)
    return Invocation(argv=tuple(argv),
                      env=applied.env,
                      stdin=prompt if backend.prompt == 'stdin' else None,
                      secret_names=frozenset(applied.secret_names),
                      unset=frozenset(applied.unset),
                      effort=effort,
                      not_kept_out=_not_kept_out(backend, matching),
                      model=model,
                      **checks)


def _require_effort_rule(backend: backends.Backend,
                         matching: Sequence[backends.Rule]) -> None:
    """Refuses a run that no matching rule passes the effort to."""
    carrier = _EFFORT if backend.effort_separator is None else _MODEL
    if not any(
            _contains([
                rule.settings, rule.arguments,
                list(rule.environment.values())
            ], carrier) for rule in matching):
        raise backends.BackendError(
            f'backend "{backend.name}" has no rule that passes the reasoning '
            f'effort: add {carrier} to a rule that every run matches')


def _not_kept_out(backend: backends.Backend,
                  matching: Sequence[backends.Rule]) -> tuple[str, ...]:
    """What of the user's own configuration no matching rule keeps out."""
    kept_out = {item for rule in matching for item in rule.isolates}
    return tuple(item for item in backend.user_config if item not in kept_out)
