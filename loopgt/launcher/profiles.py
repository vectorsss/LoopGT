"""Profiles: named sets of defaults for the unattended commands.

A whole paper takes many agent runs. Someone on a small plan can still take
part with fewer and cheaper ones, and a profile says how in one word:

```bash
python -m loopgt auto-paper <d> --profile lite ...
LOOPGT_PROFILE=lite python -m loopgt auto-solve <question>
```

The profiles are in ``agents/profiles.json`` (``PROFILES_FILE``):

```json
{
  "default": "standard",
  "profiles": {
    "lite": {
      "description": "...",
      "options": {"challenges": 2, "solvers": 1},
      "environment": {"LOOPGT_EFFORT_PROVER": "medium"},
      "models": {"claude-code": {"prover": "claude-sonnet-5-5"}}
    }
  }
}
```

*   ``default`` names the profile of a command that names none, by
    ``--profile`` or ``LOOPGT_PROFILE`` (``ENV_NAME``); ``--profile full``,
    a profile with no options, keeps the defaults of the flags.
*   ``options`` are defaults of the command's flags, by the name of the
    flag with ``_`` for ``-`` (``OPTIONS``). A flag on the command line
    wins, and a command without the flag ignores it.
*   ``environment`` are defaults of agent settings (``backends``,
    ``SETTINGS``), general or of one role, such as ``LOOPGT_EFFORT_PROVER``.
    A variable that is set wins.
*   An ``environment`` beside ``profiles`` is shared by every profile,
    under its own. It sets the second Reviewer of a claim graded
    ``SUBSTANTIVE``, ``LOOPGT_BACKEND_SECOND_REVIEWER`` and the model and
    effort beside it (``loopgt.pipelines.second_review``), so that no
    command waits for them. A model or an effort goes with the backend that
    the profile gives the same role, or every role: where the environment
    sets another backend, it is left out.
*   ``models`` are the model of a role on a backend: they apply to a role
    whose backend is set and is that one, ``LOOPGT_BACKEND_<ROLE>`` or else
    ``LOOPGT_BACKEND``, and whose ``LOOPGT_MODEL_<ROLE>`` is not set. A model
    of one backend is never given to another.

A profile holds no endpoint and no credential, and what it sets is what
every run records, so that the records show it (``docs/agents.md``,
"Profiles").
"""

import dataclasses
import json
import pathlib
from collections.abc import Callable, Mapping

from loopgt.launcher import backends

PROFILES_FILE = 'agents/profiles.json'
# Names the profile when no --profile is given.
ENV_NAME = f'{backends.ENV_PREFIX}PROFILE'
# The flags whose defaults a profile may set.
OPTIONS = ('until', 'candidates', 'challenges', 'max_rounds', 'solvers',
           'solve_rounds', 'wait_on_limit', 'budget', 'planning', 'advisor')
# A flag that a command names otherwise: auto-solve's --rounds is
# auto-paper's --solve-rounds.
ALIASES = {'solve_rounds': ('solve_rounds', 'rounds')}


def defaults(profile: 'Profile', has: Callable[[str], bool],
             given: Callable[[str], bool]) -> dict[str, object]:
    """Returns the defaults that a profile gives a command's flags.

    Args:
        profile: The profile.
        has: Whether the command has a flag, by its name with ``_``.
        given: Whether the command line gives it.

    Returns:
        The flags that the command has and the command line does not give,
        with the profile's values.
    """
    found = {}
    for key, value in profile.options.items():
        for flag in ALIASES.get(key, (key,)):
            if has(flag) and not given(flag):
                found[flag] = value
    return found


# The agent settings a profile may set, general or of a role: never an
# endpoint, a key or a permission.
SETTINGS = ('BACKEND', 'MODEL', 'EFFORT')
# The settings that go with a backend: a model or an effort of another one
# would not fit it.
_WITH_BACKEND = ('MODEL', 'EFFORT')
# Who else has settings of their own: the second Reviewer of a claim
# (``loopgt.pipelines.second_review``), which is no role.
OTHER_SCOPES = ('second_reviewer',)


class ProfileError(backends.BackendError):
    """A profile is unknown or not well formed."""


@dataclasses.dataclass(frozen=True)
class Profile:
    """A named set of defaults (module docstring).

    Attributes:
        name: Its name.
        description: What it is for.
        options: Defaults of flags, by the flag's name with ``_``.
        environment: Defaults of agent settings.
        models: For each backend, the model of each role on it.
    """
    name: str
    description: str
    options: Mapping[str, object]
    environment: Mapping[str, str]
    models: Mapping[str, Mapping[str, str]]


def _setting_problem(key: str, roles: set[str]) -> str | None:
    """Says why ``key`` is no setting that a profile may set, or None."""
    prefix = backends.ENV_PREFIX
    for name in SETTINGS:
        base = f'{prefix}{name}'
        if key == base:
            return None
        if key.startswith(f'{base}_') and key[len(base) + 1:].lower() in (
                roles | set(OTHER_SCOPES)):
            return None
    return (f'{key} is not a setting a profile may set: '
            f'{", ".join(prefix + name for name in SETTINGS)}, '
            'each also with the suffix of a role or _SECOND_REVIEWER')


def _check_settings(where: str, variables: object, roles: set[str]) -> None:
    """Refuses an ``environment`` that is not settings a profile may set."""
    if not isinstance(variables, dict) or not all(
            isinstance(value, str) for value in variables.values()):
        raise ProfileError(f'{where}: "environment" maps settings to strings')
    for key in variables:
        problem = _setting_problem(key, roles)
        if problem:
            raise ProfileError(f'{where}: {problem}')


def _parse(name: str, raw: object, roles: set[str]) -> Profile:
    """Reads one profile, checking its form."""
    if not isinstance(raw, dict):
        raise ProfileError(f'profile "{name}" is not an object')
    unknown = set(raw) - {'description', 'options', 'environment', 'models'}
    if unknown:
        raise ProfileError(
            f'profile "{name}" has unknown keys: {", ".join(sorted(unknown))}')
    options = raw.get('options', {})
    variables = raw.get('environment', {})
    models = raw.get('models', {})
    if not isinstance(options, dict) or set(options) - set(OPTIONS):
        raise ProfileError(
            f'profile "{name}": "options" is an object with keys among '
            f'{", ".join(OPTIONS)}')
    _check_settings(f'profile "{name}"', variables, roles)
    if not isinstance(models, dict) or not all(
            isinstance(by_role, dict) and set(by_role) <= roles and all(
                isinstance(model, str) and model
                for model in by_role.values())
            for by_role in models.values()):
        raise ProfileError(
            f'profile "{name}": "models" maps each backend to an object of '
            'roles and model names')
    return Profile(
        name=name,
        description=str(raw.get('description', '')),
        options=dict(options),
        environment=dict(variables),
        models={
            backend: dict(by_role) for backend, by_role in models.items()
        })


def default(root: pathlib.Path) -> str | None:
    """Returns the profile of a command that names none, or None.

    Raises:
        ProfileError: If the file cannot be read, or ``default`` is not a
            name.
    """
    path = root / PROFILES_FILE
    if not path.is_file():
        return None
    try:
        table = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as error:
        raise ProfileError(f'cannot read {PROFILES_FILE}: {error}') from error
    name = table.get('default') if isinstance(table, dict) else None
    if name is not None and not (isinstance(name, str) and name):
        raise ProfileError(f'"default" in {PROFILES_FILE} is not a name')
    return name


def load(root: pathlib.Path, roles: set[str]) -> dict[str, Profile]:
    """Reads the profiles of ``agents/profiles.json``.

    Args:
        root: Repository root.
        roles: The roles that exist (``runner.list_roles``).

    Returns:
        The profiles by name; none if the file does not exist.

    Raises:
        ProfileError: If the file cannot be read or a profile is not well
            formed.
    """
    path = root / PROFILES_FILE
    if not path.is_file():
        return {}
    try:
        table = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as error:
        raise ProfileError(f'cannot read {PROFILES_FILE}: {error}') from error
    profiles = table.get('profiles') if isinstance(table, dict) else None
    if not isinstance(profiles, dict):
        raise ProfileError(f'{PROFILES_FILE} has no object "profiles"')
    shared = table.get('environment', {})
    _check_settings(PROFILES_FILE, shared, roles)
    found = {}
    for name, raw in sorted(profiles.items()):
        profile = _parse(name, raw, roles)
        found[name] = dataclasses.replace(profile,
                                          environment={
                                              **shared,
                                              **profile.environment
                                          })
    return found


def find(root: pathlib.Path, name: str, roles: set[str]) -> Profile:
    """Returns the profile ``name``.

    Raises:
        ProfileError: If there is none, or the file is not well formed.
    """
    found = load(root, roles)
    if name not in found:
        raise ProfileError(
            f'no profile "{name}" in {PROFILES_FILE}; there are: '
            f'{", ".join(found) or "none"}')
    return found[name]


def _fits(key: str, variables: Mapping[str, str],
          environ: Mapping[str, str]) -> bool:
    """Whether a setting of a profile fits the backend that will run: a
    model or an effort does not if the profile gives its role, or every
    role, a backend and the environment sets another one."""
    prefix = backends.ENV_PREFIX
    for name in _WITH_BACKEND:
        base = f'{prefix}{name}'
        if key == base or key.startswith(f'{base}_'):
            backend = f'{prefix}BACKEND{key[len(base):]}'
            given = variables.get(backend, '').strip()
            chosen = environ.get(backend, '').strip()
            return not (given and chosen and chosen != given)
    return True


def environment(profile: Profile, environ: Mapping[str, str],
                roles: set[str]) -> dict[str, str]:
    """Returns the settings that a profile adds to ``environ``: those it
    sets that ``environ`` does not (module docstring).

    Args:
        profile: The profile.
        environ: The environment as it is.
        roles: The roles that exist.

    Returns:
        The variables to add.
    """
    prefix = backends.ENV_PREFIX
    added = {
        key: value
        for key, value in profile.environment.items()
        if not environ.get(key, '').strip() and
        _fits(key, profile.environment, environ)
    }
    merged = {**environ, **added}
    for role in sorted(roles):
        key = f'{prefix}MODEL_{role.upper()}'
        if merged.get(key, '').strip():
            continue
        backend = backends.settings_from_environ(merged, role).backend
        model = profile.models.get(backend or '', {}).get(role)
        if model:
            added[key] = model
    return added
