"""The environment an agent gets: an allowlist, not the launcher's own.

The launcher passes on only the variables that a run needs (``allowed``):

* the process: ``PATH``, ``HOME``, ``USER``, ``LOGNAME`` and ``SHELL``;
* the locale (``LANG``, ``LANGUAGE``, ``LC_*``) and the terminal (``TERM``
  and the like);
* the temporary directory (``TMPDIR``, ``TMP``, ``TEMP``);
* proxies, and the certificates a proxy may need;
* where tools keep their configuration, caches and sign-ins (``XDG_*``),
  and the session bus through which Linux keyrings are reached;
* Lean: ``ELAN_HOME``, ``ELAN_TOOLCHAIN`` and ``MATHLIB_CACHE_DIR``;
* what the backend's sign-in needs, as its row names it
  (``sign_in_environment``, ``backends``);
* the ``LOOPGT_`` variables that a nested run reads: its settings without the
  key, and how it is nested;
* in a nested bot run, the variables of the bot's environment, which the
  launcher checked first (``github_app.inherited_problems``);
* the variables that ``LOOPGT_PASS_ENV`` names, comma- or space-separated,
  for whoever needs one more.

Everything else stays out: ``SSH_AUTH_SOCK``, other tools' tokens,
``LOOPGT_API_KEY`` itself and ``LOOPGT_MAINTAINER``, which not even
``LOOPGT_PASS_ENV`` passes (``NEVER``). With a key, the backend's rule sets
the backend's own key variable (``backends``). A run records
``environment`` as not kept out only when ``LOOPGT_PASS_ENV`` passed a
variable that is set.
"""

from collections.abc import Mapping, Sequence
import re

from loopgt.bot import github_app

PASS_ENV = 'LOOPGT_PASS_ENV'
# Never passed to an agent: it lets a Claude Code session change frozen
# files (agents/claude-code/hooks/guard_frozen.py, AGENTS.md rule 1).
NEVER = frozenset({'LOOPGT_MAINTAINER'})
# The item of ``backends.USER_CONFIG`` that the allowlist keeps out.
ENVIRONMENT = 'environment'

_NAMES = frozenset({
    # The process.
    'PATH',
    'HOME',
    'USER',
    'LOGNAME',
    'SHELL',
    # The locale; LC_* below.
    'LANG',
    'LANGUAGE',
    # The terminal.
    'TERM',
    'COLORTERM',
    'TERM_PROGRAM',
    'TERM_PROGRAM_VERSION',
    'TERMINFO',
    'TERMINFO_DIRS',
    'COLUMNS',
    'LINES',
    'NO_COLOR',
    # The temporary directory.
    'TMPDIR',
    'TMP',
    'TEMP',
    # Proxies, and the certificates a proxy may need.
    'HTTP_PROXY',
    'HTTPS_PROXY',
    'ALL_PROXY',
    'NO_PROXY',
    'http_proxy',
    'https_proxy',
    'all_proxy',
    'no_proxy',
    'SSL_CERT_FILE',
    'SSL_CERT_DIR',
    'REQUESTS_CA_BUNDLE',
    'CURL_CA_BUNDLE',
    'NODE_EXTRA_CA_CERTS',
    # Where tools keep configuration, caches and sign-ins, and the session
    # bus of Linux keyrings.
    'XDG_CONFIG_HOME',
    'XDG_CACHE_HOME',
    'XDG_DATA_HOME',
    'XDG_STATE_HOME',
    'XDG_RUNTIME_DIR',
    'DBUS_SESSION_BUS_ADDRESS',
    # Lean.
    'ELAN_HOME',
    'ELAN_TOOLCHAIN',
    'MATHLIB_CACHE_DIR',
    # How a nested run is nested (``runner``, "Nested runs").
    'LOOPGT_HEADLESS',
    'LOOPGT_PERMISSION',
    'LOOPGT_BOT',
    'LOOPGT_BOT_DIR',
    'LOOPGT_RUN_DIR',
    'LOOPGT_ROLE',
    'LOOPGT_ROOT',
    PASS_ENV,
})
# A nested run's settings, also per role; not its key (``backends``).
_SETTING = re.compile(r'LOOPGT_(BACKEND|MODEL|EFFORT|BASE_URL|PROTOCOL|AUTH)'
                      r'(_[A-Z0-9_]+)?')
_NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')


def extra_names(environ: Mapping[str, str]) -> tuple[str, ...]:
    """The names that ``LOOPGT_PASS_ENV`` lists, comma- or space-separated.

    Raises:
        ValueError: If one of them is not a variable name, or is one
            that is never passed (``NEVER``).
    """
    names = tuple(
        name for name in re.split(r'[\s,]+', environ.get(PASS_ENV, '')) if name)
    wrong = [name for name in names if not _NAME.fullmatch(name)]
    if wrong:
        raise ValueError(f'{PASS_ENV} names something that is not a variable '
                         f'name: {", ".join(wrong)}')
    never = sorted(NEVER.intersection(names))
    if never:
        raise ValueError(f'{PASS_ENV} names {", ".join(never)}, which is '
                         'never passed to an agent')
    return names


def allowed(environ: Mapping[str, str],
            sign_in: Sequence[str] = (),
            nested_bot: bool = False) -> tuple[dict[str, str], tuple[str, ...]]:
    """Builds the agent's environment from the launcher's.

    Args:
        environ: The launcher's environment.
        sign_in: What the backend's sign-in needs, as its row names it.
        nested_bot: Whether this is a bot run inside a bot run, whose
            environment the launcher has checked.

    Returns:
        The variables the agent gets, and those of them that only
        ``LOOPGT_PASS_ENV`` let through.

    Raises:
        ValueError: If ``LOOPGT_PASS_ENV`` names something that is not a
            variable name, or ``LOOPGT_MAINTAINER``.
    """
    bot = github_app.BOT_VARIABLES if nested_bot else frozenset()
    env = {
        name: value
        for name, value in environ.items()
        if name in _NAMES or name.startswith('LC_') or name in sign_in or
        name in bot or _SETTING.fullmatch(name)
    }
    extras = tuple(name for name in extra_names(environ)
                   if name in environ and name not in env)
    env.update({name: environ[name] for name in extras})
    return env, extras


def not_kept_out(items: Sequence[str],
                 extras: Sequence[str]) -> tuple[str, ...]:
    """What of the user's own configuration a run may still load.

    ``environment`` stays only if ``LOOPGT_PASS_ENV`` passed a variable.
    """
    return tuple(item for item in items if item != ENVIRONMENT or extras)
