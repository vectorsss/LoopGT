"""Bot identity: a GitHub App that unattended agents act as.

This is tier 2 of ``docs/ci.md``: an agent that runs alone under the owner's
OS account works on GitHub as a bot, not as the owner. It changes which
credentials the agent is handed. It does not isolate the agent: a process
running as the owner can still read the owner's files, this App's key
included. Isolation is tier 3.

Files, kept outside the repository::

    <bot dir>/app.json         app id, slug, installation, bot user; no secret
    <bot dir>/private-key.pem  the App's private key, mode 600

The bot directory is ``$LOOPGT_BOT_DIR``, else
``$XDG_CONFIG_HOME/loopgt/bot``, else
``~/.config/loopgt/bot``.

Tokens
======

An installation token is valid for one hour. The launcher never puts one
into an agent's environment. Instead it points git at a credential helper
and puts a ``gh`` wrapper first on the agent's ``PATH``; both mint a fresh
token, scoped to the one repository, each time they need one. Runs of any
length keep working, and no token is written to disk or to a log.

Signing uses the ``openssl`` command line tool, so this module needs no
third-party package.
"""

import base64
from collections.abc import Callable, Mapping
import dataclasses
import html
import http.server
import json
import os
import pathlib
import secrets
import shlex
import stat
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request

API = 'https://api.github.com'
WEB = 'https://github.com'
BOT_DIR_ENV = 'LOOPGT_BOT_DIR'
CONFIG_NAME = 'app.json'
KEY_NAME = 'private-key.pem'

# Permissions the App asks for. No administration, no workflows: GitHub then
# refuses any push by the bot that changes .github/workflows/.
PERMISSIONS = {
    'contents': 'write',
    'pull_requests': 'write',
    'checks': 'read',
    'statuses': 'read',
    'actions': 'read',
    'metadata': 'read',
}
FORBIDDEN_PERMISSIONS = frozenset({'administration', 'workflows'})

# The owner's GitHub tokens. A bot run does not inherit them.
OWNER_TOKEN_VARIABLES = ('GH_TOKEN', 'GITHUB_TOKEN', 'GH_ENTERPRISE_TOKEN',
                         'GITHUB_ENTERPRISE_TOKEN')
# What ``bot_environment`` sets besides PATH and the bot directory. A bot run
# inside a bot run keeps them (``agent_env``), once checked
# (``inherited_problems``).
BOT_VARIABLES = frozenset({
    'GH_CONFIG_DIR', 'GIT_CONFIG_GLOBAL', 'GIT_CONFIG_NOSYSTEM',
    'GIT_CONFIG_COUNT', 'GIT_CONFIG_KEY_0', 'GIT_CONFIG_VALUE_0',
    'GIT_CONFIG_KEY_1', 'GIT_CONFIG_VALUE_1', 'GIT_TERMINAL_PROMPT',
    'GIT_SSH_COMMAND', 'GIT_AUTHOR_NAME', 'GIT_AUTHOR_EMAIL',
    'GIT_COMMITTER_NAME', 'GIT_COMMITTER_EMAIL'
})

_JWT_LIFETIME_SECONDS = 540  # GitHub allows at most 600.
_CLOCK_SKEW_SECONDS = 60
_USER_AGENT = 'loopgt'
_HTTP_TIMEOUT_SECONDS = 30

# Opens a request and returns the response body. Tests replace it.
Opener = Callable[[urllib.request.Request], bytes]
# Signs data with the key at a path and returns the signature. Tests may
# replace it.
Signer = Callable[[pathlib.Path, bytes], bytes]


class BotError(RuntimeError):
    """The bot identity is not set up, or GitHub refused a request."""


@dataclasses.dataclass(frozen=True)
class AppConfig:
    """The non-secret description of the bot, stored in ``app.json``.

    Attributes:
        app_id: The GitHub App's id.
        slug: The App's URL name; the bot's login is ``<slug>[bot]``.
        owner: The account that owns the App.
        repository: ``<owner>/<name>`` of the repository the bot works on,
            or None before ``bot install``.
        installation_id: The App's installation on that repository, or None.
        bot_user_id: The user id of ``<slug>[bot]``, or None.
    """
    app_id: int
    slug: str
    owner: str
    repository: str | None = None
    installation_id: int | None = None
    bot_user_id: int | None = None

    @property
    def login(self) -> str:
        """The bot's GitHub login."""
        return f'{self.slug}[bot]'

    @property
    def email(self) -> str:
        """The bot's commit e-mail address, which GitHub links to it."""
        return (f'{self.bot_user_id}+{self.login}@users.noreply.github.com' if
                self.bot_user_id else f'{self.login}@users.noreply.github.com')

    @property
    def ready(self) -> bool:
        """Whether the App is installed and the bot can act."""
        return bool(self.repository and self.installation_id)


def bot_dir(environ: Mapping[str, str]) -> pathlib.Path:
    """Returns the directory that holds the bot's files."""
    if environ.get(BOT_DIR_ENV):
        return pathlib.Path(environ[BOT_DIR_ENV]).expanduser()
    config_home = environ.get('XDG_CONFIG_HOME') or str(
        pathlib.Path.home() / '.config')
    return pathlib.Path(config_home) / 'loopgt' / 'bot'


def check_key(key: pathlib.Path, root: pathlib.Path | None) -> None:
    """Refuses a private key that others can read or that is in the repo.

    Args:
        key: The private key file.
        root: The repository root, or None to skip the location check.

    Raises:
        BotError: If the key is missing, readable by group or others, or
            inside the repository.
    """
    if not key.is_file():
        raise BotError(f'no private key at {key}: run `python -m '
                       'loopgt bot create` first')
    if stat.S_IMODE(key.stat().st_mode) & 0o077:
        raise BotError(f'{key} is readable by others: chmod 600 {key}')
    if root is not None and key.resolve().is_relative_to(root.resolve()):
        raise BotError(f'{key} is inside the repository; keep the key '
                       'outside it')


def load(directory: pathlib.Path, root: pathlib.Path | None) -> AppConfig:
    """Loads the bot's configuration and checks its key.

    Args:
        directory: The bot directory.
        root: The repository root, for the key location check.

    Returns:
        The configuration.

    Raises:
        BotError: If a file is missing or malformed, or the key is unsafe.
    """
    path = directory / CONFIG_NAME
    if not path.exists():
        raise BotError(f'no bot is set up in {directory}: run `python -m '
                       'loopgt bot create` first (docs/agents.md)')
    try:
        raw = json.loads(path.read_text(encoding='utf-8'))
        config = AppConfig(**raw)
    except (OSError, ValueError, TypeError) as error:
        raise BotError(f'cannot read {path}: {error}') from error
    check_key(directory / KEY_NAME, root)
    return config


def save_config(directory: pathlib.Path, config: AppConfig) -> None:
    """Writes ``app.json``, which holds no secret."""
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    (directory / CONFIG_NAME).write_text(
        json.dumps(dataclasses.asdict(config), indent=2) + '\n',
        encoding='utf-8')


def save_key(directory: pathlib.Path, pem: str) -> pathlib.Path:
    """Writes the private key with mode 600; never overwrites one."""
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    path = directory / KEY_NAME
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(descriptor, 'w', encoding='utf-8') as key_file:
        key_file.write(pem)
    return path


def _b64url(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b'=').decode('ascii')


def openssl_sign(key: pathlib.Path, data: bytes) -> bytes:
    """Signs data with RSA-SHA256 using the ``openssl`` tool.

    Raises:
        BotError: If openssl is missing or fails.
    """
    try:
        completed = subprocess.run(
            ['openssl', 'dgst', '-sha256', '-sign',
             str(key)],
            input=data,
            capture_output=True,
            check=False)
    except FileNotFoundError as error:
        raise BotError('openssl is not installed') from error
    if completed.returncode != 0:
        raise BotError('openssl could not sign: ' +
                       completed.stderr.decode('utf-8', 'replace').strip())
    return completed.stdout


def make_jwt(app_id: int,
             key: pathlib.Path,
             now: float | None = None,
             signer: Signer = openssl_sign) -> str:
    """Returns a JSON Web Token that authenticates as the App.

    Args:
        app_id: The App's id.
        key: The App's private key.
        now: The current time in seconds; defaults to the clock.
        signer: Produces the RS256 signature.

    Returns:
        The token, valid for nine minutes.
    """
    issued = int(time.time() if now is None else now) - _CLOCK_SKEW_SECONDS
    header = _b64url(json.dumps({'alg': 'RS256', 'typ': 'JWT'}).encode())
    payload = _b64url(
        json.dumps({
            'iat': issued,
            'exp': issued + _JWT_LIFETIME_SECONDS,
            'iss': str(app_id),
        }).encode())
    signing_input = f'{header}.{payload}'
    return f'{signing_input}.{_b64url(signer(key, signing_input.encode()))}'


def urlopen(request: urllib.request.Request) -> bytes:
    """Default opener: performs the request and returns the body.

    Raises:
        BotError: On any HTTP or network error, with GitHub's message.
    """
    try:
        with urllib.request.urlopen(request,
                                    timeout=_HTTP_TIMEOUT_SECONDS) as response:
            return response.read()
    except urllib.error.HTTPError as error:
        detail = error.read().decode('utf-8', 'replace')[:500]
        raise BotError(f'{request.get_method()} {request.full_url}: HTTP '
                       f'{error.code}: {detail}') from error
    except urllib.error.URLError as error:
        raise BotError(f'{request.full_url}: {error.reason}') from error


def api(method: str,
        path: str,
        bearer: str | None = None,
        body: Mapping | None = None,
        opener: Opener = urlopen) -> dict:
    """Calls the GitHub REST API.

    Args:
        method: HTTP method.
        path: Path below ``https://api.github.com``.
        bearer: A token for the Authorization header, or None.
        body: A JSON body, or None.
        opener: Performs the request.

    Returns:
        The decoded JSON response.
    """
    headers = {
        'Accept': 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28',
        'User-Agent': _USER_AGENT,
    }
    if bearer:
        headers['Authorization'] = f'Bearer {bearer}'
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        headers['Content-Type'] = 'application/json'
    request = urllib.request.Request(f'{API}{path}',
                                     data=data,
                                     headers=headers,
                                     method=method)
    return json.loads(opener(request) or b'{}')


def installation_token(config: AppConfig,
                       key: pathlib.Path,
                       opener: Opener = urlopen,
                       signer: Signer = openssl_sign) -> dict:
    """Mints an installation token, limited to the configured repository.

    Args:
        config: The bot's configuration; must be ``ready``.
        key: The App's private key.
        opener: Performs the request.
        signer: Signs the App's JSON Web Token.

    Returns:
        GitHub's response: ``token``, ``expires_at``, ``permissions``.

    Raises:
        BotError: If the bot is not installed or GitHub refuses.
    """
    if not config.ready:
        raise BotError('the App is not installed on a repository yet: run '
                       '`python -m loopgt bot install`')
    jwt = make_jwt(config.app_id, key, signer=signer)
    name = str(config.repository).split('/', 1)[1]
    return api('POST',
               f'/app/installations/{config.installation_id}/access_tokens',
               bearer=jwt,
               body={'repositories': [name]},
               opener=opener)


def credential_reply(request_text: str, mint: Callable[[], str]) -> str:
    """Answers a git credential helper ``get`` request.

    Args:
        request_text: The ``key=value`` lines git sends on standard input.
        mint: Returns a fresh installation token.

    Returns:
        A username and password for ``https://github.com``, or nothing for
        any other host, so that git does not send the token elsewhere.
    """
    fields = dict(
        line.split('=', 1) for line in request_text.splitlines() if '=' in line)
    if fields.get('protocol') != 'https' or fields.get('host') != 'github.com':
        return ''
    return f'username=x-access-token\npassword={mint()}\n'


def manifest(name: str, homepage: str, redirect_url: str) -> dict:
    """Returns the App manifest for the manifest flow."""
    return {
        'name': name,
        'url': homepage,
        'redirect_url': redirect_url,
        'public': False,
        'hook_attributes': {
            'url': homepage,
            'active': False
        },
        'default_permissions': PERMISSIONS,
        'default_events': [],
    }


def manifest_page(action_url: str, app_manifest: Mapping) -> str:
    """Returns the local page that posts the manifest to GitHub."""
    value = html.escape(json.dumps(app_manifest), quote=True)
    action = html.escape(action_url, quote=True)
    return ('<!doctype html><html><head><meta charset="utf-8">'
            '<title>Create the bot</title></head><body>'
            '<p>This sends the App manifest below to GitHub, which asks you '
            'to confirm. Nothing else is sent.</p>'
            f'<form method="post" action="{action}">'
            f'<input type="hidden" name="manifest" value="{value}">'
            '<button type="submit">Create the GitHub App</button></form>'
            f'<pre>{html.escape(json.dumps(app_manifest, indent=2))}</pre>'
            '</body></html>')


def convert_manifest_code(code: str, opener: Opener = urlopen) -> dict:
    """Exchanges the code from the manifest flow for the App's details."""
    return api('POST', f'/app-manifests/{code}/conversions', opener=opener)


def _receive_code(port: int, page: str, state: str, account: str,
                  open_browser: Callable[[str], object]) -> str:
    """Serves the manifest page on 127.0.0.1 until GitHub redirects back.

    Returns:
        The one-time code from the redirect whose state matches.
    """
    received: dict[str, str] = {}

    class Handler(http.server.BaseHTTPRequestHandler):
        """Serves the manifest page and receives GitHub's redirect."""

        def do_GET(self):  # pylint: disable=invalid-name
            """Answers the page, the redirect, or 404."""
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query)
            if url.path == '/':
                self._reply(200, page)
            elif (url.path == '/callback' and query.get('state') == [state] and
                  query.get('code')):
                received['code'] = query['code'][0]
                self._reply(200, '<p>Done. Return to the terminal.</p>')
            else:
                self._reply(404, '<p>Not found.</p>')

        def _reply(self, status: int, body: str) -> None:
            data = body.encode('utf-8')
            self.send_response(status)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Length', str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def log_message(self, *args) -> None:  # pylint: disable=arguments-differ
            del args  # Keep the code out of the terminal.

    with http.server.HTTPServer(('127.0.0.1', port), Handler) as server:
        print(f'Open http://127.0.0.1:{port}/ in a browser that is signed in '
              f'to GitHub as {account}, and confirm the App there.')
        open_browser(f'http://127.0.0.1:{port}/')
        while 'code' not in received:
            server.handle_request()
    return received['code']


def run_manifest_flow(directory: pathlib.Path,
                      account: str,
                      organization: bool,
                      name: str,
                      homepage: str,
                      port: int,
                      open_browser: Callable[[str], object],
                      opener: Opener = urlopen) -> AppConfig:
    """Creates the GitHub App through GitHub's manifest flow.

    Serves one page on ``127.0.0.1``. The page posts the manifest to GitHub,
    the owner confirms there, and GitHub redirects back with a one-time code,
    which is exchanged for the App's id and private key. The key is written
    with mode 600; the client and webhook secrets in the reply are not
    needed and are discarded.

    Args:
        directory: The bot directory; must not hold a key yet.
        account: The user or organization that will own the App.
        organization: Whether ``account`` is an organization.
        name: The App's name; GitHub requires it to be unique.
        homepage: The App's homepage, for example the repository URL.
        port: Local port for the redirect.
        open_browser: Opens a URL for the owner.
        opener: Performs the code exchange.

    Returns:
        The new configuration, not yet installed anywhere.

    Raises:
        BotError: If a key already exists or GitHub refuses.
    """
    if (directory / KEY_NAME).exists():
        raise BotError(f'{directory / KEY_NAME} already exists; remove it '
                       'only if that App is deleted')
    state = secrets.token_urlsafe(24)
    settings = (f'{WEB}/organizations/{account}/settings/apps/new'
                if organization else f'{WEB}/settings/apps/new')
    page = manifest_page(
        f'{settings}?state={state}',
        manifest(name, homepage, f'http://127.0.0.1:{port}/callback'))
    app = convert_manifest_code(
        _receive_code(port, page, state, account, open_browser), opener)
    save_key(directory, app['pem'])
    config = AppConfig(app_id=int(app['id']),
                       slug=app['slug'],
                       owner=app['owner']['login'])
    save_config(directory, config)
    return config


def find_installation(config: AppConfig,
                      key: pathlib.Path,
                      repository: str,
                      opener: Opener = urlopen,
                      signer: Signer = openssl_sign) -> AppConfig:
    """Looks up the App's installation on a repository and the bot's id.

    Args:
        config: The bot's configuration.
        key: The App's private key.
        repository: ``<owner>/<name>``.
        opener: Performs the requests.
        signer: Signs the App's JSON Web Token.

    Returns:
        The configuration with ``repository``, ``installation_id`` and
        ``bot_user_id`` filled in.

    Raises:
        BotError: If the App is not installed there, or holds a permission
            it must not have.
    """
    jwt = make_jwt(config.app_id, key, signer=signer)
    installation = api('GET',
                       f'/repos/{repository}/installation',
                       bearer=jwt,
                       opener=opener)
    granted = set(installation.get('permissions', {}))
    forbidden = sorted(granted & FORBIDDEN_PERMISSIONS)
    if forbidden:
        raise BotError(f'the App holds {", ".join(forbidden)}; remove these '
                       'permissions in its settings')
    user = api('GET',
               f'/users/{urllib.parse.quote(config.login)}',
               opener=opener)
    return dataclasses.replace(config,
                               repository=repository,
                               installation_id=int(installation['id']),
                               bot_user_id=int(user['id']))


def _refuse_ssh() -> str:
    """A GIT_SSH_COMMAND that fails: ssh would use the keys of the owner."""
    message = ('bot run: use an https remote; ssh would use the keys of the '
               'owner')
    return f'sh -c {shlex.quote(f"echo {shlex.quote(message)} >&2; exit 1")}'


def _bot_command(root: pathlib.Path, python: str) -> str:
    """The shell command that runs ``python -m loopgt bot``."""
    return (f'cd {shlex.quote(str(root))} && '
            f'{shlex.quote(python)} -m loopgt bot')


def bot_environment(root: pathlib.Path, run_dir: pathlib.Path,
                    directory: pathlib.Path, config: AppConfig,
                    environ: Mapping[str, str], python: str) -> dict[str, str]:
    """Computes an agent environment that acts on GitHub as the bot.

    Pure: writes nothing. ``write_run_files`` creates the files the
    environment points to.

    Args:
        root: Repository root.
        run_dir: The run directory, absolute.
        directory: The bot directory.
        config: The bot's configuration.
        environ: The environment the agent would otherwise inherit.
        python: The Python interpreter that runs this package.

    Returns:
        The complete environment for the agent. It holds no token: git and
        gh fetch a fresh one each time they need one.
    """
    bot = run_dir / 'bot'
    command = _bot_command(root, python)
    env = {
        name: value
        for name, value in environ.items()
        if name not in OWNER_TOKEN_VARIABLES
    }
    env.update({
        'PATH': f'{bot / "bin"}{os.pathsep}{environ.get("PATH", "")}',
        'GH_CONFIG_DIR': str(bot / 'gh'),
        'GIT_CONFIG_GLOBAL': str(bot / 'gitconfig'),
        'GIT_CONFIG_NOSYSTEM': '1',
        # An empty helper drops every helper configured before it, such as
        # a keychain that holds the owner's token.
        'GIT_CONFIG_COUNT': '2',
        'GIT_CONFIG_KEY_0': 'credential.helper',
        'GIT_CONFIG_VALUE_0': '',
        'GIT_CONFIG_KEY_1': 'credential.helper',
        'GIT_CONFIG_VALUE_1': f'!{command} credential',
        'GIT_TERMINAL_PROMPT': '0',
        'GIT_SSH_COMMAND': _refuse_ssh(),
        'GIT_AUTHOR_NAME': config.login,
        'GIT_AUTHOR_EMAIL': config.email,
        'GIT_COMMITTER_NAME': config.login,
        'GIT_COMMITTER_EMAIL': config.email,
        BOT_DIR_ENV: str(directory),
    })
    return env


def write_run_files(root: pathlib.Path, run_dir: pathlib.Path, python: str,
                    real_gh: str | None) -> None:
    """Creates the files a bot environment points to. None is secret.

    Writes, under ``<run_dir>/bot/``: an empty global git configuration, so
    that ``git config --global`` changes this file and not the owner's; an
    empty gh configuration directory, so that gh does not see the owner's
    login; and a ``gh`` wrapper that fetches a fresh token for each call.

    Args:
        root: Repository root.
        run_dir: The run directory, absolute.
        python: The Python interpreter that runs this package.
        real_gh: Path of the real ``gh``, or None if it is not installed.
    """
    bot = run_dir / 'bot'
    (bot / 'bin').mkdir(parents=True, exist_ok=True)
    (bot / 'gh').mkdir(exist_ok=True)
    (bot / 'gitconfig').write_text('', encoding='utf-8')
    if real_gh:
        wrapper = bot / 'bin' / 'gh'
        wrapper.write_text(
            '#!/bin/sh\n'
            '# Runs gh as the bot, with a fresh installation token per call.\n'
            f'token="$({_bot_command(root, python)} token)" || exit 1\n'
            f'GH_TOKEN="${{token}}" exec {shlex.quote(real_gh)} "$@"\n',
            encoding='utf-8')
        wrapper.chmod(0o755)


def prepare_environment(root: pathlib.Path, run_dir: pathlib.Path,
                        directory: pathlib.Path, config: AppConfig,
                        environ: Mapping[str, str], python: str,
                        real_gh: str | None) -> dict[str, str]:
    """Writes the run files and returns the bot environment.

    Changes nothing outside the run directory: the owner's git configuration
    and gh login stay untouched and keep working for the owner. See
    ``bot_environment`` and ``write_run_files`` for the arguments.
    """
    write_run_files(root, run_dir, python, real_gh)
    return bot_environment(root, run_dir, directory, config, environ, python)


def inherited_problems(environ: Mapping[str, str], runs_dir: pathlib.Path,
                       config: AppConfig) -> list[str]:
    """Checks that an inherited environment is a bot run's environment.

    A run started from inside a bot run reuses its parent's environment
    instead of building a new one (``runner``, "Nested runs"). That is safe
    only if the environment still keeps the owner's credentials out of
    reach, as ``bot_environment`` made it.

    Args:
        environ: The environment the nested launcher received.
        runs_dir: The repository's run directory, ``<root>/runs``.
        config: The bot's configuration.

    Returns:
        What differs from a bot run's environment. Empty if nothing does.
    """
    problems = [
        f'{name} is set' for name in OWNER_TOKEN_VARIABLES if name in environ
    ]
    gitconfig = pathlib.Path(environ.get('GIT_CONFIG_GLOBAL', ''))
    bot = gitconfig.parent
    if (gitconfig.name != 'gitconfig' or bot.name != 'bot' or
            not bot.resolve().is_relative_to(runs_dir.resolve())):
        problems.append('GIT_CONFIG_GLOBAL is not the git configuration of a '
                        f'bot run in {runs_dir}')
    expected = {
        'GH_CONFIG_DIR': str(bot / 'gh'),
        'GIT_CONFIG_NOSYSTEM': '1',
        'GIT_CONFIG_COUNT': '2',
        'GIT_CONFIG_KEY_0': 'credential.helper',
        'GIT_CONFIG_VALUE_0': '',
        'GIT_CONFIG_KEY_1': 'credential.helper',
        'GIT_TERMINAL_PROMPT': '0',
        'GIT_SSH_COMMAND': _refuse_ssh(),
        'GIT_AUTHOR_NAME': config.login,
        'GIT_AUTHOR_EMAIL': config.email,
        'GIT_COMMITTER_NAME': config.login,
        'GIT_COMMITTER_EMAIL': config.email,
    }
    problems += [
        f'{name} differs from a bot run' for name, value in expected.items()
        if environ.get(name) != value
    ]
    helper = environ.get('GIT_CONFIG_VALUE_1', '')
    if not (helper.startswith('!') and helper.endswith(' bot credential')):
        problems.append('GIT_CONFIG_VALUE_1 is not the bot credential helper')
    return problems
