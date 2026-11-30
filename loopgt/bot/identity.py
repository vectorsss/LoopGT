"""The owner's own credentials, watched while a bot run is in progress.

A bot run (``docs/ci.md``, tier 2) gives the agent the bot's identity and
hides the owner's git configuration and gh login from it, through its
environment only. An agent that reaches past that, for example by writing to
``~/.gitconfig`` directly or by running the real ``gh auth login``, changes
the owner's credentials. The launcher takes a snapshot before the run and
voids the run if the snapshot differs afterwards.

The snapshot covers:

* every global git configuration file: ``$GIT_CONFIG_GLOBAL`` if the owner
  sets it, otherwise ``~/.gitconfig`` and ``$XDG_CONFIG_HOME/git/config``;
* the output of ``gh auth status --json hosts --show-token``: each account's
  host, login, whether it is active, where its token comes from, its scopes
  and git protocol, and a sha256 of the token. The token itself is hashed in
  memory and never stored. The ``state`` field is left out, because it
  depends on the network.

This module only reads: it never writes a git configuration and never runs
a ``gh auth`` command other than ``status``.
"""

from collections.abc import Callable, Mapping, Sequence
import hashlib
import json
import pathlib
import subprocess

# Runs a command with an environment and returns (exit code, stdout).
Runner = Callable[[Sequence[str], Mapping[str, str]], tuple[int, bytes]]

_GH_TIMEOUT_SECONDS = 60
_ACCOUNT_FIELDS = ('host', 'login', 'active', 'tokenSource', 'scopes',
                   'gitProtocol')


def run_command(command: Sequence[str],
                environ: Mapping[str, str]) -> tuple[int, bytes]:
    """Default runner. Returns exit code 127 if the program is missing."""
    try:
        completed = subprocess.run(list(command),
                                   env=dict(environ),
                                   capture_output=True,
                                   timeout=_GH_TIMEOUT_SECONDS,
                                   check=False)
    except FileNotFoundError:
        return 127, b''
    except subprocess.TimeoutExpired:
        return 124, b''
    return completed.returncode, completed.stdout


def git_config_files(environ: Mapping[str, str]) -> list[pathlib.Path]:
    """Lists the owner's global git configuration files, existing or not."""
    if environ.get('GIT_CONFIG_GLOBAL'):
        return [pathlib.Path(environ['GIT_CONFIG_GLOBAL']).expanduser()]
    home = pathlib.Path(environ.get('HOME') or pathlib.Path.home())
    config_home = pathlib.Path(
        environ.get('XDG_CONFIG_HOME') or home / '.config')
    return [home / '.gitconfig', config_home / 'git' / 'config']


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def gh_accounts(environ: Mapping[str, str], runner: Runner) -> str:
    """Summarises ``gh auth status`` without keeping any token.

    Returns:
        A canonical JSON text, or ``gh not installed`` or ``gh failed``.
    """
    code, output = runner(
        ['gh', 'auth', 'status', '--json', 'hosts', '--show-token'], environ)
    if code == 127:
        return 'gh not installed'
    try:
        hosts = json.loads(output)['hosts']
        accounts = sorted(({
            field: account.get(field) for field in _ACCOUNT_FIELDS
        } | {
            'token_sha256': _digest(str(account.get('token', '')).encode())
        } for entries in hosts.values() for account in entries),
                          key=lambda account:
                          (str(account['host']), str(account['login'])))
    except (ValueError, KeyError, TypeError, AttributeError):
        return 'gh failed'
    return json.dumps(accounts, sort_keys=True)


def snapshot(environ: Mapping[str, str],
             runner: Runner = run_command) -> dict[str, str | None]:
    """Records the owner's credentials. Holds hashes, never a secret.

    Args:
        environ: The owner's environment, as the launcher received it.
        runner: Runs ``gh``; tests replace it.

    Returns:
        A mapping from what was observed to its hash or summary.
    """
    state: dict[str, str | None] = {}
    for path in git_config_files(environ):
        state[f'git config {path}'] = (_digest(path.read_bytes())
                                       if path.is_file() else None)
    state['gh auth status'] = gh_accounts(environ, runner)
    return state


def changed(before: Mapping[str, str | None],
            after: Mapping[str, str | None]) -> list[str]:
    """Names everything that differs between two snapshots."""
    return [
        f'{name}: changed during the run'
        for name in sorted(set(before) | set(after))
        if before.get(name) != after.get(name)
    ]
