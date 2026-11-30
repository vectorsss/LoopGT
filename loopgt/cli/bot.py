"""The ``bot`` commands: set up the bot identity and serve its runs.

``bot create``, ``bot install`` and ``bot status`` set up the GitHub App that
bot runs act as and check it. ``bot token`` and ``bot credential`` are used
by bot runs, through the gh wrapper and the git credential helper
(``github_app``). ``cli`` adds them to its parser (``add_commands``).
"""

import argparse
import dataclasses
import json
import os
import pathlib
import sys
import webbrowser

from loopgt.bot import github_app


def _cmd_bot_create(args: argparse.Namespace, root: pathlib.Path) -> int:
    del root  # The bot directory does not depend on the repository.
    directory = github_app.bot_dir(os.environ)
    config = github_app.run_manifest_flow(directory,
                                          args.account,
                                          args.org,
                                          args.name,
                                          f'{github_app.WEB}/{args.repo}',
                                          args.port,
                                          open_browser=webbrowser.open)
    print(f'Created the GitHub App {config.slug} (id {config.app_id}). Its '
          f'key is in {directory / github_app.KEY_NAME}, mode 600.')
    print(f'Next: install it on {args.repo} only, at '
          f'{github_app.WEB}/apps/{config.slug}/installations/new, then run '
          f'`python -m loopgt bot install --repo {args.repo}`.')
    return 0


def _cmd_bot_install(args: argparse.Namespace, root: pathlib.Path) -> int:
    directory = github_app.bot_dir(os.environ)
    config = github_app.find_installation(github_app.load(directory, root),
                                          directory / github_app.KEY_NAME,
                                          args.repo)
    github_app.save_config(directory, config)
    print(f'The bot {config.login} is installed on {config.repository} '
          f'(installation {config.installation_id}). The gate applies the '
          'strict rules to its pull requests (docs/ci.md, "Whose rules '
          'apply").')
    return 0


def _cmd_bot_status(args: argparse.Namespace, root: pathlib.Path) -> int:
    del args  # Unused.
    directory = github_app.bot_dir(os.environ)
    config = github_app.load(directory, root)
    print(json.dumps(dataclasses.asdict(config), indent=2))
    reply = github_app.installation_token(config,
                                          directory / github_app.KEY_NAME)
    print(f'A token for {config.login} on {config.repository} was issued and '
          f'not shown; it expires at {reply.get("expires_at")}. Permissions: '
          f'{json.dumps(reply.get("permissions", {}), sort_keys=True)}')
    return 0


def _cmd_bot_token(args: argparse.Namespace, root: pathlib.Path) -> int:
    del args  # Unused.
    directory = github_app.bot_dir(os.environ)
    reply = github_app.installation_token(github_app.load(directory, root),
                                          directory / github_app.KEY_NAME)
    print(reply['token'])
    return 0


def _cmd_bot_credential(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.action != 'get':
        return 0  # Nothing is stored, so there is nothing to store or erase.
    directory = github_app.bot_dir(os.environ)
    config = github_app.load(directory, root)
    key = directory / github_app.KEY_NAME
    sys.stdout.write(
        github_app.credential_reply(
            sys.stdin.read(),
            lambda: github_app.installation_token(config, key)['token']))
    return 0


def add_commands(commands) -> None:
    """Adds the commands that set up and serve the bot identity."""
    bot_parser = commands.add_parser(
        'bot', help='the GitHub App that bot runs act as (docs/agents.md)')
    bot_commands = bot_parser.add_subparsers(dest='bot_command', required=True)

    create = bot_commands.add_parser(
        'create', help='create the GitHub App through the manifest flow')
    create.add_argument('--account',
                        required=True,
                        help='user or organization that will own the App')
    create.add_argument('--org',
                        action='store_true',
                        help='the account is an organization')
    create.add_argument('--repo',
                        required=True,
                        help='<owner>/<name> of the repository it works on')
    create.add_argument('--name',
                        required=True,
                        help='App name, unique on GitHub')
    create.add_argument('--port', type=int, default=8765)
    create.set_defaults(run=_cmd_bot_create)

    install = bot_commands.add_parser(
        'install', help='record the installation of the App on a repository')
    install.add_argument('--repo', required=True, help='<owner>/<name>')
    install.set_defaults(run=_cmd_bot_install)

    bot_commands.add_parser(
        'status',
        help='check that a token can be issued; prints no token').set_defaults(
            run=_cmd_bot_status)
    bot_commands.add_parser(
        'token', help='print a fresh token; used by the gh wrapper of bot runs'
    ).set_defaults(run=_cmd_bot_token)
    credential = bot_commands.add_parser(
        'credential', help='git credential helper used by bot runs')
    credential.add_argument('action', choices=('get', 'store', 'erase'))
    credential.set_defaults(run=_cmd_bot_credential)
