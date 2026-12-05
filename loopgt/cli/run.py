"""``backends`` and ``run``: the agent backends, and one role started with
one of them.
"""

import argparse
import dataclasses
import json
import os
import pathlib
import sys

from loopgt.bot import github_app
from loopgt.cli import common
from loopgt.core import attestations
from loopgt.core import paths
from loopgt.launcher import agent_env
from loopgt.launcher import backends
from loopgt.launcher import command_line
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import pipeline


def _cmd_backends(args: argparse.Namespace, root: pathlib.Path) -> int:
    del args  # Unused.
    for name, backend in backends.load(root).items():
        installed = 'installed' if backends.on_path(
            backend.executable) else 'not installed'
        print(f'{name}\t{backend.executable} ({installed})\t'
              f'{", ".join(backend.protocols)}\t{backend.description}')
        print(f'\teffort: {", ".join(backend.efforts) or "(none)"}; default '
              f'{backend.default_effort or "(none)"}')
        if backend.effort_separator is not None:
            print(f'\tthe effort is part of the model\'s name; default model '
                  f'{backend.default_model}')
    print()
    print('roles: ' + ', '.join(runner.list_roles(root)))
    settings = backends.settings_from_environ(os.environ, role='')
    print('settings from the environment (per-role overrides not shown):')
    print(f'  backend:  {settings.backend or "(chosen by protocol)"}')
    print(f'  model:    {settings.model or "(agent default)"}')
    print(f'  effort:   {settings.effort or "(backend default)"}')
    print(f'  base URL: {settings.base_url or "(agent login)"}')
    print(f'  protocol: {settings.protocol or "(not set)"}')
    print(f'  API key:  {"set" if settings.api_key else "(not set)"}')
    print(f'  permission: {settings.permission or "(not set)"}; default '
          f'{runner.default_permission(headless=False)} for an interactive '
          f'run, {runner.default_permission(headless=True)} for a headless '
          f'run, {pipeline.DEFAULT_PERMISSION} for pipelines')
    return 0


def _resolve_run(
        args: argparse.Namespace,
        root: pathlib.Path) -> tuple[backends.Backend, backends.Settings, str]:
    """Combines command-line flags, environment and files for ``run``.

    The permission level comes from the flag, else the environment, else
    the default for ``args.headless`` (``runner.default_permission``).
    """
    settings = backends.settings_from_environ(os.environ, args.role)
    if args.model:
        settings = dataclasses.replace(settings, model=args.model)
    if args.effort:
        settings = dataclasses.replace(settings, effort=args.effort)
    settings = dataclasses.replace(
        settings,
        permission=(common.permission_flag(args) or settings.permission or
                    runner.default_permission(args.headless)))
    backend = backends.select(backends.load(root), settings, args.backend)
    task = args.task or ''
    if args.task_file:
        task = pathlib.Path(args.task_file).read_text(encoding='utf-8')
    return backend, settings, task


def _announce(record: run_record.RunRecord) -> None:
    identity = f', as {record.identity}' if record.identity else ''
    print(
        f'run {record.run_id} started in {paths.RUNS_DIR}/{record.run_id}/ '
        f'(permission: {record.permission}{identity})',
        file=sys.stderr,
        flush=True)


def _environment_dry_run(backend: backends.Backend,
                         invocation: command_line.Invocation,
                         bot: bool) -> dict:
    """Names what the agent would get from this environment; no values."""
    try:
        allowed, passed = agent_env.allowed(
            os.environ, backend.sign_in_environment, bot and
            run_record.inherited_bot(os.environ))
    except ValueError as error:
        raise run_record.RunRefusedError(str(error)) from error
    return {
        'user_config_not_kept_out':
            list(agent_env.not_kept_out(invocation.not_kept_out, passed)),
        'passed_from_environment':
            sorted(allowed),
        'passed_by_' + agent_env.PASS_ENV.lower():
            list(passed),
    }


def _bot_dry_run(root: pathlib.Path) -> dict:
    """Describes what a bot run changes in the agent's environment.

    Writes nothing: the environment is computed for a placeholder run
    directory, and no token is involved at any point.
    """
    config = runner.load_bot(root, os.environ)
    env = github_app.bot_environment(root, root / paths.RUNS_DIR / '<run_id>',
                                     github_app.bot_dir(os.environ), config,
                                     os.environ, sys.executable)
    return {
        'identity': config.login,
        'set': {
            name: value
            for name, value in sorted(env.items())
            if os.environ.get(name) != value
        },
        'removed': sorted(set(os.environ) - set(env)),
    }


def _cmd_run(args: argparse.Namespace, root: pathlib.Path) -> int:
    # A run started by a headless agent is headless too, and one started by
    # a bot run acts as the bot (runner docstring, "Nested runs").
    args.headless = args.headless or run_record.inherited_headless(os.environ)
    args.bot = args.bot or run_record.inherited_bot(os.environ)
    backend, settings, task = _resolve_run(args, root)
    runner.check_permission(args.headless, settings.permission)
    if args.dry_run:
        prompt = runner.compose_prompt(root, args.role, task)
        invocation = command_line.build(
            backend,
            settings,
            runner.launch_line(f'{paths.RUNS_DIR}/<run_id>'),
            headless=args.headless,
            permission=settings.permission,
            extra_args=args.agent_args,
            run_dir=f'{paths.RUNS_DIR}/<run_id>')
        description = {'backend': backend.name, **invocation.describe()}
        description.update(_environment_dry_run(backend, invocation, args.bot))
        if args.bot:
            description['bot'] = _bot_dry_run(root)
        print(json.dumps(description, indent=2))
        print(f'--- {run_record.PROMPT_NAME} ({len(prompt)} characters) ---')
        print(prompt, end='')
        return 0
    record = runner.run(root,
                        args.role,
                        backend,
                        settings,
                        run_record.RunOptions(
                            task=task,
                            headless=args.headless,
                            permission=settings.permission,
                            extra_args=tuple(args.agent_args),
                            allow_unlocked=args.allow_unlocked,
                            review_unit=args.unit,
                            review_kind=args.review_kind,
                            bot=args.bot),
                        on_start=_announce)
    print(json.dumps(dataclasses.asdict(record), indent=2), file=sys.stderr)
    if record.status == run_record.VOIDED:
        print(
            'RUN VOIDED: the agent changed protected files or your own '
            'credentials. Restore them from a trusted state before using '
            'any of its output.',
            file=sys.stderr)
        return common.EXIT_FROZEN_VIOLATION
    return record.exit_code or 0


def add_commands(commands) -> None:
    """Adds ``backends`` and ``run``."""
    commands.add_parser(
        'backends', help='list agent backends').set_defaults(run=_cmd_backends)

    run_parser = commands.add_parser(
        'run',
        help='start a role with a coding agent',
        epilog='Arguments after -- are passed to the agent unchanged.')
    run_parser.add_argument('--role', required=True)
    run_parser.add_argument(
        '--backend',
        help='adapter row to use (default: LOOPGT_BACKEND, or chosen by '
        'LOOPGT_PROTOCOL)')
    run_parser.add_argument('--model',
                            help='model identifier (default: LOOPGT_MODEL)')
    run_parser.add_argument(
        '--effort',
        help='reasoning effort, one of the backend\'s levels (default: '
        'LOOPGT_EFFORT, else the default in agents/backends.json)')
    task_group = run_parser.add_mutually_exclusive_group()
    task_group.add_argument('--task', help='task text for this run')
    task_group.add_argument('--task-file', help='file holding the task text')
    run_parser.add_argument(
        '--headless',
        action='store_true',
        help='run non-interactively (default when LOOPGT_HEADLESS=1, which a '
        'headless run sets for the runs it starts)')
    common.add_permission_flags(run_parser, backends.GUARDED, 'the agent')
    run_parser.add_argument(
        '--allow-unlocked',
        action='store_true',
        help='start even if freeze check fails, e.g. before the first lock')
    run_parser.add_argument('--dry-run',
                            action='store_true',
                            help='print the command and environment, then exit')
    run_parser.add_argument(
        '--unit',
        help='for a review run: the unit under review, <domain>, '
        '<domain>:<claim> or <domain>@<question>; needed before the unit can '
        'be sealed')
    run_parser.add_argument(
        '--review-kind',
        choices=attestations.REVIEW_KINDS,
        default=attestations.CONTENT_REVIEW,
        help='for a review run: what it reviews, the unit\'s content or a '
        'challenge\'s calibration alone (default: %(default)s)')
    run_parser.add_argument(
        '--bot',
        action='store_true',
        help='act on GitHub as the bot instead of as you (default when '
        'LOOPGT_BOT=1, which a bot run sets for the runs it starts; '
        'docs/agents.md)')
    run_parser.set_defaults(run=_cmd_run)
