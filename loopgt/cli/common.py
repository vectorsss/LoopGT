"""What the command groups share: exit codes and the flags of the
commands that start agents.
"""

import argparse
from collections.abc import Sequence

from loopgt.launcher import backends
from loopgt.launcher import profiles
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline

EXIT_FROZEN_VIOLATION = 3
EXIT_UNFINISHED = 4


def print_problems(problems: Sequence[str], ok_message: str) -> int:
    """Prints each problem, then a summary; returns the exit code."""
    for problem in problems:
        print(problem)
    print(ok_message if not problems else f'{len(problems)} problem(s)')
    return 1 if problems else 0


def permission_flag(args: argparse.Namespace) -> str | None:
    """Returns the permission level given on the command line, or None."""
    if args.unrestricted:
        return backends.UNRESTRICTED
    return args.permission


def add_permission_flags(parser: argparse.ArgumentParser, default: str,
                         who: str) -> None:
    """Adds ``--permission`` and its shorthand ``--unrestricted``."""
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        '--permission',
        choices=backends.PERMISSIONS,
        help=f'what {who} may do without asking (default: LOOPGT_PERMISSION, '
        f'else {default})')
    group.add_argument(
        '--unrestricted',
        action='store_true',
        help='same as --permission unrestricted: permission checks off; '
        'sandboxed machines only')


def add_start_flags(parser: argparse.ArgumentParser, who: str,
                    bot: str) -> None:
    """Adds the flags of a command that starts agents unattended."""
    add_permission_flags(parser, pipeline.DEFAULT_PERMISSION, who)
    parser.add_argument(
        '--profile',
        help='a profile of agents/profiles.json: lite for a small plan, '
        'standard, or full for everything; defaults of flags and agent '
        f'settings (default: {profiles.ENV_NAME}, else the file\'s default; '
        'docs/agents.md, "Profiles")')
    parser.add_argument('--bot', action='store_true', help=bot)
    parser.add_argument('--allow-unlocked', action='store_true')


def add_pipeline_flags(parser: argparse.ArgumentParser, commits: str,
                       bot: str) -> None:
    """Adds the flags that every pipeline shares."""
    add_start_flags(parser, 'the agents', bot)
    parser.add_argument(
        '--deliver',
        choices=delivery.LEVELS,
        default=delivery.NONE,
        help=f'{commits}; push: also push the branch; pr: also open a pull '
        'request (default: none)')
