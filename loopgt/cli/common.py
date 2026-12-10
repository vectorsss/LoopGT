"""What the command groups share: exit codes and the flags of the
commands that start agents.
"""

import argparse
from collections.abc import Sequence

from loopgt.launcher import backends
from loopgt.launcher import profiles
from loopgt.pipelines import budget as budget_lib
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


def add_planning_flag(parser: argparse.ArgumentParser) -> None:
    """Adds ``--planning`` and ``--no-planning`` (``solve``, "Planning")."""
    parser.add_argument(
        '--planning',
        action=argparse.BooleanOptionalAction,
        default=True,
        help='before a round of Solvers that is worth a plan, one with two '
        'Solvers in a direction or with attempts on record, a planner gives '
        'each Solver a route (default: on; docs/agents.md, "Solvers in '
        'parallel")')


def add_advisor_flag(parser: argparse.ArgumentParser) -> None:
    """Adds ``--advisor`` and ``--no-advisor`` (``solve``, "Advice")."""
    parser.add_argument(
        '--advisor',
        action=argparse.BooleanOptionalAction,
        default=False,
        help='before a round of Solvers that follows an attempt that did not '
        'hold, an Advisor reads how the attempts went and leaves notes on '
        'the process, none on the mathematics, for every later Solver of the '
        'challenge; without it no Advisor runs, and the notes that one left '
        'stay in the briefs (default: off; docs/agents.md, "Solvers in '
        'parallel")')


def budget(value: str) -> int:
    """Reads ``--budget``: tokens, with ``k`` or ``M``."""
    try:
        return budget_lib.parse(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from error


def add_merge_flag(parser: argparse.ArgumentParser) -> None:
    """Adds ``--merge``: what becomes of the pull requests that a command
    opens."""
    parser.add_argument(
        '--merge',
        choices=delivery.MERGES,
        default=delivery.MERGE_AUTO,
        help='with --deliver pr, what becomes of each pull request. auto: '
        'the policy on main decides, so the workflow that merges takes one '
        'that needs no person once its checks passed; wait: each is opened '
        f'with the label {delivery.HOLD_LABEL}, which keeps it for a person '
        '(default: auto; docs/ci.md, "Merging without a person")')
