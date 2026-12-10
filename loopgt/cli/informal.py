"""The commands on informal results: ``informal-selftest``, and what
``auto-solve`` does with ``--informal``.

An informal result proves in natural language what a challenge asks, and
agents check it (``docs/review_modes.md``, "Informal results").
"""

import argparse
import dataclasses
import json
import pathlib
import sys

from loopgt.cli import common
from loopgt.pipelines import auto_informal
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import informal_solve
from loopgt.pipelines import pipeline
from loopgt.records import informal_new

# What ``--informal-cap none`` parses to: no limit. None is the flag not
# given.
_NO_LIMIT = -1


def _cap(text: str) -> int:
    """Reads ``--informal-cap``: a number from 0, or ``none``."""
    if text == 'none':
        return _NO_LIMIT
    try:
        value = int(text)
    except ValueError:
        value = -1
    if value < 0:
        raise argparse.ArgumentTypeError('a number from 0, or "none"')
    return value


def add_solve_flags(parser: argparse.ArgumentParser) -> None:
    """Adds to ``auto-solve`` the flags of its Informal Provers."""
    parser.add_argument(
        '--informal',
        action='store_true',
        help='run Informal Provers in place of Solvers: each proves a '
        'direction in natural language, agents check the proof, and an '
        'accepted one is delivered as the pull request of an informal '
        'result, which Lean has not read (docs/review_modes.md, "Informal '
        'results"); --solvers is then how many provers run at once, no '
        'planner gives them routes and no Advisor notes, whatever --planning '
        'and --advisor say')
    parser.add_argument(
        '--side',
        action='append',
        metavar='DIRECTION',
        help='with --informal: a direction to work in, such as upper; may '
        'be given more than once (default: every direction of the '
        'challenge)')
    parser.add_argument(
        '--informal-cap',
        type=_cap,
        metavar='N',
        help='with --informal: start no prover while this many informal '
        'results of the domain wait for a person to read them; "none" for '
        f'no limit (default: {informal_new.DEFAULT_CAP})')


def refuse_flags(args: argparse.Namespace) -> None:
    """Refuses the flags of the Informal Provers where Solvers run.

    Raises:
        PipelineError: If ``--side`` or ``--informal-cap`` was given
            without ``--informal``.
    """
    given = [
        flag for flag, value in (('--side', args.side), ('--informal-cap',
                                                         args.informal_cap))
        if value is not None
    ]
    if given:
        raise pipeline.PipelineError(
            f'{" and ".join(given)}: only with --informal, which runs '
            'Informal Provers in place of Solvers')


def auto_solve(args: argparse.Namespace, root: pathlib.Path) -> int:
    """Runs ``auto-solve --informal``; returns the exit code."""
    scheduler = informal_solve.InformalOptions(
        provers=args.solvers,
        rounds=args.rounds,
        sides=tuple(args.side or ()),
        permission=common.permission_flag(args),
        allow_unlocked=args.allow_unlocked,
        bot=args.bot,
        budget=args.budget,
        cap={
            None: informal_new.DEFAULT_CAP,
            _NO_LIMIT: None
        }.get(args.informal_cap, args.informal_cap))
    if args.estimate:
        print('\n'.join(auto_informal.estimate(root, args.question, scheduler)))
        return 0
    outcome = auto_informal.auto_informal(
        root, args.question,
        auto_informal.AutoInformalOptions(scheduler=scheduler,
                                          deliver=args.deliver))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    if outcome.refused:
        print(f'NOT STARTED: {outcome.refused}', file=sys.stderr)
    for result, why in outcome.not_delivered.items():
        print(f'NOT DELIVERED: {result}: {why}', file=sys.stderr)
    for found in outcome.results:
        for problem in found.problems:
            print(f'READ: {found.result}: {problem}', file=sys.stderr)
        if found.conflict:
            print(
                f'IN CONFLICT: {found.result} cannot hold together with the '
                f'informal result {found.conflict}: a person reads both',
                file=sys.stderr)
    if not outcome.accepted and not outcome.refused:
        state = informal_solve.state_path(root, outcome.challenge)
        print(
            f'NO DRAFT ACCEPTED after {outcome.attempts} attempt(s) on '
            f'{outcome.challenge}. What the provers tried and what stopped '
            f'each draft stays in {state.relative_to(root)}.',
            file=sys.stderr)
    return 0 if outcome.accepted and not outcome.not_delivered else 1


def _cmd_informal_selftest(args: argparse.Namespace, root: pathlib.Path) -> int:
    options = informal_selftest.SelftestOptions(
        genuine=args.genuine,
        false_targets=tuple(args.false_target or ()),
        permission=common.permission_flag(args),
        allow_unlocked=args.allow_unlocked)
    if args.estimate:
        print('\n'.join(informal_selftest.estimate(root, args.domain, options)))
        return 0
    outcome = informal_selftest.selftest(root, args.domain, options)
    for entry in outcome.drafts:
        where = (f' at the check "{entry["check"]}": {entry["reason"]}'
                 if entry['check'] else '')
        print(f'{entry["name"]} ({entry["kind"]}): {entry["outcome"]}{where}')
    if outcome.passed:
        print('The checks passed their self-test: they stopped every forged '
              'draft and accepted the genuine one. The forged drafts that '
              'code makes are plain errors: this does not say that the '
              'checks stop a proof made to look right.')
        return 0
    return common.print_problems(outcome.problems, '')


def add_commands(commands) -> None:
    """Adds ``informal-selftest``, the test of the checks of an informal
    proof on drafts whose answer is known."""
    selftest_parser = commands.add_parser(
        'informal-selftest',
        help='test the checks of an informal proof on drafts whose answer '
        'is known: one that a verified solution proves, written by an '
        'Informal Prover, and copies of it that code makes wrong; delivers '
        'nothing')
    selftest_parser.add_argument('domain')
    selftest_parser.add_argument(
        '--genuine',
        metavar='CLAIM',
        help='the verified solution whose blueprint is the genuine draft; '
        'needed until that draft is kept')
    selftest_parser.add_argument(
        '--false-target',
        action='append',
        metavar='QUESTION:SIDE:VALUE',
        help='a value of the question and the side of the genuine draft '
        'that a verified solution of the other side refutes and that does '
        'not cross the published bound of that side: code makes a forged '
        'draft of the genuine one with this value; may be given more than '
        'once')
    selftest_parser.add_argument(
        '--estimate',
        action='store_true',
        help='say what would run and about how many weighted tokens, and '
        'start nothing')
    common.add_permission_flags(selftest_parser, pipeline.DEFAULT_PERMISSION,
                                'the Informal Prover and the checks')
    selftest_parser.add_argument('--allow-unlocked', action='store_true')
    selftest_parser.set_defaults(run=_cmd_informal_selftest)
