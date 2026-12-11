"""The command ``auto-batch``: a batch of questions, one after another.

Its command line is the go for the batch (``loopgt.pipelines.batch``): the
questions, one cap for all of them, and what becomes of the pull requests.
"""

import argparse
import dataclasses
import json
import pathlib
import sys

from loopgt.cli import common
from loopgt.pipelines import auto_solve
from loopgt.pipelines import batch
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import estimate
from loopgt.pipelines import executor
from loopgt.pipelines import inbox
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve


def _estimate(args: argparse.Namespace, root: pathlib.Path) -> int:
    """Prints what the Solvers of each question would take, and starts
    nothing."""
    for question in args.questions:
        print(f'## {question}\n')
        print(
            estimate.of_auto_solve(root,
                                   question,
                                   args.solvers,
                                   args.rounds,
                                   planning=args.planning,
                                   advisor=args.advisor))
        print()
    if args.orchestrator:
        print(estimate.ORCHESTRATED)
    print('\nThe batch runs these one after another under one cap, '
          '--budget: once it is spent, no question starts.')
    return 0


def _cmd_auto_batch(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.estimate:
        return _estimate(args, root)
    if args.orchestrator and args.budget is None:
        raise pipeline.PipelineError(
            'with --orchestrator a batch needs a cap: give --budget, the '
            'weighted tokens that the whole batch may use')
    scheduler = solve.SolveOptions(solvers=args.solvers,
                                   rounds=args.rounds,
                                   permission=common.permission_flag(args),
                                   allow_unlocked=args.allow_unlocked,
                                   bot=args.bot,
                                   planning=args.planning,
                                   advisor=args.advisor)
    outcome = batch.auto_batch(
        root,
        batch.BatchOptions(questions=tuple(args.questions),
                           solving=auto_solve.AutoSolveOptions(
                               scheduler=scheduler,
                               deliver=args.deliver,
                               merge=args.merge),
                           cap=args.budget,
                           orchestrator=args.orchestrator,
                           seal=args.seal,
                           name=args.name or ''))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    words = [
        f'{len(outcome.tasks)} of {len(args.questions)} question(s) worked '
        f'on, {budget.show(outcome.used)} weighted tokens used',
        f'{len(outcome.sealed)} solution(s) sealed',
        f'{len(outcome.waiting)} delivered and not sealed'
    ]
    print(f'BATCH {outcome.name}: ' + '; '.join(words) + '. Ended: ' +
          outcome.ended,
          file=sys.stderr)
    if (root / inbox.PATH).is_file():
        print(f'What waits for a person is in {inbox.PATH}.', file=sys.stderr)
    if outcome.paused:
        print(
            f'PAUSED: remove {executor.pause_file(root).relative_to(root)} '
            'and run the command again to go on.',
            file=sys.stderr)
    return 0 if not outcome.left and not outcome.paused else 1


def add_commands(commands) -> None:
    """Adds ``auto-batch``."""
    parser = commands.add_parser(
        'auto-batch',
        help='work on a batch of questions, one after another, under one '
        'cap: Solvers on each sealed, calibrated challenge, the best '
        'verified solution of each direction delivered, and with --seal the '
        'merged ones sealed. The command line is the go for the whole batch')
    parser.add_argument(
        'questions',
        nargs='+',
        metavar='question',
        help='the ids of the questions, in the order that the batch takes '
        'them unless an Orchestrator chooses')
    parser.add_argument(
        '--budget',
        type=common.budget,
        help='the cap of the batch: the weighted tokens that all of its '
        'runs may use, over every start of the command, such as 40M. A '
        'question gets what is left when it starts; once the cap is spent, '
        'none starts (default: no limit; docs/agents.md, "A batch of '
        'questions")')
    parser.add_argument(
        '--orchestrator',
        action='store_true',
        help='the Orchestrator chooses the next question of the batch, or '
        'ends it, and decides the steps on each question (auto-solve '
        '--orchestrator); needs --budget (default: off, the questions in '
        'the order given)')
    parser.add_argument(
        '--seal',
        action='store_true',
        help='at the end, bring main up to date and seal the solutions of '
        'the batch that are merged and that the audit proves, as '
        'seal-solutions does; started again, the command seals what was '
        'merged since (default: off; the operator\'s, not a contributor\'s)')
    parser.add_argument(
        '--name',
        help='the name of the batch\'s record, runs/batch/<name>.json '
        '(default: made from the questions, so the same questions go on '
        'where they were)')
    parser.add_argument(
        '--solvers',
        type=int,
        default=solve.DEFAULT_SOLVERS,
        help='how many Solvers run at once on a question (default: '
        f'{solve.DEFAULT_SOLVERS})')
    parser.add_argument(
        '--rounds',
        type=int,
        default=solve.DEFAULT_ROUNDS,
        help='how many rounds of Solvers each question gets from this '
        f'commit of main (default: {solve.DEFAULT_ROUNDS})')
    common.add_planning_flag(parser)
    common.add_advisor_flag(parser)
    parser.add_argument(
        '--estimate',
        action='store_true',
        help='print what the Solvers of each question would take, in runs, '
        'tokens and time; start no agent and change nothing')
    common.add_start_flags(
        parser, 'the Solvers',
        'the Solvers act on GitHub as the bot; the solutions are still '
        'committed and delivered as you')
    parser.add_argument(
        '--deliver',
        choices=delivery.LEVELS,
        default=delivery.COMMIT,
        help='how far each solution is delivered, as auto-solve --deliver '
        '(default: commit)')
    common.add_merge_flag(parser)
    parser.set_defaults(run=_cmd_auto_batch)
