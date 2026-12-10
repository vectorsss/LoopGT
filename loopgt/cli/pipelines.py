"""The unattended commands: ``auto-paper``, ``auto-setup``,
``auto-challenge``, ``auto-solve``, ``auto-research``, ``blind-review``,
``scout``, ``calibrate``, ``seal-claim``, ``seal-solutions``, ``redeliver``
and ``record-runs``. The operator runs them, never an agent from inside its
run (``docs/agents.md``); ``auto-solve`` is the one that a contributor runs
too, on a fork.
"""

import argparse
from collections.abc import Callable
import dataclasses
import functools
import json
import pathlib
import sys

from loopgt.cli import common
from loopgt.cli import informal
from loopgt.core import challenges
from loopgt.core import solutions
from loopgt.pipelines import auto_solve
from loopgt.pipelines import blind_review
from loopgt.pipelines import budget
from loopgt.pipelines import calibration
from loopgt.pipelines import challenge_sources
from loopgt.pipelines import challenge
from loopgt.pipelines import correct
from loopgt.pipelines import delivery
from loopgt.pipelines import estimate
from loopgt.pipelines import limit_wait
from loopgt.pipelines import paper
from loopgt.pipelines import paper_statement
from loopgt.pipelines import pipeline
from loopgt.pipelines import recheck
from loopgt.pipelines import redelivery
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import revision
from loopgt.pipelines import scout
from loopgt.pipelines import seal_claim
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import second_review
from loopgt.pipelines import setup
from loopgt.pipelines import solve
from loopgt.pipelines import stall
from loopgt.pipelines import survey
from loopgt.records import unit_runs

Handler = Callable[[argparse.Namespace, pathlib.Path], int]
# A command that ``--wait-on-limit`` may run again, in one session.
SessionHandler = Callable[[argparse.Namespace, pathlib.Path, pipeline.Session],
                          int]


def _add_wait_flag(parser: argparse.ArgumentParser) -> None:
    """Adds ``--wait-on-limit`` (``limit_wait``)."""
    parser.add_argument(
        '--wait-on-limit',
        nargs='?',
        type=float,
        const=limit_wait.DEFAULT_HOURS,
        default=None,
        metavar='HOURS',
        help='when an agent run stops on its backend\'s usage limit, wait '
        'until the limit resets and run the command again, waiting at most '
        f'HOURS in all (default {limit_wait.DEFAULT_HOURS:g})')


def _waiting(handler: SessionHandler) -> Handler:
    """Runs a command with ``--wait-on-limit`` (``limit_wait``), whose
    attempts share one session (``pipeline.Session``)."""

    @functools.wraps(handler)
    def run(args: argparse.Namespace, root: pathlib.Path) -> int:
        return limit_wait.run(lambda session: handler(args, root, session),
                              root, getattr(args, 'wait_on_limit', None))

    return run


def _cmd_auto_setup(args: argparse.Namespace, root: pathlib.Path,
                    session: pipeline.Session) -> int:
    outcome = setup.auto_setup(root,
                               args.domain,
                               args.source,
                               setup.SetupOptions(
                                   max_rounds=args.max_rounds,
                                   permission=common.permission_flag(args),
                                   skip_build=args.skip_build,
                                   allow_unlocked=args.allow_unlocked,
                                   deliver=args.deliver,
                                   checkers=args.checkers,
                                   bot=args.bot),
                               session=session)
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    if not outcome.sealed:
        print(stall.render(args.domain, outcome.review_rounds), file=sys.stderr)
        print(
            f'NOT SEALED after {outcome.rounds} round(s). The Setup is '
            'left as a draft; run auto-setup again to continue.',
            file=sys.stderr)
    return 0 if outcome.sealed else 1


def _cmd_auto_challenge(args: argparse.Namespace, root: pathlib.Path,
                        session: pipeline.Session) -> int:
    outcome = challenge.auto_challenge(
        root,
        args.domain,
        args.question,
        challenge.ChallengeOptions(max_rounds=args.max_rounds,
                                   kind=args.kind,
                                   permission=common.permission_flag(args),
                                   skip_build=args.skip_build,
                                   allow_unlocked=args.allow_unlocked,
                                   deliver=args.deliver,
                                   bot=args.bot),
        session=session)
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    if not outcome.sealed:
        print(stall.render(f'{args.domain}@{args.question}',
                           outcome.review_rounds),
              file=sys.stderr)
        print(
            f'NOT SEALED after {outcome.rounds} round(s). The challenge is '
            'left as a draft; run auto-challenge again to continue.',
            file=sys.stderr)
    return 0 if outcome.sealed else 1


def _paper_options(args: argparse.Namespace) -> paper.PaperOptions:
    """The options of auto-paper from its command line."""
    return paper.PaperOptions(
        source=args.source,
        until=args.until,
        candidates=args.candidates,
        challenges=args.challenges,
        allow_open_calibration=args.allow_open_calibration,
        checkers=args.checkers,
        max_rounds=args.max_rounds,
        survey=args.survey,
        questions=args.questions,
        statement=args.statement,
        auto_solve=args.auto_solve,
        solvers=args.solvers,
        solve_rounds=args.solve_rounds,
        planning=args.planning,
        advisor=args.advisor,
        orchestrator=args.orchestrator,
        budget=args.budget,
        skip_build=args.skip_build,
        permission=common.permission_flag(args),
        allow_unlocked=args.allow_unlocked,
        bot=args.bot,
        deliver=args.deliver)


def _cmd_auto_paper(args: argparse.Namespace, root: pathlib.Path,
                    session: pipeline.Session) -> int:
    options = _paper_options(args)
    if args.estimate:
        if options.statement:
            paper.check_options(args.domain, options)
            paper_statement.read(root, options.statement)
        print(
            estimate.render(estimate.plan(root, args.domain, options),
                            args.domain))
        return 0
    outcome = paper.auto_paper(root, args.domain, options, session=session)
    print(outcome.report)
    print(f'branch: {outcome.branch}')
    if outcome.pull_request:
        print(f'pull request: {outcome.pull_request}')
    if outcome.merge_command:
        print('Review it; then merge it at the commit that was pushed:\n'
              f'  {outcome.merge_command}')
    if outcome.stopped:
        print(
            f'STOPPED: {outcome.stopped}\nRun the same command again to go '
            'on.',
            file=sys.stderr)
    if outcome.voided:
        return common.EXIT_FROZEN_VIOLATION
    return 0 if outcome.complete else common.EXIT_UNFINISHED


def _add_planning_flag(parser: argparse.ArgumentParser) -> None:
    """Adds ``--planning`` and ``--no-planning`` (``solve``, "Planning")."""
    parser.add_argument(
        '--planning',
        action=argparse.BooleanOptionalAction,
        default=True,
        help='before a round of Solvers that is worth a plan, one with two '
        'Solvers in a direction or with attempts on record, a planner gives '
        'each Solver a route (default: on; docs/agents.md, "Solvers in '
        'parallel")')


def _budget(value: str) -> int:
    """Reads ``--budget``: tokens, with ``k`` or ``M``."""
    try:
        return budget.parse(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from error


def _challenges(value: str) -> int | None:
    """Reads ``--challenges``: a number from 0, or ``all``."""
    if value == 'all':
        return None
    try:
        number = int(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(
            f'"{value}" is not a number or "all"') from error
    if number < 0:
        raise argparse.ArgumentTypeError('a number from 0, or "all"')
    return number


def _add_paper_command(commands) -> None:
    """Adds ``auto-paper``."""
    paper_parser = commands.add_parser(
        'auto-paper',
        help='take a paper from its source to its results on one branch, '
        'as one pull request')
    paper_parser.add_argument('domain')
    paper_parser.add_argument(
        '--source',
        help='what to formalise, as auto-setup takes it; needed while the '
        'Setup is not sealed')
    paper_parser.add_argument('--until',
                              choices=paper.UNTIL,
                              default=paper.RESEARCH,
                              help='the last stage to run (default: research)')
    paper_parser.add_argument(
        '--candidates',
        type=int,
        default=1,
        help='research candidates to take to a final outcome; 0 runs no '
        'research (default: 1)')
    paper_parser.add_argument(
        '--challenges',
        type=_challenges,
        default=None,
        help='how many open questions get a sealed challenge, the first in '
        'the order of frontier.md: a number, or all (default: all)')
    paper_parser.add_argument(
        '--allow-open-calibration',
        action='store_true',
        help='go on when a target of the Setup stays open (default: stop)')
    paper_parser.add_argument(
        '--checkers',
        action='store_true',
        help='ask the Modeler of the Setup for Python certificate checkers '
        'and fixtures, as fast filters; a challenge\'s certificate module, '
        'checked in Lean, needs no flag')
    paper_parser.add_argument('--max-rounds',
                              type=int,
                              default=setup.DEFAULT_MAX_ROUNDS,
                              help='round limit of the Setup and of each '
                              'challenge')
    paper_parser.add_argument(
        '--survey',
        action='store_true',
        help='survey the open questions again, although the domain has them, '
        'unless this paper merged a survey after its last research or solve '
        'stage (default: only a domain without frontier.md is surveyed)')
    paper_parser.add_argument(
        '--questions',
        help='a short Markdown file of open questions, in the repository, '
        'that every survey of the paper considers besides the literature; '
        'scout prints the command with it')
    paper_parser.add_argument(
        '--statement',
        help='a statement file, in the repository: start from a question of '
        'your own, with no source. Markdown, named <id>.md, with a title '
        'and the sections Question, Definitions, Answered when and, if any, '
        'References and Hints. A Reviewer searches its literature first; '
        'the challenge and the Solvers take this question alone, and no '
        'survey and no research run (docs/agents.md, "From a statement")')
    paper_parser.add_argument(
        '--auto-solve',
        action='store_true',
        help='run Solvers in parallel on each sealed, calibrated challenge, '
        'and merge and seal the best verified solution of each direction')
    paper_parser.add_argument(
        '--solvers',
        type=int,
        default=solve.DEFAULT_SOLVERS,
        help='with --auto-solve, how many Solvers run at once, each in a work '
        f'tree of its own (default: {solve.DEFAULT_SOLVERS})')
    paper_parser.add_argument(
        '--solve-rounds',
        type=int,
        default=solve.DEFAULT_ROUNDS,
        help='with --auto-solve, how many rounds of Solvers each challenge '
        f'gets (default: {solve.DEFAULT_ROUNDS})')
    _add_planning_flag(paper_parser)
    _add_advisor_flag(paper_parser)
    paper_parser.add_argument(
        '--orchestrator',
        action='store_true',
        help='with --auto-solve, the Orchestrator decides the steps of the '
        'Solvers on each challenge in place of the fixed order '
        '(docs/agents.md, "Actions, the executor and the Orchestrator")')
    paper_parser.add_argument(
        '--budget',
        type=_budget,
        help='the weighted tokens that the agent runs of this command may '
        'use, such as 10M: past it the paper stops at the next stage or '
        'question, and the next run goes on (default: no limit; '
        'docs/agents.md, "Profiles")')
    paper_parser.add_argument(
        '--estimate',
        action='store_true',
        help='print what the paper would take with these options, in stages, '
        'tokens and time, priced by the papers that the repository records; '
        'start no agent and change nothing')
    paper_parser.add_argument('--skip-build', action='store_true')
    common.add_start_flags(
        paper_parser, 'the agents',
        'the agents act on GitHub as the bot; the stages are still merged, '
        'pushed and delivered as you')
    paper_parser.add_argument(
        '--deliver',
        choices=(delivery.COMMIT, delivery.PUSH, delivery.PR),
        default=delivery.COMMIT,
        help='commit: build the paper\'s branch here; push: also push it '
        'after every stage; pr: also open a draft pull request, renewed at '
        'every stage and ready at the end (default: commit)')
    _add_wait_flag(paper_parser)
    paper_parser.set_defaults(run=_waiting(_cmd_auto_paper))


def _add_challenge_command(commands) -> None:
    """Adds ``auto-challenge``."""
    challenge_parser = commands.add_parser(
        'auto-challenge',
        help='draft, calibrate, review and seal the challenge of an open '
        'question unattended')
    challenge_parser.add_argument('domain')
    challenge_parser.add_argument('question', help='the question\'s id')
    challenge_parser.add_argument(
        '--kind',
        choices=challenges.KINDS,
        default=challenges.BOUND,
        help='the kind of a new challenge (default: bound)')
    challenge_parser.add_argument('--max-rounds',
                                  type=int,
                                  default=challenge.DEFAULT_MAX_ROUNDS)
    challenge_parser.add_argument('--skip-build', action='store_true')
    common.add_pipeline_flags(
        challenge_parser, 'commit: commit the draft and then the seal, on a '
        'seal/ branch when on main', 'the agents act on GitHub as the bot; '
        'the draft and the seal are still committed and delivered as you')
    _add_wait_flag(challenge_parser)
    challenge_parser.set_defaults(run=_waiting(_cmd_auto_challenge))


def _add_advisor_flag(parser: argparse.ArgumentParser) -> None:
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


def _cmd_auto_solve(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.informal:
        if args.orchestrator or args.decide_only:
            raise pipeline.PipelineError(
                '--orchestrator and --decide-only: not with --informal, '
                'whose provers run in a fixed order')
        return informal.auto_solve(args, root)
    informal.refuse_flags(args)
    if args.estimate:
        print(
            estimate.of_auto_solve(root,
                                   args.question,
                                   args.solvers,
                                   args.rounds,
                                   planning=args.planning,
                                   advisor=args.advisor))
        if args.orchestrator:
            print(estimate.ORCHESTRATED)
        return 0
    scheduler = solve.SolveOptions(solvers=args.solvers,
                                   rounds=args.rounds,
                                   permission=common.permission_flag(args),
                                   allow_unlocked=args.allow_unlocked,
                                   bot=args.bot,
                                   budget=args.budget,
                                   planning=args.planning,
                                   advisor=args.advisor,
                                   orchestrator=args.orchestrator)
    if args.decide_only:
        found = auto_solve.decide(root, args.question, scheduler)
        print(json.dumps(found, indent=2))
        return 0 if found['orchestrator'] and not found['problems'] else 1
    outcome = auto_solve.auto_solve(
        root, args.question,
        auto_solve.AutoSolveOptions(scheduler=scheduler, deliver=args.deliver))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    if outcome.crossing:
        print(f'NOT DELIVERED: {outcome.crossing}', file=sys.stderr)
    elif not outcome.best:
        print(
            f'NO SOLUTION after {outcome.attempts} attempt(s) on '
            f'{outcome.challenge}. What the Solvers searched stays in '
            f'{solve.state_path(root, outcome.challenge).relative_to(root)}: '
            'a pull request of failed attempts alone is not accepted.',
            file=sys.stderr)
    return 0 if outcome.best else 1


def _add_solve_command(commands) -> None:
    """Adds ``auto-solve``."""
    solve_parser = commands.add_parser(
        'auto-solve',
        help='run Solvers in parallel on a sealed, calibrated challenge, and '
        'deliver the best verified solution of each direction as a solution '
        'pull request, with the records of its runs')
    solve_parser.add_argument('question', help='the question\'s id')
    solve_parser.add_argument(
        '--solvers',
        type=int,
        default=solve.DEFAULT_SOLVERS,
        help='how many Solvers run at once, each in a work tree of its own '
        f'(default: {solve.DEFAULT_SOLVERS})')
    solve_parser.add_argument(
        '--rounds',
        type=int,
        default=solve.DEFAULT_ROUNDS,
        help='how many rounds of Solvers the challenge gets from this commit '
        'of main, counting those run before (default: '
        f'{solve.DEFAULT_ROUNDS})')
    _add_planning_flag(solve_parser)
    _add_advisor_flag(solve_parser)
    solve_parser.add_argument(
        '--orchestrator',
        action='store_true',
        help='the Orchestrator decides each step from a menu that code '
        'checks, in place of the fixed order: the runs before a round, the '
        'split of its Solvers, and when to stop; give a cap with --budget '
        '(default: off; docs/agents.md, "Actions, the executor and the '
        'Orchestrator")')
    solve_parser.add_argument(
        '--decide-only',
        action='store_true',
        help='ask the Orchestrator once what it would do next on the '
        'challenge as it stands, print its decision beside the default '
        'policy\'s and carry nothing out: one short run and no Solver')
    solve_parser.add_argument(
        '--budget',
        type=_budget,
        help='the weighted tokens that the runs of this command may use, '
        'such as 10M: once they are spent nothing with a cost starts, and '
        'the next run goes on (default: no limit; docs/agents.md, '
        '"Profiles")')
    solve_parser.add_argument(
        '--estimate',
        action='store_true',
        help='print what the Solvers of this command would take on the '
        'challenge, in runs, tokens and time, priced by the papers that the '
        'repository records; start no agent and change nothing')
    common.add_start_flags(
        solve_parser, 'the Solvers',
        'the Solvers act on GitHub as the bot; the solutions are still '
        'committed and delivered as you')
    solve_parser.add_argument(
        '--deliver',
        choices=delivery.LEVELS,
        default=delivery.COMMIT,
        help='none: leave each verified attempt on its Solver\'s branch; '
        'commit: one branch per solution, from main; push: also push each; '
        'pr: also open a pull request of each (default: commit)')
    informal.add_solve_flags(solve_parser)
    solve_parser.set_defaults(run=_cmd_auto_solve)


def _survey(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.candidates != 1:
        raise pipeline.PipelineError(
            '--survey develops no claim, so it takes no --candidates')
    outcome = survey.survey(
        root, args.domain,
        survey.SurveyOptions(permission=common.permission_flag(args),
                             allow_unlocked=args.allow_unlocked,
                             deliver=args.deliver,
                             bot=args.bot))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    for problem in outcome.problems:
        print(f'NOT DELIVERED: {problem}', file=sys.stderr)
    return 1 if outcome.problems else 0


def _cmd_auto_research(args: argparse.Namespace, root: pathlib.Path,
                       session: pipeline.Session) -> int:
    del session  # Unused: the command seals nothing.
    if args.survey:
        return _survey(args, root)
    revise = None
    if args.revise:
        claim, review = args.revise
        revise = revision.read(root, claim, pathlib.Path(review))
    outcomes = research.auto_research(
        root, args.domain,
        research_outcome.ResearchOptions(
            permission=common.permission_flag(args),
            allow_unlocked=args.allow_unlocked,
            deliver=args.deliver,
            candidates=args.candidates,
            re_review=args.re_review,
            revise=revise,
            bot=args.bot))
    print(
        json.dumps([dataclasses.asdict(outcome) for outcome in outcomes],
                   indent=2))
    for outcome in outcomes:
        for result_id, rounds in outcome.stalled.items():
            print(stall.render(f'{args.domain}:{result_id}', rounds),
                  file=sys.stderr)
        prefix = ''
        if outcome.interrupted:
            prefix = 'INTERRUPTED, not failed: '
        elif outcome.waiting:
            prefix = 'NOT REVIEWED: '
        for step in outcome.next_steps:
            print(f'{prefix}{step}', file=sys.stderr)
        if outcome.no_claim:
            notes = outcome.no_claim
            if not (root / notes).is_file():
                notes += ' (not written)'
            print(
                f'NO CLAIM: run {outcome.run_id} ended its round without a '
                f'claim; the reasons are in {notes}',
                file=sys.stderr)
        for result_id, entry in outcome.negative_examples.items():
            print(
                f'Entry for {research_outcome.NEGATIVE_EXAMPLES} ({result_id}, '
                f'graded KNOWN; only the owner adds it):\n\n{entry}\n',
                file=sys.stderr)
    if outcomes[-1].interrupted or outcomes[-1].waiting:
        return common.EXIT_UNFINISHED
    return 1 if any(outcome.problems for outcome in outcomes) else 0


def _cmd_blind_review(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = blind_review.blind_review(
        root, args.claim,
        blind_review.BlindReviewOptions(commit=args.commit,
                                        permission=common.permission_flag(args),
                                        allow_unlocked=args.allow_unlocked,
                                        bot=args.bot))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    return 0


def _cmd_challenge_sources(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = challenge_sources.challenge_sources(
        root, args.domain, tuple(args.question),
        challenge_sources.ChallengeSourcesOptions(
            permission=common.permission_flag(args),
            allow_unlocked=args.allow_unlocked,
            bot=args.bot,
            deliver=args.deliver))
    for item in outcome.written:
        print(f'{args.domain}@{item.question}: {item.records} records, '
              f'{item.unverified} not read in full ({item.run_id})')
    if outcome.delivered.pull_request:
        print(f'pull request: {outcome.delivered.pull_request}')
    return 0


def _cmd_recheck(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = recheck.recheck(
        root, args.domain,
        recheck.RecheckOptions(papers=args.papers,
                               units=tuple(args.unit or ()),
                               permission=common.permission_flag(args),
                               allow_unlocked=args.allow_unlocked,
                               bot=args.bot,
                               deliver=args.deliver))
    placement = outcome.placement
    if placement is not None:
        for pdf, file in placement.placed:
            print(f'placed {pdf} as {file}')
        for pdf in placement.unmatched:
            print(f'NOT MATCHED: {pdf} shows no source that a unit wants',
                  file=sys.stderr)
        for pdf, files in placement.ambiguous:
            print(f'NOT MATCHED: {pdf} shows more than one: {", ".join(files)}',
                  file=sys.stderr)
    missing = sorted({
        item.file
        for item in outcome.wanted
        if not (root / item.file).is_file()
    })
    for item in outcome.checked:
        print(f'{item.unit}: RECHECK {item.verdict}, FINDING {item.finding} '
              f'({item.file})' +
              (', kept from an earlier run' if item.reused else ''))
        if item.verdict == recheck.INCONSISTENT and (
                item.finding == recheck.WORDING and
                item.kind == recheck.RESULT):
            print(f'  prose alone: python -m loopgt correct {item.unit}')
    for unit, why in outcome.refused:
        print(
            f'REFUSED: {unit}: {why}. Run recheck again in this work tree '
            'once it is clean: the units that passed are kept',
            file=sys.stderr)
    for delivered in outcome.delivered:
        if delivered.pull_request:
            print(f'pull request: {delivered.pull_request}')
    if missing:
        print('Still missing; put each text there, or in a folder for '
              '--papers, and run recheck again:\n  ' + '\n  '.join(missing),
              file=sys.stderr)
    if not outcome.wanted:
        print(f'{args.domain}: every source was read in full; nothing to '
              'recheck')
    return 1 if outcome.refused or any(
        item.verdict == recheck.INCONSISTENT for item in outcome.checked) else 0


def _cmd_correct(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = correct.correct(root,
                              args.result_id,
                              deliver=args.deliver,
                              permission=common.permission_flag(args),
                              allow_unlocked=args.allow_unlocked,
                              bot=args.bot)
    print(f'{outcome.result_id}: correction {outcome.verdict}: '
          f'{", ".join(outcome.changed)}')
    if outcome.delivered.pull_request:
        print(f'pull request: {outcome.delivered.pull_request}')
    return 0


def _cmd_scout(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = scout.scout(
        root, args.domain, args.questions,
        scout.ScoutOptions(permission=common.permission_flag(args),
                           allow_unlocked=args.allow_unlocked,
                           bot=args.bot))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    for problem in outcome.problems:
        print(f'NOT READY: {problem}', file=sys.stderr)
    if outcome.command:
        seed = '' if outcome.seed_found else (
            f', the seed paper first ({outcome.seed}, not there yet)')
        print(
            f'Read {outcome.report}, and fetch the texts that it lists under '
            f'"To fetch by hand"{seed}. Then start the paper:\n'
            f'  {outcome.command}',
            file=sys.stderr)
    if outcome.voided:
        return common.EXIT_FROZEN_VIOLATION
    return 1 if outcome.problems else 0


def _cmd_calibrate(args: argparse.Namespace, root: pathlib.Path,
                   session: pipeline.Session) -> int:
    del session  # Unused: the command seals nothing.
    outcome = calibration.calibrate(
        root, args.domains,
        calibration.CalibrateOptions(permission=common.permission_flag(args),
                                     allow_unlocked=args.allow_unlocked,
                                     deliver=args.deliver,
                                     bot=args.bot))
    print(outcome.report, end='')
    print(json.dumps(dataclasses.asdict(outcome.delivered), indent=2),
          file=sys.stderr)
    if outcome.voided:
        print(
            'RUN VOIDED: an agent changed protected files or your own '
            'credentials. Restore them from a trusted state before using any '
            'of its output.',
            file=sys.stderr)
        return common.EXIT_FROZEN_VIOLATION
    return 0 if outcome.proved == outcome.total else 1


def _cmd_seal_claim(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = seal_claim.seal_claim(
        root,
        args.result,
        args.deliver,
        second_reviewer=second_review.Reviewer(
            options=blind_review.BlindReviewOptions(
                permission=common.permission_flag(args),
                allow_unlocked=args.allow_unlocked)))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    if not outcome.holds:
        print(('SEALED, but the status stays'
               if outcome.entry else 'NOT SEALED: the status stays') +
              f' "{outcome.status}": {outcome.reason}',
              file=sys.stderr)
    return 0 if outcome.holds else 1


def _cmd_seal_solutions(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = seal_solutions.seal_solutions(root, args.deliver)
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    return 1 if outcome.failed else 0


def _cmd_redeliver(args: argparse.Namespace, root: pathlib.Path) -> int:
    outcome = redelivery.redeliver(root, args.branch, args.bot)
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    return 0


def _cmd_record_runs(args: argparse.Namespace, root: pathlib.Path) -> int:
    written = unit_runs.record_by_hand(root, args.unit, args.runs, args.round)
    if written.added:
        print(f'added {len(written.added)} run(s) to {written.file}: ' +
              ', '.join(written.added))
    else:
        print(f'{written.file} already has every one of these runs')
    for run_id, fields in written.incomplete.items():
        print(f'note: {run_id} was not recorded with {", ".join(fields)}; '
              'the gate refuses that in a new entry, unless a maintainer adds '
              'it to a unit that is already sealed or frozen')
    for run_id in written.unnamed:
        print(f'note: result.json names {run_id}, which {written.file} still '
              'lacks; the gate refuses the pull request until it has it')
    files = ' '.join(unit_runs.committed_paths(written.file.rsplit('/', 1)[0]))
    claim = args.unit.partition(':')[2]
    if claim and solutions.find(root, claim) is not None:
        print(f'Commit {files} in a pull request under the owner\'s rules, or '
              'in a manual stage of a paper: a solution has no review, and '
              'under the strict rules nothing of a solution on the base '
              'changes. There the gate lets the record of its runs grow, and '
              'nothing else of it change but its status.')
    elif claim:
        print(f'Commit {files} with the review commit of the round: under '
              'the strict rules the gate accepts a result\'s record only in a '
              'commit that also changes its review.md. If HEAD is that commit '
              f'and is not pushed: git add {files} && git commit --amend '
              '--no-edit')
    else:
        print(f'Commit {files} on their own, as the last commit of the pull '
              'request.')
    return 0


def _add_research_command(commands) -> None:
    """Adds ``auto-research``, the rounds of research and the survey."""
    research_parser = commands.add_parser(
        'auto-research',
        help='unattended rounds of the research loop, one per candidate')
    research_parser.add_argument('domain')
    research_parser.add_argument(
        '--candidates',
        type=int,
        default=1,
        help='after a final outcome below SUBSTANTIVE (approved but graded '
        'INCREMENTAL or KNOWN, or rejected), go on with a new candidate on a '
        'new branch with its own pull request, up to this many candidates '
        '(default: 1)')
    kind_group = research_parser.add_mutually_exclusive_group()
    kind_group.add_argument(
        '--survey',
        action='store_true',
        help='develop no claim: rewrite the domain\'s open questions, '
        'domains/<domain>/frontier.md, from the literature, the results on '
        'main and the local notes, in a pull request of its own; run it on '
        'main')
    kind_group.add_argument(
        '--re-review',
        metavar='CLAIM',
        help='first ask for a new review of CLAIM, whose last review was '
        'written under an earlier rubric, instead of developing a claim; run '
        'it on the branch of its pull request (docs/review_modes.md)')
    kind_group.add_argument(
        '--revise',
        nargs=2,
        metavar=('CLAIM', 'REVIEW'),
        help='first revise CLAIM, which must be unsealed, by the required '
        'changes in the file REVIEW, whatever its last review says, instead of '
        'developing a claim; run it on the branch of its pull request '
        '(docs/review_modes.md)')
    common.add_pipeline_flags(
        research_parser, 'the research and the review are committed on an '
        'agent/ branch in any case, so none and commit are the same',
        'the Researcher, every run it starts and the Reviewer act on GitHub as '
        'the bot, which also commits the review, pushes and opens the pull '
        'request; deliver every later round of that pull request with --bot '
        'too')
    _add_wait_flag(research_parser)
    research_parser.set_defaults(run=_waiting(_cmd_auto_research))


def _add_blind_review_command(commands) -> None:
    """Adds ``blind-review``, a second review that is not recorded."""
    blind_parser = commands.add_parser(
        'blind-review',
        help='have a claim reviewed again by a Reviewer who does not see the '
        'earlier reviews; records nothing')
    blind_parser.add_argument('claim', help='the result id')
    blind_parser.add_argument(
        '--commit',
        help='the commit to review (default: the last research commit of the '
        'claim on HEAD)')
    common.add_start_flags(blind_parser, 'the Reviewer',
                           'the Reviewer acts on GitHub as the bot')
    blind_parser.set_defaults(run=_cmd_blind_review)


def _add_scout_command(commands) -> None:
    """Adds ``scout``, which prepares the sources of a new paper."""
    scout_parser = commands.add_parser(
        'scout',
        help='have a Reviewer find the papers on a list of open questions, '
        'choose the seed paper of a new domain and fetch the open texts into '
        'notes/sources/<domain>/; commits nothing')
    scout_parser.add_argument('domain', help='the name of the domain to come')
    scout_parser.add_argument(
        '--questions',
        required=True,
        help='a short Markdown file of open questions, in the repository, '
        'for example in notes/')
    common.add_start_flags(scout_parser, 'the Reviewer',
                           'the Reviewer acts on GitHub as the bot')
    scout_parser.set_defaults(run=_cmd_scout)

    recheck_parser = commands.add_parser(
        'recheck',
        help='have the units of a domain whose reviews could not read a '
        'source in full rechecked against its text, once it is in '
        'notes/sources/<domain>/')
    recheck_parser.add_argument('domain')
    recheck_parser.add_argument(
        '--papers',
        help='a folder of PDFs: each one that shows exactly one wanted '
        'source, by DOI, arXiv id, or title and author, is copied where the '
        'list puts it (needs pdftotext, from Poppler)')
    recheck_parser.add_argument(
        '--unit',
        action='append',
        help='recheck only this unit: a result id, or the domain for its '
        'model; may be given more than once')
    common.add_pipeline_flags(
        recheck_parser, 'commit: one commit on a recheck/ branch when on main',
        'the reviewers act on GitHub as the bot')
    recheck_parser.set_defaults(run=_cmd_recheck)

    correct_parser = commands.add_parser(
        'correct',
        help='correct the prose of a sealed result whose recheck found it '
        'wrong on a source, and have the correction reviewed, without '
        'unsealing it')
    correct_parser.add_argument('result_id')
    common.add_pipeline_flags(
        correct_parser,
        'commit: two commits, the correction and its review, on a correct/ '
        'branch when on main', 'the agents act on GitHub as the bot')
    correct_parser.set_defaults(run=_cmd_correct)

    sources_parser = commands.add_parser(
        'challenge-sources',
        help='write the records of the sources of sealed challenges that have '
        'none, from their files and reviews, so that recheck can read them')
    sources_parser.add_argument('domain')
    sources_parser.add_argument(
        'question',
        nargs='*',
        help='the challenges (default: every sealed one without records)')
    common.add_pipeline_flags(
        sources_parser, 'commit: one commit on a records/ branch when on main',
        'the Setup Reviewer acts on GitHub as the bot')
    sources_parser.set_defaults(run=_cmd_challenge_sources)


def _add_redeliver_command(commands) -> None:
    """Adds ``redeliver``, which rebases and force-pushes an agent branch."""
    redeliver_parser = commands.add_parser(
        'redeliver',
        help='rebase an agent branch onto main, audit it and push it again')
    redeliver_parser.add_argument(
        'branch',
        nargs='?',
        help='the agent/ branch (default: the current branch)')
    redeliver_parser.add_argument(
        '--bot',
        action='store_true',
        help='rebase and push as the bot; required when the bot opened the '
        'pull request')
    redeliver_parser.set_defaults(run=_cmd_redeliver)


def _add_record_runs_command(commands) -> None:
    """Adds ``record-runs``, which records runs that no pipeline recorded."""
    record_parser = commands.add_parser(
        'record-runs',
        help='add runs started by hand to the runs.json of a result or a '
        'model (docs/agents.md, "Records of runs")')
    record_parser.add_argument(
        'unit',
        help='<domain> for a model, <domain>@<question> for a challenge, '
        'whose runs its model\'s record holds, <domain>:<claim> for a result')
    record_parser.add_argument(
        'runs',
        nargs='+',
        help='run ids in runs/; the runs they started and the interrupted '
        'runs they resumed come with them')
    record_parser.add_argument(
        '--round',
        type=int,
        help='the review round, or auto-setup round, of the runs (default: '
        'none)')
    record_parser.set_defaults(run=_cmd_record_runs)


def add_commands(commands) -> None:
    """Adds the commands that run unattended pipelines."""
    _add_paper_command(commands)
    auto_parser = commands.add_parser(
        'auto-setup', help='model, review and seal a Setup unattended')
    auto_parser.add_argument('domain')
    auto_parser.add_argument(
        '--source',
        required=True,
        help='what to formalise: a path to a paper or notes, or a short '
        'description')
    auto_parser.add_argument('--max-rounds',
                             type=int,
                             default=setup.DEFAULT_MAX_ROUNDS)
    auto_parser.add_argument('--skip-build', action='store_true')
    auto_parser.add_argument(
        '--checkers',
        action='store_true',
        help='ask the Modeler for Python certificate checkers and fixtures, '
        'as fast filters; a challenge\'s certificate module, checked in Lean, '
        'needs no flag (default: none)')
    common.add_pipeline_flags(
        auto_parser, 'commit: commit the revision and then the seal, on a '
        'seal/ branch when on main', 'the agents act on GitHub as the bot; '
        'the revision and the seal are still committed and delivered as you')
    _add_wait_flag(auto_parser)
    auto_parser.set_defaults(run=_waiting(_cmd_auto_setup))

    _add_challenge_command(commands)
    _add_solve_command(commands)
    _add_research_command(commands)
    _add_blind_review_command(commands)
    informal.add_commands(commands)
    _add_scout_command(commands)

    calibrate_parser = commands.add_parser(
        'calibrate', help='prove the open calibration targets unattended')
    calibrate_parser.add_argument('domains',
                                  nargs='*',
                                  help='domains in order (default: all)')
    common.add_pipeline_flags(
        calibrate_parser, 'the Provers commit on an agent/ branch in any '
        'case, so none and commit are the same',
        'the Provers act on GitHub as the bot, which also pushes and opens the '
        'pull request')
    _add_wait_flag(calibrate_parser)
    calibrate_parser.set_defaults(run=_waiting(_cmd_calibrate))

    seal_claim_parser = commands.add_parser(
        'seal-claim',
        help='seal an approved claim after its pull request was merged')
    seal_claim_parser.add_argument('result', help='the result id')
    seal_claim_parser.add_argument(
        '--deliver',
        choices=delivery.LEVELS,
        default=delivery.NONE,
        help='commit: one commit on a seal/ branch when on main; push: also '
        'push it; pr: also open a pull request (default: none)')
    common.add_permission_flags(
        seal_claim_parser, pipeline.DEFAULT_PERMISSION,
        'the second Reviewer of a claim graded SUBSTANTIVE '
        '(LOOPGT_*_SECOND_REVIEWER)')
    seal_claim_parser.add_argument('--allow-unlocked', action='store_true')
    seal_claim_parser.set_defaults(run=_cmd_seal_claim)

    solutions_parser = commands.add_parser(
        'seal-solutions',
        help='seal the merged solutions that the audit proves, without a '
        'review')
    solutions_parser.add_argument(
        '--deliver',
        choices=delivery.LEVELS,
        default=delivery.NONE,
        help='commit: one commit on a seal/ branch when on main; push: also '
        'push it; pr: also open a pull request (default: none)')
    solutions_parser.set_defaults(run=_cmd_seal_solutions)
    _add_redeliver_command(commands)
    _add_record_runs_command(commands)
