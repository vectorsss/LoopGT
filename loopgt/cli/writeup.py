"""The commands of a write-up: ``auto-writeup`` and ``build-writeup``.

``auto-writeup`` writes a paper about results of a domain, with agents
(``loopgt.pipelines.writeup``). ``build-writeup`` builds a paper of the
work tree again from its source and the records, with no agent
(``loopgt.pipelines.writeup_build``).
"""

import argparse
import dataclasses
import json
import pathlib
import re
import sys

from loopgt.cli import common
from loopgt.launcher import profiles
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import executor
from loopgt.pipelines import inbox
from loopgt.pipelines import pipeline
from loopgt.pipelines import writeup
from loopgt.pipelines import writeup_build
from loopgt.records import writeups


def _estimate(args: argparse.Namespace, root: pathlib.Path) -> int:
    """Prints what a paper of the domain may cover and the runs that the
    command starts at most; starts nothing."""
    rows = writeups.candidates(root, args.domain)
    print(f'{len(rows)} result(s) of {args.domain} that a paper may cover:')
    for row in rows:
        print(f'  {row.result}\t{row.trust}\t{row.review}\t{row.status}\t'
              f'{row.heading}')
    runs = (0 if args.results else 1) + 2 * args.drafts
    print(f'At most {runs} run(s): ' +
          ('' if args.results else 'one Comparator, ') +
          f'{args.drafts} of the writer and {args.drafts} of the verifier. '
          'No record prices them yet: give --budget.')
    return 0


def _notes(path: str | None) -> tuple[str, ...]:
    """The notes of a file: its paragraphs, each on one line."""
    if path is None:
        return ()
    try:
        text = pathlib.Path(path).read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError) as error:
        raise pipeline.PipelineError(f'--notes: {error}') from error
    paragraphs = re.split(r'\n\s*\n', text)
    notes = tuple(' '.join(part.split()) for part in paragraphs if part.strip())
    if not notes:
        raise pipeline.PipelineError(f'--notes: {path} is empty')
    return notes


def _cmd_auto_writeup(args: argparse.Namespace, root: pathlib.Path) -> int:
    if args.estimate:
        return _estimate(args, root)
    outcome = writeup.auto_writeup(
        root,
        writeup.WriteupOptions(domain=args.domain,
                               name=args.name,
                               results=tuple(args.results or ()),
                               title=args.title or '',
                               drafts=args.drafts,
                               notes=_notes(args.notes),
                               cap=args.budget,
                               deliver=args.deliver,
                               permission=common.permission_flag(args),
                               allow_unlocked=args.allow_unlocked,
                               update=args.update))
    print(json.dumps(dataclasses.asdict(outcome), indent=2))
    delivered = outcome.delivered or {}
    print(f'WRITE-UP {outcome.name}: {len(outcome.results)} result(s), '
          f'{len(outcome.drafts)} draft(s), {len(outcome.reviews)} review(s), '
          f'{budget.show(outcome.used)} weighted tokens used. ' +
          (f'Delivered on {delivered.get("pull_request") or outcome.branch}. '
           if delivered else 'Not delivered. ') + 'Ended: ' + outcome.ended,
          file=sys.stderr)
    if delivered and (root / inbox.PATH).is_file():
        print(f'What waits for a person is in {inbox.PATH}.', file=sys.stderr)
    if outcome.paused:
        print(
            f'PAUSED: remove {executor.pause_file(root).relative_to(root)} '
            'and run the command again to go on.',
            file=sys.stderr)
    return 0 if delivered else 1


def _cmd_build_writeup(args: argparse.Namespace, root: pathlib.Path) -> int:
    missing = writeup_build.missing_tools()
    if missing:
        raise pipeline.PipelineError('the build of a paper needs ' +
                                     ' and '.join(missing) +
                                     ', which this machine does not have')
    try:
        facts = writeup_build.rebuild(root, args.name)
    except writeup_build.BuildError as error:
        raise pipeline.PipelineError(str(error)) from error
    top = writeups.folder(args.name)
    print(f'built {top}/{writeups.PDF_NAME}, sha256 {facts.sha256}')
    print(f'wrote {top}/{writeups.README_NAME} and '
          f'{top}/{writeups.LATEX_DIR}/{writeups.BIB_NAME}')
    if not facts.verifier:
        print('No verifier has accepted this source: the README says so.')
    return 0


def add_commands(commands) -> None:
    """Adds ``auto-writeup`` and ``build-writeup``."""
    parser = commands.add_parser(
        'auto-writeup',
        help='write a paper about results of a domain that machines '
        'checked: a Comparator picks them, a writer writes the LaTeX, a '
        'verifier reads each theorem against its Lean statement, and the '
        'PDF is built and delivered on a branch of its own. The operator\'s')
    parser.add_argument('domain')
    parser.add_argument(
        'name',
        help='the name of the paper\'s folder, '
        f'{writeups.DIR}/<name>/: lower-case letters, digits and "_"')
    parser.add_argument(
        '--results',
        nargs='+',
        metavar='result',
        help='the results that the paper covers, in its order, in place of '
        'a Comparator\'s choice; needs --title')
    parser.add_argument('--title', help='the paper\'s title, with --results')
    parser.add_argument(
        '--drafts',
        type=int,
        default=writeup.DRAFTS,
        help='the most drafts that the writer makes, each checked by code '
        f'and, if it passes, read by the verifier (default: {writeup.DRAFTS})')
    parser.add_argument(
        '--notes',
        metavar='file',
        help='what a person who read the paper asks for, a note in each '
        'paragraph of the file: the paper is written again, with --drafts '
        'further drafts')
    parser.add_argument(
        '--update',
        action='store_true',
        help='write the new version of the published paper of that name '
        'from the ledger: a Comparator picks what the results that came '
        'since change, the writer revises the published text, and the '
        'verifier reads it again; nothing starts if no result came since '
        'and no --notes are given')
    parser.add_argument(
        '--budget',
        type=common.budget,
        help='the cap of the task: the weighted tokens that its runs may '
        'use, over every start of the command, such as 5M (default: no '
        'limit)')
    parser.add_argument(
        '--estimate',
        action='store_true',
        help='print the results that a paper of the domain may cover and '
        'the runs that the command starts at most; start no agent')
    common.add_permission_flags(parser, pipeline.DEFAULT_PERMISSION,
                                'the agents')
    parser.add_argument(
        '--profile',
        help='a profile of agents/profiles.json, for the settings of the '
        f'agents (default: {profiles.ENV_NAME}, else the file\'s default)')
    parser.add_argument('--allow-unlocked', action='store_true')
    parser.add_argument(
        '--deliver',
        choices=(delivery.COMMIT, delivery.PUSH, delivery.PR),
        default=delivery.COMMIT,
        help='how far the paper is delivered. Its branch, writeup/<name>, '
        'or writeup/<name>-<stamp> for an update, is always made on this '
        'machine; push: also push it; pr: also open '
        'its pull request, which a person reads and merges (default: '
        'commit)')
    parser.set_defaults(run=_cmd_auto_writeup)

    parser = commands.add_parser(
        'build-writeup',
        help='build a paper of the work tree again from its source and the '
        'records: its bibliography, its PDF and its README. No agent '
        'runs. For a level of a result that changed, or a correction of '
        'the source by hand, which takes the verifier\'s line out')
    parser.add_argument('name',
                        help=f'the name of the paper\'s folder in '
                        f'{writeups.DIR}/')
    parser.set_defaults(run=_cmd_build_writeup)
