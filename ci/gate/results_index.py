"""Results index: ``results/README.md`` is what the ledger generates.

The index lists every result, one row each (``ledger``, "The index"). Every
claim pull request would change it, and two open ones would then conflict
on it. So only the owner's tools write it: ``seal-claim`` in its seal
commit, ``auto-setup`` and ``auto-challenge`` when their seal changes a row,
and ``status --write``. Two rules keep it that way:

1.  A pull request under the strict rules (``maintainers``) fails if it
    changes the index.
2.  The index must equal what the ledger generates from the pull request's
    own files. Its inputs are the records and the summaries under
    ``results/``; ``sealed.lock``, ``FROZEN`` and ``frozen.lock``, with the
    files of the units they cover and the files that those import, which
    decide the review levels and whether a specification is stale, and the
    published records of the runs that back a calibration a solution relies
    on; and of each domain pack the manifest, the claims,
    ``setup_review.md``, ``calibration.md`` and whether it has a
    ``findings.md``. A pull request under the owner's rules fails if the
    index differs and the pull request changes something under
    ``results/`` or ``sealed.lock``. Otherwise the
    difference is only reported: under the strict rules, because a claim
    reaches ``main`` without its row, which ``seal-claim`` adds after the
    merge; under the owner's rules, because ``main``'s index may be waiting
    for such a seal, and the pull request should not be blocked by it. There
    the report says where the difference comes from
    (``origin``): a row of the models can differ because of what the pull
    request itself changes in ``domains/``.

In the pull request of a paper (``stages``), rule 1 holds for every stage
under the strict rules, and rule 2 for the pull request as a whole: the
index matches at its last commit. A stage in the middle is not asked for
it, because a rebase onto a ``main`` whose index moved would break it there
and nowhere else. If no seal regenerated the index at the end, a stage of
kind ``index`` does.

Usage::

    python -m ci.gate.results_index --root <pull request tree> --base B \\
      --head H [--branch x] [--author login] [--summary file]
"""

import argparse
from collections.abc import Sequence
import dataclasses
import pathlib
import re
import sys

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.records import ledger
from ci.gate import maintainers
from ci.gate import stages
from ci import git

REGENERATE = 'python -m loopgt status --write'
# Diff lines shown in a report; the rest are counted.
MAX_DIFF_LINES = 40
# How the pull request of a paper brings in the regenerated index.
_STAGE = ('a branch of its own, merged by a merge commit (git merge --no-ff) '
          f'with the line "{stages.TRAILER}: {stages.INDEX}" (docs/ci.md, '
          '"Stages of a paper")')
# In a diff: a row of the models, which starts with the name of a domain, and
# a row of the results, which starts with a link.
_MODEL_ROW = re.compile(r'[+-]\| ([a-z0-9_]+) \|')
_RESULT_ROW = re.compile(r'[+-]\| \[')


@dataclasses.dataclass
class Report:
    """What the check found."""
    problems: list[str] = dataclasses.field(default_factory=list)
    notes: list[str] = dataclasses.field(default_factory=list)
    diff: list[str] = dataclasses.field(default_factory=list)


def changes_inputs(changed: Sequence[str]) -> bool:
    """Whether paths touch results/ or sealed.lock.

    These are the inputs of the index whose change obliges a maintainer to
    regenerate it, not all of them (module docstring).
    """
    return any(
        path.startswith(f'{paths.RESULTS_DIR}/') or path == freeze.SEAL_NAME
        for path in changed)


def origin(changed: Sequence[str],
           diff: Sequence[str],
           staged: bool = False) -> str:
    """Says where a difference comes from that is only reported.

    Args:
        changed: The paths that the pull request changes, none of them under
            results/ and not sealed.lock.
        diff: The diff from the index to what the ledger generates.
        staged: Whether it is the pull request of a paper (``stages``),
            where a commit of the regenerated index needs a stage.

    Returns:
        One or two sentences. A row of the models can be the pull request's
        own if it changes the domain pack, and any row if it changes
        ``FROZEN`` or ``frozen.lock``, which decide the review levels.
        Everything else comes from its base.
    """
    models = {match[1] for line in diff if (match := _MODEL_ROW.match(line))}
    packs = {
        name: f'{paths.DOMAINS_DIR}/{name}/' for name in models if any(
            path.startswith(f'{paths.DOMAINS_DIR}/{name}/') for path in changed)
    }
    locks = {freeze.LIST_NAME, freeze.LOCK_NAME}.intersection(changed)
    if any(_RESULT_ROW.match(line) for line in diff):
        why = ', probably a claim waiting for seal-claim'
    elif models - set(packs):
        why = ', where a row of the models changed'
    else:
        why = ''
    regenerate = f'regenerate the index with `{REGENERATE}`, ' + (
        f'on {_STAGE}, or after the merge'
        if staged else 'here or after the merge')
    if locks:
        return (f'It changes {", ".join(sorted(locks))}, which decides the '
                f'review levels, so the difference can be its own: {regenerate}'
                '. What it does not cause comes from its base.')
    if not packs:
        return f'The difference comes from its base{why}.'
    own = (f'It changes {", ".join(sorted(packs.values()))}, which decides the '
           f'row of {", ".join(sorted(packs))} among the models, so that row '
           f'can be its own: {regenerate}.')
    return f'{own} The other rows come from its base{why}.' if why else own


def check(root: pathlib.Path,
          base: str,
          head: str,
          strict: bool = False,
          staged: bool = False) -> Report:
    """Checks the index of a pull request.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        strict: Whether the pull request gets the strict rules.
        staged: Whether it is the pull request of a paper (``stages``),
            where a commit of the regenerated index needs a stage.

    Returns:
        The problems, which make the check fail, notes for the reader, and
        the diff from the index to what the ledger generates.
    """
    report = Report()
    changed = git.changed_between(root, base, head)
    if strict and ledger.INDEX_PATH in changed:
        report.problems.append(
            'under the strict rules a pull request may not change '
            f'{ledger.INDEX_PATH}: it is generated, and the owner regenerates '
            'it after the merge. Undo the change: the file must stay as it is '
            f'at {base[:12]}')
    report.diff = ledger.index_diff(root)
    stale = f'{ledger.INDEX_PATH} differs from what the ledger generates.'
    if not report.diff:
        report.notes.append(f'{ledger.INDEX_PATH} matches the ledger.')
    elif strict:
        report.notes.append(
            f'{stale} Only reported under the strict rules: leave the file '
            'alone, seal-claim regenerates it after the merge.')
    elif not changes_inputs(changed):
        report.notes.append(
            f'{stale} Only reported: this pull request changes nothing under '
            f'{paths.RESULTS_DIR}/ and not {freeze.SEAL_NAME}. '
            f'{origin(changed, report.diff, staged)}')
    else:
        how = f'on {_STAGE}' if staged else 'and commit it'
        report.problems.append(
            f'{stale} Regenerate it with `{REGENERATE}` {how}.')
    return report


def render(report: Report, rules: maintainers.Rules) -> str:
    """Returns the text of a report."""
    lines = [f'Results index of a pull request under {rules}.']
    lines.extend(f'note: {note}' for note in report.notes)
    lines.extend(f'FAIL: {problem}' for problem in report.problems)
    if report.diff:
        lines.append(f'Diff from {ledger.INDEX_PATH} to the generated index:')
        lines.extend(f'    {line}' for line in report.diff[:MAX_DIFF_LINES])
        if len(report.diff) > MAX_DIFF_LINES:
            lines.append(
                f'    ... {len(report.diff) - MAX_DIFF_LINES} more line(s)')
    lines.append(f'{len(report.problems)} problem(s)' if report.
                 problems else 'results index OK')
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.results_index')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', help='Markdown file to append a report to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        report = check(root, args.base, args.head, rules.strict,
                       stages.is_staged(rules))
        for segment in stages.split(root, args.base, args.head, rules):
            if (segment.kind and segment.rules.strict and
                    ledger.INDEX_PATH in git.changed_between(
                        root, segment.base, segment.head)):
                report.problems.append(
                    f'under the strict rules {segment.label} may not change '
                    f'{ledger.INDEX_PATH}: it is generated. In the pull '
                    'request of a paper a seal regenerates it, or '
                    f'{_STAGE}')
    except (git.GitError, OSError, ValueError) as error:
        print(f'error: {error}')
        return 2
    text = render(report, rules)
    print(text, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Results index\n\n```\n' + text + '```\n')
    return 1 if report.problems else 0


if __name__ == '__main__':
    sys.exit(main())
