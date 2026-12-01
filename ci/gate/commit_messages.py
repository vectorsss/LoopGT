"""Commit messages: the form ``AGENTS.md`` requires of agent commits.

A commit message is a subject of at most ``MAX_SUBJECT`` characters, then,
after a blank line, a body of at most ``MAX_SENTENCES`` sentences. The gate
checks every commit of a pull request; in the pull request of a paper, every
commit of its stages, and not the merge commits that name them, which are
the owner's (``stages``). A message is read as UTF-8, with bytes that are
not replaced (``ci.git.message``). Of this form it fails a commit under the
strict rules (``maintainers``) only for a longer subject (``failures``). The
rest it reports, never failing on it (``remarks``): a second line that is
not blank, and a body of more sentences, because the sentence count is a
heuristic. A pull request under the owner's rules is only reported on.

Under the strict rules a commit also fails if its message has a
``LoopGT-Stage`` line: only the owner writes one, on the branch of a paper
(``stages``). The pull request of a paper is checked stage by stage, each
with its own rules.

How the rules are read:

*   The subject is the first line. A body, if there is one, starts after a
    blank second line.
*   A sentence ends at ``.``, ``!`` or ``?``, possibly followed by closing
    quotes, brackets or backticks, where whitespace and then anything but a
    lower-case letter follows, or the message ends. A dot after a single
    capital letter (an initial) or after one of ``ABBREVIATIONS`` ends no
    sentence, and neither does a dot inside a word or number, such as
    ``Proofs.lean`` or ``1.43``. Text after the last end counts as one more
    sentence.
*   Trailers do not count as sentences. A trailer is a line ``Key: value``
    in the last paragraph of a message with a body, whose key contains a
    hyphen (``Signed-off-by``, ``Reviewed-by``, co-author lines) or is one
    of ``TRAILER_KEYS``. These are the lines that git and GitHub read as
    trailers.

Usage::

    python -m ci.gate.commit_messages --root <pull request tree> --base B \\
      --head H [--branch x] [--author login]
"""

import argparse
from collections.abc import Sequence
import pathlib
import re
import sys
from typing import NamedTuple

from ci.gate import maintainers
from ci.gate import stages
from ci import git

MAX_SUBJECT = 72
MAX_SENTENCES = 2
ABBREVIATIONS = ('e.g.', 'i.e.', 'cf.', 'al.', 'vs.', 'resp.', 'Fig.', 'Eq.',
                 'Thm.', 'Prop.', 'Lem.', 'Cor.', 'Def.', 'Sec.', 'Ch.', 'No.',
                 'Vol.', 'pp.')
TRAILER_KEYS = frozenset({'bug', 'cc', 'closes', 'fixes', 'refs', 'resolves'})

_CLOSING = '\'")]`*_'
_SENTENCE_END = re.compile(rf'[.!?][{re.escape(_CLOSING)}]*'
                           r'(?=\s+[^a-z\s]|\s*$)')
# The last word of a text, if it is an initial or ends in an abbreviation.
_NO_SENTENCE_END = re.compile(
    r'(?:^|\s)(?:[(\[]?[A-Z]\.|\S*?(?<![A-Za-z])(?:' +
    '|'.join(re.escape(abbreviation) for abbreviation in ABBREVIATIONS) +
    r'))$')
_TRAILER = re.compile(r'([A-Za-z][A-Za-z0-9-]*)\s*:\s+\S')
_SHORT_HASH = 12


def _ends_abbreviation(text: str, end: int) -> bool:
    """Whether the dot before ``end`` belongs to an initial or abbreviation."""
    return bool(_NO_SENTENCE_END.search(text[:end].rstrip(_CLOSING)))


def count_sentences(text: str) -> int:
    """Counts the sentences of a body by the rule of the module docstring."""
    text = ' '.join(text.split())
    count = 0
    start = 0
    for match in _SENTENCE_END.finditer(text):
        if _ends_abbreviation(text, match.end()):
            continue
        if text[start:match.end()].strip():
            count += 1
        start = match.end()
    if text[start:].strip():
        count += 1
    return count


def trailers(message: str) -> list[str]:
    """Returns the trailer lines of a message (module docstring)."""
    paragraphs = [
        paragraph for paragraph in re.split(r'\n\s*\n', message.strip())
        if paragraph.strip()
    ]
    if len(paragraphs) < 2:
        return []
    found = []
    for line in paragraphs[-1].splitlines():
        match = _TRAILER.match(line.strip())
        if match and ('-' in match.group(1) or
                      match.group(1).lower() in TRAILER_KEYS):
            found.append(line.strip())
    return found


def failures(message: str) -> list[str]:
    """Lists the problems that fail under the strict rules; may be empty."""
    subject = message.strip('\n').split('\n', 1)[0].strip()
    found = []
    if len(subject) > MAX_SUBJECT:
        found.append(f'the subject has {len(subject)} characters, more than '
                     f'{MAX_SUBJECT}')
    return found


def remarks(message: str) -> list[str]:
    """Lists what the check reports but never fails on; empty if nothing."""
    lines = message.strip('\n').splitlines()
    if not lines or not lines[0].strip():
        return ['the message is empty']
    found = []
    if len(lines) > 1 and lines[1].strip():
        found.append('the subject is not followed by a blank line')
    trailer_lines = trailers(message)
    body = '\n'.join(
        line for line in lines[1:] if line.strip() not in trailer_lines)
    sentences = count_sentences(body)
    if sentences > MAX_SENTENCES:
        found.append(f'the body has {sentences} sentences, more than '
                     f'{MAX_SENTENCES} (a heuristic count)')
    return found


class Findings(NamedTuple):
    """What the check finds in the message of one commit."""

    failures: list[str]
    remarks: list[str]


def check(root: pathlib.Path, base: str, head: str) -> dict[str, Findings]:
    """Checks the message of every commit between two revisions.

    Args:
        root: Any directory inside the repository.
        base: The revision the pull request started from.
        head: The pull request's last commit.

    Returns:
        For each commit whose message has failures or remarks, both, by
        full commit hash, oldest first.
    """
    found = {}
    for commit in git.commits(root, base, head):
        message = git.message(root, commit)
        findings = Findings(failures(message), remarks(message))
        if findings.failures or findings.remarks:
            found[commit] = findings
    return found


def _listing(root: pathlib.Path, found: dict[str, list[str]]) -> list[str]:
    lines = []
    for commit, items in found.items():
        subject = git.subject(root, commit)
        lines.append(f'    {commit[:_SHORT_HASH]} {subject[:60]}')
        lines.extend(f'        {item}' for item in items)
    return lines


def staged(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Lists the commits between two revisions that name a stage.

    Args:
        root: Any directory inside the repository.
        base: The revision the pull request started from.
        head: The pull request's last commit.

    Returns:
        Full commit hashes, oldest first.
    """
    return [
        commit for commit in git.commits(root, base, head)
        if stages.stage_lines(git.message(root, commit))
    ]


def _report(root: pathlib.Path,
            found: dict[str, Findings],
            rules: maintainers.Rules,
            marked: Sequence[str] = (),
            paper: bool = False,
            merge: str = '') -> str:
    """Renders what was found in one segment of a pull request.

    Args:
        root: Any directory inside the repository.
        found: The findings, by commit.
        rules: The segment's rules.
        marked: Its commits that have a stage line.
        paper: Whether it is a segment of a paper's pull request.
        merge: The merge commit on the paper's branch that the segment is
            what brings, if it is no stage (``stages.Segment.commit``).
    """
    failed = {
        commit: findings.failures
        for commit, findings in found.items()
        if findings.failures
    }
    remarked = {
        commit: findings.remarks
        for commit, findings in found.items()
        if findings.remarks
    }
    lines = [f'Commit messages of a pull request under {rules}.']
    if not failed:
        lines.append(f'Every subject has at most {MAX_SUBJECT} characters.')
    else:
        lines.append(('FAIL: t' if rules.strict else 'T') +
                     f'hese have a subject of more than {MAX_SUBJECT} '
                     'characters (AGENTS.md):')
        lines.extend(_listing(root, failed))
        if rules.strict and paper:
            lines.append('Reword them on the branch of the paper with git '
                         'rebase -i --rebase-merges, which keeps its stages, '
                         'then push the branch again.')
        elif rules.strict:
            lines.append('Reword them (git rebase -i on the branch), then '
                         'deliver the branch again.')
    if merge in marked and rules.strict:
        lines.append(
            f'FAIL: the merge commit {merge[:12]} has a {stages.TRAILER} line '
            'but is no stage; Protected files says what is wrong with it.')
    inner = [commit for commit in marked if commit != merge]
    if inner and rules.strict:
        lines.append(f'FAIL: these have a {stages.TRAILER} line, which only '
                     'the owner writes, in the merge commit of a stage '
                     '(AGENTS.md):')
        lines.extend(_listing(root, {commit: [] for commit in inner}))
    if remarked:
        lines.append(f'Reported, never a failure: AGENTS.md also asks for a '
                     f'blank second line and at most {MAX_SENTENCES} sentences '
                     'after it, and sentences are counted by a heuristic:')
        lines.extend(_listing(root, remarked))
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.commit_messages')
    parser.add_argument('--root', default='.', help='repository root')
    parser.add_argument('--base', required=True)
    parser.add_argument('--head', required=True)
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', help='Markdown file to append a report to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    report, failed = '', False
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        for segment in stages.split(root, args.base, args.head, rules):
            found = check(root, segment.base, segment.head)
            marked = staged(root, segment.base, segment.head)
            report += segment.heading + _report(
                root, found, segment.rules, marked, bool(segment.kind),
                segment.commit if segment.kind == stages.UNMARKED else '')
            failed = failed or (segment.rules.strict and (bool(marked) or any(
                findings.failures for findings in found.values())))
    except (git.GitError, maintainers.MaintainersError) as error:
        print(f'error: {error}')
        return 2
    print(report, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Commit messages\n\n```\n' + report + '```\n')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
