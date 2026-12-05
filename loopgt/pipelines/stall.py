"""Stall reports: what the reviews of a unit asked for, round by round.

A unit that a pipeline cannot get approved within its round limit has
stalled. ``auto-setup`` stops after ``--max-rounds`` Setup reviews, and a
claim is dropped after its fifth review round. To show why, this module
reads the review files of every round and tabulates their required changes
by kind. It contains no LLM: it parses the reviews' own markup.

Kinds
=====

Both reviewer roles (``agents/roles/setup_reviewer.md`` and
``agents/roles/reviewer.md``) number their required changes and start each
one with its kind in brackets, then a title that ends with a full stop::

    ## Required changes

    1.  [fixture] Add a forged fixture with a repeated facility. ...
        Done when: ...

The kinds are ``KINDS``. An item without a tag, or with another word in
the brackets, counts as ``untagged``. The kind ``calibration`` is a change
of a challenge's calibration alone, its ``calibration.json`` and the
statements of ``Calibration.lean``: the only kind that the calibration of a
sealed challenge sends back to the Modeler (``challenge``).

Recurrence
==========

An item *recurs* when a later round asks for it again. Reviews are written
by independent runs, so the same request is rarely worded the same way.
Two items are taken to be the same request when they have the same kind and
their titles share most of their words: the Jaccard index of their sets of
content words is at least ``SIMILARITY``. This is a heuristic, so the
report lists each recurrence with its titles for a human to judge.
"""

from collections.abc import Sequence
import dataclasses
import re

CALIBRATION = 'calibration'
KINDS = ('setup', 'statement', 'checker', 'fixture', 'wording', 'proof',
         CALIBRATION)
UNTAGGED = 'untagged'
SIMILARITY = 0.6

_HEADING = re.compile(r'(#+\s*|\*\*)?required changes\b', re.IGNORECASE)
_SECTION_END = re.compile(r'#+\s|\*\*[^*]+\*\*:?$|(SIGNIFICANCE|VERDICT):')
_ITEM = re.compile(r'(\d+)[.)]\s+(.*)')
_TAG = re.compile(r'\[([A-Za-z]+)\]\s*(.*)')
_BOLD_TITLE = re.compile(r'\*\*(.+?)\*\*')
_SENTENCE_END = re.compile(r'[.:](\s|$)')
_WORD = re.compile(r'[a-z0-9_]+')
_STOP_WORDS = frozenset(
    'a an and are as at be by for from has have in is it its of on or that '
    'the this to with'.split())
_TITLE_LENGTH = 120
_VERDICT_PREFIX = 'VERDICT:'


@dataclasses.dataclass(frozen=True)
class Change:
    """One required change of a review.

    Attributes:
        kind: One of ``KINDS``, or ``untagged``.
        title: The first sentence of the item, or its bold title.
        text: The whole item, without its tag, on one line. Two changes
            are equal if their kinds and titles are.
    """
    kind: str
    title: str
    text: str = dataclasses.field(default='', compare=False)


@dataclasses.dataclass(frozen=True)
class Round:
    """The review of one round.

    Attributes:
        source: Where the review was read: a run id or a commit.
        verdict: The review's verdict, or None if there is no review.
        changes: Its required changes, in order.
    """
    source: str
    verdict: str | None
    changes: tuple[Change, ...]


# The review rounds of one unit, oldest first.
Rounds = tuple[Round, ...]


@dataclasses.dataclass(frozen=True)
class Recurrence:
    """A required change that more than one round asked for.

    Attributes:
        kind: The kind of the change.
        rounds: The rounds that asked for it, numbered from 1.
        titles: Its title in each of those rounds.
    """
    kind: str
    rounds: tuple[int, ...]
    titles: tuple[str, ...]


def _section(text: str) -> list[str]:
    """Returns the lines of the section "Required changes", or []."""
    lines = text.splitlines()
    for start, line in enumerate(lines):
        if _HEADING.match(line.strip()):
            break
    else:
        return []
    section = []
    for line in lines[start + 1:]:
        if _SECTION_END.match(line.strip()):
            break
        section.append(line)
    return section


def _title(text: str) -> str:
    """Returns the bold title of an item, or else its first sentence."""
    bold = _BOLD_TITLE.match(text)
    if bold:
        title = bold.group(1)
    else:
        end = _SENTENCE_END.search(text)
        title = text[:end.start()] if end else text
    title = title.strip().rstrip('.:')
    if len(title) > _TITLE_LENGTH:
        title = title[:_TITLE_LENGTH - 3].rstrip() + '...'
    return title


def required_changes(text: str) -> tuple[Change, ...]:
    """Parses the required changes of a review.

    Args:
        text: The review file's content.

    Returns:
        One change per top-level numbered item of the section "Required
        changes". Empty if the section is missing or says "none".
    """
    items: list[list[str]] = []
    for line in _section(text):
        match = _ITEM.match(line)
        if match:
            items.append([match.group(2)])
        elif items and line.strip():
            items[-1].append(line.strip())
    changes = []
    for item in items:
        body = ' '.join(item)
        kind = UNTAGGED
        tag = _TAG.match(body)
        if tag and tag.group(1).lower() in KINDS:
            kind = tag.group(1).lower()
            body = tag.group(2)
        changes.append(Change(kind=kind, title=_title(body), text=body))
    return tuple(changes)


def read_round(source: str, text: str | None) -> Round:
    """Builds a round from a review.

    Args:
        source: Where the review was read.
        text: The review's content, or None if it was not kept.

    Returns:
        The round. Its verdict is the word after ``VERDICT:`` on the last
        non-empty line, or None.
    """
    if text is None:
        return Round(source=source, verdict=None, changes=())
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    verdict = None
    if lines and lines[-1].startswith(_VERDICT_PREFIX):
        verdict = lines[-1][len(_VERDICT_PREFIX):].strip()
    return Round(source=source, verdict=verdict, changes=required_changes(text))


def _words(title: str) -> frozenset[str]:
    return frozenset(_WORD.findall(title.lower())) - _STOP_WORDS


def _similar(first: str, second: str) -> bool:
    words_first, words_second = _words(first), _words(second)
    union = words_first | words_second
    if not union:
        return first == second
    return len(words_first & words_second) / len(union) >= SIMILARITY


def recurrences(rounds: Sequence[Round]) -> list[Recurrence]:
    """Finds the required changes that more than one round asked for.

    Each change is compared with the changes of the same kind in the
    earlier rounds. A change joins the first earlier group it is similar
    to, and a change is counted once per round.

    Args:
        rounds: The rounds, oldest first.

    Returns:
        One entry per request that occurs in at least two rounds, in the
        order of first occurrence.
    """
    groups: list[tuple[str, list[int], list[str]]] = []
    for number, review in enumerate(rounds, start=1):
        for change in review.changes:
            for kind, numbers, titles in groups:
                if (kind == change.kind and numbers[-1] != number and
                        any(_similar(change.title, title) for title in titles)):
                    numbers.append(number)
                    titles.append(change.title)
                    break
            else:
                groups.append((change.kind, [number], [change.title]))
    return [
        Recurrence(kind=kind, rounds=tuple(numbers), titles=tuple(titles))
        for kind, numbers, titles in groups
        if len(numbers) > 1
    ]


def render(unit: str, rounds: Sequence[Round]) -> str:
    """Renders the stall report: a table of changes per round, by kind.

    Args:
        unit: The unit that stalled, ``<domain>``, ``<domain>:<claim>`` or
            ``<domain>@<question>``.
        rounds: Its review rounds, oldest first.

    Returns:
        The report, ending with a newline.
    """
    if not rounds:
        return f'{unit}: no review was kept, so there is no stall report.\n'
    kinds = [
        kind for kind in KINDS + (UNTAGGED,)
        if any(change.kind == kind
               for review in rounds
               for change in review.changes)
    ]
    header = ['round', 'review', 'verdict'] + kinds + ['total']
    header_range = range(len(header))
    rows = [header]
    for number, review in enumerate(rounds, start=1):
        counts = [
            sum(1
                for change in review.changes
                if change.kind == kind)
            for kind in kinds
        ]
        rows.append([str(number), review.source, review.verdict or '-'] +
                    [str(count) for count in counts] +
                    [str(len(review.changes))])
    widths = [max(len(row[column]) for row in rows) for column in header_range]
    lines = [f'Required changes of {unit} per review round, by kind:', ''] + [
        '  '.join(cell.ljust(width)
                  for cell, width in zip(row, widths)).rstrip()
        for row in rows
    ]
    found = recurrences(rounds)
    lines.append('')
    if not found:
        lines.append('No required change recurred.')
    else:
        lines.append(f'{len(found)} required change(s) recurred:')
        for recurrence in found:
            rounds_text = ', '.join(str(number) for number in recurrence.rounds)
            lines.append(f'*   [{recurrence.kind}] rounds {rounds_text}: ' +
                         ' / '.join(
                             f'"{title}"' for title in recurrence.titles))
    return '\n'.join(lines) + '\n'
