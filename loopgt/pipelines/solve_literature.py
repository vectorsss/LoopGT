"""A literature search when the attempts on a challenge stall: one run that
looks for what the Solvers did not know.

It is an action of the rounds on a challenge (``solve``, "Steps"), and the
first one that no fixed order ever started: whoever decides the next step
may choose it where it is on the menu. One Reviewer, whose role is the
independent literature search, follows
``agents/prompts/solve_literature.md``: it reads the digest of the task,
forms its own queries, and writes what it found.

When
====

A search helps where the attempts stopped getting anywhere. It is on the
menu if the last round verified nothing, and no search has run since the
last attempt that was verified (``wanted``): at most one search until
something new holds.

What it writes
==============

``literature.json`` (``NAME``) in its run's directory, and nothing else::

    {"conclusion": "technique",
     "summary": "...",
     "findings": [{"source": {...}, "says": "...", "use": "..."}]}

``conclusion`` is one of four (``CONCLUSIONS``): nothing new was found; a
technique was found that the Solvers can use; a source proves a bound
better than the baseline of the challenge; a source answers the question.
Each finding names its source as a source record
(``docs/source_records.md``), says what the source states, and what use
it is to a Solver. The form is checked (``parse``), and nothing of the
content: nobody read the sources again.

What follows
============

The findings go into every later brief of the challenge and into the
digest, marked as found by a search and checked by nobody
(``finding_lines``). On the last two conclusions the task stops, and an
entry for the owner goes into the inbox (``inbox``): if the baseline is
beaten in print or the question is answered, further rounds prove what is
known, and whether the source says what the search read into it is a
person's to judge.

The run works in a fresh work tree of the base, which goes when it ends. A
search that does not start or fails, or whose file does not pass the
check, is logged, and the task goes on without findings.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import json
import pathlib

from loopgt.core import challenges
from loopgt.core import paths
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import sources

PROMPT = 'agents/prompts/solve_literature.md'
# What the search writes in its run's directory.
NAME = 'literature.json'
# The Reviewer searches: its role is the independent literature search.
ROLE = 'reviewer'
NOTHING_NEW = 'nothing_new'
TECHNIQUE = 'technique'
BASELINE_IMPROVED = 'baseline_improved'
ANSWERED = 'answered'
CONCLUSIONS = (NOTHING_NEW, TECHNIQUE, BASELINE_IMPROVED, ANSWERED)
# The conclusions that stop the task for a person to read.
STOPPING = (BASELINE_IMPROVED, ANSWERED)
MOST_FINDINGS = 8
_LONGEST_SUMMARY = 1200
_LONGEST_TEXT = 800
_VERIFIED = 'verified'


@dataclasses.dataclass(frozen=True)
class Found:
    """What a search wrote.

    Attributes:
        conclusion: One of ``CONCLUSIONS``.
        summary: What the search found, in a few sentences.
        findings: Each finding: its ``source``, a source record, what the
            source ``says`` and what ``use`` it is.
    """
    conclusion: str
    summary: str
    findings: tuple[dict, ...] = ()


def wanted(attempts: Sequence[Mapping], searches: Sequence[Mapping]) -> bool:
    """Whether a search is allowed now (module docstring, "When").

    Args:
        attempts: The attempts on the challenge so far.
        searches: The searches on it so far: each one's ``attempts``, how
            many attempts there were when it ran.
    """
    if not attempts:
        return False
    # The rounds are counted from 1 on each base, so the last round is
    # that of the base of the last attempt.
    base = attempts[-1].get('base')
    own = [(place, attempt)
           for place, attempt in enumerate(attempts, 1)
           if attempt.get('base') == base]
    last = max(int(attempt.get('round') or 0) for _, attempt in own)
    stalled = not any(
        attempt.get('outcome') == _VERIFIED
        for _, attempt in own
        if int(attempt.get('round') or 0) == last)
    held = max((
        place for place, attempt in own if attempt.get('outcome') == _VERIFIED),
               default=0)
    return stalled and not any(
        int(search.get('attempts') or 0) >= held for search in searches)


def task(challenge: challenges.Challenge, digest: str) -> str:
    """Returns the task of a search.

    Args:
        challenge: The challenge.
        digest: The digest of the task (``solve_digest``).
    """
    lines = [
        f'Search the literature for the challenge `{challenge.unit}`, whose '
        'Solvers have stopped getting anywhere.', '',
        f'This run searches: follow `{PROMPT}` in place of the procedure of '
        'your role file. There is no claim to review. Write no review, '
        'prove nothing, start no other agent and change no file of this '
        'work tree.', '',
        digest.strip(), '', f'Write what you found to {NAME} in your run '
        'directory (`LOOPGT_RUN_DIR`).'
    ]
    return '\n'.join(lines) + '\n'


def _text(value: object, longest: int) -> str | None:
    """A non-empty text of at most ``longest`` characters, on one line,
    or None. What a search wrote goes into briefs and digests, where a
    line break of its own could pass for a heading of theirs."""
    if not isinstance(value, str) or not value.strip():
        return None
    line = ' '.join(value.split())
    return line if len(line) <= longest else None


def parse(found: object) -> tuple[Found | None, list[str]]:
    """Reads what a search wrote and checks its form (module docstring,
    "What it writes").

    Args:
        found: What ``literature.json`` holds.

    Returns:
        What was found, None with a violation, and one message per
        violation: no object, a conclusion that is not one of the four, no
        summary, findings that are no list or more than ``MOST_FINDINGS``,
        a finding without a source record of the right form or without
        its two texts, or a conclusion other than ``nothing_new`` with no
        finding.
    """
    if not isinstance(found, dict):
        return None, ['what the search wrote is no object']
    wrong = []
    conclusion = found.get('conclusion')
    if conclusion not in CONCLUSIONS:
        wrong.append('"conclusion" is none of ' + ', '.join(CONCLUSIONS))
    summary = _text(found.get('summary'), _LONGEST_SUMMARY)
    if summary is None:
        wrong.append(f'it has no "summary" of at most {_LONGEST_SUMMARY} '
                     'characters')
    raw = found.get('findings', [])
    if not isinstance(raw, list) or len(raw) > MOST_FINDINGS:
        return None, [
            *wrong, f'"findings" is no list of at most {MOST_FINDINGS}'
        ]
    findings = []
    for number, entry in enumerate(raw, 1):
        entry = entry if isinstance(entry, dict) else {}
        source = entry.get('source')
        says = _text(entry.get('says'), _LONGEST_TEXT)
        use = _text(entry.get('use'), _LONGEST_TEXT)
        if not isinstance(source, dict):
            wrong.append(f'finding {number} names no "source"')
            continue
        wrong += [
            f'finding {number}: {problem}'
            for problem in sources.problems([source], False, False)
        ]
        if says is None or use is None:
            wrong.append(f'finding {number} lacks "says" or "use", each a '
                         f'text of at most {_LONGEST_TEXT} characters')
            continue
        findings.append({'source': source, 'says': says, 'use': use})
    if conclusion in CONCLUSIONS and conclusion != NOTHING_NEW and not raw:
        wrong.append(f'the conclusion "{conclusion}" has no finding')
    if wrong:
        return None, wrong
    return Found(conclusion, summary, tuple(findings)), []


def read(root: pathlib.Path, run_id: str) -> object:
    """Returns what a search's run wrote, or None."""
    try:
        return json.loads(
            (root / paths.RUNS_DIR / run_id / NAME).read_text(encoding='utf-8'))
    except (OSError, ValueError, RecursionError):
        return None


def make(context: pipeline.Context, repository: delivery.Repository,
         challenge: challenges.Challenge, base: str,
         text: str) -> tuple[str | None, Found | None]:
    """Runs a search and reads what it found.

    Args:
        context: The pipeline's context.
        repository: The repository.
        challenge: The challenge.
        base: The commit of the task: the run reads a work tree of it.
        text: The task of the search (``task``).

    Returns:
        The run, None if it did not start, and what it found, None if the
        run failed or its file does not pass the check.
    """
    root = context.root
    try:
        with seal_solutions.fresh_tree(root, repository, base) as tree:
            record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                       ROLE, text)
            pipeline.keep_runs(tree, root, record.run_id)
    except pipeline.NOT_RUN as error:
        context.log(f'{challenge.unit}: no literature search, since the '
                    f'Reviewer did not run: {error}')
        return None, None
    if not record.ok:
        context.log(f'{challenge.unit}: the literature search of run '
                    f'{record.run_id} ended with status "{record.status}"')
        return record.run_id, None
    found, wrong = parse(read(root, record.run_id))
    if wrong:
        context.log(f'{challenge.unit}: what the search of run '
                    f'{record.run_id} wrote is not used: ' + '; '.join(wrong))
    return record.run_id, found


def _cited(source: Mapping) -> str:
    """A source as a line cites it: its authors, its year and its title."""
    authors = source.get('authors')
    names = ', '.join(
        str(author) for author in authors) if isinstance(authors, list) else ''
    year = f' ({source["year"]})' if source.get('year') else ''
    return f'{names}{year}, "{source.get("title")}"'.lstrip(', ')


def finding_lines(searches: Sequence[Mapping]) -> list[str]:
    """What briefs and the digest say of the searches of a challenge: one
    line for each finding, with its source and the run that found it."""
    lines = []
    for search in searches:
        for finding in search.get('findings') or ():
            lines.append(
                f'*   {_cited(finding.get("source") or {})}: '
                f'{finding.get("says")} Use: {finding.get("use")} (search of '
                f'run `{search.get("run_id")}`)')
    return lines
