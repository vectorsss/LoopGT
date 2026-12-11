"""Source records: every result and every model lists what it cites.

``loopgt.records.sources`` defines the records, one file per unit:
``results/<id>/sources.json`` and ``domains/<d>/sources.json``. The ledger
(``status``) checks the records of a pull request's files, and that every
entry of ``unverified_sources`` matches a record, and the form of a result's
``title`` in ``result.json``. This check adds what depends on the base of the
pull request. For every author:

1.  A result or a model that the pull request adds has its file, except a
    solution, whose challenge cites the baseline (``solution_rules``). A
    file that the base has is not removed as long as its unit stays.
2.  The records that the pull request adds or changes are well formed. They
    are complete, unless their unit was already protected, that is sealed or
    frozen, at the base: there a field that nobody could confirm may be empty,
    and the check lists it.
3.  The records of a unit that was already protected at the base only grow
    (``sources.only_adds``), and only in a pull request under the owner's
    rules (``maintainers``). The optional fields of a use, ``improved_to`` and
    ``answered``, count as empty fields while they are not there. They need no
    new review there, and the pull request changes nothing else about such a
    result except for rule 4: ``sealed_result`` says so, for ``review_gate``,
    which checks the results.
4.  The title of a result that was already protected at the base counts as a
    field that may be empty: a pull request under the owner's rules may fill
    it in, without a new review, and nobody changes or removes it afterwards.
5.  No PDF of a source enters the repository: no added or changed file is a
    PDF by its name or its first bytes. One file is the exception, under the
    owner's rules: ``loopgt_research_papers/<paper>/paper.pdf``, the PDF of a
    paper that the project wrote (``loopgt.records.writeups``), which the
    ledger holds to the hash in the paper's README. An agent commits no PDF.

Usage::

    python -m ci.gate.source_records --root <pull request tree> --base B \\
      --head H [--branch x] [--author login] [--summary file]
"""

import argparse
from collections.abc import Iterable, Sequence
import dataclasses
import json
import pathlib
import sys
from typing import Any

from loopgt.core import domains
from loopgt.core import paths
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.records import unit_runs
from loopgt.records import writeups
from ci.gate import lock_rules
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import solution_rules
from ci.gate import stages
from ci import git

_PDF_SUFFIX = '.pdf'
_PDF_MAGIC = b'%PDF-'
# Readers look for the magic bytes near the start, not only at it.
_PDF_HEAD = 1024


@dataclasses.dataclass
class Report:
    """What the check found."""
    problems: list[str] = dataclasses.field(default_factory=list)
    notes: list[str] = dataclasses.field(default_factory=list)


@dataclasses.dataclass(frozen=True)
class Unit:
    """A result or a model.

    Attributes:
        name: The result's id or the model's domain.
        is_result: Whether it is a result.
    """
    name: str
    is_result: bool

    @property
    def directory(self) -> str:
        """The unit's directory, from the repository root."""
        parent = paths.RESULTS_DIR if self.is_result else paths.DOMAINS_DIR
        return f'{parent}/{self.name}'

    @property
    def file(self) -> str:
        """The path of the unit's records."""
        return f'{self.directory}/{sources.FILE_NAME}'

    @property
    def record(self) -> str:
        """The path of a result's record, which holds its title."""
        return f'{self.directory}/{ledger.RECORD_NAME}'

    def __str__(self) -> str:
        return f'the {"result" if self.is_result else "model"} {self.name}'


def units_at(root: pathlib.Path, revision: str) -> dict[Unit, set[str]]:
    """Returns the results and models at a revision, with their files.

    A result is a directory in ``results/`` that holds more than its records.
    A model is a domain pack with a manifest.

    Args:
        root: Any directory inside the repository.
        revision: The revision.
    """
    files: dict[Unit, set[str]] = {}
    for parent, is_result in ((paths.RESULTS_DIR, True), (paths.DOMAINS_DIR,
                                                          False)):
        for path in git.files_at(root, revision, parent):
            parts = path.split('/')
            if len(parts) >= 3:
                files.setdefault(Unit(parts[1], is_result), set()).add(path)
    return {
        unit: found
        for unit, found in files.items()
        if (found - {unit.file} if unit.
            is_result else f'{unit.directory}/{domains.MANIFEST_NAME}' in found)
    }


def _manifests(root: pathlib.Path, revision: str, unit: Unit) -> list[str]:
    """Returns the file that stands for a unit: its manifest or its claim."""
    if not unit.is_result:
        return [f'{unit.directory}/{domains.MANIFEST_NAME}']
    return [
        path for path in git.files_at(root, revision, paths.DOMAINS_DIR)
        if path.count('/') == 3 and
        path.endswith(f'/{domains.CLAIMS_DIR}/{unit.name}.json')
    ]


def is_protected_at(root: pathlib.Path, revision: str, unit: Unit) -> bool:
    """Returns whether a unit is sealed or frozen at a revision."""
    return any(
        protected.protected_at(root, revision, path)
        for path in _manifests(root, revision, unit))


def _text(root: pathlib.Path, revision: str, path: str) -> str | None:
    content = git.show(root, revision, path)
    return None if content is None else content.decode('utf-8', 'replace')


def _only_adds(root: pathlib.Path, base: str, head: str, path: str) -> bool:
    """Whether the records of a file only grow between two revisions."""
    after = _text(root, head, path)
    if after is None:
        return False
    before = _text(root, base, path)
    try:
        return sources.only_adds(
            [] if before is None else sources.parse(before),
            sources.parse(after))
    except sources.SourcesError:
        return False


def _protected_problems(root: pathlib.Path, base: str, head: str, unit: Unit,
                        strict: bool) -> list[str]:
    """Checks changed records of a unit that was protected at the base."""
    found = []
    if strict:
        found.append(
            f'{unit.file}: {unit} is already sealed or frozen, so only a '
            'maintainer\'s pull request may add source records to it')
    if not _only_adds(root, base, head, unit.file):
        found.append(
            f'{unit.file}: {unit} is already sealed or frozen, so its records '
            'may only grow: every earlier record stays, in its place, with '
            'every field that was not empty as it was')
    return found


def _result_record(root: pathlib.Path, revision: str,
                   unit: Unit) -> dict[str, Any] | None:
    """Reads a result's record at a revision, or returns None."""
    try:
        record = json.loads(_text(root, revision, unit.record) or '')
    except (ValueError, RecursionError):
        return None  # Absent, or reported by `status`.
    return record if isinstance(record, dict) else None


def _fills_title(root: pathlib.Path, base: str, head: str, unit: Unit) -> bool:
    """Whether a result's record changes only by the title it lacked."""
    before = _result_record(root, base, unit)
    after = _result_record(root, head, unit)
    if before is None or after is None:
        return False
    titles = [record.pop(ledger.TITLE, None) for record in (before, after)]
    return titles[0] is None and titles[1] is not None and before == after


@dataclasses.dataclass(frozen=True)
class Additions:
    """What a pull request adds to a result that was protected at the base.

    Attributes:
        paths: The files that it only adds to, which need no new review.
        problems: One message per problem, if it changes anything else about
            the result.
    """
    paths: frozenset[str]
    problems: tuple[str, ...] = ()


def sealed_result(root: pathlib.Path, base: str, head: str, result_id: str,
                  own_changes: Iterable[str]) -> Additions | None:
    """Says whether a pull request fills in fields of a protected result.

    Args:
        root: Any directory inside the repository.
        base: The revision the pull request started from.
        head: The pull request's head commit.
        result_id: The result.
        own_changes: The paths of the result that the pull request changes.

    Returns:
        None if the result was not protected at the base, or if the pull
        request changes neither its records nor, of all its files, only its
        record by a title that it lacked: then the usual rules hold. Otherwise
        what it adds.
    """
    unit = Unit(result_id, True)
    changed = set(own_changes)
    if not changed or not is_protected_at(root, base, unit):
        return None
    added = changed & {unit.file}
    if unit.record in changed and _fills_title(root, base, head, unit):
        added.add(unit.record)
    # The record of runs has rules of its own (ci/gate/run_records.py).
    other = sorted(changed - added -
                   {f'{unit.directory}/{unit_runs.FILE_NAME}'})
    if unit.file not in changed and (other or not added):
        return None
    if not other:
        return Additions(frozenset(added))
    return Additions(
        frozenset(added),
        (f'{result_id}: a pull request that changes the source records of a '
         'sealed or frozen result may change nothing else about it, except '
         'that it may fill in its title, but this one changes '
         f'{", ".join(other)}',))


def _check_title(root: pathlib.Path, base: str, head: str, unit: Unit,
                 strict: bool, report: Report) -> None:
    """Checks the title of a result that was protected at the base."""
    before, after = ((_result_record(root, revision, unit) or
                      {}).get(ledger.TITLE) for revision in (base, head))
    if before == after or not is_protected_at(root, base, unit):
        return
    if before is not None:
        report.problems.append(
            f'{unit.record}: {unit} is already sealed or frozen, so its title '
            'may be filled in, but not changed or removed')
    elif strict:
        report.problems.append(
            f'{unit.record}: {unit} is already sealed or frozen, so only a '
            'maintainer\'s pull request may give it a title')
    else:
        report.notes.append(
            f'{unit} was sealed or frozen before, so its title is added '
            'without a new review.')


def _check_records(root: pathlib.Path, base: str, head: str, unit: Unit,
                   strict: bool, report: Report) -> None:
    """Checks the records that a pull request adds or changes."""
    text = _text(root, head, unit.file)
    if text is None:
        return  # Reported as removed.
    fixed = is_protected_at(root, base, unit)
    found = [
        f'{unit.file}: {problem}' for problem in sources.file_problems(
            text, unit.is_result, complete=not fixed)
    ]
    if fixed:
        found += _protected_problems(root, base, head, unit, strict)
    report.problems.extend(found)
    if found or not fixed:
        return
    report.notes.append(
        f'{unit} was sealed or frozen before, so its records are added '
        'without a new review.')
    for record in sources.parse(text):
        empty = sources.empty_fields(record)
        if empty:
            report.notes.append(
                f'{unit.file}: {sources.label(record)} leaves empty: '
                f'{", ".join(empty)}')


def is_paper_pdf(path: str) -> bool:
    """Whether a path is the PDF of a paper that the project wrote:
    ``loopgt_research_papers/<paper>/paper.pdf`` and no other."""
    parts = path.split('/')
    return (len(parts) == 3 and parts[0] == writeups.DIR and
            writeups.name_problem(parts[1]) is None and
            parts[2] == writeups.PDF_NAME)


def _check_pdfs(root: pathlib.Path, head: str, changed: Sequence[str],
                strict: bool, report: Report) -> None:
    """No PDF enters the repository but that of a paper that the project
    wrote, under the owner's rules."""
    for path in changed:
        content = git.show(root, head, path)
        if content is None:
            continue
        if not (path.lower().endswith(_PDF_SUFFIX) or
                _PDF_MAGIC in content[:_PDF_HEAD]):
            continue
        if not is_paper_pdf(path):
            report.problems.append(
                f'{path}: no PDF enters the repository. Link to the text in '
                f'the source record instead ({sources.FILE_NAME})')
        elif strict:
            report.problems.append(
                f'{path}: an agent commits no PDF. The PDF of a paper is '
                'built and committed by the operator (`python -m loopgt '
                'auto-writeup`, `build-writeup`)')
        else:
            report.notes.append(
                f'{path} is the PDF of a paper that the project wrote. The '
                'ledger holds it to the hash in the README beside it; '
                'nothing here builds it from its source.')


def check(root: pathlib.Path,
          base: str,
          head: str,
          strict: bool = False) -> Report:
    """Checks the source records of a pull request.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        strict: Whether the pull request gets the strict rules.

    Returns:
        The problems, which make the check fail, and notes for the reader.
    """
    report = Report()
    changed = git.changed_between(root, base, head)
    before, after = units_at(root, base), units_at(root, head)
    for unit, files in sorted(after.items(), key=lambda item: item[0].file):
        if unit.file in files:
            if unit.file in changed:
                _check_records(root, base, head, unit, strict, report)
        elif unit not in before:
            if not (unit.is_result and
                    solution_rules.solution_at(root, head, unit.name)):
                report.problems.append(
                    f'{unit.file} is missing: {unit} is new, so it lists its '
                    'sources (docs/source_records.md)')
        elif unit.file in before[unit]:
            report.problems.append(f'{unit.file} is removed, but {unit} stays')
        if unit.is_result and unit.record in changed:
            _check_title(root, base, head, unit, strict, report)
    _check_pdfs(root, head, changed, strict, report)
    if not report.problems and not report.notes:
        report.notes.append('Every changed source record is complete.' if any(
            unit.file in changed for unit in after
        ) else 'This pull request changes no source record.')
    return report


def render(report: Report, rules: maintainers.Rules) -> str:
    """Returns the text of a report."""
    lines = [f'Source records of a pull request under {rules}.']
    lines.extend(f'note: {note}' for note in report.notes)
    lines.extend(f'FAIL: {problem}' for problem in report.problems)
    lines.append(f'{len(report.problems)} problem(s)' if report.
                 problems else 'source records OK')
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.source_records')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', help='Markdown file to append a report to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    text, failed = '', False
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        for segment in stages.split(root, args.base, args.head, rules):
            report = check(root, segment.base, segment.head,
                           segment.rules.strict)
            text += segment.heading + render(report, segment.rules)
            failed = failed or bool(report.problems)
    except (git.GitError, lock_rules.LockError,
            maintainers.MaintainersError) as error:
        print(f'error: {error}')
        return 2
    print(text, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Source records\n\n```\n' + text + '```\n')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
