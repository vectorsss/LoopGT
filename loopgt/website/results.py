"""The results, as the site shows them.

A result is its record, its source records, its ``summary.md``, its history
and the files that the page links to. The files are those of the sealed
commit, or of the commit that the site is built from if it is not sealed.
"""

import dataclasses
import json
import pathlib
import re

from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import scaffold
from loopgt.records import sources
from loopgt.records import unit_runs
from loopgt.website import gitlog
from loopgt.website import history
from loopgt.website import papers
from loopgt.website import text
from loopgt.website import wording

# The optional key of a record that is the heading (docs/source_records.md).
TITLE = 'title'
_CLAIM = 'claim.md'
_EVIDENCE = 'evidence.md'
_RESPONSE = 'response.md'
_LITERATURE = 'review_literature.md'

_LEAN_END = re.compile(r'^(?:end\b|/-|(?:noncomputable |@|private )*'
                       r'(?:def|theorem|lemma|abbrev|structure|namespace)\b)')


@dataclasses.dataclass(frozen=True)
class File:
    """A file that the page of a result links to.

    Attributes:
        label: What it is.
        path: Its path in the repository.
        commit: The commit it is linked at.
        lines: How many lines it has there; 0 if that says nothing.
    """
    label: str
    path: str
    commit: str
    lines: int


def published_files(root: pathlib.Path,
                    unit_dir: str) -> tuple[tuple[str, tuple[str, ...]], ...]:
    """The published files of a unit's runs (``run_files``), by run."""
    return tuple(
        (run_id, tuple(names))
        for run_id, names in run_files.published(root, unit_dir).items())


@dataclasses.dataclass(frozen=True)
class Result:
    """A result.

    Attributes:
        record: Its record.
        title: Its heading: the title in its record, or its id.
        level: The review level of its specification: of its Setup, its
            claim and everything the claim's statement imports
            (``seal.result_level``), as ``levels`` and the ledger show it.
        sealed: Its seal, if it has one.
        events: Its history, oldest first.
        entries: Its source records.
        summary: Its ``summary.md``.
        statement: The formal statement, from its statement file.
        files: The files of the claim, for the list of files.
        review: The review, if there is one.
        literature: The reviewer's literature search, if there is one.
        files_commit: The commit at which the files are linked.
        runs: The entries of its record of runs (``unit_runs``), as the
            commit that the site is built from has them.
        published: The published files of each run (``run_files``), by
            run.
        stale: Why what its specification rests on is no longer what the
            seals recorded, each reason once (``ledger.result_stale``);
            empty if it is not stale. A stale result counts as a draft in
            ``level``.
        solution: Whether it is a solution of a challenge, whose record of
            runs is what its contributor reports (``solution_records``).
    """
    record: ledger.Result
    title: str
    level: str
    sealed: history.Seal | None
    events: tuple[history.Event, ...]
    entries: tuple[papers.Entry, ...]
    summary: str
    statement: str
    files: tuple[File, ...]
    review: File | None
    literature: File | None
    files_commit: str
    runs: tuple[dict, ...] = ()
    published: tuple[tuple[str, tuple[str, ...]], ...] = ()
    stale: tuple[str, ...] = ()
    solution: bool = False

    @property
    def result_id(self) -> str:
        """Its id."""
        return self.record.result_id

    @property
    def grade(self) -> str | None:
        """The grade of its last review."""
        return self.record.review_significance

    @property
    def is_rejected(self) -> bool:
        """Whether its review rejected it."""
        return self.record.status == 'rejected'

    @property
    def is_proved(self) -> bool:
        """Whether it counts as a result: verified, and not only evidence."""
        return self.record.status in ('verified', 'approved', 'accepted')

    @property
    def rounds(self) -> int:
        """How many review rounds it had."""
        return sum(event.kind == history.REVIEWED for event in self.events)

    @property
    def date(self) -> str:
        """The day it was sealed, or of its last event before that."""
        if self.sealed is not None:
            return self.sealed.at[:10]
        return self.events[-1].at[:10] if self.events else ''


def claim_paths(manifest: domains.Domain, result_id: str) -> list[str]:
    """Returns the paths of a result and of its claim."""
    lean = f'{manifest.lean_dir}/Claims/{scaffold.camel_case(result_id)}'
    return [
        f'{paths.RESULTS_DIR}/{result_id}',
        f'{paths.DOMAINS_DIR}/{manifest.name}/{domains.CLAIMS_DIR}/'
        f'{result_id}.json',
        f'{lean}.lean',
        lean,
    ]


def statement_source(content: str, name: str) -> str:
    """Returns a formal statement from a statement file.

    Args:
        content: The Lean file.
        name: The last name of the statement.

    Returns:
        The right side of its definition, without the common indentation.
        Empty if there is none.
    """
    lines = content.split('\n')
    start = re.compile(rf'(?:noncomputable )?def {re.escape(name)}\b')
    for number, line in enumerate(lines):
        if start.match(line):
            break
    else:
        return ''
    body = [lines[number].partition(':=')[2].strip()]
    for line in lines[number + 1:]:
        if _LEAN_END.match(line):
            break
        body.append(line.rstrip())
    while body and not body[0]:
        body.pop(0)
    while body and not body[-1]:
        body.pop()
    indent = min(
        (len(line) - len(line.lstrip()) for line in body if line.strip()),
        default=0)
    return '\n'.join(line[indent:] for line in body)


class _Files:
    """The files of a result at a commit."""

    def __init__(self, repository: gitlog.Repository, commit: str,
                 root: pathlib.Path, is_sealed: bool):
        self._repository = repository
        self._commit = commit
        self._root = root
        self._is_sealed = is_sealed

    def content(self, path: str) -> str | None:
        """Returns the text of a file, or None if there is none."""
        if self._is_sealed:
            return self._repository.show(self._commit, path)
        found = self._root / path
        return found.read_text('utf-8') if found.is_file() else None

    def file(self, label: str, path: str) -> File | None:
        """Returns a file to link to, or None if there is none."""
        content = self.content(path)
        if content is None:
            return None
        return File(label, path, self._commit, len(content.splitlines()))

    def proof(self, manifest: domains.Domain, record: ledger.Result,
              folder: str) -> File | None:
        """Returns the file that proves the theorem of a result."""
        name = (record.lean_theorem or '').rsplit('.', 1)[-1]
        if not name:
            return None
        pattern = re.compile(rf'^theorem {re.escape(name)}\b', re.M)
        shared = f'{manifest.lean_dir}/Proofs.lean'
        for path in (f'{folder}/Proof.lean', shared):
            content = self.content(path)
            if content is not None and pattern.search(content):
                found = self.file(wording.FILE_PROOF, path)
                # Several claims share this file, so its length says nothing.
                return (dataclasses.replace(found, lines=0)
                        if path == shared else found)
        return None


def _raw(root: pathlib.Path, record: ledger.Result) -> dict:
    """Returns a result's ``result.json`` as it is."""
    path = root / paths.RESULTS_DIR / record.result_id / ledger.RECORD_NAME
    return json.loads(path.read_text(encoding='utf-8'))


def _title(root: pathlib.Path, record: ledger.Result) -> str:
    """Returns the heading of a result."""
    title = _raw(root, record).get(TITLE)
    if isinstance(title, str) and title.strip():
        return text.one_line(title)
    return record.result_id


def _statement(manifest: domains.Domain, record: ledger.Result,
               content: str | None) -> str:
    """Returns the formal statement of a result."""
    unit = f'{manifest.name}:{record.result_id}'
    names = [t.statement for t in manifest.targets if t.unit == unit]
    if not names or content is None:
        return ''
    return statement_source(content, names[0].rsplit('.', 1)[-1])


def load(root: pathlib.Path, repository: gitlog.Repository, head: str,
         manifest: domains.Domain, record: ledger.Result,
         sealed: history.Seal | None) -> Result:
    """Reads a result.

    Args:
        root: The repository root.
        repository: Its history.
        head: The commit that the site is built from.
        manifest: The domain pack of the result.
        record: The result's record.
        sealed: The seal of its claim, if it has one.

    Returns:
        The result. Its entries have no age yet.

    Raises:
        sources.SourcesError: If its source records cannot be read.
    """
    result_id = record.result_id
    directory = f'{paths.RESULTS_DIR}/{result_id}'
    own = claim_paths(manifest, result_id)
    commit = sealed.commit if sealed else head
    at = _Files(repository, commit, root, sealed is not None)
    files = [
        at.file(wording.FILE_STATEMENT, own[2]),
        at.proof(manifest, record, own[3]),
        at.file(wording.FILE_CLAIM, f'{directory}/{_CLAIM}'),
        at.file(wording.FILE_EVIDENCE, f'{directory}/{_EVIDENCE}'),
        at.file(wording.FILE_RESPONSE, f'{directory}/{_RESPONSE}'),
    ]
    summary = root / directory / ledger.SUMMARY_NAME
    records = root / directory / sources.FILE_NAME
    entries = [
        papers.Entry(found, result_id, True, position)
        for position, found in enumerate(
            sources.parse(records.read_text(
                encoding='utf-8')) if records.is_file() else ())
    ]
    return Result(
        record=record,
        title=_title(root, record),
        level=seal.result_level(root, manifest.name, result_id),
        sealed=sealed,
        events=tuple(history.of_result(repository, result_id, own, sealed)),
        entries=tuple(entries),
        summary=(summary.read_text(
            encoding='utf-8') if summary.is_file() else ''),
        statement=_statement(manifest, record, at.content(own[2])),
        files=tuple(file for file in files if file is not None),
        review=at.file(wording.FULL_REVIEW,
                       f'{directory}/{seal.CLAIM_REVIEW_FILE}'),
        literature=at.file(wording.LITERATURE_SEARCH,
                           f'{directory}/{_LITERATURE}'),
        files_commit=commit,
        runs=unit_runs.readable(unit_runs.path(root, directory)),
        published=published_files(root, directory),
        stale=tuple(ledger.result_stale(root, manifest.name, result_id)),
        solution=isinstance(_raw(root, record).get('solves'), dict))
