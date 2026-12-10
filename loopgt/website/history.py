"""The history of the models and results, from the commits that changed them.

Two things a commit does not say by itself are read from the records as they
were at the commit: which run an agent played (``research_run`` and
``review_run`` of ``result.json``), and the model that a Reviewer ran on, which
the entry of its run in the record of runs, ``runs.json``, names. Nothing is
read from the prose of ``summary.md``, whose wording may change. A run id
starts with the time the run started, and that is the time of an event if
the record names a run that the commit before did not. Otherwise it is the
author date of the commit.

After its seal a result's directory still gets commits. One that publishes
the records of runs, the files of ``runs/<run id>/`` with their entries in
the record of runs, changes nothing of the result, so it is an event of its
own (``PUBLISHED``) that counts the runs. Every other file that changes
after the seal is named (``CHANGED``), the files of a run that an earlier
commit published included.
"""

from collections.abc import Iterable, Sequence
import dataclasses
import json
import re
from typing import Any

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.pipelines import correct
from loopgt.pipelines import recheck
from loopgt.pipelines import stall
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import sources
from loopgt.records import unit_runs
from loopgt.website import gitlog
from loopgt.website import models
from loopgt.website import papers

PROPOSED = 'proposed'
REVISED = 'revised'
REVIEWED = 'reviewed'
SEALED = 'sealed'
CHANGED = 'changed'
PUBLISHED = 'published'
RECHECKED = 'rechecked'
CORRECTED = 'corrected'
# What happens to a result after its seal, which only its own page shows.
AFTER_SEAL = frozenset({CHANGED, PUBLISHED, RECHECKED, CORRECTED})
REPRODUCED = 'reproduced'
SURVEYED = 'surveyed'
FINDINGS = 'findings'

_STAMP = re.compile(r'(\d{4})(\d\d)(\d\d)T(\d\d)(\d\d)(\d\d)Z')
# A run id: the stamp, the role, the backend, which can contain hyphens, and
# four hexadecimal digits or so.
_RUN = re.compile(r'(\d{8}T\d{6}Z)-([a-z][a-z_]*)-(.+)-([0-9a-f]+)')
_VERDICT = 'VERDICT:'
_SIGNIFICANCE = 'SIGNIFICANCE:'
# The file types of a claim that a review judges or that change with it.
_REVIEW_FILES = re.compile(r'review(?:_[a-z_]+)?\.md')
# A source as a recheck's task numbers it (``recheck.task``).
_NUMBERED = re.compile(r'^\[(\d+)\] (.+)$', re.M)
_PROMPT = re.compile(
    rf'{run_files.DIR_NAME}/[^/]+/{re.escape(run_files.PROMPT_NAME)}')


@dataclasses.dataclass(frozen=True)
class Seal:
    """When a unit was sealed.

    Attributes:
        at: The time, in UTC.
        commit: The commit that sealed it.
        backend: The agent that wrote the approving review, if recorded.
        model: The model it ran on, if recorded.
    """
    at: str
    commit: str
    backend: str | None
    model: str | None


@dataclasses.dataclass(frozen=True)
class Event:
    """Something that happened to a model or a result.

    Attributes:
        kind: What happened, one of the constants of this module.
        unit: The result's id or the model's name.
        at: The time, in UTC.
        commit: The commit.
        backend: The agent that did it, if recorded.
        model: The model it ran on, if recorded.
        number: The number of the review round, from 1, or a count: of
            the runs, of ``PUBLISHED``.
        total: The number of statements, of ``REPRODUCED``.
        verdict: The verdict of a review.
        grade: The grade of a review, or the finding of a recheck.
        details: The titles of a review's required changes, the files that
            changed, or the sources that a recheck read in full.
    """
    kind: str
    unit: str
    at: str
    commit: str
    backend: str | None = None
    model: str | None = None
    number: int = 0
    total: int = 0
    verdict: str | None = None
    grade: str | None = None
    details: tuple[str, ...] = ()


def run_backend(run_id: str | None) -> str | None:
    """Returns the agent that a run id names, or None."""
    match = _RUN.fullmatch(run_id or '')
    return match[3] if match else None


def _run_time(run_id: str | None) -> str | None:
    """Returns when a run started, or None."""
    match = _STAMP.match(run_id or '')
    if match is None:
        return None
    year, month, day, hour, minute, second = match.groups()
    return f'{year}-{month}-{day}T{hour}:{minute}:{second}Z'


def outcome(review: str) -> tuple[str | None, str | None]:
    """Returns the verdict and the grade at the end of a review."""
    lines = [line.strip() for line in review.splitlines() if line.strip()]
    if not lines or not lines[-1].startswith(_VERDICT):
        return None, None
    grade = None
    if len(lines) > 1 and lines[-2].startswith(_SIGNIFICANCE):
        grade = lines[-2][len(_SIGNIFICANCE):].strip()
    return lines[-1][len(_VERDICT):].strip(), grade


def utc(time: str) -> str:
    """Returns the time in a seal in the form of this module."""
    return re.sub(r'(\.\d+)?\+00:00$', 'Z', time)


def _json(content: str | None) -> dict[str, Any]:
    try:
        found = json.loads(content or '{}')
    except ValueError:
        return {}
    return found if isinstance(found, dict) else {}


def seals(repository: gitlog.Repository, head: gitlog.Commit,
          present: dict[str, dict]) -> dict[str, Seal]:
    """Returns the seals of the sealed units.

    A seal is known by its ``sealed_at``, which nothing but a new seal
    changes: not the records of evidence beside it, and not the one
    migration of the seals to schema 2, which added ``imports`` to every
    entry and moved the calibrations out of the JSON files of challenges.
    So the day and the commit of a seal stay those of the seal itself, and
    a result's files are not changed after it.

    Args:
        repository: The repository.
        head: The commit the site is built from.
        present: The units of ``sealed.lock`` now.

    Returns:
        The seals by unit. The commit of a seal is the one that brought its
        ``sealed_at`` into ``sealed.lock``.
    """
    commits: dict[str, tuple[str, str]] = {}
    for commit in repository.commits([freeze.SEAL_NAME]):
        units = _json(repository.show(commit.hash,
                                      freeze.SEAL_NAME)).get('units') or {}
        for name, entry in units.items():
            at = str(entry.get('sealed_at'))
            if commits.get(name, ('', ''))[0] != at:
                commits[name] = (at, commit.hash)
    found = {}
    for name, entry in present.items():
        at = str(entry.get('sealed_at'))
        recorded, commit = commits.get(name, ('', ''))
        review = entry.get('review') or {}
        found[name] = Seal(utc(at), commit if recorded == at else head.hash,
                           review.get('backend'), review.get('model'))
    return found


class _ResultHistory:
    """Reads the commits of one result, oldest first."""

    def __init__(self, repository: gitlog.Repository, result_id: str,
                 sealed: Seal | None):
        self._repository = repository
        self._id = result_id
        self._sealed = sealed
        self._directory = f'{paths.RESULTS_DIR}/{result_id}/'
        self._record: dict[str, Any] | None = None
        self._rounds = 0
        self._is_sealed = False
        # The runs whose files the commits read so far published.
        self._runs: set[str] = set()
        self.events: list[Event] = []

    def _show(self, commit: gitlog.Commit, name: str) -> str:
        return self._repository.show(commit.hash, self._directory + name) or ''

    def _is_new(self, record: dict[str, Any], key: str) -> str | None:
        """Returns the run of a key if the commit before named another."""
        run = record.get(key)
        before = (self._record or {}).get(key)
        return run if isinstance(run, str) and run != before else None

    def add(self, commit: gitlog.Commit) -> None:
        """Reads the next commit."""
        record = _json(self._show(commit, ledger.RECORD_NAME))
        own = {
            path[len(self._directory):]
            for path in commit.paths
            if path.startswith(self._directory)
        }
        research = {
            path for path in commit.paths
            if not path.startswith(self._directory) or
            not _is_bookkeeping(path[len(self._directory):])
        }
        has_review = seal.CLAIM_REVIEW_FILE in own
        if self._sealed and commit.hash == self._sealed.commit:
            self._is_sealed = True
            self.events.append(
                Event(SEALED, self._id, self._sealed.at, commit.hash))
        elif self._is_sealed:
            self._add_change(commit, own)
        elif self._record is None and record:
            self._add_research(PROPOSED, commit, record)
        elif not has_review and research - {
                self._directory + ledger.SUMMARY_NAME
        }:
            self._add_research(REVISED, commit, record)
        if has_review and not self._is_sealed:
            self._add_review(commit, record)
        self._runs.update(self._run_files(own))
        self._record = record or self._record

    def _add_research(self, kind: str, commit: gitlog.Commit,
                      record: dict[str, Any]) -> None:
        run = self._is_new(record, 'research_run')
        self.events.append(
            Event(kind,
                  self._id,
                  _run_time(run) or commit.when,
                  commit.hash,
                  backend=run_backend(run)))

    def _add_review(self, commit: gitlog.Commit, record: dict[str,
                                                              Any]) -> None:
        review = self._show(commit, seal.CLAIM_REVIEW_FILE)
        verdict, grade = outcome(review)
        self._rounds += 1
        run = self._is_new(record, 'review_run')
        try:
            entries = unit_runs.parse(self._show(commit, unit_runs.FILE_NAME))
        except unit_runs.RunsError:
            entries = []
        model = next((entry.get('model')
                      for entry in entries
                      if run is not None and entry.get('run_id') == run), None)
        self.events.append(
            Event(
                REVIEWED,
                self._id,
                _run_time(run) or commit.when,
                commit.hash,
                backend=run_backend(run),
                model=model,
                number=self._rounds,
                verdict=verdict,
                grade=grade,
                details=tuple(
                    change.title for change in stall.required_changes(review))))

    def _add_change(self, commit: gitlog.Commit, own: Iterable[str]) -> None:
        files = tuple(sorted(own))
        if recheck.RESULT_FILE in files:
            verdict, finding, read = models.recheck_outcome(
                self._show(commit, recheck.RESULT_FILE))
            self.events.append(
                Event(RECHECKED,
                      self._id,
                      commit.when,
                      commit.hash,
                      verdict=verdict,
                      grade=finding,
                      details=self._read(commit, files, read)))
        elif correct.REVIEW_FILE in files:
            self.events.append(
                Event(CORRECTED,
                      self._id,
                      commit.when,
                      commit.hash,
                      verdict=outcome(self._show(commit,
                                                 correct.REVIEW_FILE))[0]))
        else:
            self._add_files(commit, files)

    def _add_files(self, commit: gitlog.Commit, files: Sequence[str]) -> None:
        """Tells the runs that a commit publishes from the other files that
        it changes (module docstring)."""
        new = {
            run: names
            for run, names in self._run_files(files).items()
            if run not in self._runs
        }
        published = {name for names in new.values() for name in names}
        if new:
            # Their entries are in the record of runs.
            published.add(unit_runs.FILE_NAME)
        rest = tuple(name for name in files if name not in published)
        if rest:
            self.events.append(
                Event(CHANGED, self._id, commit.when, commit.hash,
                      details=rest))
        if new:
            self.events.append(
                Event(PUBLISHED,
                      self._id,
                      commit.when,
                      commit.hash,
                      number=len(new)))

    def _run_files(self, files: Iterable[str]) -> dict[str, list[str]]:
        """The published files of runs among files of the result's
        directory, by run."""
        found: dict[str, list[str]] = {}
        for name in files:
            located = run_files.locate(self._directory + name)
            if located is not None and located.name:
                found.setdefault(located.run_id, []).append(name)
        return found

    def _read(self, commit: gitlog.Commit, files: Sequence[str],
              read: Sequence[int]) -> tuple[str, ...]:
        """The citations of the sources that a recheck read in full, from
        the numbered list of its task, which the commit publishes."""
        numbered: dict[int, str] = {}
        for name in files:
            if _PROMPT.fullmatch(name):
                numbered.update((int(number), citation.strip())
                                for number, citation in _NUMBERED.findall(
                                    self._show(commit, name)))
        return tuple(numbered[number] for number in read if number in numbered)


def _is_bookkeeping(name: str) -> bool:
    """Whether a file of a result's directory records the review rather than
    the research: a review file, the record of runs or a published file of a
    run."""
    return bool(
        _REVIEW_FILES.fullmatch(name) or name == unit_runs.FILE_NAME or
        name.startswith(f'{run_files.DIR_NAME}/'))


def of_result(repository: gitlog.Repository, result_id: str,
              own_paths: Sequence[str], sealed: Seal | None) -> list[Event]:
    """Returns what happened to a result, oldest first.

    Args:
        repository: The repository.
        result_id: The result.
        own_paths: Its directory and the files of its claim.
        sealed: Its seal, if it has one.
    """
    reader = _ResultHistory(repository, result_id, sealed)
    for commit in repository.commits(own_paths):
        reader.add(commit)
    return reader.events


def of_model(repository: gitlog.Repository, manifest: domains.Domain,
             sealed: Seal | None) -> list[Event]:
    """Returns what happened to a model, oldest first.

    Args:
        repository: The repository.
        manifest: The model's domain pack.
        sealed: Its seal, if it has one.
    """
    name = manifest.name
    events = []
    if sealed is not None:
        events.append(Event(SEALED, name, sealed.at, sealed.commit))
    files = {
        models.path(name, ledger.CALIBRATION_NAME): REPRODUCED,
        models.path(name, ledger.FINDINGS_NAME): FINDINGS,
        models.path(name, frontier.NAME): SURVEYED,
    }
    before: dict[str, tuple[int, int]] = {}
    for commit in repository.commits(list(files)):
        for path, kind in files.items():
            if path not in commit.paths:
                continue
            content = repository.show(commit.hash, path) or ''
            found = _count(kind, manifest, content)
            # A survey is an event even if it lists as many questions.
            if found[0] and (kind == SURVEYED or before.get(path) != found):
                events.append(
                    Event(kind,
                          name,
                          commit.when,
                          commit.hash,
                          number=found[0],
                          total=found[1]))
            before[path] = found
    return events


def _count(kind: str, manifest: domains.Domain,
           content: str) -> tuple[int, int]:
    """Counts what a file of a model lists."""
    if kind == REPRODUCED:
        return models.progress(manifest, content)
    if kind == FINDINGS:
        kinds = models.parse_findings(content)
        return sum(len(found.findings) for found in kinds), 0
    return len(models.parse_questions(content, manifest.name)[1]), 0


def ages(repository: gitlog.Repository) -> dict[papers.Key, int]:
    """Returns when each title with its authors entered the repository.

    The commits are those on the first parents of HEAD, so a record is as old
    as the pull request that brought it, and a record of a later pull request
    is never older than one that was there.

    Args:
        repository: The repository.

    Returns:
        The position of the commit, by the normalised title and surnames.
    """
    found: dict[papers.Key, int] = {}
    specs = [
        f'{paths.RESULTS_DIR}/*/{sources.FILE_NAME}',
        f'{paths.DOMAINS_DIR}/*/{sources.FILE_NAME}',
    ]
    commits = repository.commits(specs, first_parent=True)
    for number, commit in enumerate(commits):
        for path in commit.paths:
            content = repository.show(commit.hash, path)
            try:
                records = sources.parse(content or '')
            except sources.SourcesError:
                continue
            for record in records:
                key = papers.key(record)
                if key is not None:
                    found.setdefault(key, number)
    return found
