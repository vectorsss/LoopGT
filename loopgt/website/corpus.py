"""Everything the site shows, read once from the repository."""

from collections.abc import Iterable, Sequence
import dataclasses
import functools
import pathlib

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import sources
from loopgt.website import bounds
from loopgt.website import gitlog
from loopgt.website import history
from loopgt.website import models as models_lib
from loopgt.website import papers as papers_lib
from loopgt.website import relations as relations_lib
from loopgt.website import results as results_lib

METHOD_PATH = 'docs/method.md'
# The instructions for an agent that wants to contribute (``agents``).
JOIN_PATH = 'agents/prompts/join.md'
# What the site is built from, for ``gitlog.Repository.is_changed``.
INPUTS = (paths.RESULTS_DIR, paths.DOMAINS_DIR, paths.LEAN_DIR, METHOD_PATH,
          JOIN_PATH, freeze.SEAL_NAME, freeze.LIST_NAME, freeze.LOCK_NAME,
          'loopgt/website')

_GRADES = {grade: rank for rank, grade in enumerate(ledger.GRADES)}


class CorpusError(ValueError):
    """A record of the repository cannot be read."""


@dataclasses.dataclass(frozen=True)
class Corpus:
    """What the site shows.

    Attributes:
        head: The commit it is built from.
        is_changed: Whether the work tree differs from that commit.
        models: The models, by name.
        results: The results that were not rejected, the newest first.
        rejected: The rejected ones.
        table: The papers.
        relations: How the results relate to the papers.
        events: What happened, newest first.
        method: The document about the method, as Markdown.
        join: The instructions for agents, as Markdown; '' if there are
            none.
    """
    head: gitlog.Commit
    is_changed: bool
    models: tuple[models_lib.Model, ...]
    results: tuple[results_lib.Result, ...]
    rejected: tuple[results_lib.Result, ...]
    table: papers_lib.Table
    relations: tuple[relations_lib.Relation, ...]
    events: tuple[history.Event, ...]
    method: str
    join: str = ''

    @property
    def all_papers(self) -> tuple[papers_lib.Paper, ...]:
        """The papers, by slug."""
        return self.table.papers

    def model(self, name: str) -> models_lib.Model | None:
        """Returns a model by its name."""
        return next((m for m in self.models if m.name == name), None)

    def result(self, result_id: str) -> results_lib.Result | None:
        """Returns a result by its id, rejected or not."""
        return next((r for r in self.results + self.rejected
                     if r.result_id == result_id), None)

    @functools.cached_property
    def _sources(self) -> dict[str, papers_lib.Paper]:
        """The first source of each model."""
        found = {}
        for model in self.models:
            for paper in self.all_papers:
                for entry in paper.entries_of(model.name, False):
                    if entry.position == 0:
                        found[model.name] = paper
        return found

    def source_of(self, name: str) -> papers_lib.Paper | None:
        """Returns the first source record's paper of a model."""
        return self._sources.get(name)

    def models_of(self, paper: papers_lib.Paper) -> list[models_lib.Model]:
        """Returns the models that a paper is the source record of."""
        return [m for m in self.models if paper.entries_of(m.name, False)]

    def citing(self, paper: papers_lib.Paper) -> list[results_lib.Result]:
        """Returns the results that cite a paper, the best grade first."""
        found = [
            result for result in self.results
            if paper.entries_of(result.result_id, True)
        ]
        return sorted(found, key=lambda result: _GRADES.get(result.grade, 3))

    def questions_citing(
        self, paper: papers_lib.Paper
    ) -> list[tuple[models_lib.Model, models_lib.Question]]:
        """Returns the questions whose challenges cite a paper, by number."""
        found = []
        for model in self.models:
            for question in model.questions + model.retired:
                if question.challenge and paper.entries_of(
                        question.challenge.unit, False):
                    found.append((model, question))
        return sorted(found, key=lambda pair: pair[1].number or 10**9)

    def cited_around(
        self, model: models_lib.Model
    ) -> tuple[list[tuple[papers_lib.Paper, list[models_lib.Question]]],
               list[tuple[papers_lib.Paper, list[results_lib.Result]]]]:
        """Returns the papers cited around a model, but its source: those
        that the challenges of its questions cite, each with the questions,
        then those that only its results cite, each with the results."""
        start = self.source_of(model.name)
        posed, cited = [], []
        for paper in sorted(self.all_papers,
                            key=lambda paper: (-(paper.year or 0), paper.slug)):
            if paper is start:
                continue
            asked = [
                question for found, question in self.questions_citing(paper)
                if found is model
            ]
            results = [
                result for result in self.citing(paper)
                if result.record.domain == model.name
            ]
            if asked:
                posed.append((paper, asked))
            elif results:
                cited.append((paper, results))
        return posed, cited

    def relations_of(self,
                     paper: papers_lib.Paper) -> list[relations_lib.Relation]:
        """Returns how the results relate to a paper."""
        shown = {result.result_id for result in self.results}
        return [
            r for r in self.relations
            if r.paper is paper and r.result_id in shown
        ]

    def relations_from(self, result_id: str) -> list[relations_lib.Relation]:
        """Returns how a result relates to the papers, in its own order."""
        found = [r for r in self.relations if r.result_id == result_id]
        return sorted(found, key=lambda relation: relation.position)

    def starting_from(self,
                      paper: papers_lib.Paper) -> list[results_lib.Result]:
        """Returns the results that cite a paper with the role ``model``."""
        starting = {
            r.result_id
            for r in self.relations_of(paper)
            if r.label == relations_lib.wording.MODEL_CITED
        }
        return [r for r in self.results if r.result_id in starting]

    @property
    def human_units(self) -> list[str]:
        """The models and results at the review level ``human``. An
        informal result is one only if a person also signed its proof off,
        which no machine checked."""
        found = [m.name for m in self.models if m.level == seal.HUMAN]
        return found + [
            r.title for r in self.results if r.level == seal.HUMAN and
            (r.informal is None or r.record.human_signoff)
        ]


def _aged(entries: Iterable[papers_lib.Entry],
          ages: dict[papers_lib.Key, int]) -> tuple[papers_lib.Entry, ...]:
    """Returns records with their age; one that git lacks is the newest."""
    newest = len(ages) + max(ages.values(), default=0)
    found = []
    for entry in entries:
        key = papers_lib.key(entry.record)
        found.append(
            dataclasses.replace(
                entry, seen=newest if key is None else ages.get(key, newest)))
    return tuple(found)


def _load_results(root: pathlib.Path, repository: gitlog.Repository,
                  head: gitlog.Commit, manifests: dict[str, domains.Domain],
                  seals: dict[str, history.Seal]) -> list[results_lib.Result]:
    records, problems = ledger.load_all(root)
    if problems:
        raise CorpusError('; '.join(problems))
    states = informal.states(root, records)
    found = []
    for record in records:
        if record.domain not in manifests:
            raise CorpusError(f'{record.result_id}: unknown domain '
                              f'"{record.domain}"')
        found.append(
            results_lib.load(root, repository, head.hash,
                             manifests[record.domain], record,
                             seals.get(f'{record.domain}:{record.result_id}'),
                             states.get(record.result_id)))
    found.sort(key=lambda result: result.result_id)
    found.sort(key=lambda result: (result.sealed.at
                                   if result.sealed else result.date),
               reverse=True)
    return found


def _newest_first(events: list[history.Event],
                  positions: dict[str, int]) -> tuple[history.Event, ...]:
    """Sorts events by time, newest first.

    A date has whole seconds, so events of the same second are sorted by the
    position of their commit in the history, and those of one commit by the
    rest.

    Args:
        events: The events.
        positions: Where each commit stands in the history, oldest at 0.
    """
    found = sorted(events, key=lambda e: (e.kind, e.unit, e.number))
    found.sort(key=lambda e: (e.at, positions.get(e.commit, -1)), reverse=True)
    return tuple(found)


def load(root: pathlib.Path) -> Corpus:
    """Reads everything the site shows.

    Args:
        root: The repository root, a git work tree.

    Returns:
        The corpus.

    Raises:
        CorpusError: If a record cannot be read.
        gitlog.GitError: If the history cannot be read.
    """
    try:
        with gitlog.Repository(root) as repository:
            return _load(root, repository)
    except (domains.DomainError, sources.SourcesError, questions.QuestionsError,
            UnicodeDecodeError) as error:
        raise CorpusError(str(error)) from error


def _seals(root: pathlib.Path, repository: gitlog.Repository,
           head: gitlog.Commit) -> dict[str, history.Seal]:
    """The seals of the units that ``sealed.lock`` holds now.

    Raises:
        CorpusError: If ``sealed.lock`` cannot be read.
    """
    try:
        present = freeze.read_seals(root)
    except ValueError as error:
        raise CorpusError(str(error)) from error
    return history.seals(repository, head, present)


def _load(root: pathlib.Path, repository: gitlog.Repository) -> Corpus:
    head = repository.head()
    names = domains.list_names(root)
    manifests = {name: domains.load(root, name) for name in names}
    seals = _seals(root, repository, head)
    ages = history.ages(repository)
    all_models = []
    events = []
    for name in names:
        model = models_lib.load(root, name, repository.first_author,
                                repository.last_change, repository.versions)
        all_models.append(
            dataclasses.replace(model, entries=_aged(model.entries, ages)))
        events += history.of_model(repository, manifests[name], seals.get(name))
    # A solution is called by its question and by what it moved, which its
    # record's title does not say.
    titles = bounds.solution_titles(
        (question, question.challenge)
        for model in all_models
        for question in model.questions + model.retired
        if question.challenge is not None)
    all_results = []
    for result in _load_results(root, repository, head, manifests, seals):
        all_results.append(
            dataclasses.replace(result,
                                entries=_aged(result.entries, ages),
                                title=titles.get(result.result_id,
                                                 result.title)))
        events += [e for e in result.events if e.kind not in history.AFTER_SEAL]
    table = _table(all_models, all_results, ages)
    return Corpus(head=head,
                  is_changed=repository.is_changed(INPUTS),
                  models=tuple(all_models),
                  results=tuple(r for r in all_results if not r.is_rejected),
                  rejected=tuple(r for r in all_results if r.is_rejected),
                  table=table,
                  relations=tuple(relations_lib.of_papers(table.papers)),
                  events=_newest_first(events, repository.positions()),
                  method=_text(root, METHOD_PATH),
                  join=_text(root, JOIN_PATH))


def _table(all_models: Sequence[models_lib.Model],
           all_results: Sequence[results_lib.Result],
           ages: dict[papers_lib.Key, int]) -> papers_lib.Table:
    """Joins the records of the models, of the results and of the
    challenges into papers, so that the papers that pose the open questions
    and give their bounds are on record too."""
    posed = _aged((entry for model in all_models
                   for question in model.questions + model.retired
                   if question.challenge is not None
                   for entry in question.challenge.entries), ages)
    return papers_lib.table((*(entry for unit in (*all_models, *all_results)
                               for entry in unit.entries), *posed))


def _text(root: pathlib.Path, path: str) -> str:
    """Returns the text of a file of the repository; '' if it is missing."""
    found = root / path
    return found.read_text(encoding='utf-8') if found.is_file() else ''
