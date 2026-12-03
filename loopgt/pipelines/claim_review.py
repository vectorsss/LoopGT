"""The review of an unattended research round.

An unattended round is three runs: the Researcher, up to the round's research
commit, the refuter and then the Reviewer. The research pipeline
(``research``) starts them, as ``auto-setup`` starts the Setup Reviewer. The
Reviewer is not nested in the Researcher's run, so neither that run's sandbox
nor its approval policy can stop it, and its backend, model and permission
level are those of its own role (``LOOPGT_*_REVIEWER``). The claim is the
run's unit, so the run records the files the Reviewer saw, which ``seal``
requires.

The refuter
===========

Before each Reviewer, an Explorer tries to refute the claim
(``agents/prompts/refutation.md``): from ``claim.md`` and the domain's model
alone, not from the Lean statement, the proof or the Researcher's notes, it
looks for an instance that satisfies the claim's hypotheses and for a
counterexample, and writes ``REFUTATION_FILE``, a review file, which ends with
``HYPOTHESES: satisfied`` or ``unknown`` and then ``REFUTATION: found`` or
``none``. The Reviewer reads the report and may not change it. The pipeline
decides nothing from it: a counterexample, or hypotheses that nothing was
found to satisfy, beside the verdict ``APPROVE`` is a problem of the round,
for a person to read.

The refuter runs in a work tree of its own at the research commit
(``seal_solutions.fresh_tree``), from which the pipeline removed what it does
not read (``hidden``): the claim's files in ``results/`` but ``claim.md``,
the reports of earlier rounds among them, and its Lean statement and proof.
``notes/`` and ``runs/`` are not committed, so they are not there either. Git's
history still holds the removed files, and the prompt forbids reading them;
the work tree keeps the refuter from reading them by chance. Only its report
comes back into the repository's work tree, replacing an earlier round's, and
the files of its run into ``runs/``. If the refuter does not start, fails,
commits, changes other files of its work tree or writes no such report,
nothing comes back but the files of its run, the Reviewer does not start, and
the round waits for its review as below.

Rounds that wait for their review
=================================

A claim waits for its review if the branch changes it after the last commit
that changes its ``review.md``, or changes it and has no such commit
(``waiting``). The review files, ``summary.md``, ``runs.json``, the
``BOOKKEEPING_FIELDS`` of ``result.json`` and unread sources appended to
``sources.json`` do not count, because recording a review changes them. So a
claim waits after its research commit, and goes on waiting if the review does
not come about: the
Reviewer does not start, fails, changes other files, or leaves no new
``review.md`` with a grade and a verdict. ``review_claim`` then raises
``ReviewMissingError``; what the Reviewer wrote is kept in its run directory,
and its review files are taken back, so that the next Reviewer finds the
claim as the research commit left it. Run on such a branch, the pipeline runs
only the review.

Who records the review
======================

The pipeline, without an LLM, from ``review.md`` and the run record. The
Researcher, whose work was judged, has no part in it, and the Reviewer writes
only its review:

*   ``result.json``: ``review_verdict``, ``review_significance`` and
    ``review_run``; ``unverified_sources`` becomes exactly the sources that
    the review lists under "Unverified sources", word for word
    (``unverified_sources``) and each once (``citations``), so an entry of the
    Researcher or of an earlier round that this Reviewer read is dropped; it
    stays as it was if the review has no such section or an empty one, which
    the pipeline reports; after ``REJECT``, and after ``REVISE`` in the last
    round, the status is ``rejected``;
*   ``sources.json``: the records that the review gives of sources without one
    are appended (``review_sources``);
*   ``summary.md``: the section ``RECORD_HEADING``, replaced or appended. The
    Researcher writes the rest of the file, in the research commit;
*   ``runs.json``: an entry for each run of the round that it lacks: the
    Researcher's runs, with the interrupted runs they resumed and the runs
    they started, the refuter's and the Reviewer's (``unit_runs``), and in
    ``runs/`` the published files of each of these runs (``run_files``);
*   the review commit: the review files and these four, and nothing else.
    With the bot it is the bot's commit (``delivery``, "Who pushes").
"""

import dataclasses
import json
import pathlib
import re
import shutil

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.pipelines import stall
from loopgt.records import ledger
from loopgt.records import review_sources
from loopgt.records import run_files
from loopgt.records import scaffold
from loopgt.records import sources
from loopgt.records import unit_runs

REVIEWER_ROLE = seal.CLAIM_REVIEWER_ROLE
# The refuter, and the roles that review a round, in the order they run.
REFUTER_ROLE = 'explorer'
ROLES = (REFUTER_ROLE, REVIEWER_ROLE)
# The refuter's report, in results/<id>/, and its instructions.
REFUTATION_FILE = 'review_refutation.md'
REFUTATION_PROMPT = 'agents/prompts/refutation.md'
HYPOTHESES_PREFIX = 'HYPOTHESES:'
REFUTATION_PREFIX = 'REFUTATION:'
SATISFIED = 'satisfied'
UNKNOWN = 'unknown'
FOUND = 'found'
NONE_FOUND = 'none'
# Review rounds per claim, as agents/prompts/research_loop.md and
# ci/gate/review_gate.py count them.
MAX_ROUNDS = 5
# The Researcher's answer to the last review, in results/<id>/.
RESPONSE_NAME = 'response.md'
REJECT = 'REJECT'
VERDICTS = (seal.APPROVE, seal.REVISE, REJECT)
REJECTED = 'rejected'
# The section of review.md that lists the sources the Reviewer could not read
# in full (agents/roles/reviewer.md), and the one of summary.md that the
# pipeline writes.
SOURCES_HEADING = 'Unverified sources'
RECORD_HEADING = 'Review record'
# The fields of result.json that may change after the review, as
# ci/gate/review_gate.py has them.
BOOKKEEPING_FIELDS = frozenset({
    'status', 'review_verdict', 'review_significance', 'human_signoff',
    'review_run', 'unverified_sources'
})

_GRADE_PREFIX = 'SIGNIFICANCE:'
_HEADING = re.compile(r'(#+)\s')
_ITEM = re.compile(r'(?:[*+-]|\d+[.)])\s+(.*)')
_NONE = re.compile(r'none\s*(?:\.|$)', re.IGNORECASE)
_MAX_SUBJECT = 72  # AGENTS.md, Git.


class ReviewMissingError(RuntimeError):
    """The round has no review, so it still waits for one."""


@dataclasses.dataclass(frozen=True)
class Refutation:
    """The refuter's report of a round (module docstring).

    Attributes:
        run_id: The refuter's run.
        hypotheses: ``SATISFIED`` or ``UNKNOWN``.
        refutation: ``FOUND`` or ``NONE_FOUND``.
    """
    run_id: str
    hypotheses: str
    refutation: str


@dataclasses.dataclass(frozen=True)
class Review:
    """A review that was recorded and committed.

    Attributes:
        run_id: The Reviewer's run.
        problems: What could not be recorded from the review, and what a
            person should read.
        refutation: The refuter's report that the Reviewer read.
    """
    run_id: str
    problems: tuple[str, ...] = ()
    refutation: Refutation | None = None


def refutation_path(claim: str) -> str:
    """Returns where the refuter of a claim writes its report."""
    return f'{paths.RESULTS_DIR}/{claim}/{REFUTATION_FILE}'


def refuter_task(claim: str) -> str:
    """Returns the refuter's task for the review of an unattended round."""
    return '\n\n'.join([
        f'Try to refute the claim in {paths.RESULTS_DIR}/{claim}/claim.md, '
        f'following {REFUTATION_PROMPT}.',
        'Nobody is watching this run, so do not ask questions: decide, and say '
        f'in the report what you decided. {pipeline.FOREGROUND}',
        f'Write nothing but {refutation_path(claim)}, and keep scripts and '
        'scratch files in your run directory: if anything else in the work '
        'tree changes, the report is not recorded and the Reviewer does not '
        'start. Commit nothing; the pipeline commits the report with the '
        'review.',
    ])


def reviewer_task(claim: str) -> str:
    """Returns the Reviewer's task for the review of an unattended round."""
    return '\n\n'.join([
        f'Review {paths.RESULTS_DIR}/{claim}.',
        f'Before you, an Explorer tried to refute the claim from claim.md and '
        f'the domain\'s model alone ({REFUTATION_PROMPT}). Its report is '
        f'{refutation_path(claim)}. Check every counterexample and every '
        'instance it gives yourself, and say in the review what you made of '
        'them: a counterexample that you confirm rules out APPROVE. Do not '
        'change that file.',
        'Nobody is watching this run, so do not ask questions: decide, and say '
        f'in the review what you decided. {pipeline.FOREGROUND}',
        'Write nothing but the review files, and keep scratch files in your '
        'run directory: if anything else in the work tree changes, the review '
        'is not recorded. Commit nothing; the pipeline commits the review.',
    ])


def read_refutation(path: pathlib.Path) -> tuple[str | None, str | None]:
    """Reads the last two lines of a refuter's report.

    Returns:
        The words after ``HYPOTHESES:`` on the second-to-last non-empty line
        and after ``REFUTATION:`` on the last, each None if the line is
        missing or the word is not one of the two that the line takes.
    """
    if not path.is_file():
        return None, None
    lines = [
        line.strip()
        for line in path.read_text(encoding='utf-8').splitlines()
        if line.strip()
    ]

    def word(index: int, prefix: str, words: tuple[str, str]) -> str | None:
        if len(lines) < -index or not lines[index].startswith(prefix):
            return None
        found = lines[index][len(prefix):].strip()
        return found if found in words else None

    return (word(-2, HYPOTHESES_PREFIX, (SATISFIED, UNKNOWN)),
            word(-1, REFUTATION_PREFIX, (FOUND, NONE_FOUND)))


def is_review_file(claim: str, path: str) -> bool:
    """Whether a path is a review file of a claim, as the CI gate has it."""
    prefix = f'{paths.RESULTS_DIR}/{claim}/'
    name = path[len(prefix):] if path.startswith(prefix) else ''
    return name == seal.CLAIM_REVIEW_FILE or (name.startswith('review_') and
                                              name.endswith('.md') and
                                              '/' not in name)


def _section_span(lines: list[str], title: str) -> tuple[int, int] | None:
    """Returns where a section starts, at its heading, and where it ends.

    Of several headings with the title, the first of the highest level
    starts it: a review may give a subsection the title of a section."""
    heading = re.compile(rf'(#+)\s*{re.escape(title)}\s*:?', re.IGNORECASE)
    found = [(len(match.group(1)), index) for index, match in enumerate(
        heading.fullmatch(line.strip()) for line in lines) if match]
    if not found:
        return None
    level, start = min(found)
    for end in range(start + 1, len(lines)):
        other = _HEADING.match(lines[end])
        if ((other and len(other.group(1)) <= level) or
                lines[end].startswith(_GRADE_PREFIX)):
            return start, end
    return start, len(lines)


def section(text: str, title: str) -> str | None:
    """Returns a section of a Markdown file without its heading.

    The section starts at a heading with this title, of any level and in any
    case; of several, at the first of the highest level. It ends at the next
    heading of the same or a higher level, or at the grade of a review.

    Args:
        text: The file's content.
        title: The title of the section.

    Returns:
        The section's text, '' if it is empty, or None if there is none.
    """
    lines = text.splitlines()
    span = _section_span(lines, title)
    if span is None:
        return None
    return '\n'.join(lines[span[0] + 1:span[1]]).strip('\n')


def replace_section(text: str, title: str, body: str) -> str:
    """Returns a Markdown file with a section replaced, or appended.

    Args:
        text: The file's content.
        title: The title of the section, which gets a level 2 heading.
        body: The section's new text.

    Returns:
        The new content.
    """
    lines = text.splitlines()
    start, end = _section_span(lines, title) or (len(lines), len(lines))
    parts = [
        '\n'.join(lines[:start]).rstrip(), f'## {title}\n\n{body.strip()}',
        '\n'.join(lines[end:]).strip('\n')
    ]
    return '\n\n'.join(part for part in parts if part) + '\n'


def remove_section(text: str, title: str) -> str:
    """Returns a Markdown file without a section."""
    lines = text.splitlines()
    span = _section_span(lines, title)
    if span is None:
        return text
    parts = ['\n'.join(lines[:span[0]]).rstrip(), '\n'.join(lines[span[1]:])]
    return '\n\n'.join(part for part in parts if part).rstrip('\n') + '\n'


def _blocks(text: str) -> tuple[list[str], list[str]]:
    """Returns the first paragraphs of the list items, and the paragraphs.

    An item that is indented further than the first one is a nested item, a
    detail of the item above it, and is not returned.
    """
    items: list[list[str]] = []
    paragraphs: list[list[str]] = []
    current: list[str] | None = None
    level = None
    for line in text.expandtabs(4).splitlines():
        stripped = line.strip()
        indent = len(line) - len(line.lstrip())
        item = _ITEM.match(stripped)
        if item and (level is None or indent <= level + 1):
            level = indent if level is None else level
            current = [item.group(1)]
            items.append(current)
        elif item or not stripped or _HEADING.match(line):
            current = None
        elif current is not None:
            current.append(stripped)
        else:
            current = [stripped]
            paragraphs.append(current)
    return ([' '.join(block) for block in items],
            [' '.join(block) for block in paragraphs])


def unverified_sources(review: str) -> tuple[str, ...] | None:
    """Returns the sources a review lists as unverified.

    The section has one top-level list item per source, which starts with the
    citation; nested items and later paragraphs of an item are details
    (``agents/roles/reviewer.md``). A section without a list is read
    paragraph by paragraph. What says "none" is no source. A section that
    says something else is never read as empty.

    Args:
        review: The text of ``review.md``.

    Returns:
        The first paragraph of each item, or None if the review has no such
        section or an empty one, which does not say that there are none.
    """
    body = section(review, SOURCES_HEADING)
    if body is None or not body.strip():
        return None
    items, paragraphs = _blocks(body)
    blocks = items or paragraphs or [' '.join(body.split())]
    return tuple(block for block in blocks
                 if block and not _NONE.match(block.strip('*_` ')))


def require_draft(root: pathlib.Path, unit: seal.Unit) -> None:
    """Refuses a claim that cannot have another round.

    Raises:
        PipelineError: If the claim is not in the work tree, or is protected.
    """
    if not all(
        (root / name).is_file() for name in seal.required_files(root, unit)):
        raise pipeline.PipelineError(
            f'{unit.name} is not a claim on this branch; switch to the branch '
            'of its pull request')
    level = seal.level(root, unit.name)
    if level != seal.DRAFT:
        raise pipeline.PipelineError(
            f'{unit.name} is at review level "{level}", so its review is '
            'fixed by the seal or the freeze')


def review_rounds(repository: delivery.Repository, base: str,
                  claim: str) -> stall.Rounds:
    """Returns the review of each round of a claim on this branch.

    A round ends with its review commit, the commit that changes
    ``review.md``, as ``ci/gate/review_gate.py`` defines it. The review of a
    round is that file as its commit left it.

    Args:
        repository: The repository, on the claim's branch.
        base: Where the branch left ``main``.
        claim: The claim.

    Returns:
        One round per commit since ``base`` that changes the claim's
        ``review.md`` without deleting it, oldest first.
    """
    review = f'{paths.RESULTS_DIR}/{claim}/{seal.CLAIM_REVIEW_FILE}'
    commits = repository.git('log', '--reverse', '--diff-filter=ACMRT',
                             '--format=%H', f'{base}..HEAD', '--',
                             review).split()
    return tuple(
        stall.read_round(commit[:12],
                         repository.git('show', f'{commit}:{review}'))
        for commit in commits)


def last_review_commit(repository: delivery.Repository, base: str,
                       claim: str) -> str | None:
    """Returns the last commit since ``base`` that changes the review."""
    return repository.git(
        'log', '-1', '--format=%H', f'{base}..HEAD', '--',
        f'{paths.RESULTS_DIR}/{claim}/{seal.CLAIM_REVIEW_FILE}') or None


def _reviewed_fields(repository: delivery.Repository, commit: str,
                     path: str) -> dict | None:
    """Returns a commit's result.json without its bookkeeping, or None."""
    if not repository.git('ls-tree', '--name-only', commit, '--', path):
        return None
    try:
        record = json.loads(repository.git('show', f'{commit}:{path}'))
    except ValueError:
        return None
    if not isinstance(record, dict):
        return None
    return {
        key: value
        for key, value in record.items()
        if key not in BOOKKEEPING_FIELDS
    }


def _claim_paths(root: pathlib.Path, domain: str, claim: str) -> list[str]:
    """Lists where a claim's files are: result, unit and proof."""
    unit = seal.parse_unit(f'{domain}:{claim}')
    # The claim's folder, Claims/<Id>/, holds its proof (docs/domain_packs.md).
    folder = (f'{domains.load(root, domain).lean_dir}/Claims/'
              f'{scaffold.camel_case(claim)}')
    return [
        f'{paths.RESULTS_DIR}/{claim}', folder,
        *seal.required_files(root, unit)
    ]


def _appends_unread(repository: delivery.Repository, path: str, before: str,
                    after: str) -> bool:
    """Whether two commits differ only in unread sources at the end."""
    if not all(
            repository.git('ls-tree', '--name-only', commit, '--', path)
            for commit in (before, after)):
        return False
    try:
        return sources.appends_unread(
            *(sources.parse(repository.git('show', f'{commit}:{path}'))
              for commit in (before, after)))
    except sources.SourcesError:
        return False


def _changes_research(repository: delivery.Repository, claim: str,
                      claim_paths: list[str], before: str, after: str) -> bool:
    """Whether two commits differ in more than a claim's review.

    Review files, ``summary.md``, ``runs.json``, the bookkeeping fields of
    ``result.json`` and unread sources appended to ``sources.json`` do not
    count (module docstring).
    """
    directory = f'{paths.RESULTS_DIR}/{claim}'
    changed = repository.git('diff', '--name-only', '--no-renames', before,
                             after, '--', *claim_paths).splitlines()
    record = f'{directory}/{ledger.RECORD_NAME}'
    if record in changed:
        fields = _reviewed_fields(repository, before, record)
        if fields is None or fields != _reviewed_fields(repository, after,
                                                        record):
            return True
    records = f'{directory}/{sources.FILE_NAME}'
    if records in changed and not _appends_unread(repository, records, before,
                                                  after):
        return True
    recorded = (record, records, f'{directory}/{ledger.SUMMARY_NAME}',
                f'{directory}/{unit_runs.FILE_NAME}')
    return any(path not in recorded and not is_review_file(claim, path)
               for path in changed)


def _is_unreviewed(root: pathlib.Path, repository: delivery.Repository,
                   domain: str, base: str, claim: str) -> bool:
    """Whether the branch changes a claim after its last review commit."""
    since = last_review_commit(repository, base, claim) or base
    return _changes_research(repository, claim,
                             _claim_paths(root, domain, claim), since, 'HEAD')


def last_research_commit(root: pathlib.Path, repository: delivery.Repository,
                         domain: str, claim: str) -> str | None:
    """Returns the last commit on HEAD that changes more than a claim's review.

    Args:
        root: Repository root.
        repository: The work tree.
        domain: The claim's domain.
        claim: The claim.

    Returns:
        The commit, or None if no commit changes the claim. Merge commits do
        not count.
    """
    claim_paths = _claim_paths(root, domain, claim)
    commits = repository.git('log', '--no-merges', '--format=%H', 'HEAD', '--',
                             *claim_paths).split()
    for commit in commits:
        parents = repository.git('rev-list', '--parents', '-n', '1',
                                 commit).split()[1:]
        if not parents or _changes_research(repository, claim, claim_paths,
                                            parents[0], commit):
            return commit
    return None


def _require_reviewable(root: pathlib.Path, domain: str, claim: str) -> None:
    """Refuses a claim whose review could not count.

    Raises:
        PipelineError: If its record is unreadable or names another domain,
            files of its unit are missing, or its research run was voided.
    """
    results, problems = ledger.load_all(root)
    record = {result.result_id: result for result in results}.get(claim)
    where = f'{paths.RESULTS_DIR}/{claim}/{ledger.RECORD_NAME}'
    if record is None:
        raise pipeline.PipelineError(
            f'{claim} waits for its review, but {where} is missing or '
            'unreadable' +
            ''.join(f'; {problem}' for problem in problems if where in problem))
    if record.domain != domain:
        raise pipeline.PipelineError(
            f'{claim} waits for its review on this branch, but it belongs to '
            f'{record.domain}, not to {domain}')
    missing = [
        name for name in seal.required_files(
            root, seal.parse_unit(f'{domain}:{claim}'))
        if not (root / name).is_file()
    ]
    if missing:
        raise pipeline.PipelineError(
            f'{claim} waits for its review, but its claim unit lacks '
            f'{", ".join(missing)}')
    run_id = record.research_run
    if run_id and pipeline.read_record(
            root, run_id).get('status') == run_record.VOIDED:
        raise pipeline.PipelineError(
            f'{claim} waits for its review, but its research run {run_id} was '
            'voided, so its commit must not be reviewed')


def waiting(root: pathlib.Path, repository: delivery.Repository, domain: str,
            base: str, touched: list[str]) -> str | None:
    """Returns the claim on this branch that waits for its review, or None.

    Args:
        root: Repository root.
        repository: The work tree, on the claim's branch.
        domain: The domain under research.
        base: Where the branch left ``main``.
        touched: The results with files changed since ``base``.

    Returns:
        The claim that the branch changes after its last review commit
        (module docstring).

    Raises:
        PipelineError: If more than one claim waits, or the review of the one
            that does could not count.
    """
    found = [
        claim for claim in touched
        if _is_unreviewed(root, repository, domain, base, claim)
    ]
    if not found:
        return None
    if len(found) > 1:
        raise pipeline.PipelineError(
            'a round has one claim, but more than one waits for its review on '
            f'this branch: {", ".join(found)}')
    _require_reviewable(root, domain, found[0])
    return found[0]


def _keep(root: pathlib.Path, run_id: str, files: list[str]) -> None:
    """Keeps copies of the Reviewer's files in its run directory."""
    for name in files:
        path = root / name
        if path.is_file():
            shutil.copyfile(path, root / paths.RUNS_DIR / run_id / path.name)


def _refuter_refusal(root: pathlib.Path, claim: str,
                     record: run_record.RunRecord,
                     changed: list[str]) -> str | None:
    """Says why a refuter run left no report to record, or returns None.

    Args:
        root: The refuter's work tree.
        claim: The claim.
        record: The refuter's run.
        changed: What the run changed in its work tree.
    """
    name = refutation_path(claim)
    other = [path for path in changed if path != name]
    if other:
        return (f'the refuter run {record.run_id} changed files that are not '
                f'its report: {", ".join(other)}')
    if not record.ok:
        return (f'the refuter run {record.run_id} ended with status '
                f'"{record.status}"')
    if not (root / name).is_file():
        return f'the refuter run {record.run_id} wrote no {name}'
    hypotheses, refutation = read_refutation(root / name)
    if hypotheses is None or refutation is None:
        return (f'the {REFUTATION_FILE} of the refuter run {record.run_id} '
                f'does not end with "{HYPOTHESES_PREFIX} {SATISFIED}" or '
                f'"{UNKNOWN}" and then "{REFUTATION_PREFIX} {FOUND}" or '
                f'"{NONE_FOUND}"')
    return None


def hidden(tree: pathlib.Path, domain: str, claim: str) -> list[str]:
    """Lists the files of a claim that its refuter does not read, as a work
    tree holds them: those of its ``results/`` directory but ``claim.md``, and
    its Lean statement and proof (module docstring, "The refuter")."""
    statement = solutions.statement_file(domains.load(tree, domain), claim)
    found = [tree / statement]
    for folder in (tree / paths.RESULTS_DIR / claim,
                   tree / statement.removesuffix('.lean')):
        if folder.is_dir():
            found += folder.rglob('*')
    return sorted({
        path.relative_to(tree).as_posix()
        for path in found
        if path.is_file() and
        path.relative_to(tree).as_posix() != claim_file(claim)
    })


def claim_file(claim: str) -> str:
    """Returns the path of a claim's ``claim.md``, from the root."""
    return f'{paths.RESULTS_DIR}/{claim}/claim.md'


def _refute(context: pipeline.Context, repository: delivery.Repository,
            domain: str, claim: str, start: tuple[str, str]) -> Refutation:
    """Has the refuter try to refute a claim, in a work tree of its own
    (module docstring).

    Returns:
        Its report, which is now in the work tree.

    Raises:
        ReviewMissingError: If it left no report to record.
        PipelineError: If its run was voided, or HEAD moved.
    """
    root = context.root
    name = refutation_path(claim)
    with seal_solutions.fresh_tree(root, repository, start[1]) as tree:
        own = repository.in_tree(tree)
        record, changed = _run_refuter(context, own, domain, claim)
        if (repository.branch(), repository.git('rev-parse', 'HEAD')) != start:
            raise pipeline.PipelineError(
                f'HEAD moved while the refuter run {record.run_id} ran, so no '
                f'review was started. Go back to {start[0]} at '
                f'{start[1][:12]} and run auto-research there again')
        refusal = (f'the refuter run {record.run_id} committed in its work '
                   'tree' if own.git('rev-parse', 'HEAD') != start[1] else
                   _refuter_refusal(tree, claim, record, changed))
        if refusal:
            raise ReviewMissingError(refusal)
        hypotheses, refutation = read_refutation(tree / name)
        shutil.copyfile(tree / name, root / name)
    _keep(root, record.run_id, [name])
    return Refutation(record.run_id, hypotheses or UNKNOWN, refutation or
                      NONE_FOUND)


def _run_refuter(context: pipeline.Context, own: delivery.Repository,
                 domain: str,
                 claim: str) -> tuple[run_record.RunRecord, list[str]]:
    """Runs the refuter in its work tree, ``own``, without the files that it
    does not read (``hidden``), and keeps the files of its run.

    Returns:
        Its run, and what it changed in its work tree.

    Raises:
        ReviewMissingError: If it did not start.
        PipelineError: If its run was voided.
    """
    tree = own.root
    removed = hidden(tree, domain, claim)
    for path in removed:
        (tree / path).unlink()
    try:
        record = pipeline.run_role(dataclasses.replace(context, root=tree),
                                   REFUTER_ROLE, refuter_task(claim))
    except (backends.BackendError, run_record.RunRefusedError,
            run_record.AgentNotFoundError) as error:
        raise ReviewMissingError(
            f'the refuter did not start: {error}') from error
    pipeline.keep_run(tree, context.root, record.run_id)
    if record.status == run_record.VOIDED:
        pipeline.require_ok(record)
    return record, [
        path for path in own.changed_paths()
        if path not in removed or (tree / path).exists()
    ]


def _refusal(root: pathlib.Path, claim: str, record: run_record.RunRecord,
             changed: list[str], report: str) -> str | None:
    """Says why a Reviewer run left no review to record, or returns None.

    Args:
        root: Repository root.
        claim: The claim.
        record: The Reviewer's run.
        changed: What the work tree changes, the refuter's report included.
        report: The digest of the refuter's report before the Reviewer ran.
    """
    other = [path for path in changed if not is_review_file(claim, path)]
    if other:
        return (f'the Reviewer run {record.run_id} changed files that are not '
                f'its review: {", ".join(other)}. Discard these changes first')
    refutation = root / refutation_path(claim)
    if not refutation.is_file() or freeze.digest(refutation) != report:
        return (f'the Reviewer run {record.run_id} changed '
                f'{refutation_path(claim)}, the refuter\'s report')
    if not record.ok:
        return (f'the Reviewer run {record.run_id} ended with status '
                f'"{record.status}"')
    name = f'{paths.RESULTS_DIR}/{claim}/{seal.CLAIM_REVIEW_FILE}'
    if name not in changed:
        return f'the Reviewer run {record.run_id} wrote no new {name}'
    verdict = seal.verdict(root / name)
    grade = ledger.significance(root / name)
    if verdict not in VERDICTS or grade not in ledger.GRADES:
        return (f'the {seal.CLAIM_REVIEW_FILE} of the Reviewer run '
                f'{record.run_id} does not end with a grade and a verdict '
                f'(found: {grade or "no grade"}, {verdict or "no verdict"})')
    return None


def _record_result(directory: pathlib.Path, run_id: str, review: str,
                   last: bool) -> review_sources.Recorded:
    """Records a review in result.json and its sources (module docstring)."""
    path = directory / ledger.RECORD_NAME
    verdict = seal.verdict(directory / seal.CLAIM_REVIEW_FILE)
    record = json.loads(path.read_text(encoding='utf-8'))
    recorded = review_sources.record(
        directory, section(review, review_sources.RECORDS_HEADING),
        record.get('unverified_sources', []), unverified_sources(review))
    record.update(review_verdict=verdict,
                  review_significance=ledger.significance(
                      directory / seal.CLAIM_REVIEW_FILE),
                  review_run=run_id,
                  unverified_sources=recorded.unverified)
    if verdict == REJECT or (verdict == seal.REVISE and last):
        record['status'] = REJECTED
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n',
                    encoding='utf-8')
    return recorded


def _run_line(root: pathlib.Path, run_id: str) -> str:
    """Returns how a summary names a run: its id, backend and model."""
    record = pipeline.read_record(root, run_id)
    model = f', model `{record["model"]}`' if record.get('model') else ''
    return f'`{run_id}` (backend `{record.get("backend")}`{model})'


def _record_summary(directory: pathlib.Path, record: run_record.RunRecord,
                    number: int, recorded: review_sources.Recorded,
                    refutation: Refutation, refuter: str) -> None:
    """Writes the section ``RECORD_HEADING`` of a claim's summary.md.

    Args:
        directory: The claim's results directory.
        record: The Reviewer's run.
        number: The number of the round.
        recorded: What was recorded from the review.
        refutation: The refuter's report.
        refuter: How the summary names the refuter's run (``_run_line``).
    """
    path = directory / ledger.SUMMARY_NAME
    review = directory / seal.CLAIM_REVIEW_FILE
    text = (path.read_text(encoding='utf-8') if path.is_file() else
            f'# Summary: `{directory.name}`\n\nThe Researcher wrote none.\n')
    model = f', model `{record.model}`' if record.model else ''
    lines = [
        'Written by `auto-research` from the review and the record of its run. '
        f'The reasons are in [{review.name}]({review.name}).',
        '',
        f'*   Round {number}: `{_GRADE_PREFIX} {ledger.significance(review)}`, '
        f'`VERDICT: {seal.verdict(review)}`.',
        f'*   Review run: `{record.run_id}` (backend `{record.backend}`'
        f'{model}).',
        f'*   Refutation run: {refuter}: '
        f'`{HYPOTHESES_PREFIX} {refutation.hypotheses}`, '
        f'`{REFUTATION_PREFIX} {refutation.refutation}`, in '
        f'[{REFUTATION_FILE}]({REFUTATION_FILE}).',
        '*   Unverified sources:' + ('' if recorded.unverified else ' none.'),
    ] + [f'    *   {source}' for source in recorded.unverified]
    path.write_text(replace_section(text, RECORD_HEADING, '\n'.join(lines)),
                    encoding='utf-8')


def _message(claim: str, number: int, verdict: str, grade: str,
             run_id: str) -> str:
    """Returns the message of a review commit, in the form of AGENTS.md."""
    subject = f'Record the review of {claim}'
    if len(subject) > _MAX_SUBJECT:
        subject = 'Record the review of the claim'
    return (f'{subject}\n\nRound {number} of {claim} ended with {verdict}, '
            f'graded {grade}, in the review run {run_id}.')


def review_claim(context: pipeline.Context, repository: delivery.Repository,
                 domain: str, claim: str, number: int, last: bool) -> Review:
    """Has a claim that waits for its review reviewed, and commits the review.

    Args:
        context: The pipeline context.
        repository: The work tree, at the claim's research commit.
        domain: The claim's domain.
        claim: The claim, from ``waiting``.
        number: The number of this review round, from 1.
        last: Whether it is the last round a claim has.

    Returns:
        The review, recorded and committed (module docstring).

    Raises:
        ReviewMissingError: If no review came about. The work tree is at the
            research commit, except for changes that the message names.
        PipelineError: If the Reviewer's run was voided, or it moved HEAD.
        delivery.DeliveryError: If a git command fails.
    """
    root = context.root
    left = repository.changed_paths()
    if left:
        raise ReviewMissingError(
            'the Reviewer did not start, because the work tree has changes '
            f'that the research commit does not hold: {", ".join(left)}. Add '
            'them to that commit or discard them first')
    start = (repository.branch(), repository.git('rev-parse', 'HEAD'))
    refutation = _refute(context, repository, domain, claim, start)
    record, files = _review(context, repository, f'{domain}:{claim}', start)
    return _record(context, repository, record, refutation, files,
                   root / paths.RESULTS_DIR / claim, number, last)


def _review(context: pipeline.Context, repository: delivery.Repository,
            unit: str,
            start: tuple[str, str]) -> tuple[run_record.RunRecord, list[str]]:
    """Has the Reviewer review a claim, after the refuter (``review_claim``).

    Returns:
        The Reviewer's run and the review files that the work tree changes.

    Raises:
        ReviewMissingError: If it left no review to record. Its review files
            and the refuter's report are taken back.
        PipelineError: If its run was voided, or it moved HEAD.
    """
    root = context.root
    claim = unit.partition(':')[2]
    report = refutation_path(claim)
    digest = freeze.digest(root / report)
    try:
        record = pipeline.run_role(context, REVIEWER_ROLE, reviewer_task(claim),
                                   unit)
    except (backends.BackendError, run_record.RunRefusedError,
            run_record.AgentNotFoundError) as error:
        repository.restore([report])
        raise ReviewMissingError(
            f'the Reviewer did not start: {error}') from error
    changed = repository.changed_paths()
    files = [path for path in changed if is_review_file(claim, path)]
    _keep(root, record.run_id, files)
    if record.status == run_record.VOIDED:
        pipeline.require_ok(record)
    if (repository.branch(), repository.git('rev-parse', 'HEAD')) != start:
        raise pipeline.PipelineError(
            f'the Reviewer run {record.run_id} committed or left the branch, '
            f'so its review was not recorded. Go back to {start[0]} at '
            f'{start[1][:12]} and run auto-research there again')
    refusal = _refusal(root, claim, record, changed, digest)
    if refusal:
        repository.restore(sorted({*files, report}))
        raise ReviewMissingError(refusal)
    return record, files


def _attention(claim: str, refutation: Refutation,
               verdict: str) -> tuple[str, ...]:
    """What a person should read because of the refuter's report."""
    if verdict != seal.APPROVE:
        return ()
    found = []
    if refutation.refutation == FOUND:
        found.append('a counterexample')
    if refutation.hypotheses == UNKNOWN:
        found.append('no instance that satisfies the hypotheses')
    if not found:
        return ()
    return (f'{claim}: the refuter run {refutation.run_id} reports '
            f'{" and ".join(found)} in {REFUTATION_FILE}, and the Reviewer '
            f'approved: a person should read both',)


def _record_runs(root: pathlib.Path, directory: pathlib.Path, number: int,
                 review_runs: list[str]) -> bool:
    """Adds the runs of a round to the claim's record of runs.

    Args:
        root: Repository root.
        directory: The claim's results directory.
        number: The number of the round.
        review_runs: The runs of its review, in order, after the Researcher's.

    Returns:
        Whether the record changed.
    """
    research_run = json.loads(
        (directory /
         ledger.RECORD_NAME).read_text(encoding='utf-8')).get('research_run')
    runs = (unit_runs.research_runs(root, research_run)
            if isinstance(research_run, str) and research_run else [])
    return bool(
        unit_runs.record_runs(
            root, f'{paths.RESULTS_DIR}/{directory.name}',
            [(run_id, number) for run_id in [*runs, *review_runs]]))


def _record(context: pipeline.Context, repository: delivery.Repository,
            record: run_record.RunRecord, refutation: Refutation,
            files: list[str], directory: pathlib.Path, number: int,
            last: bool) -> Review:
    """Records the review in ``directory`` and makes the review commit."""
    path = directory / seal.CLAIM_REVIEW_FILE
    review = path.read_text(encoding='utf-8')
    recorded = _record_result(directory, record.run_id, review, last)
    _record_summary(directory, record, number, recorded, refutation,
                    _run_line(context.root, refutation.run_id))
    names = [ledger.RECORD_NAME, ledger.SUMMARY_NAME]
    if recorded.appended:
        names.append(sources.FILE_NAME)
    if _record_runs(context.root, directory, number,
                    [refutation.run_id, record.run_id]):
        names += [unit_runs.FILE_NAME, run_files.DIR_NAME]
    with pipeline.agent_delivery(context, repository) as committer:
        committer.commit(
            _message(directory.name, number, seal.verdict(path),
                     ledger.significance(path), record.run_id), files +
            [f'{paths.RESULTS_DIR}/{directory.name}/{name}' for name in names])
    problems = recorded.problems + _attention(directory.name, refutation,
                                              seal.verdict(path) or '')
    if unverified_sources(review) is None:
        problems += (
            f'{directory.name}: {path.name} has no section '
            f'"{SOURCES_HEADING}", or an empty one, so unverified_sources is '
            'as it was before the review',)
    return Review(record.run_id, problems, refutation)
