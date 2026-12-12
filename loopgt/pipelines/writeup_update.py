"""The new version of a published paper (``writeup``, ``update``).

A paper is written once, and the ledger goes on: a later result may
replace one of its theorems or strengthen it. With ``update``
``auto-writeup`` writes the paper's new version from what ``main`` holds,
on any machine:

*   Code reads the published version from the paper's folder, its title
    and its results from the README (``published``), and lists the results
    that a paper of the domain may cover which it does not, among those
    that changed since the last commit of the folder (``fresh``). With
    none, and no notes and no results that the operator names, nothing
    starts.
*   ``compare`` is asked in its update form: a Comparator keeps each
    published result that still holds unless a new one implies it, adds
    the new ones that belong to the paper's question, keeps the title
    unless what the paper shows changed, and says what changes, theorem by
    theorem. If it keeps the paper as it is, nothing more starts. With
    notes alone the new version keeps the published results and title
    (``keep``), and no Comparator runs; with the results that the operator
    names, none runs either.
*   The writer's first draft revises the published source, which is in
    its work tree; the verifier reads the whole as for any paper, and the
    paper is delivered on a branch of its own, ``writeup/<name>-<stamp>``.
    The README names the runs of every version.

The record of the task names the version of the folder that it updates,
the id of the folder's tree, so a command started again goes on with it,
and the next ``update`` after its merge starts the version after it.
"""

from collections.abc import Sequence
import pathlib

from loopgt.core import paths
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import writeups

# Who chose the results of a new version that keeps those of the last.
PUBLISHED = 'published'


def check(root: pathlib.Path, name: str, domain: str, update: bool) -> None:
    """Refuses a paper that exists without ``update``, and an update of
    one that does not, or of another domain.

    Raises:
        PipelineError: If so.
    """
    top = writeups.folder(name)
    exists = (root / top).exists()
    if exists and not update:
        raise pipeline.PipelineError(
            f'{top} exists: a paper is written once; --update writes its new '
            'version from the ledger, and `python -m loopgt build-writeup` '
            'builds it again')
    if not update:
        return
    if not exists:
        raise pipeline.PipelineError(
            f'{top} does not exist: leave --update out to write the paper')
    found = published(root, name)
    if found.domain != domain:
        raise pipeline.PipelineError(
            f'the paper {name} is one of the domain {found.domain}, not '
            f'{domain}')


def published(root: pathlib.Path, name: str) -> writeups.Facts:
    """Reads the published version of a paper from its README.

    Raises:
        PipelineError: If the work tree has no paper of that name whose
            README can be read.
    """
    path = root / writeups.folder(name) / writeups.README_NAME
    try:
        return writeups.parse_readme(name, path.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError, writeups.WriteupError) as error:
        raise pipeline.PipelineError(
            f'{writeups.folder(name)} holds no published paper whose README '
            f'can be read ({error}): leave --update out to write one'
        ) from error


def tree(repository: delivery.Repository, name: str) -> str:
    """The id of the tree of a paper's folder at HEAD: the version that an
    update starts from."""
    return repository.git('rev-parse', f'HEAD:{writeups.folder(name)}')


def fresh(root: pathlib.Path, repository: delivery.Repository, domain: str,
          facts: writeups.Facts) -> list[str]:
    """The results that a paper of the domain may cover and the published
    version does not, among those whose records changed since the last
    commit of the paper's folder."""
    last = repository.git('log', '-1', '--format=%H', '--',
                          writeups.folder(facts.name))
    changed = repository.git('diff', '--name-only', last, 'HEAD', '--',
                             f'{paths.RESULTS_DIR}/')
    touched = {
        pathlib.PurePosixPath(line).parts[1]
        for line in changed.splitlines()
        if len(pathlib.PurePosixPath(line).parts) > 2
    }
    return [
        row.result
        for row in writeups.candidates(root, domain)
        if row.result in touched and row.result not in facts.results
    ]


def begin(root: pathlib.Path, repository: delivery.Repository, name: str,
          domain: str, branch: str, wanted: bool) -> dict:
    """Returns what the record of a new version starts with: its
    ``update`` and its ``branch``.

    Args:
        root: Repository root, on ``main``.
        repository: The repository.
        name: The paper.
        domain: Its domain.
        branch: The branch of the paper's first version; the new one's
            adds a time stamp.
        wanted: Whether the operator asked for a new version whatever
            the ledger holds: with notes, or with the results to cover.

    Raises:
        PipelineError: If there is nothing to update.
    """
    facts = published(root, name)
    found = fresh(root, repository, domain, facts)
    top = writeups.folder(name)
    if not (found or wanted):
        raise pipeline.PipelineError(
            f'nothing to update in {top}: no result of the domain {domain} '
            'that a paper may cover was added or changed since its last '
            'commit. Give --notes to have its text revised')
    return {
        'update': {
            'tree': tree(repository, name),
            'commit': repository.git('log', '-1', '--format=%H', '--', top),
            'title': facts.title,
            'results': list(facts.results),
            'runs': list(facts.runs),
            'fresh': found
        },
        'branch': f'{branch}-{delivery.stamp()}'
    }


def keep(state: dict) -> None:
    """Gives a new version the results and the title of the published
    one."""
    update = state['update']
    state.update(title=update['title'],
                 results=list(update['results']),
                 chosen_by=PUBLISHED)


def runs(state: dict, run_ids: Sequence[str]) -> tuple[str, ...]:
    """The runs that made a paper: for a new version, those of the
    published one first."""
    return tuple(
        dict.fromkeys([*(state.get('update') or {}).get('runs', ()), *run_ids]))
