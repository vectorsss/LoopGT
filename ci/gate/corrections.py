"""Corrections of the prose of a sealed result (``review_gate``, rule 6).

A recheck can find that a sealed or frozen result says something of a
source that the source's text contradicts. When that is prose alone,
``python -m loopgt correct`` changes the prose and has the change reviewed
on its own (``loopgt.pipelines.correct``); the seal, ``review.md`` and the
claim's statement stay. A pull request that changes the prose of such a
result alone, ``claim.md`` and ``evidence.md`` (``CORRECTABLE``;
``summary.md`` is bookkeeping, and source records only grow), and leaves
its ``review.md`` as it is, is a correction (``is_correction``). Rule 2 of
the gate holds for any other change. A correction holds in this form alone
(``problems``):

1.  A later commit changes ``results/<id>/review_correction.md`` (``FILE``),
    which ends with ``VERDICT: APPROVE``.
2.  The pull request adds to ``results/<id>/runs.json`` a completed run of
    the Reviewer, published with the result, whose prompt asked for that
    file.
"""

from collections.abc import Sequence
import json
import pathlib

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs
from ci import git

FILE = 'review_correction.md'
CORRECTABLE = frozenset({'claim.md', 'evidence.md'})
_REVIEWER = 'reviewer'
_COMPLETED = 'completed'


def settled(root: pathlib.Path, result_id: str) -> bool:
    """Whether a result's claim is sealed or frozen in a tree."""
    try:
        record = json.loads((root / paths.RESULTS_DIR / result_id /
                             ledger.RECORD_NAME).read_text(encoding='utf-8'))
        domain = record['domain']
    except (OSError, ValueError, KeyError, TypeError):
        return False
    claim = f'{paths.DOMAINS_DIR}/{domain}/claims/{result_id}.json'
    return (f'{domain}:{result_id}' in freeze.read_seals(root) or
            claim in freeze.frozen_locked(root))


def _entries(root: pathlib.Path, revision: str | None, path: str) -> list[dict]:
    """The entries of a record of runs, in the tree or at a revision; none
    if it is missing or unreadable."""
    if revision is None:
        file = root / path
        text = file.read_text(encoding='utf-8') if file.is_file() else None
    else:
        content = git.show(root, revision, path)
        text = None if content is None else content.decode('utf-8', 'replace')
    try:
        return unit_runs.parse(text) if text is not None else []
    except unit_runs.RunsError:
        return []


def _review_run(root: pathlib.Path, base: str, result_id: str) -> bool:
    """Whether the pull request records a completed run of the Reviewer that
    was asked for the result's ``FILE`` (step 3)."""
    home = f'{paths.RESULTS_DIR}/{result_id}'
    record = f'{home}/{unit_runs.FILE_NAME}'
    known = {entry.get('run_id') for entry in _entries(root, base, record)}
    wanted = f'{home}/{FILE}'
    for entry in _entries(root, None, record):
        run_id = entry.get('run_id')
        if (run_id in known or entry.get('role') != _REVIEWER or
                entry.get('outcome') != _COMPLETED):
            continue
        prompt = root / run_files.path(home, str(run_id), run_files.PROMPT_NAME)
        if prompt.is_file() and wanted in prompt.read_text(encoding='utf-8'):
            return True
    return False


def is_correction(result_id: str, changed: Sequence[str]) -> bool:
    """Whether the reviewed files that a pull request changes are the prose
    of the result alone."""
    prefix = f'{paths.RESULTS_DIR}/{result_id}/'
    return bool(changed) and all(
        path.startswith(prefix) and path[len(prefix):] in CORRECTABLE
        for path in changed)


def problems(root: pathlib.Path, base: str, result_id: str,
             reviewed: Sequence[tuple[int, str]],
             reviews: Sequence[int]) -> list[str]:
    """What is wrong with a correction of a sealed result's prose.

    Args:
        root: A work tree of the pull request's head commit.
        base: The commit the pull request started from.
        result_id: The result, whose claim is sealed or frozen.
        reviewed: The reviewed files of the result that the pull request
            changes, its prose alone (``is_correction``), each with the
            position of its commit, from 0.
        reviews: The positions of the commits that change the result's
            ``FILE``.

    Returns:
        The problems; none for a correction that holds.
    """
    prefix = f'{paths.RESULTS_DIR}/{result_id}/'
    found = []
    path = prefix + FILE
    if not reviews or max(reviews) <= max(index for index, _ in reviewed):
        found.append(
            f'{result_id}: a correction of its prose needs {path}, changed in '
            'a later commit than the correction (python -m loopgt correct)')
    elif seal.verdict(root / path) != seal.APPROVE:
        found.append(f'{result_id}: {path} must end with "VERDICT: '
                     f'{seal.APPROVE}" (found: {seal.verdict(root / path)})')
    if not _review_run(root, base, result_id):
        found.append(
            f'{result_id}: the pull request records in {prefix}'
            f'{unit_runs.FILE_NAME} no completed run of the Reviewer that was '
            f'asked for {path} (python -m loopgt correct)')
    return found
