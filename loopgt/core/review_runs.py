"""The review run that a seal or a record of evidence rests on.

A seal rests on a completed run of the unit's reviewing role that reviewed
the unit's content, and a record of origin ``attest`` on one that reviewed
its material alone (``seal``, ``attestations``). Each is a run of its own,
which no other run started. This module reads the record of such a run on
this machine, ``runs/<id>/run.json``, and says what it lacks; the checks of
a record read the copy that the repository publishes (``attestations``).
``seal`` names ``content_review_problems`` as its own, for the gate.
"""

import json
import pathlib

from loopgt.core import attestations
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import units

_RUN_RECORD = 'run.json'


def run_problems(unit: units.Unit, run_id: str, run: dict) -> list[str]:
    """Says what a review run lacks to back anything about a unit: it is a
    completed run of the unit's reviewing role on the unit, and one of its
    own, which no other run started (``parent_run``)."""
    found = []
    if run.get('role') != unit.reviewer_role:
        found.append(f'run {run_id} played "{run.get("role")}", but '
                     f'{unit.name} needs a review by "{unit.reviewer_role}"')
    if run.get('status') != 'completed':
        found.append(f'review run {run_id} has status "{run.get("status")}"')
    if run.get('reviewed_unit') != unit.name:
        found.append(f'run {run_id} reviewed "{run.get("reviewed_unit")}", '
                     f'not {unit.name}: start the review with --unit '
                     f'{unit.name}')
    if run.get('parent_run') is not None:
        found.append(f'review run {run_id} was started inside the run '
                     f'{run.get("parent_run")}: a review that a seal or a '
                     'record rests on is a run of its own')
    return found


def read_run(root: pathlib.Path, run_id: str) -> dict:
    """Reads the record of a run of this machine."""
    try:
        record = json.loads((root / paths.RUNS_DIR / run_id /
                             _RUN_RECORD).read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        raise units.SealError(
            f'cannot read review run {run_id}: {error}') from error
    if not isinstance(record, dict):
        raise units.SealError(f'cannot read review run {run_id}: not an object')
    return record


def read_review(root: pathlib.Path, unit: units.Unit, run_id: str) -> dict:
    """Loads and validates the run record of the review (``run_problems``)."""
    record = read_run(root, run_id)
    problems = run_problems(unit, run_id, record)
    if problems:
        raise units.SealError('; '.join(problems))
    return record


def kind_problem(unit: units.Unit, run: dict, run_id: str,
                 review_kind: str) -> str | None:
    """Says whether a review run did not record what it saw, or saw another
    kind of review."""
    if (run.get('review_kind') is None or
            not isinstance(run.get('reviewed_imports'), dict) or
            not isinstance(run.get('reviewed_files'), dict)):
        return (f'review run {run_id} did not record what it reviewed and '
                'what that imports, as runs made before this version did not: '
                f'review {unit.name} again')
    if run['review_kind'] != review_kind:
        return (f'review run {run_id} reviewed the {run["review_kind"]} of '
                f'{unit.name}, not its {review_kind}')
    return None


def check_verdict(path: pathlib.Path, name: str) -> None:
    """Checks that a review file approves."""
    found = units.verdict(path)
    if found != units.APPROVE:
        raise units.SealError(
            f'{name} does not end with "{units.VERDICT_PREFIX} '
            f'{units.APPROVE}" (found: {found or "no verdict"})')


def check_digest(path: pathlib.Path, name: str, run: dict, run_id: str) -> None:
    """Checks that a review file approves and is the one the run left."""
    check_verdict(path, name)
    if run.get('review_sha256') != freeze.digest(path):
        raise units.SealError(
            f'{name} is not the review that run {run_id} left '
            'when it ended. Review again')


def content_review_problems(root: pathlib.Path, unit: units.Unit, run_id: str,
                            run: dict, files: dict, found_imports: dict,
                            review_sha256: object) -> list[str]:
    """Says what a run lacks to be the review that a seal of a unit's
    content rests on (condition 3 of ``seal``'s docstring).

    ``seal`` asks it of the record of the run on this machine, with the
    unit's files as they are, and the gate of the record that the tree
    publishes, with what the seal holds (``ci/gate/seal_checks.py``).

    Args:
        root: Repository root.
        unit: The unit.
        run_id: The run's id.
        run: The record of the run.
        files: The content's digests that the seal holds.
        found_imports: What the content imports, with digests, as the seal
            holds it.
        review_sha256: The digest of the review file that the seal names.

    Returns:
        One message per problem: the run is not a review of the unit's
        content of its own (``run_problems``), or did not see exactly these
        files and imports, a challenge's material and what it imports
        besides, or did not leave this review.
    """
    found = run_problems(unit, run_id, run)
    problem = kind_problem(unit, run, run_id, attestations.CONTENT_REVIEW)
    if problem:
        return found + [problem]
    reviewed, seen = run['reviewed_files'], run['reviewed_imports']
    try:
        material = set(units.material_files(root, unit))
    except domains.DomainError:
        material = set()
    if {
            name: reviewed.get(name) for name in files
    } != files or not set(reviewed) - set(files) <= material:
        found.append(f'its files changed since review run {run_id} started. '
                     'Review the current files again')
    if {
            name: seen.get(name) for name in found_imports
    } != found_imports or (unit.kind != units.CHALLENGE and
                           seen != found_imports):
        found.append(f'the files it imports changed since review run {run_id} '
                     'started. Review it again')
    if run.get('review_sha256') != review_sha256:
        found.append(
            f'{units.review_file(unit)} is not the review that run {run_id} '
            'left when it ended. Review again')
    return found


def check_content_review(root: pathlib.Path, unit: units.Unit,
                         run_id: str) -> tuple[dict, dict, dict]:
    """Checks condition 3 of ``seal``'s docstring, and that the review
    approves. Returns the run's record, the content and its imports."""
    run = read_run(root, run_id)
    files, found = units.hashes(root, unit), units.imports(root, unit)
    path = root / units.review_file(unit)
    problems = content_review_problems(
        root, unit, run_id, run, files, found,
        freeze.digest(path) if path.is_file() else None)
    if problems:
        raise units.SealError(f'{unit.name}: {"; ".join(problems)}')
    check_verdict(path, units.review_file(unit))
    return run, files, found
