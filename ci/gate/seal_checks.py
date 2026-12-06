"""Seal checks: rules 4 and 5 of the review gate, on ``sealed.lock``.

``review_gate`` checks every segment of a pull request (``stages``). This
module checks what the segment does to ``sealed.lock`` (``loopgt.core.freeze``)
against its base, in a tree of the segment's last commit:

*   A seal that the segment adds or changes holds (rule 4 of
    ``review_gate``). The gate reads the record of a review run from the
    copy that the tree publishes, ``<unit>/runs/<run id>/run.json``
    (``run_files``, ``published_reader``), never from a machine's ``runs/``,
    which is not committed. A new or changed seal of a solution relies on
    exactly the effective calibrations of its challenge and of the
    conjecture it assumes.
*   The seal of a result that the segment touches still records its review,
    and a seal of a solution that it keeps, while its result has a checked
    status, still rests on evidence that counts: each record it relies on is
    effective, or the effective record of the same unit and kind attests the
    same bytes (``attestations.effective_for``), as when the challenge was
    sealed again on the same files.
*   A record that the segment appends is valid (``attestations.problems``),
    and the one of its unit and kind in force and valid at the tree. One of
    origin ``seal`` or ``attest`` is about the content that its unit is
    sealed with, at the seal's time or after it, and pins what its material
    imports now: ``freeze.check`` compares it.
*   No record that the segment appends is of origin ``migrate`` (rule 5 of
    ``review_gate``).

What a segment may append, and what a pipeline's stage may protect, are
``lock_rules``'s, which the check of protected files applies.
"""

import dataclasses
import json
import pathlib

from loopgt.core import attestations
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import ledger
from loopgt.records import run_files
from ci.gate import lock_rules

RUNS_NOTE = (
    'The ledger (status) checks that result.json names the research run and '
    'a different review run, and that a seal names the same review run.')


@dataclasses.dataclass
class Report:
    """What the checks found."""
    problems: list[str] = dataclasses.field(default_factory=list)
    notes: list[str] = dataclasses.field(default_factory=list)


def published_reader(root: pathlib.Path, unit: str) -> attestations.RunReader:
    """Returns a reader of the runs that a unit publishes in a tree.

    It reads ``<unit home>/runs/<run id>/run.json`` (``run_files``), which
    must name its run, and nothing else: the gate never reads the runs of
    the machine it runs on. It is the core's reader
    (``attestations.published_reader``), with which the ledger, the index
    and the site read runs too, so that they judge a record as the gate
    does.
    """
    return attestations.published_reader(root, unit)


def _run_role(run_id: object) -> str | None:
    """Reads the role from a run id ``<stamp>-<role>-<backend>-<hex>``."""
    parts = str(run_id).split('-')
    return parts[1] if len(parts) >= 4 else None


def check_seal(root: pathlib.Path, unit_name: str, entry: dict) -> list[str]:
    """Checks that a seal records an approving review that is present.

    Args:
        root: The pull request's tree.
        unit_name: The sealed unit.
        entry: Its entry in ``sealed.lock``.

    Returns:
        One message per problem.
    """
    try:
        unit = seal.parse_unit(unit_name)
    except seal.SealError as error:
        return [f'sealed.lock: {error}']
    if 'derived' in entry:
        return _check_derived_seal(root, unit, entry)
    review = entry.get('review') or {}
    expected_file = seal.review_file(unit)
    problems = []
    if review.get('file') != expected_file:
        problems.append(f'sealed.lock: {unit_name} names review file '
                        f'"{review.get("file")}", expected "{expected_file}"')
    path = root / expected_file
    if not path.is_file():
        problems.append(f'sealed.lock: {unit_name}: {expected_file} is '
                        'missing')
    elif freeze.digest(path) != review.get('sha256'):
        problems.append(f'sealed.lock: {unit_name}: {expected_file} differs '
                        'from the review recorded when the unit was sealed')
    elif seal.verdict(path) != seal.APPROVE:
        problems.append(f'sealed.lock: {unit_name}: {expected_file} does not '
                        f'end with "VERDICT: {seal.APPROVE}"')
    role = _run_role(review.get('run_id'))
    if role != unit.reviewer_role:
        problems.append(f'sealed.lock: {unit_name} was sealed on run '
                        f'"{review.get("run_id")}", which played "{role}", not '
                        f'"{unit.reviewer_role}"')
    return problems


def _check_derived_seal(root: pathlib.Path, unit: seal.Unit,
                        entry: dict) -> list[str]:
    """Checks a seal without a review (rule 4 of ``review_gate``)."""
    if unit.kind != seal.CLAIM:
        return [
            f'sealed.lock: {unit.name} is sealed without a review, but only '
            'a solution is'
        ]
    problems = [
        f'sealed.lock: {unit.name}: {problem}'
        for problem in solutions.check(root, unit.domain, unit.claim)
    ]
    if entry.get('review') is not None:
        problems.append(f'sealed.lock: {unit.name} is derived and names a '
                        'review')
    try:
        solution = solutions.load(root, unit.domain, unit.claim)
    except solutions.SolutionError:
        solution = None
    if problems or solution is None:
        return problems or [f'sealed.lock: {unit.name} is not a solution']
    derived = entry.get('derived') or {}
    value = None if solution.value is None else str(solution.value)
    if (derived.get('challenge'), derived.get('side'),
            derived.get('value')) != (solution.challenge, solution.side, value):
        problems.append(f'sealed.lock: {unit.name} records another challenge, '
                        'side or value than its claim')
    if derived.get('assuming') != solution.assuming:
        problems.append(f'sealed.lock: {unit.name} records another hypothesis '
                        'than its claim')
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        if seal.level(root, challenge) == seal.DRAFT:
            problems.append(f'sealed.lock: {unit.name} is sealed on the '
                            f'challenge {challenge}, which is a draft')
    return problems


def _differing(recorded: object, now: dict[str, str]) -> str:
    """Names the files in which two objects of path -> sha256 differ."""
    if not isinstance(recorded, dict):
        return 'it records none'
    names = sorted(name for name in set(recorded) | set(now)
                   if recorded.get(name) != now.get(name))
    return f'they differ in {", ".join(names)}'


def _run_problems(root: pathlib.Path, unit: seal.Unit,
                  entry: dict) -> list[str]:
    """Checks the published record of a seal's review run (rule 4), with the
    check that ``seal`` makes of it (``seal.content_review_problems``): a
    completed review of the unit's content by its reviewing role, a run of
    its own, that saw the content as sealed, perhaps with the material of a
    challenge's calibration, whose record checks it
    (``attestations.problems``), and what the content imports, and left the
    review that the seal names.
    """
    where = f'{freeze.SEAL_NAME}: {unit.name}'
    review = entry.get('review') if isinstance(entry.get('review'),
                                               dict) else {}
    run_id = str(review.get('run_id'))
    run = published_reader(root, unit.name)(run_id)
    if run is None:
        published = run_files.path(attestations.unit_home(unit.name), run_id,
                                   run_files.RECORD_NAME)
        return [
            f'{where}: the record of its review run, {published}, is not in '
            'the tree: a seal is delivered with the published record of the '
            'run that reviewed it'
        ]
    files = entry.get('files') if isinstance(entry.get('files'), dict) else {}
    imports = entry.get('imports') if isinstance(entry.get('imports'),
                                                 dict) else {}
    return [
        f'{where}: {problem}' for problem in seal.content_review_problems(
            root, unit, run_id, run, files, imports, review.get('sha256'))
    ]


def _effective(root: pathlib.Path, lock: freeze.Lock,
               challenge: str) -> str | None:
    """The key of a challenge's effective calibration, read with the runs
    that the tree publishes; None if it has none."""
    counted = attestations.effective(root, lock, challenge,
                                     attestations.CALIBRATION,
                                     published_reader(root, challenge))
    return None if counted is None else counted[0]


def _reliance_problems(root: pathlib.Path, unit: seal.Unit, entry: dict,
                       lock: freeze.Lock) -> list[str]:
    """Checks what a derived seal relies on (rule 4)."""
    where = f'{freeze.SEAL_NAME}: {unit.name}'
    try:
        solution = solutions.load(root, unit.domain, unit.claim)
    except solutions.SolutionError:
        return []  # The checks of the derived seal say so.
    if solution is None:
        return []
    wanted, problems = [], []
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        key = _effective(root, lock, challenge)
        if key is None:
            problems.append(f'{where}: {challenge} has no effective '
                            'calibration to rely on, read with the runs that '
                            'the tree publishes')
        else:
            wanted.append(key)
    if not problems and entry.get('relies_on') != sorted(wanted):
        problems.append(f'{where}: it relies on {entry.get("relies_on")!r}, '
                        'not on the effective calibrations of its challenges, '
                        f'{sorted(wanted)!r}')
    return problems


def _checked(root: pathlib.Path, name: str) -> bool:
    """Whether the result of a claim has a status that says a check passed
    (``ledger.CHECKED_STATUSES``), or a record that cannot be read."""
    path = (root / paths.RESULTS_DIR / name.partition(':')[2] /
            ledger.RECORD_NAME)
    try:
        record = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return True
    return not isinstance(
        record, dict) or record.get('status') in ledger.CHECKED_STATUSES


def kept_reliance_problems(root: pathlib.Path, name: str, entry: dict,
                           lock: freeze.Lock) -> list[str]:
    """Checks that a seal that a pull request keeps still rests on evidence
    that counts (module docstring), while its result says that a check
    passed.

    A result that the owner lowered to ``candidate``, so that its challenge
    may be revoked or changed (``docs/review_modes.md``, "Stale seals"),
    claims nothing that rests on the evidence, and its seal is left alone;
    the ledger fails it again if its status rises while the seal is stale.

    Args:
        root: The tree of the segment's last commit.
        name: The sealed unit.
        entry: Its entry, as the base has it.
        lock: The lock at the tree.

    Returns:
        One message per record relied on that no longer counts; none for a
        seal that relies on nothing, or whose result has no checked status.
    """
    relies_on = entry.get('relies_on')
    if relies_on is None or not _checked(root, name):
        return []
    where = f'{freeze.SEAL_NAME}: {name}'
    if not isinstance(relies_on, list) or not all(
            isinstance(key, str) for key in relies_on):
        return [f'{where}: its relies_on is not a list of keys']
    return [
        f'{where}: it relies on {key}, which is no longer effective, and no '
        'effective record of the same bytes replaced it, read with the runs '
        'that the tree publishes'
        for key in relies_on
        if attestations.effective_for(
            root, lock, key, published_reader(root, attestations.unit_of(key)))
        is None
    ]


def entry_problems(root: pathlib.Path, name: str, entry: dict,
                   lock: freeze.Lock) -> list[str]:
    """Applies rule 4 of ``review_gate`` to a seal that a pull request adds
    or changes.

    Args:
        root: The tree of the segment's last commit.
        name: The sealed unit.
        entry: Its entry.
        lock: The lock that holds it.

    Returns:
        One message per problem.
    """
    where = f'{freeze.SEAL_NAME}: {name}'
    try:
        unit = seal.parse_unit(name)
    except seal.SealError as error:
        return [f'{freeze.SEAL_NAME}: {error}']
    problems = check_seal(root, name, entry)
    try:
        files = seal.hashes(root, unit)
        imports = seal.imports(root, unit)
    except (seal.SealError, domains.DomainError) as error:
        return problems + [f'{where}: {error}']
    if entry.get('files') != files:
        problems.append(f'{where}: its files are not the content of {name} as '
                        f'it is: {_differing(entry.get("files"), files)}')
    if entry.get('imports') != imports:
        problems.append(f'{where}: its imports are not what {name} rests on '
                        f'now: {_differing(entry.get("imports"), imports)}')
    if 'derived' in entry:
        return problems + _reliance_problems(root, unit, entry, lock)
    return problems + _run_problems(root, unit, entry)


def _others_in_force(root: pathlib.Path, lock: freeze.Lock, key: str,
                     record: dict) -> list[str]:
    """The other records of a record's unit and kind that are in force and
    valid at the tree: a unit has one that counts, never two."""
    unit = str(record.get('unit'))
    reader = published_reader(root, unit)
    return [
        other for other, item in attestations.records(lock, unit,
                                                      str(record.get('kind')))
        if other != key and freeze.record_in_force(root, lock, other, item) and
        not attestations.problems(root, lock, other, item, reader)
    ]


def _appended_problems(root: pathlib.Path, lock: freeze.Lock, key: str,
                       record: dict) -> list[str]:
    """What a record that a pull request appends is at the tree, besides
    valid (rule 4): the one record of its unit and kind in force and valid;
    and, for a record of origin ``seal`` or ``attest``, about the content
    that its unit is sealed with, at the seal's time for ``seal`` and not
    earlier for ``attest``, with what its material imports now
    (``seal.material_imports``). So ``freeze.check`` compares it
    (``freeze.current_records``)."""
    if not isinstance(record, dict) or record.get('kind') == freeze.REVOKE:
        return []
    where = f'{freeze.SEAL_NAME}: {key}'
    others = _others_in_force(root, lock, key, record)
    found = [
        f'{where}: {", ".join(others)} of the same unit and kind is in force '
        'and valid too: a unit has one record of a kind that counts'
    ] if others else []
    origin = record.get('origin')
    if origin not in (attestations.SEAL, attestations.ATTEST):
        return found
    try:
        unit = seal.parse_unit(str(record.get('unit')))
        wanted = seal.material_imports(root, unit)
    except (seal.SealError, domains.DomainError) as error:
        return found + [f'{where}: {error}']
    entry = lock.units.get(unit.name) or {}
    if record.get('content') != entry.get('files'):
        found.append(f'{where}: it is about other content than the seal of '
                     f'{unit.name} holds')
    if origin == attestations.SEAL:
        untimely = record.get('recorded_at') != entry.get('sealed_at')
    else:
        recorded = freeze.read_time(record.get('recorded_at'))
        sealed = freeze.read_time(entry.get('sealed_at'))
        untimely = recorded is None or sealed is None or recorded < sealed
    if untimely:
        found.append(f'{where}: it is recorded at another time than the seal '
                     f'of {unit.name}, or before it')
    if record.get('imports') != wanted:
        found.append(f'{where}: its imports are not what the material of '
                     f'{unit.name} imports now: '
                     f'{_differing(record.get("imports"), wanted)}')
    return found


def _record_problems(root: pathlib.Path, before: freeze.Lock,
                     after: freeze.Lock) -> list[str]:
    """Checks the records that a pull request appends (rules 4 and 5)."""
    added = lock_rules.appended(before, after)
    problems = []
    for key, record in added.items():
        unit = record.get('unit') if isinstance(record, dict) else None
        if isinstance(record,
                      dict) and record.get('origin') == attestations.MIGRATE:
            problems.append(f'{freeze.SEAL_NAME}: {key}: a record of origin '
                            f'{attestations.MIGRATE} is never appended: the '
                            'one migration of the seals is done')
        problems += attestations.problems(root, after, key, record,
                                          published_reader(root, str(unit)))
        problems += _appended_problems(root, after, key, record)
    return problems


def check(root: pathlib.Path, base: str, touched: set[str]) -> Report:
    """Applies rules 4 and 5 of ``review_gate`` to a segment.

    Args:
        root: A tree of the segment's last commit.
        base: The commit the segment starts from.
        touched: The results that it touches.

    Returns:
        The problems and notes.
    """
    report = Report()
    try:
        before = lock_rules.lock_at(root, base)
    except lock_rules.LockError as error:
        report.problems.append(str(error))
        return report
    try:
        after = freeze.read_lock(root)
    except ValueError as error:
        report.problems.append(str(error))
        return report
    names = sorted(name for name, entry in after.units.items()
                   if before.units.get(name) != entry)
    for name in names:
        report.problems += entry_problems(root, name, after.units[name], after)
    kept = [
        name for name in sorted(after.units)
        if name not in names and name.partition(':')[2] in touched
    ]
    for name in kept:
        report.problems += check_seal(root, name, after.units[name])
        report.problems += kept_reliance_problems(root, name, after.units[name],
                                                  after)
    report.problems += _record_problems(root, before, after)
    if names or kept:
        report.notes.append(RUNS_NOTE)
    return report
