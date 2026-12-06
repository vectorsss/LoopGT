"""Seal checks: rules 4 and 5 of the review gate, on ``sealed.lock``.

``review_gate`` checks every segment of a pull request (``stages``). This
module checks what the segment does to ``sealed.lock`` (``loopgt.core.freeze``)
against its base, in a tree of the segment's last commit:

*   A seal that the segment adds or changes holds (rule 4 of
    ``review_gate``), and is in the current layout: it records no audit of a
    calibration, and the JSON file of a challenge it seals lists no
    calibration (transitional: removed in PR C). The gate reads the record
    of a review run from the copy that the tree publishes,
    ``<unit>/runs/<run id>/run.json`` (``run_files``, ``published_reader``),
    never from a machine's ``runs/``, which is not committed. A new or
    changed seal of a solution relies on exactly the effective calibrations
    of its challenge and of the conjecture it assumes.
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
*   A seal that changes and records no ``imports`` at the base is migrated
    exactly (rule 5 of ``review_gate``, ``loopgt.core.migration``).
    Transitional: removed in PR C.

What a segment may append, and what a pipeline's stage may protect, are
``lock_rules``'s, which the check of protected files applies.
"""

from collections.abc import Callable, Sequence
import dataclasses
import json
import pathlib

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import migration
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import ledger
from loopgt.records import run_files
from ci.gate import lock_rules
from ci import git

RUNS_NOTE = (
    'The ledger (status) checks that result.json names the research run and '
    'a different review run, and that a seal names the same review run.')
# The index of the results (``loopgt.records.ledger.INDEX_PATH``).
_INDEX_PATH = f'{paths.RESULTS_DIR}/README.md'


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
        seal that relies on nothing, whose result has no checked status, or
        that records no imports, which was made before records existed
        (transitional: removed in PR C).
    """
    relies_on = entry.get('relies_on')
    if 'imports' not in entry or relies_on is None or not _checked(root, name):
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


def _legacy_problems(root: pathlib.Path, unit: seal.Unit,
                     entry: dict) -> list[str]:
    """What no seal made since the records of evidence holds, and
    ``seal.seal`` refuses: the audit of a calibration inside the seal, and
    the seal of a challenge whose JSON file lists its calibration (rule 4).
    Only the migration of a seal made before keeps them for a while (rule
    5). Transitional: removed in PR C."""
    where = f'{freeze.SEAL_NAME}: {unit.name}'
    found = []
    if challenges.CALIBRATION in entry:
        found.append(f'{where}: it records the audit of a calibration, as '
                     'seals did before the records of evidence: a calibration '
                     'is recorded apart (attestations)')
    if unit.kind == seal.CHALLENGE and challenges.legacy_calibration(
            root, unit.domain, unit.question):
        found.append(
            f'{where}: its JSON file lists its calibration, which '
            'no seal holds since the records of evidence: move it to '
            f'{challenges.calibration_json(unit.domain, unit.question)}')
    return found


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
    problems = check_seal(root, name, entry) + _legacy_problems(
        root, unit, entry)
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


Reader = Callable[[str], bytes | None]


def _tree_reader(root: pathlib.Path) -> Reader:
    """Reads the files of a tree, as ``migration.expected`` takes them."""

    def read(name: str) -> bytes | None:
        try:
            return (root / name).read_bytes() if (root /
                                                  name).is_file() else None
        except OSError:
            return None

    return read


def _relied(root: pathlib.Path, unit: seal.Unit, entry: dict,
            lock: freeze.Lock) -> list[str]:
    """What a derived seal relies on once it is migrated.

    Raises:
        migration.MigrationError: If a challenge has no effective
            calibration.
    """
    if 'derived' not in entry or unit.kind != seal.CLAIM:
        return []
    try:
        solution = solutions.load(root, unit.domain, unit.claim)
    except solutions.SolutionError as error:
        raise migration.MigrationError(str(error)) from error
    if solution is None:
        raise migration.MigrationError(f'{unit.name} is derived and no '
                                       'solution')
    keys = []
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        key = _effective(root, lock, challenge)
        if key is None:
            raise migration.MigrationError(f'{challenge} has no effective '
                                           'calibration to rely on')
        keys.append(key)
    return keys


def _proofs(record: object) -> dict | None:
    """The proofs that a record's audit names, if it names them."""
    audit = record.get('audit') if isinstance(record, dict) else None
    proofs = audit.get('proofs') if isinstance(audit, dict) else None
    return proofs if isinstance(proofs, dict) else None


def _migrated(root: pathlib.Path, base: str, name: str, before: freeze.Lock,
              after: freeze.Lock) -> tuple[dict, dict | None]:
    """Recomputes the migration of one seal (rule 5).

    The record's proofs are taken from the pull request's own record, whose
    form ``attestations.problems`` checks: they are no part of the base.

    Raises:
        migration.MigrationError, seal.SealError, domains.DomainError,
            ValueError, KeyError, TypeError: If it cannot be recomputed.
    """
    unit = seal.parse_unit(name)
    entry = before.units[name]

    def base_read(path: str) -> bytes | None:
        return git.show(root, base, path)

    found = (seal.imports(root, unit), seal.material_imports(root, unit),
             _relied(root, unit, entry, after))
    wanted, record = migration.expected(name, entry, base_read,
                                        _tree_reader(root), *found)
    if record is None:
        return wanted, None
    proofs = _proofs(after.attestations.get(attestations.key_of(record)))
    return migration.expected(name, entry, base_read, _tree_reader(root),
                              *found, proofs)


def _migration_problems(root: pathlib.Path, base: str, before: freeze.Lock,
                        after: freeze.Lock,
                        names: Sequence[str]) -> tuple[list[str], dict]:
    """Checks the seals that change and record no imports at the base.

    Returns:
        The problems, and the records of origin ``migrate`` that their
        migration appends, by key.
    """
    problems, records = [], {}
    for name in names:
        where = f'{freeze.SEAL_NAME}: {name}'
        try:
            wanted, record = _migrated(root, base, name, before, after)
        except (migration.MigrationError, seal.SealError, domains.DomainError,
                ValueError, KeyError, TypeError) as error:
            problems.append(
                f'{where}: its seal changes and records no imports at the '
                'base, so the pull request may only migrate it, and it is no '
                f'migration: {error}')
            continue
        if after.units[name] != wanted:
            problems.append(
                f'{where}: its seal changes and records no imports at the '
                'base, so the pull request may only migrate it, and it is not '
                'what the migration of the seals makes of it')
        if record is not None:
            records[attestations.key_of(record)] = record
    return problems, records


def _json_at(read: Reader, name: str) -> object:
    try:
        return json.loads(read(name) or b'')
    except ValueError:
        return None


def _rewritten(root: pathlib.Path, base: str, path: str) -> bool:
    """Whether a path is the JSON file of a challenge whose calibration the
    pull request moves to ``calibration.json``, or that file, as the
    migration of the seals writes them."""
    parts = path.split('/')
    if (len(parts) not in (4, 5) or parts[0] != paths.DOMAINS_DIR or
            parts[2] != challenges.DIR):
        return False
    domain = parts[1]
    question = (parts[3].removesuffix('.json') if len(parts) == 4 else parts[3])
    if path not in (challenges.json_file(domain, question),
                    challenges.calibration_json(domain, question)):
        return False

    def base_read(name: str) -> bytes | None:
        return git.show(root, base, name)

    head_read = _tree_reader(root)
    before = _json_at(base_read, challenges.json_file(domain, question))
    if not isinstance(before, dict) or challenges.CALIBRATION not in before:
        return False
    rest = {
        key: value
        for key, value in before.items()
        if key != challenges.CALIBRATION
    }
    return (
        _json_at(head_read, challenges.json_file(domain, question)) == rest and
        _json_at(head_read, challenges.calibration_json(domain, question)) == {
            'challenge': f'{domain}@{question}',
            'targets': before[challenges.CALIBRATION]
        })


def _path_problems(root: pathlib.Path, base: str,
                   changed: Sequence[str]) -> list[str]:
    """What a pull request that migrates seals changes beside them."""
    return [
        f'{path}: a pull request that migrates the seals changes nothing but '
        f'{freeze.SEAL_NAME}, the JSON files of the challenges whose '
        'calibration it moves, the calibration.json they move it to, and the '
        'index'
        for path in sorted(changed)
        if path not in (freeze.SEAL_NAME,
                        _INDEX_PATH) and not _rewritten(root, base, path)
    ]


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
                     after: freeze.Lock, migrated: dict) -> list[str]:
    """Checks the records that a pull request appends (rules 4 and 5)."""
    added = lock_rules.appended(before, after)
    problems = []
    for key, record in added.items():
        unit = record.get('unit') if isinstance(record, dict) else None
        problems += attestations.problems(root, after, key, record,
                                          published_reader(root, str(unit)))
        problems += _appended_problems(root, after, key, record)
    for key in sorted(
            set(migrated) |
        {
            key for key, record in added.items() if isinstance(record, dict) and
            record.get('origin') == attestations.MIGRATE
        }):
        if key not in added:
            problems.append(f'{freeze.SEAL_NAME}: {key}: the migration of the '
                            'seals appends this record, which is missing')
        elif key not in migrated:
            problems.append(f'{freeze.SEAL_NAME}: {key}: a record of origin '
                            f'{attestations.MIGRATE} is appended only by the '
                            'migration of a seal that records the audit of '
                            'its calibration')
        elif added[key] != migrated[key]:
            problems.append(f'{freeze.SEAL_NAME}: {key}: it is not the record '
                            'that the migration of the seals appends')
    return problems


def check(root: pathlib.Path, base: str, changed: Sequence[str],
          touched: set[str]) -> Report:
    """Applies rules 4 and 5 of ``review_gate`` to a segment.

    Args:
        root: A tree of the segment's last commit.
        base: The commit the segment starts from.
        changed: The paths that the segment changes.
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
    # The seals that rule 5 migrates, transitional: removed in PR C.
    legacy = [
        name for name in names
        if name in before.units and 'imports' not in before.units[name]
    ]
    for name in names:
        if name not in legacy:
            report.problems += entry_problems(root, name, after.units[name],
                                              after)
    kept = [
        name for name in sorted(after.units)
        if name not in names and name.partition(':')[2] in touched
    ]
    for name in kept:
        report.problems += check_seal(root, name, after.units[name])
        report.problems += kept_reliance_problems(root, name, after.units[name],
                                                  after)
    migrated = {}
    if legacy:
        found, migrated = _migration_problems(root, base, before, after, legacy)
        report.problems += found + _path_problems(root, base, changed)
    report.problems += _record_problems(root, before, after, migrated)
    if names or kept:
        report.notes.append(RUNS_NOTE)
    return report
