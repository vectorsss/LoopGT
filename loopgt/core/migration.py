"""The one migration of the seals to schema 2. Transitional: removed in PR C.

Seals made before ``attestations`` existed record no imports, and a
challenge in the legacy layout lists its calibration in its JSON file and
keeps the audit of it in its seal's entry (``units``). ``migrate`` moves a
repository to schema 2 once. ``expected`` recomputes the migration of one
entry from the bytes of the revision before it, so that the gate can accept
exactly that change of a seal and nothing else. Both go when no legacy seal
is left.

What ``migrate`` does
=====================

It refuses, and leaves the repository as it was, unless:

*   ``freeze.check`` is clean;
*   the record of the review run of every seal can be read as the
    repository publishes it (``attestations.published_reader``), as the
    gate reads it;
*   no sealed unit imports a calibration's module, and every module that a
    sealed unit or the calibration of a sealed challenge reaches belongs to
    a unit (``units.imports``);
*   no challenge in the legacy layout is frozen, or has a
    ``calibration.json`` already;
*   the trusted revision of the history check resolves to a commit, unless
    the caller skips that check explicitly.

It computes the migration on a copy of what it reads, in a temporary
folder: the lock files, the frozen files, ``domains/`` and ``lean/``. It
reads the records of runs as the repository publishes them, never this
machine's, and writes into the repository only once every check passed,
and never with ``check_only``. Then, in that copy:

1.  Every challenge in the legacy layout, sealed or a draft, gets its
    ``<question>/calibration.json`` with the targets verbatim, and its JSON
    file is written again without ``calibration``, in the repository's JSON
    format. The JSON is what it was but for that key.
2.  The entry of every sealed one keeps its content but ``Calibration.lean``,
    with the digest of its JSON file now, and loses ``calibration``. A
    record of origin ``migrate`` takes the audit over (``expected``): at the
    entry's ``sealed_at``, about the new content, with the digests of the
    material and of the proofs now, the seal's review, the theorems the
    audit proved, and under ``migrated_from`` the files that the review saw.
3.  Every entry gets ``imports``, the digests now, after the rewrite, and
    every derived entry ``relies_on``, the keys of the effective
    calibrations of its challenge and of the conjecture it assumes.
4.  The history is compared and reported: for every entry and every file it
    imports, if the review run's ``base_commit`` is reachable from the
    trusted revision, ``origin/main`` by default, the file there with the
    file as the review could have seen it: as it is now, or for a file that
    the migration rewrites, as it was before. A file that differs refuses
    the migration, unless its unit is accepted; one that cannot be compared
    is listed, with why: a commit unknown here or one that the trusted
    revision does not reach.

``sealed_at``, ``review``, ``derived``, ``kind`` and ``domain`` never change,
and an entry that has ``imports`` is left alone, so a second run changes
nothing. The migration is computed with the functions that check its result
later.
"""

from collections.abc import Callable, Collection, Mapping, Sequence
import dataclasses
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.core import units

# Reads a file of a revision by its path from the root: bytes, or None.
Reader = Callable[[str], bytes | None]
# Files by their paths from the root: their bytes, or None for none.
_Contents = Mapping[str, bytes | None]

SAME = 'same'
DIFFERENT = 'different'
UNVERIFIABLE = 'unverifiable'
_TRUSTED = 'origin/main'
# A commit as a run records it.
_COMMIT = re.compile(r'[0-9a-f]{7,64}')


class MigrationError(ValueError):
    """An entry's migration cannot be computed from the revisions given."""


@dataclasses.dataclass(frozen=True)
class Verdict:
    """What the history says of one file that a seal imports.

    Attributes:
        unit: The sealed unit.
        file: The file it imports, from the root.
        status: ``same``, ``different`` or ``unverifiable``.
        detail: The commit compared with, or why none was.
    """
    unit: str
    file: str
    status: str
    detail: str = ''


@dataclasses.dataclass
class Report:
    """What a migration changed, found and refused.

    Attributes:
        changed: One line per change: a file written, an entry or a record.
        history: The verdict of the history on each file a seal imports.
        problems: Why the migration is refused; empty if it is not.
    """
    changed: list[str] = dataclasses.field(default_factory=list)
    history: list[Verdict] = dataclasses.field(default_factory=list)
    problems: list[str] = dataclasses.field(default_factory=list)


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def json_text(value: object) -> str:
    """Returns JSON in the repository's format for records and challenges."""
    return json.dumps(value, indent=2, ensure_ascii=False) + '\n'


def _load_json(read: Reader, name: str) -> object:
    data = read(name)
    if data is None:
        raise MigrationError(f'{name} does not exist')
    try:
        return json.loads(data)
    except ValueError as error:
        raise MigrationError(f'{name} is not JSON: {error}') from error


def _calibration_file(unit: units.Unit, files: Mapping[str, str]) -> str:
    """The legacy entry's ``Calibration.lean``, among its files."""
    suffix = (f'/{challenges.LEAN_DIR}/{units.camel_case(unit.question)}/'
              f'{challenges.CALIBRATION_LEAN}.lean')
    found = [name for name in files if name.endswith(suffix)]
    if len(found) != 1:
        raise MigrationError(f'{unit.name}: its seal does not hold one '
                             f'Calibration.lean among its files')
    return found[0]


def _legacy_targets(unit: units.Unit, read: Reader) -> list | None:
    """The targets that a challenge's JSON file lists, or None if it lists
    none (it is not in the legacy layout)."""
    if unit.kind != units.CHALLENGE:
        return None
    raw = _load_json(read, challenges.json_file(unit.domain, unit.question))
    if not isinstance(raw, dict) or challenges.CALIBRATION not in raw:
        return None
    return raw[challenges.CALIBRATION]


def _moved(unit: units.Unit, base_files: Mapping[str, str], base_read: Reader,
           head_read: Reader) -> tuple[dict, dict] | None:
    """Checks that the head moved a legacy calibration out of the JSON
    file, and changed nothing else of it.

    Returns:
        None if the base lists no calibration in the JSON file; otherwise
        the unit's files after the migration, and the material's.
    """
    targets = _legacy_targets(unit, base_read)
    if targets is None:
        return None
    statements = _calibration_file(unit, base_files)
    name = challenges.json_file(unit.domain, unit.question)
    base = _load_json(base_read, name)
    without = {
        key: value
        for key, value in base.items()
        if key != challenges.CALIBRATION
    }
    if _load_json(head_read, name) != without:
        raise MigrationError(f'{name} is not its base version without '
                             f'"{challenges.CALIBRATION}"')
    listed = challenges.calibration_json(unit.domain, unit.question)
    if _load_json(head_read, listed) != {
            'challenge': unit.name,
            'targets': targets
    }:
        raise MigrationError(f'{listed} does not hold the targets that the '
                             'base version of the JSON file lists')
    files = {
        key: (_sha(head_read(name)) if key == name else value)
        for key, value in sorted(base_files.items())
        if key != statements
    }
    return files, {
        listed: _sha(head_read(listed)),
        statements: base_files[statements]
    }


def expected(
    unit_name: str,
    base_entry: Mapping,
    base_read: Reader,
    head_read: Reader,
    imports: Mapping[str, str],
    material_imports: Mapping[str, str] | None = None,
    relies_on: Sequence[str] = (),
    proofs: Mapping[str, str] | None = None,
) -> tuple[dict, dict | None]:
    """Recomputes the migration of one seal entry (module docstring).

    Pure: it reads nothing but what the readers return.

    Args:
        unit_name: The sealed unit.
        base_entry: Its entry before the migration, without ``imports``.
        base_read: Reads a file of the revision before the migration.
        head_read: Reads a file of the revision after it.
        imports: What the unit's content rests on after it
            (``units.imports``).
        material_imports: For a challenge in the legacy layout, what its
            calibration's statements import after it
            (``units.material_imports``).
        relies_on: For a derived entry, the keys of the effective
            calibrations of its challenge and of its hypothesis.
        proofs: For a challenge in the legacy layout whose seal records the
            audit, the digests of its calibration's proofs.

    Returns:
        The migrated entry, and the record of origin ``migrate`` that takes
        the audit over, or None if the entry recorded none.

    Raises:
        MigrationError: If the entry has ``imports`` already, or the head is
            not the migration of the base.
    """
    if 'imports' in base_entry:
        raise MigrationError(f'{unit_name} has imports: it is migrated')
    entry = {
        key: value
        for key, value in base_entry.items()
        if key != challenges.CALIBRATION
    }
    entry['imports'] = dict(sorted(imports.items()))
    if 'derived' in base_entry:
        entry['relies_on'] = sorted(relies_on)
    moved = _moved(units.parse_unit(unit_name), base_entry['files'], base_read,
                   head_read)
    if moved is None:
        return entry, None
    entry['files'], material = moved
    audit = base_entry.get(challenges.CALIBRATION)
    if not isinstance(audit, dict):
        return entry, None
    return entry, {
        'kind': attestations.CALIBRATION,
        'unit': unit_name,
        'origin': attestations.MIGRATE,
        'recorded_at': attestations.canonical_time(base_entry['sealed_at']),
        'content': entry['files'],
        'imports': dict(sorted((material_imports or {}).items())),
        'files': material,
        'review': base_entry['review'],
        'audit': {
            'proofs': dict(sorted((proofs or {}).items())),
            'proved': audit
        },
        'migrated_from': dict(base_entry['files']),
    }


def _reader(root: pathlib.Path) -> Reader:
    """Reads the files below a root as they are now."""

    def read(name: str) -> bytes | None:
        path = root / name
        try:
            return path.read_bytes() if path.is_file() else None
        except OSError:
            return None

    return read


def _legacy_challenges(root: pathlib.Path) -> list[units.Unit]:
    """Every challenge in the legacy layout, sealed or a draft."""
    found = []
    for name in domains.list_names(root):
        for question in challenges.ids(root / paths.DOMAINS_DIR / name):
            if challenges.is_valid_question(
                    question) and challenges.legacy_calibration(
                        root, name, question):
                found.append(units.parse_unit(f'{name}@{question}'))
    return found


def _preflight(root: pathlib.Path, lock: freeze.Lock,
               legacy: Sequence[units.Unit]) -> list[str]:
    """The conditions of the module docstring under which it runs."""
    problems = []
    frozen = freeze.frozen_locked(root)
    for unit in legacy:
        listed = challenges.calibration_json(unit.domain, unit.question)
        if (root / listed).exists():
            problems.append(f'{unit.name}: its JSON file lists a calibration '
                            f'and {listed} exists')
        if challenges.json_file(unit.domain, unit.question) in frozen:
            problems.append(f'{unit.name} is frozen: a human migrates it')
    for name, entry in sorted(lock.units.items()):
        if 'imports' in entry:
            continue
        review = entry.get('review')
        if isinstance(review, dict) and attestations.published_reader(
                root, name)(str(review.get('run_id'))) is None:
            problems.append(f'{name}: the record of its review run '
                            f'{review.get("run_id")} is not published in '
                            f'{attestations.unit_home(name)}/{paths.RUNS_DIR}/')
        try:
            unit = units.parse_unit(name)
            units.imports(root, unit)
            units.material_imports(root, unit)
        except (units.SealError, domains.DomainError) as error:
            problems.append(f'{name}: {error}')
    return problems


def _rewrite(root: pathlib.Path, unit: units.Unit, report: Report) -> None:
    """Moves a legacy calibration to ``calibration.json`` (step 1), and
    checks that the challenge reads as before, from the new files."""
    name = challenges.json_file(unit.domain, unit.question)
    raw = json.loads((root / name).read_text(encoding='utf-8'))
    try:
        before = challenges.parse(raw, unit.domain, unit.question)
    except challenges.ChallengeError:
        before = None
    targets = raw.pop(challenges.CALIBRATION)
    listed = challenges.calibration_json(unit.domain, unit.question)
    (root / listed).parent.mkdir(parents=True, exist_ok=True)
    (root / listed).write_text(json_text({
        'challenge': unit.name,
        'targets': targets
    }),
                               encoding='utf-8')
    (root / name).write_text(json_text(raw), encoding='utf-8')
    report.changed += [
        f'wrote {listed}', f'wrote {name} without "{challenges.CALIBRATION}"'
    ]
    try:
        after = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        after = error
    if json.loads(
        (root /
         name).read_text(encoding='utf-8')) != raw or (before is not None and
                                                       after != before):
        report.problems.append(f'{unit.name} does not read as before once '
                               f'its calibration is in {listed}')


def _proofs(root: pathlib.Path, unit: units.Unit) -> dict[str, str]:
    folder = challenges.calibration_proof_dir(domains.load(root, unit.domain),
                                              unit.question)
    return {
        name: freeze.digest(root / name)
        for name in freeze.expand_entries(root, [folder])
    }


def _relied_on(root: pathlib.Path, lock: freeze.Lock, name: str,
               report: Report) -> list[str]:
    """The keys of the effective calibrations a derived entry rests on."""
    domain, _, claim = name.partition(':')
    try:
        solution = solutions.load(root, domain, claim)
    except solutions.SolutionError as error:
        report.problems.append(f'{name}: {error}')
        return []
    if solution is None:
        report.problems.append(f'{name} is derived but no solution')
        return []
    keys = []
    for challenge in filter(None, (solution.challenge, solution.assumed)):
        counted = attestations.effective(
            root, lock, challenge, attestations.CALIBRATION,
            attestations.published_reader(root, challenge))
        if counted is None:
            report.problems.append(f'{name}: {challenge} has no effective '
                                   'calibration to rely on')
        else:
            keys.append(counted[0])
    return keys


def _migrated(root: pathlib.Path, lock: freeze.Lock,
              base: Mapping[str, bytes | None], report: Report) -> freeze.Lock:
    """Migrates every entry without imports (steps 2 and 3)."""
    head_read = _reader(root)

    def base_read(name: str) -> bytes | None:
        return base[name] if name in base else head_read(name)

    found = freeze.Lock(lock.schema, dict(lock.units), dict(lock.attestations))
    todo = [
        name for name, entry in sorted(lock.units.items())
        if 'imports' not in entry
    ]
    # Derived entries last: they rely on the records of their challenges.
    for name in sorted(todo, key=lambda name: 'derived' in lock.units[name]):
        entry = lock.units[name]
        unit = units.parse_unit(name)
        try:
            entry, record = expected(
                name, entry, base_read, head_read, units.imports(root, unit),
                units.material_imports(root, unit),
                _relied_on(root, found, name, report) if 'derived' in entry else
                (),
                _proofs(root, unit) if unit.kind == units.CHALLENGE else None)
        except (MigrationError, units.SealError, domains.DomainError,
                ValueError) as error:
            report.problems.append(f'{name}: {error}')
            continue
        found.units[name] = entry
        report.changed.append(f'{name}: recorded its imports')
        if record is not None:
            key = attestations.key_of(record)
            found.attestations[key] = record
            report.changed.append(f'{name}: its calibration moved to {key}')
    return found


def _git(root: pathlib.Path, *args: str) -> tuple[int, bytes]:
    try:
        completed = subprocess.run(['git', *args],
                                   cwd=root,
                                   capture_output=True,
                                   check=False)
    except FileNotFoundError:
        return -1, b''
    return completed.returncode, completed.stdout


def resolve(root: pathlib.Path, ref: str) -> str | None:
    """Returns the commit that a revision names in the repository, or None if
    it names none there or git cannot tell: the trusted revision of the
    history check (``migrate``) must name one."""
    code, found = _git(root, 'rev-parse', '--verify', '--quiet',
                       f'{ref}^{{commit}}')
    commit = found.decode('utf-8', 'replace').strip()
    return commit if code == 0 and _COMMIT.fullmatch(commit) else None


def _commit(root: pathlib.Path, name: str, entry: Mapping, trusted: str,
            ref: str) -> tuple[str, str]:
    """The commit that a seal's review run started from, if the trusted
    revision reaches it.

    Args:
        root: Repository root.
        name: The sealed unit.
        entry: Its seal.
        trusted: The commit that ``ref`` names.
        ref: The trusted revision, as the caller named it.

    Returns:
        The commit, and '' or why it cannot be compared with.
    """
    run_id = (entry.get('review') or {}).get('run_id')
    if not run_id:
        return '', 'sealed without a review'
    run = attestations.published_reader(root, name)(str(run_id)) or {}
    commit = run.get('base_commit')
    if not isinstance(commit, str) or not _COMMIT.fullmatch(commit):
        return '', 'its review run names no commit'
    if _git(root, 'cat-file', '-e', f'{commit}^{{commit}}')[0] != 0:
        return commit, f'{commit} is not a commit known here'
    code = _git(root, 'merge-base', '--is-ancestor', commit, trusted)[0]
    if code == 1:
        return commit, f'{commit} is not reachable from {ref}'
    if code != 0:
        return commit, f'git cannot tell whether {ref} reaches {commit}'
    return commit, ''


def _history(root: pathlib.Path, before: freeze.Lock, after: freeze.Lock,
             trusted: str, ref: str, base: _Contents) -> list[Verdict]:
    """Compares the files every migrated seal imports with the commit its
    review run started from (step 4).

    A file that the migration rewrites is compared as it was before, in
    ``base``: as the review could have seen it.
    """
    verdicts = []
    for name, entry in sorted(after.units.items()):
        if 'imports' in before.units.get(name, {}) or 'imports' not in entry:
            continue
        commit, why = _commit(root, name, entry, trusted, ref)
        for file, sha in sorted(entry['imports'].items()):
            if why:
                verdicts.append(Verdict(name, file, UNVERIFIABLE, why))
                continue
            seen = _sha(base[file]) if base.get(file) is not None else sha
            verdicts.append(
                Verdict(name, file, _status(root, commit, file, seen), commit))
    return verdicts


def _status(root: pathlib.Path, commit: str, file: str, sha: str) -> str:
    """Whether a file has a digest at a commit: ``same`` or
    ``different``."""
    code, data = _git(root, 'show', f'{commit}:{file}')
    return SAME if code == 0 and _sha(data) == sha else DIFFERENT


def _copy_file(root: pathlib.Path, tree: pathlib.Path, name: str) -> None:
    """Copies the bytes of a file, not its permissions: the copy is
    written to, even where the repository's files are read-only."""
    if (root / name).is_file():
        (tree / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, tree / name)


def _copy(root: pathlib.Path, tree: pathlib.Path) -> None:
    """Copies what the migration reads into a tree of its own (module
    docstring)."""
    names = [
        freeze.LIST_NAME, freeze.LOCK_NAME, freeze.SEAL_NAME,
        *freeze.expand_entries(root, freeze.read_entries(root))
    ]
    for folder in (paths.DOMAINS_DIR, paths.LEAN_DIR):
        for directory, _, files in os.walk(root / folder):
            names += [
                pathlib.Path(directory, name).relative_to(root).as_posix()
                for name in files
            ]
    for name in sorted(set(names)):
        _copy_file(root, tree, name)


def _check(tree: pathlib.Path, before: freeze.Lock, after: freeze.Lock,
           report: Report) -> None:
    """Checks the new records, and notes the new schema."""
    for key, record in after.attestations.items():
        if key not in before.attestations:
            report.problems += attestations.problems(
                tree, after, key, record,
                attestations.published_reader(tree, record['unit']))
    if after != before or (before.schema != freeze.SCHEMA and
                           (tree / freeze.SEAL_NAME).is_file()):
        report.changed.append(f'{freeze.SEAL_NAME}: schema {freeze.SCHEMA}')


def _writable(root: pathlib.Path, name: str) -> bool:
    """Whether a file can be written below the root: the file, or the
    nearest folder that exists on its way."""
    path = root / name
    while not path.exists() and path != root:
        path = path.parent
    return os.access(path, os.W_OK)


def _undo(root: pathlib.Path, base: _Contents, written: Sequence[str],
          folders: Sequence[pathlib.Path], report: Report) -> None:
    """Puts back the files that a migration wrote before it failed, and
    removes the folders it made; reports what it cannot put back."""
    for name in reversed(written):
        try:
            if base[name] is None:
                (root / name).unlink(missing_ok=True)
            else:
                (root / name).write_bytes(base[name])
        except OSError as error:
            report.problems.append(f'{name} could not be put back: {error}')
    for folder in reversed(folders):
        try:
            folder.rmdir()
        except OSError:
            pass  # Not empty: it holds what could not be put back.


def _apply(root: pathlib.Path, base: _Contents, files: _Contents,
           after: freeze.Lock, report: Report) -> None:
    """Writes a migration into the repository: the files it rewrote and
    made, ``files``, then the lock; on a failure, puts back what it wrote
    as it was, ``base``."""
    if not report.changed:
        return
    blocked = [
        name for name in [*sorted(files), freeze.SEAL_NAME]
        if not _writable(root, name)
    ]
    if blocked:
        report.problems.append(f'{", ".join(blocked)} cannot be written: '
                               'nothing was written')
        return
    before = {**base, freeze.SEAL_NAME: _reader(root)(freeze.SEAL_NAME)}
    written, folders = [], []
    try:
        for name, data in sorted(files.items()):
            folders += [
                folder for folder in reversed((root / name).parents)
                if folder.is_relative_to(root) and not folder.exists()
            ]
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            written.append(name)
            (root / name).write_bytes(data)
        written.append(freeze.SEAL_NAME)
        freeze.write_lock(root, after)
    except OSError as error:
        report.problems.append(f'the migration stopped and was undone: '
                               f'{error}')
        _undo(root, before, written, folders, report)


def migrate(root: pathlib.Path,
            accept: Collection[str] = (),
            check_only: bool = False,
            ref: str = _TRUSTED,
            skip_history: bool = False) -> Report:
    """Migrates the seals to schema 2 (module docstring). Human only.

    Args:
        root: Repository root.
        accept: The units whose imports may differ from the commit their
            review started from.
        check_only: Compute and report on a copy, and write nothing in the
            repository.
        ref: The trusted revision of the history check. If it does not name
            a commit, the migration is refused.
        skip_history: Do not compare with the history at all, as for a
            repository that has none. The caller says so explicitly.

    Returns:
        What changed, or would change, what the history says, and the
        problems; nothing is changed if there are any.
    """
    report = Report()
    report.problems = freeze.check(root)
    if report.problems:
        return report
    lock = freeze.read_lock(root)
    legacy = _legacy_challenges(root)
    report.problems = _preflight(root, lock, legacy)
    trusted = None if skip_history else resolve(root, ref)
    if not skip_history and trusted is None:
        report.problems.append(
            f'the trusted revision {ref} does not name a commit here, so the '
            'history cannot be compared: fetch it, name another, or skip the '
            'history check explicitly')
    if report.problems:
        return report
    base = {
        name: _reader(root)(name) for unit in legacy
        for name in (challenges.json_file(unit.domain, unit.question),
                     challenges.calibration_json(unit.domain, unit.question))
    }
    with tempfile.TemporaryDirectory(prefix='loopgt-migration-') as folder:
        tree = pathlib.Path(folder)
        _copy(root, tree)
        for unit in legacy:
            _rewrite(tree, unit, report)
        after = _migrated(tree, lock, base, report)
        _check(tree, lock, after, report)
        if trusted is not None:
            report.history = _history(root, lock, after, trusted, ref, base)
        report.problems += [
            f'{verdict.unit}: {verdict.file} differs from {verdict.detail}, '
            'where its review run started: review it again, or accept it'
            for verdict in report.history
            if verdict.status == DIFFERENT and verdict.unit not in accept
        ]
        if report.problems or check_only:
            return report
        files = {name: (tree / name).read_bytes() for name in base}
    _apply(root, base, files, after, report)
    return report
