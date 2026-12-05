"""Lock rules: what each part of a pull request does to ``sealed.lock``.

``sealed.lock`` holds the seals of units and the records of evidence about
them (``loopgt.core.freeze``, ``loopgt.core.attestations``). The gate reads
it at a revision with the core's strict parse, and checks the review that
each seal names as ``freeze`` does: a lock that does not read is a problem,
never an empty lock (``lock_at``).

Each segment of a pull request (``stages``) is held to these rules, which
the check of protected files applies (``protected``):

1.  A record that the segment's base holds stays as it is: no segment
    changes or removes one, and the schema of the lock never decreases. A
    tool that does not know the records would drop them.
2.  A ``revoke`` record is appended only in the owner's own stage,
    ``manual``, or in a pull request under the owner's rules that is not
    staged (``maintainers``): only the owner withdraws evidence.
3.  A stage that a pipeline committed (``stages.PIPELINE_KINDS``) appends
    what its pipeline writes, and nothing else:

    *   ``attest``: exactly one record, of kind ``calibration`` and origin
        ``attest``, about the challenge that it names, which has no record of
        that kind in force at the stage's base;
    *   ``challenge``: at most one record, of kind ``calibration`` and origin
        ``seal``, about the challenge that it names, whose review run is that
        of the challenge's new seal (``seal.seal``);
    *   ``setup``, ``seal`` and ``index``: none.

4.  Such a stage changes no file that is protected at its base but
    ``sealed.lock`` and the index, and every file that it newly protects is
    one of the units that it names, their content and the review of their
    seals, or one of a record that it appends, its material and its review
    file, or of a record about such a unit that is in force again: a seal
    of the very content that a valid record is about appends no second one
    (``seal.seal``).
5.  A record in force at a segment's base is in force at its head, unless
    the segment revokes it, but in the owner's own stage and in the owner's
    pull request that is not staged. Only the owner withdraws evidence, and
    a record goes out of force without a ``revoke`` whenever a file it
    attests or rests on changes: its material, its review, a file its
    material imports, its unit's content or seal. Rule 4 keeps a pipeline's
    stage off what is protected; this rule also holds every other segment,
    a pull request under the strict rules included, to the files that a
    record rests on and that nothing protects.

*Protected* is what the core protects in a revision's files
(``freeze.protected_files``): the files of ``FROZEN``, the content of every
seal, the review file of every seal, the material and the review file of
every record in force and the lock files themselves. Whether a record is in
force depends on the digests of files, so the gate reads it in a work tree
of the revision (``snapshot``).

That every appended record is valid (``attestations.problems``), that a
new or changed seal holds, and the migration of the seals are the review
gate's (``review_gate``); that the audit proves what a record says it
proved is the audit gate's (``ci.lean.audit_gate``).
"""

from collections.abc import Sequence
import dataclasses
import pathlib

from loopgt.core import attestations
from loopgt.core import freeze
from ci.gate import stages
from ci import git

# The work trees already read, by the hash of their tree (``snapshot``):
# what the core protects is a function of a tree's files alone.
_SNAPSHOTS: dict[str, 'Snapshot'] = {}


class LockError(ValueError):
    """``sealed.lock`` cannot be read at a revision."""


@dataclasses.dataclass(frozen=True)
class Snapshot:
    """What the core protects in the files of a revision.

    Attributes:
        lock: Its ``sealed.lock``.
        protected: The files that the core protects (module docstring).
        in_force: The keys of the records in force.
        attested: The files of the records in force.
    """
    lock: freeze.Lock
    protected: frozenset[str]
    in_force: frozenset[str]
    attested: frozenset[str]


def review_files(lock: freeze.Lock) -> dict[str, str]:
    """Returns the review file of every seal that names one, with its digest.

    Raises:
        LockError: If a seal's review names no file and digest, which
            ``freeze.check`` reports too.
    """
    files = {}
    for name, entry in sorted(lock.units.items()):
        if 'review' not in entry:
            continue
        review = entry['review']
        if not isinstance(review, dict) or not isinstance(
                review.get('file'), str) or not freeze.is_digest(
                    review.get('sha256')):
            raise LockError(f'{freeze.SEAL_NAME} is unreadable: the review of '
                            f'{name} names no file and digest')
        files[review['file']] = review['sha256']
    return files


def parse(text: str | bytes, where: str = '') -> freeze.Lock:
    """Reads the content of a ``sealed.lock``.

    Args:
        text: The content.
        where: Where it was read, for a message, such as ``at abc123``.

    Returns:
        The lock.

    Raises:
        LockError: If ``freeze.parse_lock`` refuses it, or a seal's review
            names no file and digest.
    """
    try:
        found = freeze.parse_lock(text)
        review_files(found)
    except ValueError as error:
        raise LockError(f'{error}{f" ({where})" if where else ""}') from error
    return found


def lock_at(root: pathlib.Path, revision: str) -> freeze.Lock:
    """Reads ``sealed.lock`` at a revision.

    Args:
        root: Any directory inside the repository.
        revision: The revision.

    Returns:
        The lock; schema 1 with nothing in it if the revision has none.

    Raises:
        LockError: If it is not a regular file or does not read (``parse``).
    """
    mode = git.mode(root, revision, freeze.SEAL_NAME)
    if mode is None:
        return freeze.Lock(1, {}, {})
    where = f'at {revision[:12]}'
    if mode not in git.REGULAR:
        raise LockError(f'{freeze.SEAL_NAME} is not a regular file {where} '
                        f'(git mode {mode})')
    return parse(git.show(root, revision, freeze.SEAL_NAME) or b'', where)


def sealed_files(lock: freeze.Lock) -> set[str]:
    """Returns the content of every seal and the review file of every seal
    that names one: what a lock protects by itself, without the records."""
    return {name for entry in lock.units.values() for name in entry['files']
           } | set(review_files(lock))


def appended(before: freeze.Lock, after: freeze.Lock) -> dict[str, dict]:
    """Returns the records of ``after`` that ``before`` does not hold."""
    return {
        key: record
        for key, record in sorted(after.attestations.items())
        if key not in before.attestations
    }


def _take(tree: pathlib.Path, lock: freeze.Lock) -> Snapshot:
    """Reads what the core protects in a tree (``freeze.protected_files``).

    It is the core's set, read without its fallback: a tree without
    ``FROZEN`` freezes nothing, and a lock that does not read is an error.
    """
    listed = (freeze.expand_entries(tree, freeze.read_entries(tree)) if
              (tree / freeze.LIST_NAME).is_file() else [])
    in_force = freeze.in_force(tree, lock)
    attested = freeze.attested_files(tree, lock)
    protected = {*listed, *sealed_files(lock), *attested}
    protected.update((freeze.LIST_NAME, freeze.LOCK_NAME, freeze.SEAL_NAME))
    return Snapshot(lock, frozenset(protected), frozenset(in_force),
                    frozenset(attested))


def snapshot(root: pathlib.Path, revision: str) -> Snapshot:
    """Reads what the core protects at a revision, in a work tree of it.

    Args:
        root: Any directory inside the repository.
        revision: The revision.

    Returns:
        The snapshot; the same object for revisions of one tree.

    Raises:
        LockError: As ``lock_at``.
        git.GitError: If git cannot check the revision out.
    """
    lock = lock_at(root, revision)
    tree = git.tree_of(root, revision)
    if tree not in _SNAPSHOTS:
        with git.work_tree(root, revision) as directory:
            _SNAPSHOTS[tree] = _take(directory, lock)
    return _SNAPSHOTS[tree]


def _kept(segment: stages.Segment, before: freeze.Lock,
          after: freeze.Lock) -> list[str]:
    """Applies rule 1 of the module docstring."""
    found = [
        f'{segment.label} changes or removes the record {key} of '
        f'{freeze.SEAL_NAME}: records are only appended, and a revoke record '
        'withdraws one'
        for key in sorted(before.attestations)
        if after.attestations.get(key) != before.attestations[key]
    ]
    if after.schema < before.schema:
        found.append(
            f'{segment.label} lowers the schema of {freeze.SEAL_NAME} from '
            f'{before.schema} to {after.schema}, as a tool that does not know '
            'its records would')
    return found


def owners_work(segment: stages.Segment) -> bool:
    """Whether a segment is the owner's own work: a stage ``manual``, or a
    pull request under the owner's rules that is not staged."""
    return segment.kind == stages.MANUAL or (not segment.kind and
                                             not segment.rules.strict)


def _revokes(segment: stages.Segment, added: dict[str, dict]) -> list[str]:
    """Applies rule 2 of the module docstring."""
    if owners_work(segment):
        return []
    return [
        f'{segment.label} appends the revoke record {key}: only the owner '
        'withdraws a record, in a stage of the owner\'s own work (the line '
        f'"{stages.TRAILER}: {stages.MANUAL}") or in a pull request of the '
        'owner\'s that is not staged'
        for key, record in added.items()
        if record.get('kind') == freeze.REVOKE
    ]


def _attest_problems(root: pathlib.Path, segment: stages.Segment,
                     before: freeze.Lock, added: dict[str, dict]) -> list[str]:
    """The records that a stage of kind ``attest`` appends."""
    unit = segment.units[0]
    found = []
    records = list(added.values())
    if len(records) != 1 or (records[0].get('kind'), records[0].get('origin'),
                             records[0].get('unit')) != (
                                 attestations.CALIBRATION, attestations.ATTEST,
                                 unit):
        found.append(
            f'{segment.label} appends {", ".join(added) or "no record"}: it '
            f'appends exactly one record, of kind {attestations.CALIBRATION} '
            f'and origin {attestations.ATTEST}, about {unit}')
    counted = sorted(
        key for key in snapshot(root, segment.base).in_force
        if (before.attestations[key].get('kind'),
            before.attestations[key].get('unit')) == (attestations.CALIBRATION,
                                                      unit))
    if counted:
        found.append(
            f'{segment.label}: {unit} has a calibration in force at the '
            f'stage\'s base, {", ".join(counted)}: a calibration is attested '
            'only for a challenge that has none')
    return found


def _challenge_problems(segment: stages.Segment, before: freeze.Lock,
                        after: freeze.Lock, added: dict[str,
                                                        dict]) -> list[str]:
    """The records that a stage of kind ``challenge`` appends."""
    unit = segment.units[0]
    entry = after.units.get(unit) if unit not in before.units else None
    run = ((entry or {}).get('review') or {}).get('run_id')
    if len(added) > 1:
        return [
            f'{segment.label} appends {len(added)} records, '
            f'{", ".join(added)}: a stage of a challenge appends at most one'
        ]
    return [
        f'{segment.label} appends the record {key}: a stage of a challenge '
        f'appends only the record of origin {attestations.SEAL} that the new '
        f'seal of {unit} writes with it, on the same review run'
        for key, record in added.items()
        if run is None or (record.get('kind'), record.get('origin'),
                           record.get('unit'),
                           (record.get('review') or {}).get('run_id')) !=
        (attestations.CALIBRATION, attestations.SEAL, unit, run)
    ]


def _append_problems(root: pathlib.Path, segment: stages.Segment,
                     before: freeze.Lock, after: freeze.Lock) -> list[str]:
    """Applies rule 3 of the module docstring."""
    added = appended(before, after)
    if segment.kind == stages.ATTEST:
        return _attest_problems(root, segment, before, added)
    if segment.kind == stages.CHALLENGE:
        return _challenge_problems(segment, before, after, added)
    if not added:
        return []
    return [
        f'{segment.label} appends {", ".join(added)}: a stage of kind '
        f'"{segment.kind}" appends no record to {freeze.SEAL_NAME}'
    ]


def _protection_problems(root: pathlib.Path, segment: stages.Segment,
                         changed: Sequence[str]) -> list[str]:
    """Applies rule 4 of the module docstring."""
    before = snapshot(root, segment.base)
    after = snapshot(root, segment.head)
    found = [
        f'{segment.label} changes {path}, which is protected at its base: a '
        f'pipeline\'s stage changes no protected file but {freeze.SEAL_NAME} '
        'and the index'
        for path in sorted(set(changed) & before.protected)
        if path not in (freeze.SEAL_NAME, stages.INDEX_PATH)
    ]
    own = set()
    for name in segment.units:
        entry = after.lock.units.get(name) or {}
        own.update(entry.get('files') or {})
        if isinstance(entry.get('review'), dict):
            own.add(entry['review']['file'])
    # The record that the stage appends, and one of a unit that it names
    # which is in force again: a seal of the content that a record is about
    # writes no second record (``seal.seal``). The core protects the
    # material and the review file of a record in force.
    for key, record in after.lock.attestations.items():
        if key not in before.lock.attestations or (
                key in after.in_force and record.get('unit') in segment.units):
            if freeze.is_digests(record.get('files')):
                own.update(record['files'])
            review = record.get('review')
            if isinstance(review, dict) and isinstance(review.get('file'), str):
                own.add(review['file'])
    found += [
        f'{segment.label} protects {path}, which is no file of a unit that '
        'its line names, of the review of its seal, or of a record that the '
        'stage appends or that is about such a unit and in force again, its '
        'material or its review'
        for path in sorted(after.protected - before.protected - own)
    ]
    return found


def _rested_on(record: object) -> set[str]:
    """The files whose digests decide whether a record is in force
    (``freeze.record_in_force``): its unit's content, the files its
    material imports, its material and its review file."""
    if not isinstance(record, dict) or record.get('kind') == freeze.REVOKE:
        return set()
    found = set()
    for field in ('content', 'imports', 'files'):
        if isinstance(record.get(field), dict):
            found.update(record[field])
    review = record.get('review')
    if isinstance(review, dict) and isinstance(review.get('file'), str):
        found.add(review['file'])
    return found


def _withdrawal_problems(root: pathlib.Path, segment: stages.Segment,
                         changed: Sequence[str]) -> list[str]:
    """Applies rule 5 of the module docstring.

    A record's force depends on ``sealed.lock``, the lists of frozen files
    and the files it rests on (``_rested_on``), so a segment that changes
    none of them leaves every record as it was, and no tree is read.
    """
    if owners_work(segment):
        return []
    base = lock_at(root, segment.base)
    touched = set(changed)
    if not touched & {freeze.SEAL_NAME, freeze.LIST_NAME, freeze.LOCK_NAME
                     } and not any(touched & _rested_on(record)
                                   for record in base.attestations.values()):
        return []
    before = snapshot(root, segment.base)
    after = snapshot(root, segment.head)
    withdrawn = freeze.revoked(after.lock)
    found = []
    for key in sorted(before.in_force - after.in_force - withdrawn):
        paths = sorted(touched & _rested_on(base.attestations[key]))
        what = (f'it changes {", ".join(paths)}, which the record rests on'
                if paths else 'its seal or the frozen files change')
        found.append(
            f'{segment.label} puts the record {key}, which is in force at its '
            f'base, out of force without a revoke: {what}. Only the owner '
            'withdraws a record, with a revoke in a stage of the owner\'s own '
            f'work (the line "{stages.TRAILER}: {stages.MANUAL}") or in a pull '
            'request of the owner\'s that is not staged')
    return found


def problems(root: pathlib.Path, segment: stages.Segment) -> list[str]:
    """Applies the rules of the module docstring to one segment.

    Args:
        root: Any directory inside the repository.
        segment: A segment of a pull request (``stages.plan``).

    Returns:
        One message per problem; none for a segment that is no pipeline's,
        leaves ``sealed.lock`` as it is and leaves every record in force.

    Raises:
        git.GitError: If a git command fails.
    """
    changed = git.changed_between(root, segment.base, segment.head)
    pipeline = segment.kind in stages.PIPELINE_KINDS
    try:
        found = _withdrawal_problems(root, segment, changed)
        if not pipeline and freeze.SEAL_NAME not in changed:
            return found
        before = lock_at(root, segment.base)
        after = lock_at(root, segment.head)
        found += _kept(segment, before, after)
        found += _revokes(segment, appended(before, after))
        if pipeline:
            found += _append_problems(root, segment, before, after)
            found += _protection_problems(root, segment, changed)
    except LockError as error:
        return [f'{segment.label}: {error}']
    return found
