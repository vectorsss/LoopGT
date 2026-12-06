"""Attestations: evidence about a unit's content, recorded beside its seal.

A seal (``seal``) locks a unit's content: what other units import. Evidence
about that content, such as the calibration of a challenge, is recorded
apart from it, in the section ``attestations`` of ``sealed.lock``
(``freeze``), so that adding evidence never changes a seal and never
unseals the units that import it. Each record names the version of the
content it is about, by hashes, and stops counting when that content
changes.

Records
=======

A record has a key ``<unit>/<kind>/<stamp>``, where ``<stamp>`` is its
``recorded_at`` in UTC as ``YYYYMMDDTHHMMSSZ`` (``key``)::

    "<unit>/calibration/<stamp>": {
      "kind": "calibration", "unit": "<domain>@<question>",
      "origin": "seal" | "attest" | "migrate",
      "recorded_at": "<UTC time, ISO 8601, in seconds>",
      "content": {"<content file>": "<sha256>"},
      "imports": {"<file of another unit>": "<sha256>"},
      "files": {"<material file>": "<sha256>"},
      "review": {"run_id", "backend", "model", "endpoint", "file", "sha256"},
      "audit": {"proofs": {"<proof file>": "<sha256>"},
                "proved": {"<theorem>": ["<axiom>", ...]}},
      "migrated_from": {"<file before the migration>": "<sha256>"}
    }
    "<unit>/revoke/<stamp>": {"kind": "revoke", "unit": "<unit>",
      "revokes": "<key>", "reason": "<text>", "recorded_at": "..."}

*   ``content`` is the unit's content as it was sealed (its seal's
    ``files``), ``imports`` the files of other units that the material
    imports, and ``files`` the material itself.
*   ``origin`` says how the record was made: by ``seal.seal`` with the
    unit's seal, from the review of the content and its material together;
    by ``seal.attest`` for a sealed unit, from a review of the material
    alone; or by the one migration of the seals to schema 2 of
    ``sealed.lock``, from a seal of schema 1 that recorded the evidence
    inside its entry. That migration is done: nothing writes a record of
    origin ``migrate`` again, and the gate refuses one that a pull request
    appends, but those it wrote stay valid.
*   ``migrated_from`` holds the unit's files before that migration, which
    its review run saw: the content, with the JSON file as it was, and
    ``Calibration.lean``. Only a record of origin ``migrate`` has it.

Records are only appended. A ``revoke`` record withdraws one; nothing is
ever removed.

A revoke lasts. The key that it withdraws never counts again, not even
through a later record of the same bytes (``effective_for``), and no new
record attests the same bytes as a revoked one, its ``content``, ``files``
and ``imports`` (``revoked_twins``): ``seal`` and ``attest`` refuse to write
one, and so does the gate in every part of a pull request but the owner's
own work. Only the owner records such bytes again, with ``attest`` asked
for it explicitly. A new review of the same material, by an agent told
nothing of the revoke or its reason, does not undo it.

Kinds
=====

``KINDS`` names the kinds of evidence, each with the kinds of unit it is
about, the paths of its material, the role and the file of its review, and
the checks of its own (``Kind``). Only ``calibration`` exists now: the
calibration of a challenge (``challenges``). A new kind is a new entry.

In force, valid, effective
==========================

A record is *in force* while no ``revoke`` names it, its unit is sealed or
frozen with exactly its ``content``, and the bytes it attests are as it
records them: every file of its ``imports`` and of its ``files``, and its
review file (``freeze.record_in_force``). That needs nothing but hashes, so
the material and the review file of every record in force are protected
like sealed files. A record whose material or review changes, while its
unit is unsealed or at any time, is out of force until those bytes are
back.

A record is *valid* if ``problems``, the one check of a record, finds
nothing. It reads hashes, files and the record of the review run, and runs
no Lean:

*   the key matches the record, whose kind and origin are known;
*   its ``files`` are exactly the kind's material of the unit, as they are
    now;
*   for a calibration: the unit is a challenge, the targets of the material
    parse and lack no kind (``challenges.calibration_problems``), and the
    audit proved exactly them from the three standard axioms;
*   the review: of origin ``seal`` or ``migrate``, the review of the unit's
    content, by the run its seal names; of origin ``attest``, the review of
    the material. The file is as the record says and approves;
*   the run that wrote the review is a completed run of the kind's role on
    the unit, a run of its own, which no other run started
    (``parent_run``), and it saw exactly what the record holds: for
    ``seal`` a review of the content, for ``attest`` one of the material,
    each with the content and the material, the imports of both, and the
    review's digest at its end. A ``migrate`` record needs only the role,
    the status, the unit, a run of its own, and the files that the run saw:
    ``migrated_from``. Runs made before these fields existed have none, and
    published records never change; a run that has them is newer than the
    migration;
*   for a ``migrate`` record of a calibration, ``migrated_from`` is the
    seal of a challenge of schema 1, whose JSON file listed its calibration
    and whose review saw it: the content with ``Calibration.lean``, at the
    digest of the record's ``files``, and every content file as it is now
    but the JSON file, which the migration rewrote;
*   no other record rests on the same run: one review backs one record. A
    record of origin ``seal`` shares its run with its seal, by design.

A ``revoke`` record is checked for its form and for withdrawing a record of
its own unit, nothing else.

The record of a run is read in one of three ways, which the caller chooses:

*   ``published_reader`` reads only the copy that the unit publishes,
    ``<unit home>/runs/<run id>/run.json`` (``unit_home``). Every judgment
    that ends up in a committed file or in CI reads runs this way: whether a
    challenge is calibrated, whether a seal is stale, levels, the ledger,
    the index, the site and the gate. A record whose run is
    only on this machine does not count there.
*   ``local_reader`` reads this machine's ``runs/``: ``seal`` and
    ``attest`` check the record they write against the run they just made.
    Its files are then published in the same change, by the pipeline or by
    the command.
*   ``repository_reader`` reads the published copy, and this machine's if
    there is none yet: ``seal`` uses it to see whether a record counts for
    the content already, so that a cleaned ``runs/`` makes no second
    record.

A record of origin ``seal`` or ``migrate`` rests on the review that the
unit's seal names, so it is valid only while that seal exists. A frozen
challenge is calibrated by such a record while its seal entry exists: a
human calibrates a challenge before freezing it, and freezes it without
unsealing it. A frozen challenge is never attested.

The *effective* record of a unit and a kind is its one record that is in
force and valid (``effective``). With none, or with two or more, there is
none: a unit is never calibrated by two records at once.

A seal that relies on evidence, such as the seal of a solution on the
calibration of its challenge, names the record it relied on. That key
counts while its record is effective, or, once a new record has replaced
it, while the effective record of the same unit and kind attests the same
bytes: the same ``content``, ``files`` and ``imports`` (``effective_for``).
A challenge unsealed and sealed again on the same bytes, after a new review
of its content, gets a new record, and the solutions that relied on the old
one keep counting. A key that a revoke withdrew counts no more: the seals
that relied on it are sealed again, after ``unseal``, on the record that
counts then.
"""

from collections.abc import Callable, Mapping
import dataclasses
import datetime
import json
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths

CALIBRATION = 'calibration'
REVOKE = freeze.REVOKE

SEAL = 'seal'
ATTEST = 'attest'
MIGRATE = 'migrate'
ORIGINS = (SEAL, ATTEST, MIGRATE)

# The ``review_kind`` of a run that reviews a unit's content, and of one
# that reviews the material of a calibration.
CONTENT_REVIEW = 'content'
CALIBRATION_REVIEW = 'calibration'
REVIEW_KINDS = (CONTENT_REVIEW, CALIBRATION_REVIEW)

# The kinds of unit (``seal``), named here as ``seal`` names them.
SETUP_UNIT = 'setup'
CLAIM_UNIT = 'claim'
CHALLENGE_UNIT = 'challenge'

COMPLETED = 'completed'
SETUP_REVIEWER = 'setup_reviewer'

# Reads the record of a run by its id; None if there is none.
RunReader = Callable[[str], dict | None]

_RECORD_KEYS = frozenset({
    'kind', 'unit', 'origin', 'recorded_at', 'content', 'imports', 'files',
    'review'
})
_REVOKE_KEYS = frozenset({'kind', 'unit', 'revokes', 'reason', 'recorded_at'})
_REVIEW_KEYS = frozenset(
    {'run_id', 'backend', 'model', 'endpoint', 'file', 'sha256'})
_MIGRATED_FROM = 'migrated_from'
# What a review run records since records exist, and no run that a record of
# origin ``migrate`` rests on recorded.
_NEW_RUN_FIELDS = ('review_kind', 'reviewed_imports', 'review_sha256')
# What a record attests, which a record that replaces it attests too
# (``effective_for``).
_SAME_BYTES = ('content', 'files', 'imports')
_AUDIT_KEYS = frozenset({'proofs', 'proved'})
_STAMP = '%Y%m%dT%H%M%SZ'
# A run's id, as the launcher makes it: a copy of ``run_files``'s, since
# this module is frozen and imports no module that is not.
_RUN_ID = re.compile(r'\d{8}T\d{6}Z-[a-z][a-z_]*-[a-z0-9][a-z0-9-]*-[0-9a-f]+')
_RUN_RECORD = 'run.json'
# The line that ends a review: ``VERDICT: APPROVE``, for one that approves.
VERDICT_PREFIX = 'VERDICT:'
APPROVE = 'APPROVE'
_VERDICT_APPROVE = f'{VERDICT_PREFIX} {APPROVE}'


@dataclasses.dataclass(frozen=True)
class Kind:
    """A kind of evidence (module docstring, "Kinds").

    Attributes:
        name: The kind, as its records name it.
        subjects: The kinds of unit that its records may be about.
        review_role: The role whose review backs a record.
        review_kind: The ``review_kind`` of a run that reviews the material
            alone, which backs a record of origin ``attest``.
        fields: The keys that its records hold besides the common ones.
        materials: Given the root and a unit's name, the paths of the
            unit's material, from the root.
        review_file: Given a unit's name, where a review of its material
            alone is written, from the root.
        founding_review_file: Given a unit's name, where the review of its
            content is, from the root: a record of origin ``seal`` or
            ``migrate`` rests on it.
        validate: Given the root, a unit's name and a record, the checks of
            the kind itself, by hashes alone: one message per problem.
    """
    name: str
    subjects: tuple[str, ...]
    review_role: str
    review_kind: str
    fields: frozenset[str]
    materials: Callable[[pathlib.Path, str], list[str]]
    review_file: Callable[[str], str]
    founding_review_file: Callable[[str], str]
    validate: Callable[[pathlib.Path, str, dict], list[str]]


def unit_kind(unit: str) -> str:
    """Returns the kind of a unit by its name's form, as ``seal`` reads
    it."""
    if '@' in unit:
        return CHALLENGE_UNIT
    return CLAIM_UNIT if ':' in unit else SETUP_UNIT


def challenge_of(unit: str) -> tuple[str, str]:
    """Splits a challenge's name into its domain and its question.

    Raises:
        ValueError: If the name is not ``<domain>@<question>``.
    """
    domain, _, question = unit.partition('@')
    if not domains.is_valid_name(domain) or not challenges.is_valid_question(
            question):
        raise ValueError(f'"{unit}" is not a challenge')
    return domain, question


def _calibration_materials(root: pathlib.Path, unit: str) -> list[str]:
    domain, question = challenge_of(unit)
    return [
        challenges.calibration_json(domain, question),
        challenges.calibration_file(domains.load(root, domain), question)
    ]


def _calibration_review(unit: str) -> str:
    return challenges.calibration_review_file(*challenge_of(unit))


def _challenge_review(unit: str) -> str:
    return challenges.review_file(*challenge_of(unit))


def _audit_problems(audit: object, proofs_dir: str,
                    targets: set[str]) -> list[str]:
    """Checks the ``audit`` of a calibration record."""
    if not isinstance(audit, dict) or set(audit) != _AUDIT_KEYS:
        return [
            f'its audit is not an object with the keys '
            f'{", ".join(sorted(_AUDIT_KEYS))}'
        ]
    found = []
    proofs = audit['proofs']
    if not freeze.is_digests(proofs) or not proofs or not all(
            name.startswith(proofs_dir) for name in proofs):
        found.append(f'its audit\'s proofs are not files of {proofs_dir} '
                     'with their digests')
    proved = audit['proved']
    if not isinstance(proved, dict) or not all(
            isinstance(axioms, list) and all(
                isinstance(axiom, str)
                for axiom in axioms)
            for axioms in proved.values()):
        return found + [
            'its audit\'s proved theorems are not an object of '
            'theorem -> axioms'
        ]
    if set(proved) != targets:
        found.append('the audit proved other theorems than the targets: '
                     f'{", ".join(sorted(set(proved) ^ targets))}')
    other = sorted({
        axiom for axioms in proved.values() for axiom in axioms
        if axiom not in lean_audit.STANDARD_AXIOMS
    })
    if other:
        found.append('the audit proved them from axioms beyond the three '
                     f'standard ones: {", ".join(other)}')
    return found


def _migrated_problems(unit: str, statements: str, record: dict) -> list[str]:
    """Checks that a calibration record of origin ``migrate`` rests on the
    seal of a challenge of schema 1 whose review saw this calibration
    (module docstring)."""
    before = record[_MIGRATED_FROM]
    json_file = challenges.json_file(*challenge_of(unit))
    held = {*record['content'], statements}
    found = []
    if json_file not in before or set(before) != held:
        found.append(f'its {_MIGRATED_FROM} is not the content with '
                     f'{statements}, as the seal of a challenge of schema 1 '
                     'held them')
    seen = before.get(statements)
    if seen is None or seen != record['files'].get(statements):
        found.append(f'its {_MIGRATED_FROM} does not hold {statements} as its '
                     'files do: the review it rests on did not see this '
                     'calibration')
    changed = sorted(name for name, sha in record['content'].items()
                     if name != json_file and before.get(name) != sha)
    if changed:
        found.append(f'{", ".join(changed)} changed after the review that it '
                     'rests on')
    return found


def _validate_calibration(root: pathlib.Path, unit: str,
                          record: dict) -> list[str]:
    """The checks of a calibration record (module docstring)."""
    domain_name, question = challenge_of(unit)
    try:
        challenge = challenges.load(root, domain_name, question)
        domain = domains.load(root, domain_name)
    except (challenges.ChallengeError, domains.DomainError) as error:
        return [str(error)]
    found = []
    if record['origin'] == MIGRATE:
        found += _migrated_problems(
            unit, challenges.calibration_file(domain, question), record)
    if challenge.calibration is None:
        return found + [f'{unit} has no calibration']
    found += challenges.calibration_problems(challenge)
    return found + _audit_problems(
        record.get('audit'), challenges.calibration_proof_dir(domain, question),
        {target.theorem for target in challenge.calibration})


KINDS: dict[str, Kind] = {
    CALIBRATION:
        Kind(name=CALIBRATION,
             subjects=(CHALLENGE_UNIT,),
             review_role=SETUP_REVIEWER,
             review_kind=CALIBRATION_REVIEW,
             fields=frozenset({'audit'}),
             materials=_calibration_materials,
             review_file=_calibration_review,
             founding_review_file=_challenge_review,
             validate=_validate_calibration),
}


def utc_now() -> str:
    """Returns the time now in UTC, ISO 8601, in seconds, as records and
    seals note it."""
    return datetime.datetime.now(
        datetime.timezone.utc).isoformat(timespec='seconds')


def _moment(recorded_at: object) -> datetime.datetime | None:
    """Reads a time in UTC in the one form records use, or None."""
    moment = freeze.read_time(recorded_at)
    if moment is None or moment.utcoffset() != datetime.timedelta(
            0) or moment.isoformat(timespec='seconds') != recorded_at:
        return None
    return moment


def canonical_time(text: str) -> str:
    """Returns a time with a time zone as records note it: in UTC, ISO
    8601, in seconds.

    It reads the time the same way on every version of Python
    (``freeze.read_time``), and drops a fraction of a second.

    Raises:
        ValueError: If the text is not an ISO 8601 time with a time zone.
    """
    moment = freeze.read_time(text)
    if moment is None:
        raise ValueError(f'"{text}" is not an ISO 8601 time with a time zone')
    return moment.astimezone(datetime.timezone.utc).replace(
        microsecond=0).isoformat(timespec='seconds')


def stamp(recorded_at: str) -> str:
    """Returns the stamp of a record's time, ``YYYYMMDDTHHMMSSZ``.

    Raises:
        ValueError: If the time is not in UTC, ISO 8601, in seconds.
    """
    moment = _moment(recorded_at)
    if moment is None:
        raise ValueError(f'"{recorded_at}" is not a time in UTC, ISO 8601, in '
                         'seconds')
    return moment.strftime(_STAMP)


def key(unit: str, kind: str, recorded_at: str) -> str:
    """Returns the key of a record: ``<unit>/<kind>/<stamp>``.

    Raises:
        ValueError: As ``stamp``.
    """
    return f'{unit}/{kind}/{stamp(recorded_at)}'


def key_of(record: Mapping) -> str:
    """Returns the key that a record's own fields give it.

    Raises:
        ValueError: As ``stamp``.
    """
    return key(str(record.get('unit')), str(record.get('kind')),
               str(record.get('recorded_at')))


def records(lock: freeze.Lock,
            unit: str | None = None,
            kind: str | None = None) -> list[tuple[str, dict]]:
    """Lists the records of a lock, by key.

    Args:
        lock: The lock.
        unit: Only the records about this unit, if given.
        kind: Only the records of this kind, ``revoke`` included, if given.

    Returns:
        ``(key, record)`` pairs, sorted by key.
    """
    return [(name, record)
            for name, record in sorted(lock.attestations.items())
            if (unit is None or record.get('unit') == unit) and
            (kind is None or record.get('kind') == kind)]


def revoked(lock: freeze.Lock) -> set[str]:
    """Returns the keys of the records that a ``revoke`` record
    withdraws."""
    return freeze.revoked(lock)


def revoked_twins(lock: freeze.Lock, record: object) -> list[str]:
    """Lists the revoked records that attest the same bytes as a record: a
    revoke lasts (module docstring, "Records").

    Args:
        lock: The lock.
        record: A record, which the lock may hold or not.

    Returns:
        The keys of the records of the same unit and kind that a revoke
        withdrew and that attest the same ``content``, ``files`` and
        ``imports``, sorted; none for a ``revoke`` record, or for what is no
        record of a unit and a kind.
    """
    if not isinstance(record, Mapping):
        return []
    unit, kind = record.get('unit'), record.get('kind')
    if not isinstance(unit, str) or not isinstance(kind, str) or kind == REVOKE:
        return []
    withdrawn = revoked(lock)
    return [
        name for name, other in records(lock, unit, kind)
        if name in withdrawn and all(
            other.get(field) == record.get(field) for field in _SAME_BYTES)
    ]


def _is_unit_name(unit: object) -> bool:
    """Whether a value has the form of a unit's name."""
    if not isinstance(unit, str):
        return False
    if unit_kind(unit) == CHALLENGE_UNIT:
        domain, _, question = unit.partition('@')
        return domains.is_valid_name(domain) and challenges.is_valid_question(
            question)
    domain, _, claim = unit.partition(':')
    return domains.is_valid_name(domain) and (':' not in unit or
                                              domains.is_valid_name(claim))


def _review_form(review: object) -> list[str]:
    """Checks the form of a record's ``review``."""
    if not isinstance(review, dict) or set(review) != _REVIEW_KEYS:
        return [
            'its review is not an object with the keys '
            f'{", ".join(sorted(_REVIEW_KEYS))}'
        ]
    found = []
    if not isinstance(review['run_id'], str) or not _RUN_ID.fullmatch(
            review['run_id']):
        found.append(f'its review names no run: {review["run_id"]!r}')
    if not isinstance(review['file'], str) or not freeze.is_digest(
            review['sha256']):
        found.append('its review names no file and digest')
    if not all(review[name] is None or isinstance(review[name], str)
               for name in ('backend', 'model', 'endpoint')):
        found.append('its review\'s backend, model and endpoint are text')
    return found


def _form_problems(name: str, record: object) -> list[str]:
    """Checks the form of a record and its key (module docstring)."""
    if not isinstance(record, dict):
        return ['not an object']
    kind = record.get('kind')
    if not isinstance(kind, str) or (kind != REVOKE and kind not in KINDS):
        return [
            f'its kind is {kind!r}, not one of '
            f'{", ".join([*KINDS, REVOKE])}'
        ]
    if not _is_unit_name(record.get('unit')):
        return [f'{record.get("unit")!r} is not a unit']
    if _moment(record.get('recorded_at')) is None:
        return [
            f'its time {record.get("recorded_at")!r} is not in UTC, '
            'ISO 8601, in seconds'
        ]
    if name != key_of(record):
        return [f'its key is not {key_of(record)}']
    if kind == REVOKE:
        if set(record) != _REVOKE_KEYS:
            return [f'a revoke has the keys {", ".join(sorted(_REVOKE_KEYS))}']
        if not isinstance(record['reason'], str) or not record['reason'].strip(
        ) or not isinstance(record['revokes'], str):
            return ['a revoke names a record and gives a reason']
        return []
    origin = record.get('origin')
    if origin not in ORIGINS:
        return [f'its origin is {origin!r}, not one of {", ".join(ORIGINS)}']
    wanted = _RECORD_KEYS | KINDS[kind].fields | ({_MIGRATED_FROM} if origin
                                                  == MIGRATE else set())
    if set(record) != wanted:
        return [f'its keys are not {", ".join(sorted(wanted))}']
    found = [
        f'its "{field}" is not an object of path -> sha256'
        for field in ('content', 'imports', 'files', _MIGRATED_FROM)
        if field in record and not freeze.is_digests(record[field])
    ]
    if not record['content']:
        found.append('its content is empty')
    if unit_kind(record['unit']) not in KINDS[kind].subjects:
        found.append(f'a {kind} is about a ' +
                     ' or a '.join(KINDS[kind].subjects))
    return found + _review_form(record['review'])


def _revoke_problems(lock: freeze.Lock, record: dict) -> list[str]:
    """Checks that a revoke withdraws a record of its own unit."""
    target = lock.attestations.get(record['revokes'])
    if target is None or target.get('kind') == REVOKE or target.get(
            'unit') != record['unit']:
        return [
            f'it revokes {record["revokes"]}, which is not a record of '
            f'{record["unit"]} that a revoke can withdraw'
        ]
    return []


def _material_problems(root: pathlib.Path, kind: Kind,
                       record: dict) -> list[str]:
    """Checks that a record's files are the unit's material, as it is."""
    try:
        wanted = kind.materials(root, record['unit'])
    except (ValueError, domains.DomainError) as error:
        return [str(error)]
    if sorted(record['files']) != sorted(wanted):
        return [
            f'its files are not the material of {record["unit"]}: '
            f'{", ".join(wanted)}'
        ]
    return [
        f'{name} is not as recorded'
        for name, sha in sorted(record['files'].items())
        if freeze.current_digest(root, name) != sha
    ]


def verdict(path: pathlib.Path) -> str | None:
    """Reads the verdict of a review file.

    Every check of a review reads it so: ``seal``, as ``units.verdict``,
    the checks of records here, the ledger and the gate.

    Args:
        path: The review file.

    Returns:
        The word after ``VERDICT:`` on the last non-empty line, for example
        ``APPROVE``; None if the file is missing, cannot be read or is not
        UTF-8 text, or has no verdict line.
    """
    try:
        text = path.read_text(encoding='utf-8') if path.is_file() else ''
    except (OSError, UnicodeDecodeError):
        return None
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    if not lines or not lines[-1].startswith(VERDICT_PREFIX):
        return None
    return lines[-1][len(VERDICT_PREFIX):].strip()


def _review_problems(root: pathlib.Path, lock: freeze.Lock, kind: Kind,
                     record: dict) -> list[str]:
    """Checks the review a record rests on, by its origin."""
    unit = record['unit']
    review = record['review']
    found = []
    if record['origin'] == ATTEST:
        expected = kind.review_file(unit)
    else:
        expected = kind.founding_review_file(unit)
        entry = lock.units.get(unit) or {}
        sealed_run = (entry.get('review') or {}).get('run_id')
        if review['run_id'] != sealed_run:
            found.append(f'its review run {review["run_id"]} is not the one '
                         f'that the seal of {unit} names, {sealed_run}')
    if review['file'] != expected:
        return found + [f'its review is {review["file"]}, not {expected}']
    if freeze.current_digest(root, expected) != review['sha256']:
        found.append(f'{expected} is not the review it records')
    elif verdict(root / expected) != APPROVE:
        found.append(f'{expected} does not end with "{_VERDICT_APPROVE}"')
    return found


def _run_problems(lock: freeze.Lock, kind: Kind, record: dict,
                  run_reader: RunReader) -> list[str]:
    """Checks that the review run saw what the record holds."""
    unit = record['unit']
    run_id = record['review']['run_id']
    run = run_reader(run_id)
    if not isinstance(run, dict):
        return [f'the record of its review run {run_id} cannot be read']
    found = []
    for field, wanted in (('role', kind.review_role), ('status', COMPLETED),
                          ('reviewed_unit', unit)):
        if run.get(field) != wanted:
            found.append(f'its review run has the {field} '
                         f'{run.get(field)!r}, not {wanted!r}')
    if run.get('parent_run') is not None:
        found.append(f'its review run was started inside the run '
                     f'{run.get("parent_run")}: a review that a record rests '
                     'on is a run of its own')
    if record['origin'] == MIGRATE:
        if run.get('reviewed_files') != record[_MIGRATED_FROM]:
            found.append('its review run saw other files than '
                         f'{_MIGRATED_FROM}')
        newer = [
            field for field in _NEW_RUN_FIELDS if run.get(field) is not None
        ]
        if newer:
            found.append(f'its review run records {", ".join(newer)}, as runs '
                         'newer than the migration do')
        return found
    review_kind = CONTENT_REVIEW if record['origin'] == SEAL else (
        kind.review_kind)
    sealed_imports = (lock.units.get(unit) or {}).get('imports') or {}
    expected = {
        'review_kind': review_kind,
        'reviewed_files': {
            **record['content'],
            **record['files']
        },
        'reviewed_imports': {
            **sealed_imports,
            **record['imports']
        },
        'review_sha256': record['review']['sha256'],
    }
    for field, wanted in expected.items():
        if run.get(field) != wanted:
            found.append(f'its review run has another {field} than the '
                         'record and the seal')
    return found


def _reuse_problems(lock: freeze.Lock, name: str, record: dict) -> list[str]:
    """Checks that no other record rests on the same review run."""
    run_id = record['review']['run_id']
    others = [
        other for other, item in sorted(lock.attestations.items())
        if other != name and item.get('kind') != REVOKE and isinstance(
            item.get('review'), dict) and item['review'].get('run_id') == run_id
    ]
    if others:
        return [
            f'its review run {run_id} backs {", ".join(others)} too: one '
            'review backs one record'
        ]
    return []


def problems(root: pathlib.Path, lock: freeze.Lock, name: str, record: dict,
             run_reader: RunReader) -> list[str]:
    """Checks a record: the one check of a record (module docstring).

    It reads hashes, files and the record of a run, and runs no Lean. A
    ``revoke`` record is checked for its form and for naming a record of its
    own unit, nothing else.

    Args:
        root: Repository root.
        lock: The lock that holds the record, or will hold it.
        name: The record's key.
        record: The record.
        run_reader: Reads the record of a run by its id: the local
            ``runs/<id>/run.json`` (``local_reader``) or a published one.

    Returns:
        One message per problem, each naming the record.
    """
    where = f'{freeze.SEAL_NAME}: {name}'
    form = _form_problems(name, record)
    if form:
        return [f'{where}: {problem}' for problem in form]
    if record['kind'] == REVOKE:
        return [
            f'{where}: {problem}' for problem in _revoke_problems(lock, record)
        ]
    kind = KINDS[record['kind']]
    found = _material_problems(root, kind, record)
    found += kind.validate(root, record['unit'], record)
    found += _review_problems(root, lock, kind, record)
    found += _run_problems(lock, kind, record, run_reader)
    found += _reuse_problems(lock, name, record)
    return [f'{where}: {problem}' for problem in found]


def in_force(root: pathlib.Path, lock: freeze.Lock, name: str,
             record: dict) -> bool:
    """Whether a record is in force (``freeze.record_in_force``)."""
    return freeze.record_in_force(root, lock, name, record)


def effective(root: pathlib.Path, lock: freeze.Lock, unit: str, kind: str,
              run_reader: RunReader) -> tuple[str, dict] | None:
    """Returns the record of a unit and a kind that counts.

    Args:
        root: Repository root.
        lock: The lock.
        unit: The unit's name.
        kind: A kind of ``KINDS``.
        run_reader: As ``problems`` takes it.

    Returns:
        ``(key, record)`` of the one record of that unit and kind that is
        in force and valid; None if there is none, or two or more.
    """
    frozen = freeze.frozen_locked(root)
    counted = [(name, record)
               for name, record in records(lock, unit, kind)
               if freeze.record_in_force(root, lock, name, record, frozen) and
               not problems(root, lock, name, record, run_reader)]
    return counted[0] if len(counted) == 1 else None


def unit_of(name: str) -> str:
    """Returns the unit that a record's key names: ``<unit>`` of
    ``<unit>/<kind>/<stamp>``."""
    return name.partition('/')[0]


def effective_for(root: pathlib.Path, lock: freeze.Lock, name: str,
                  run_reader: RunReader) -> tuple[str, dict] | None:
    """Returns the effective record that counts for a record relied on.

    A seal that relies on evidence names the record it relied on, as the
    seal of a solution names the calibration of its challenge under
    ``relies_on``. That key counts while its record is effective, or else
    while the effective record of the same unit and kind attests the same
    bytes as it: the same ``content``, ``files`` and ``imports``; never once
    a revoke withdrew it (module docstring). Every check of such a key calls
    this function.

    Args:
        root: Repository root.
        lock: The lock.
        name: The key relied on.
        run_reader: Reads the runs of the key's unit (``unit_of``), as
            ``problems`` takes it.

    Returns:
        ``(key, record)`` of the effective record that counts for it: the
        record itself, or the one that replaced it; None if the key names no
        record of a kind of ``KINDS``, a revoke withdrew it, the unit has no
        effective record of that kind, or that record attests other bytes.
    """
    record = lock.attestations.get(name)
    if not isinstance(record, dict) or not isinstance(
            record.get('kind'), str) or record['kind'] not in KINDS or (
                record.get('unit') != unit_of(name)) or name in revoked(lock):
        return None
    counted = effective(root, lock, unit_of(name), record['kind'], run_reader)
    if counted is None:
        return None
    if counted[0] == name or all(counted[1].get(field) == record.get(field)
                                 for field in _SAME_BYTES):
        return counted
    return None


def _read_run(path: pathlib.Path, run_id: str) -> dict | None:
    """Reads a run's record, which must name the run."""
    try:
        record = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return None
    if not isinstance(record, dict) or record.get('run_id') != run_id:
        return None
    return record


def local_reader(root: pathlib.Path) -> RunReader:
    """Returns a reader of the runs of this machine, ``runs/<id>/run.json``.
    """

    def read(run_id: str) -> dict | None:
        if not isinstance(run_id, str) or not _RUN_ID.fullmatch(run_id):
            return None
        return _read_run(root / paths.RUNS_DIR / run_id / _RUN_RECORD, run_id)

    return read


def unit_home(unit: str) -> str:
    """Returns the directory whose ``runs/`` holds the published runs of a
    unit: ``results/<claim>`` for a claim, ``domains/<domain>``
    otherwise."""
    if unit_kind(unit) == CLAIM_UNIT:
        return f'{paths.RESULTS_DIR}/{unit.partition(":")[2]}'
    return f'{paths.DOMAINS_DIR}/{unit.partition("@")[0]}'


def published_reader(root: pathlib.Path, unit: str) -> RunReader:
    """Returns a reader of the runs that a unit publishes, and of nothing
    else (module docstring).

    It reads ``<unit home>/runs/<id>/run.json`` (``unit_home``), which must
    name its run, never the runs of this machine.
    """

    def read(run_id: str) -> dict | None:
        if not isinstance(run_id, str) or not _RUN_ID.fullmatch(run_id):
            return None
        return _read_run(
            root / unit_home(unit) / paths.RUNS_DIR / run_id / _RUN_RECORD,
            run_id)

    return read


def repository_reader(root: pathlib.Path, unit: str) -> RunReader:
    """Returns a reader of the runs of a unit, as the repository holds them
    or will once its runs are published.

    It reads the published record (``published_reader``), and, if there is
    none yet, the record of this machine. Only a writer uses it (module
    docstring); a judgment reads the published record alone.
    """
    published = published_reader(root, unit)
    local = local_reader(root)

    def read(run_id: str) -> dict | None:
        found = published(run_id)
        return found if found is not None else local(run_id)

    return read
