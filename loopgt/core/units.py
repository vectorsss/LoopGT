"""Review units: their files, what they rest on, and their levels.

Review units
============

A *unit* is a set of files that is reviewed and made immutable as a whole
(``seal``), its *content*: what other units import and build on.

* a **setup** unit, named ``<domain>``: the manifest, ``Setup.lean``,
  ``Statements.lean``, the certificate checkers and their fixtures;
* a **claim** unit, named ``<domain>:<claim>``: one research statement, in
  ``domains/<domain>/claims/<claim>.json`` and
  ``lean/.../<Domain>/Claims/<Claim>.lean``. The claim name is also the id
  of its result directory ``results/<claim>/``;
* a **challenge** unit, named ``<domain>@<question>``: one open question
  stated in Lean, in ``domains/<domain>/challenges/<question>.json`` and
  ``lean/.../<Domain>/Challenges/<Question>.lean`` (``challenges``).

Evidence about a unit's content, such as a challenge's calibration, is not
content: ``attestations`` records it beside the seal, about one version of
the content. Its files are the unit's *material* (``material_files``). A
challenge in the legacy layout, whose JSON file lists its calibration,
keeps ``Calibration.lean`` among its content until the migration of the
seals (``migration``) moves it out (transitional: removed in PR C).

Imports
=======

A unit rests on what its Lean files import, at any depth: the files of the
modules of the library (``LoopGT``) that they reach (``closure``), but the
Core, which a human froze, and modules outside the library, such as
Mathlib. A seal records the digest of each of those files under
``imports`` (``imports``), and of the files besides Lean that the content
rests on: for a challenge with a side that takes a certificate, its
domain's ``checkers.py``; for a solution, its challenge's JSON file, the
JSON file of the conjecture that a reduction assumes, and ``checkers.py``
for one that gives a certificate. Every module reached must belong to a
unit and none may be a calibration's, which is evidence. Content may
import a draft unit, and its seal is stale until that unit is sealed or
frozen (``stale``). The material of evidence may not
(``material_imports``): a record is in force or not, never stale, and an
edit of a draft, which nothing protects, would withdraw it unrevoked.

The imports of a file are read from its header as Lean reads it
(``module_imports``, ``lean_imports``), and every module must be named in
its plain form, ASCII components between dots, which names exactly one
file. If an import of the header has another form, if Lean would stop in
the header at a comment that does not end or at a tab, or if an ``import``
anywhere in the text is followed by anything but a plain name, or by a
module of the library outside the header, the file is unreadable
(``ImportsUnreadable``): its unit counts as a draft and is not sealed.

A Lean file can also read other files while it is elaborated, with
``include_str`` or code that runs; no seal records those. The Lean lint
refuses ``include_str`` and its kin in every pull request, and code that
runs wherever agents wrote the file (``ci/gate/lean_lint.py``).

Review levels
=============

Every unit is at exactly one level, and nothing an agent writes inside the
unit can raise it:

    draft   not protected: its files may still change
    agent   sealed after an agent review and automatic checks; no human
            has compared it with the source
    human   listed in ``FROZEN`` and locked by a human

The level compares hashes (``level``): ``human`` if every content file is
listed in ``FROZEN`` and locked with its current digest, and so is every
file that its Lean files reach; ``agent`` if its seal records exactly the
current digests of its content files; ``draft`` otherwise.

A sealed unit is *stale* when what it rests on is no longer what it was
sealed on (``stale``): a file it imports changed or is gone, its Lean files
reach a file that its seal does not record, a unit it imports is no longer
sealed or frozen, or, for a solution, a calibration it relies on is no
longer effective and no effective record of the same bytes replaced it
(``attestations.effective_for``), read with the runs that the repository
publishes (``attestations.published_reader``). A seal made before imports
were recorded is never stale (transitional: removed in PR C).

A result takes the lowest level among its domain's Setup, its claim and
every unit that the claim's statement file imports, at any depth: Setups,
challenges and the statement files of other claims (``result_level``). A
unit that is stale counts as a draft, and so does a module of the library
that belongs to no unit; the Core and modules outside the library do not
lower it. The ledger, ``levels`` and the site show that level, and the
ledger refuses ``accepted`` below ``human``, so results of the two kinds
are never mixed (``docs/review_modes.md``).

``seal`` names everything public here as its own, for its callers.
"""

import dataclasses
import pathlib
import re

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_imports
from loopgt.core import paths
from loopgt.core import solutions

SETUP = attestations.SETUP_UNIT
CLAIM = attestations.CLAIM_UNIT
CHALLENGE = attestations.CHALLENGE_UNIT

DRAFT = 'draft'
AGENT = 'agent'
HUMAN = 'human'
LEVELS = (DRAFT, AGENT, HUMAN)  # In ascending order of trust.
# The library's own Lean modules; Mathlib and the rest are outside it.
_LIBRARY = 'LoopGT'
# The Core, which a human froze: it lowers no level (``statement_levels``).
_CORE = f'{_LIBRARY}.Core'
# The file of a calibration's statements or proofs: evidence, not content.
_CALIBRATION_FILE = re.compile(r'/Challenges/[^/]+/Calibration(?:\.lean$|/)')

SETUP_REVIEWER_ROLE = attestations.SETUP_REVIEWER
CLAIM_REVIEWER_ROLE = 'reviewer'
SETUP_REVIEW_FILE = 'setup_review_agent.md'
CLAIM_REVIEW_FILE = 'review.md'
# Next to the challenge's JSON file: ``<question>_review_agent.md``.
CHALLENGE_REVIEW_SUFFIX = challenges.REVIEW_SUFFIX

VERDICT_PREFIX = attestations.VERDICT_PREFIX
APPROVE = attestations.APPROVE
REVISE = 'REVISE'


class SealError(RuntimeError):
    """A unit cannot be sealed. The message says which condition failed."""


class ImportsUnreadable(SealError):
    """A Lean file's imports cannot be read as Lean reads them
    (``lean_imports``), or it is not UTF-8 text."""


@dataclasses.dataclass(frozen=True)
class Unit:
    """A review unit.

    Attributes:
        name: ``<domain>``, ``<domain>:<claim>`` or ``<domain>@<question>``.
        kind: ``setup``, ``claim`` or ``challenge``.
        domain: The domain pack the unit belongs to.
        claim: The claim name, or None for a setup or challenge unit.
        question: The question's id, for a challenge unit; otherwise None.
    """
    name: str
    kind: str
    domain: str
    claim: str | None = None
    question: str | None = None

    @property
    def reviewer_role(self) -> str:
        """The role whose approval the unit needs."""
        return CLAIM_REVIEWER_ROLE if self.kind == CLAIM else (
            SETUP_REVIEWER_ROLE)


def parse_unit(name: str) -> Unit:
    """Parses a unit name.

    Args:
        name: ``<domain>``, ``<domain>:<claim>`` or ``<domain>@<question>``,
            all in snake_case.

    Returns:
        The unit.

    Raises:
        SealError: If the name is malformed.
    """
    malformed = SealError(f'"{name}" is not a unit name: use <domain>, '
                          '<domain>:<claim> or <domain>@<question>')
    if '@' in name:
        domain, _, question = name.partition('@')
        if not domains.is_valid_name(domain) or (
                not challenges.is_valid_question(question)):
            raise malformed
        return Unit(name=name, kind=CHALLENGE, domain=domain, question=question)
    domain, _, claim = name.partition(':')
    if not domains.is_valid_name(domain) or (':' in name and
                                             not domains.is_valid_name(claim)):
        raise malformed
    if claim:
        return Unit(name=name, kind=CLAIM, domain=domain, claim=claim)
    return Unit(name=name, kind=SETUP, domain=domain)


def camel_case(name: str) -> str:
    """Converts a snake_case name to a Lean module name component.

    A copy of ``scaffold.camel_case``: this module is frozen, so it imports no
    module that is not.
    """
    return ''.join(part.capitalize() for part in name.split('_'))


def required_files(root: pathlib.Path, unit: Unit) -> list[str]:
    """Lists the files a unit must have, relative to the root.

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        The required paths, whether or not they exist. For a challenge in
        the legacy layout, ``Calibration.lean`` is one of them (module
        docstring).

    Raises:
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    domain = domains.load(root, unit.domain)
    pack = f'{paths.DOMAINS_DIR}/{unit.domain}'
    if unit.kind == SETUP:
        return [
            f'{pack}/{domains.MANIFEST_NAME}',
            f'{domain.lean_dir}/Setup.lean',
            f'{domain.lean_dir}/Statements.lean',
        ]
    if unit.kind == CHALLENGE:
        found = [
            challenges.json_file(unit.domain, unit.question),
            challenges.lean_file(domain, unit.question),
        ]
        # The legacy layout, transitional: removed in PR C.
        if challenges.legacy_calibration(root, unit.domain, unit.question):
            found.append(challenges.calibration_file(domain, unit.question))
        return found
    return [
        f'{pack}/{domains.CLAIMS_DIR}/{unit.claim}.json',
        f'{domain.lean_dir}/Claims/{camel_case(unit.claim)}.lean',
    ]


def unit_files(root: pathlib.Path, unit: Unit) -> list[str]:
    """Lists the content of a unit: every file that belongs to it.

    For a setup unit this adds the checkers and all fixtures to the required
    files, when they exist, and for a solution that gives a certificate the
    certificate (``solutions``).

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        Sorted paths relative to the root.

    Raises:
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    files = set(required_files(root, unit))
    if unit.kind == SETUP:
        pack = f'{paths.DOMAINS_DIR}/{unit.domain}'
        if (root / pack / domains.CHECKERS_NAME).is_file():
            files.add(f'{pack}/{domains.CHECKERS_NAME}')
        files.update(
            freeze.expand_entries(root, [f'{pack}/{domains.FIXTURES_DIR}/']))
    if unit.kind == CLAIM:
        try:
            solution = solutions.load(root, unit.domain, unit.claim)
        except solutions.SolutionError:
            solution = None
        if solution is not None and solution.certificate:
            files.add(solution.certificate)
    return sorted(files)


def hashes(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Returns the sha256 digest of each content file of a unit (None if
    absent)."""
    return {
        name: freeze.current_digest(root, name)
        for name in unit_files(root, unit)
    }


def material_files(root: pathlib.Path, unit: Unit) -> list[str]:
    """Lists the material of a unit's evidence (module docstring).

    Returns:
        For a challenge, the two files of its calibration:
        ``<question>/calibration.json`` and ``Calibration.lean``; nothing for
        another unit.

    Raises:
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    if unit.kind != CHALLENGE:
        return []
    return attestations.KINDS[attestations.CALIBRATION].materials(
        root, unit.name)


def material_hashes(root: pathlib.Path, unit: Unit) -> dict[str, str | None]:
    """Returns the sha256 digest of each file of a unit's material (None if
    absent)."""
    return {
        name: freeze.current_digest(root, name)
        for name in material_files(root, unit)
    }


def _is_library(module: str) -> bool:
    """Whether a module is the library's own, the Core included."""
    return module == _LIBRARY or module.startswith(f'{_LIBRARY}.')


def module_file(module: str) -> str:
    """Returns the file of a module of the library, from the root."""
    return f'{paths.LEAN_DIR}/{module.replace(".", "/")}.lean'


def _read_imports(path: pathlib.Path, name: str) -> list[str]:
    """Reads the imports of a Lean file (``module_imports``)."""
    try:
        text = path.read_text(encoding='utf-8')
    except UnicodeDecodeError as error:
        raise ImportsUnreadable(f'{name} is not UTF-8 text') from error
    except OSError:
        return []
    try:
        return lean_imports.library_imports(text, _LIBRARY)
    except lean_imports.Unreadable as error:
        raise ImportsUnreadable(f'{name} {error}') from error


def module_imports(path: pathlib.Path) -> list[str]:
    """Returns the modules that a Lean file imports.

    Reads the file's header as Lean does (``lean_imports.header_imports``):
    ``module``, ``prelude``, whitespace, comments, and import commands, with
    their modifiers ``public``, ``private`` and ``meta``, up to the first
    other command. A doc comment (``/-!`` or ``/--``) ends the header, as it
    does for Lean. Every module must be named in the plain form that this
    reader reads exactly as Lean does (``lean_imports``).

    Args:
        path: The Lean file.

    Returns:
        The imported modules, in order; none if the file cannot be read.

    Raises:
        ImportsUnreadable: If an import of the header names its module in
            another form than the plain one, or Lean would stop in the
            header at a comment that does not end or at a tab; if an
            ``import`` anywhere in the text is followed by anything but a
            plain name, or names a module of the library outside the
            header; or if the file is not UTF-8 text.
    """
    return _read_imports(path, str(path))


def closure(root: pathlib.Path, lean_files: list[str]) -> list[str]:
    """Lists what Lean files rest on: the files of the modules they import.

    Args:
        root: Repository root.
        lean_files: Lean files, from the root.

    Returns:
        The sorted files of every module of the library that the files
        import, at any depth, but the Core and the given files themselves.
        A file that does not exist is listed and imports nothing.

    Raises:
        ImportsUnreadable: If a file on the way imports a module of the
            library outside its header.
    """
    given = set(lean_files)
    todo = [
        module for name in sorted(given)
        for module in _read_imports(root / name, name)
    ]
    seen, found = set(), set()
    while todo:
        module = todo.pop()
        if module in seen or module == _CORE or not _is_library(module):
            continue
        seen.add(module)
        name = module_file(module)
        if name in given:
            continue
        found.add(name)
        todo += _read_imports(root / name, name)
    return sorted(found)


def _owners(root: pathlib.Path) -> dict[str, str]:
    """Maps every content file of every unit to the unit's name."""
    owners = {}
    for name in domains.list_names(root):
        pack = root / paths.DOMAINS_DIR / name
        unit_names = [
            name, *(f'{name}:{claim}' for claim in domains.claim_ids(pack)),
            *(f'{name}@{question}' for question in challenges.ids(pack)
              if challenges.is_valid_question(question))
        ]
        for unit_name in unit_names:
            try:
                files = unit_files(root, parse_unit(unit_name))
            except (SealError, domains.DomainError):
                continue
            for file in files:
                owners[file] = unit_name
    return owners


def _beside_lean(root: pathlib.Path, unit: Unit) -> list[str]:
    """The files besides Lean that a unit's content rests on (module
    docstring, "Imports").

    A malformed JSON file rests on nothing besides Lean: such a unit is not
    sealed, and its content changes when it is repaired.
    """
    checkers = f'{paths.DOMAINS_DIR}/{unit.domain}/{domains.CHECKERS_NAME}'
    if unit.kind == CHALLENGE:
        try:
            challenge = challenges.load_statement(root, unit.domain,
                                                  unit.question)
        except challenges.ChallengeError:
            return []
        return [checkers] if any(
            side.certificate for side in challenge.sides.values()) else []
    if unit.kind != CLAIM:
        return []
    try:
        solution = solutions.load(root, unit.domain, unit.claim)
    except solutions.SolutionError:
        return []
    if solution is None:
        return []
    found = [
        challenges.json_file(unit.domain, question)
        for question in filter(None, (solution.question, solution.assuming))
    ]
    return found + ([checkers] if solution.certificate else [])


def _pinned(root: pathlib.Path, unit: Unit, lean_files: list[str],
            beside: list[str], owners: dict[str, str]) -> dict[str, str]:
    """Records the digests of what a unit rests on, refusing a module of
    no unit and a calibration's (module docstring, "Imports")."""
    for name in lean_files:
        if _CALIBRATION_FILE.search(name):
            raise SealError(f'{unit.name}: it imports {name}, which is a '
                            'calibration\'s: evidence, not content')
        if name not in owners:
            raise SealError(f'{unit.name}: it imports {name}, which belongs '
                            'to no unit')
    found = {}
    for name in [*lean_files, *beside]:
        sha = freeze.current_digest(root, name)
        if sha is None:
            raise SealError(f'{unit.name}: it rests on {name}, which does not '
                            'exist')
        found[name] = sha
    return dict(sorted(found.items()))


def _imports(root: pathlib.Path, unit: Unit,
             owners: dict[str, str]) -> dict[str, str]:
    lean_files = [
        name for name in unit_files(root, unit) if name.endswith('.lean')
    ]
    return _pinned(root, unit, closure(root, lean_files),
                   _beside_lean(root, unit), owners)


def imports(root: pathlib.Path, unit: Unit) -> dict[str, str]:
    """Returns the digests of what a unit's content rests on.

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        Each file of ``closure`` of the unit's Lean files, and each file
        besides Lean that the content rests on (module docstring, "Imports"),
        with its digest.

    Raises:
        SealError: If a module reached belongs to no unit, is a
            calibration's, or does not exist; ``ImportsUnreadable`` if a file
            on the way cannot be read as Lean reads it.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    return _imports(root, unit, _owners(root))


def material_imports(root: pathlib.Path, unit: Unit) -> dict[str, str]:
    """Returns the digests of what a unit's material imports.

    Args:
        root: Repository root.
        unit: The unit.

    Returns:
        For a challenge, each file of ``closure`` of ``Calibration.lean`` but
        the challenge's own content and material, with its digest; nothing
        for another unit or if the file does not exist.

    Raises:
        SealError: As ``imports``, and if a file reached belongs to a unit
            that is a draft (module docstring, "Imports").
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    if unit.kind != CHALLENGE:
        return {}
    statements = challenges.calibration_file(domains.load(root, unit.domain),
                                             unit.question)
    own = set(unit_files(root, unit)) | set(material_files(root, unit))
    found = [name for name in closure(root, [statements]) if name not in own]
    owners = _owners(root)
    pinned = _pinned(root, unit, found, [], owners)
    drafts = sorted(owner for owner in {owners[name] for name in found} -
                    {unit.name} if level(root, owner) == DRAFT)
    if drafts:
        raise SealError(
            f'{unit.name}: its calibration imports {", ".join(drafts)}, which '
            f'{"is" if len(drafts) == 1 else "are"} not sealed or frozen. A '
            'record of evidence rests only on units whose files are protected: '
            'seal or freeze it first')
    return pinned


def review_scope(
    root: pathlib.Path,
    unit: Unit,
    review_kind: str = attestations.CONTENT_REVIEW
) -> tuple[dict[str, str | None], dict[str, str]]:
    """Says what a review run of a unit records when it starts.

    The launcher records it, and ``seal`` and ``attest`` compare it with the
    files as they are.

    Args:
        root: Repository root.
        unit: The unit under review.
        review_kind: ``content``, a review of the unit, or ``calibration``,
            a review of a challenge's calibration alone.

    Returns:
        The files the run reviews, with their digests: the content, and for
        a challenge the files of its material that exist, all of which a
        review of the calibration needs; and the files that they import,
        with their digests (``imports``, ``material_imports``).

    Raises:
        SealError: If the review kind is unknown or is a calibration's for
            another unit than a challenge, the material of such a review is
            missing, or ``imports`` refuses what the unit rests on.
        domains.DomainError: If the unit's domain cannot be loaded.
    """
    if review_kind not in attestations.REVIEW_KINDS:
        raise SealError(f'"{review_kind}" is not a kind of review: use one of '
                        f'{", ".join(attestations.REVIEW_KINDS)}')
    if review_kind != attestations.CONTENT_REVIEW and unit.kind != CHALLENGE:
        raise SealError(f'{unit.name} has no {review_kind} to review: only a '
                        'challenge does')
    files = hashes(root, unit)
    found = imports(root, unit)
    materials = material_hashes(root, unit)
    missing = [name for name, sha in materials.items() if sha is None]
    if review_kind == attestations.CALIBRATION_REVIEW and missing:
        raise SealError(f'{unit.name}: a review of its calibration needs '
                        f'{", ".join(missing)}')
    present = {name: sha for name, sha in materials.items() if sha is not None}
    if present:
        found = {**found, **material_imports(root, unit)}
    return {**files, **present}, dict(sorted(found.items()))


def _human(root: pathlib.Path, current: dict[str, str]) -> bool:
    """Whether content files and every file that they reach are listed in
    ``FROZEN`` and locked with their current digests."""
    frozen = freeze.frozen_locked(root)
    if any(frozen.get(name) != sha for name, sha in current.items()):
        return False
    try:
        reached = closure(root,
                          [name for name in current if name.endswith('.lean')])
    except SealError:
        return False
    return all(
        name in frozen and freeze.current_digest(root, name) == frozen[name]
        for name in reached)


def level(root: pathlib.Path, unit_name: str) -> str:
    """Returns the review level of a unit (module docstring).

    Args:
        root: Repository root.
        unit_name: ``<domain>``, ``<domain>:<claim>`` or
            ``<domain>@<question>``.

    Returns:
        ``human`` if every content file of the unit and every file that its
        Lean files reach is listed in ``FROZEN`` and locked with its current
        digest, ``agent`` if the unit is sealed with exactly the current
        digests of its content files, and ``draft`` otherwise, including
        when the unit cannot be loaded or a file is missing or unreadable.
    """
    try:
        unit = parse_unit(unit_name)
        files = unit_files(root, unit)
        found = freeze.read_lock(root)
    except (SealError, domains.DomainError, ValueError):
        return DRAFT
    current = {name: freeze.current_digest(root, name) for name in files}
    if None in current.values():
        return DRAFT
    if _human(root, current):
        return HUMAN
    entry = found.units.get(unit.name)
    if entry is not None and entry.get('files') == current:
        return AGENT
    return DRAFT


def _reliance_problems(root: pathlib.Path, found: freeze.Lock,
                       entry: dict) -> list[str]:
    """Says which calibrations that a solution relies on stopped counting."""
    relies_on = entry.get('relies_on')
    if 'derived' in entry and not relies_on:
        return ['its seal names no calibration that it relies on']
    if relies_on is None:
        return []
    if not isinstance(relies_on, list) or not all(
            isinstance(name, str) for name in relies_on):
        return ['the calibrations that it relies on are not a list of keys']
    problems = []
    for name in relies_on:
        reader = attestations.published_reader(root, attestations.unit_of(name))
        if attestations.effective_for(root, found, name, reader) is None:
            problems.append(f'{name}, which it relies on, is no longer '
                            'effective')
    return problems


def _stale(root: pathlib.Path, unit: Unit, found: freeze.Lock,
           owners: dict[str, str]) -> list[str]:
    """Says why a sealed unit is stale (``stale``)."""
    entry = found.units.get(unit.name)
    # A seal made before imports were recorded, transitional: removed in
    # PR C.
    if entry is None or 'imports' not in entry:
        return []
    recorded = entry['imports']
    if not freeze.is_digests(recorded):
        return ['its seal records its imports in another form']
    reasons = []
    for name, sha in sorted(recorded.items()):
        current = freeze.current_digest(root, name)
        if current is None:
            reasons.append(f'{name}, which it imports, is gone')
        elif current != sha:
            reasons.append(f'{name}, which it imports, changed after its seal')
    try:
        now = _imports(root, unit, owners)
    except (SealError, domains.DomainError) as error:
        reasons.append(str(error))
        now = {}
    reasons += [
        f'it imports {name}, which its seal does not record'
        for name in sorted(set(now) - set(recorded))
    ]
    for name in sorted(recorded):
        owner = owners.get(name)
        if owner is None:
            reasons.append(f'{name}, which it imports, belongs to no unit')
        elif owner != unit.name and level(root, owner) == DRAFT:
            reasons.append(f'{owner}, which it imports, is not sealed or '
                           'frozen')
    return reasons + _reliance_problems(root, found, entry)


def _stale_of(root: pathlib.Path, unit_name: str, found: freeze.Lock,
              owners: dict[str, str]) -> list[str]:
    """``_stale`` of a unit by its name; nothing for a malformed name, which
    has no seal and counts as a draft anyway."""
    try:
        unit = parse_unit(unit_name)
    except SealError:
        return []
    return _stale(root, unit, found, owners)


def stale(root: pathlib.Path, unit_name: str) -> list[str]:
    """Says why a unit is stale (module docstring, "Review levels").

    Args:
        root: Repository root.
        unit_name: The unit.

    Returns:
        One reason per file it imports that changed or is gone, per file
        that its Lean files reach and its seal does not record, per unit it
        imports that is no longer sealed or frozen, and, for a solution, per
        calibration it relies on that is no longer effective and that no
        effective record of the same bytes replaced. Nothing if it is fresh,
        has no seal, or its seal records no imports (transitional: removed
        in PR C).
    """
    try:
        found = freeze.read_lock(root)
    except ValueError as error:
        return [str(error)]
    return _stale_of(root, unit_name, found, _owners(root))


@dataclasses.dataclass
class _Walk:
    """What a result's statement rests on (``statement_levels``).

    Attributes:
        units: The units met, by name.
        drafts: The modules of the library that belong to no unit, and the
            units and modules whose imports cannot be read.
    """
    units: list[str] = dataclasses.field(default_factory=list)
    drafts: list[str] = dataclasses.field(default_factory=list)


def _walk(root: pathlib.Path, statement: str, claim: str,
          owners: dict[str, str]) -> _Walk:
    """Walks the imports of a claim's statement file, at any depth."""
    found = _Walk()
    try:
        todo = _read_imports(root / statement, statement)
    except ImportsUnreadable:
        found.drafts.append(claim)
        return found
    seen = set()
    while todo:
        module = todo.pop(0)
        if module in seen or module == _CORE or not _is_library(module):
            continue
        seen.add(module)
        name = module_file(module)
        unit = owners.get(name)
        if unit is None:
            found.drafts.append(module)
        elif unit not in found.units:
            found.units.append(unit)
        try:
            todo += _read_imports(root / name, name)
        except ImportsUnreadable:
            found.drafts.append(unit or module)
    return found


def _units_of(root: pathlib.Path, domain: str, result_id: str,
              owners: dict[str, str]) -> tuple[list[str], list[str]]:
    """The units that a result rests on, the Setup and the claim first, and
    the names that count as drafts whatever their level."""
    claim = f'{domain}:{result_id}'
    claim_file = (root / paths.DOMAINS_DIR / domain / domains.CLAIMS_DIR /
                  f'{result_id}.json')
    if not claim_file.is_file():
        return [domain], []
    try:
        statement = required_files(root, parse_unit(claim))[1]
    except (SealError, domains.DomainError):
        return [domain, claim], [claim]
    walked = _walk(root, statement, claim, owners)
    units = [domain, claim]
    units += [unit for unit in walked.units if unit not in units]
    return units, walked.drafts


def statement_levels(root: pathlib.Path, domain: str,
                     result_id: str) -> dict[str, str]:
    """Returns the levels that a result's specification rests on.

    They are the level of the domain's Setup and, if ``result_id`` names a
    claim of the domain, of that claim and of everything that its statement
    file imports, at any depth:

    * a module of a Setup, of a challenge or of another claim's statement
      file counts with the level of its unit;
    * a unit that is stale (``stale``), or one of whose files cannot be read
      as Lean reads it, counts as a draft;
    * any other module of the library (``LoopGT``), such as a proof, a
      calibration's statements, a shared lemma or the library's root,
      belongs to no unit and counts as a draft, and so does a module whose
      file is missing;
    * the Core, which a human froze, and every module outside the library,
      such as Mathlib, do not count.

    Args:
        root: Repository root.
        domain: The result's domain.
        result_id: The result id, which is also its claim name if it has one.

    Returns:
        The level of each unit, by its name, and of each library module that
        belongs to no unit, by the module's name.
    """
    owners = _owners(root)
    units, drafts = _units_of(root, domain, result_id, owners)
    try:
        found = freeze.read_lock(root)
    except ValueError:
        return dict.fromkeys(units + drafts, DRAFT)
    levels = {
        unit:
            DRAFT if _stale_of(root, unit, found, owners) else level(
                root, unit) for unit in units
    }
    levels.update(dict.fromkeys(drafts, DRAFT))
    return levels


def result_level(root: pathlib.Path, domain: str, result_id: str) -> str:
    """Returns the review level a result may claim.

    Args:
        root: Repository root.
        domain: The result's domain.
        result_id: The result id, which is also its claim name if it has one.

    Returns:
        The lowest of the levels that its specification rests on
        (``statement_levels``).
    """
    return min(statement_levels(root, domain, result_id).values(),
               key=LEVELS.index)


def result_stale(root: pathlib.Path, domain: str, result_id: str) -> list[str]:
    """Says why a result's specification is stale.

    Returns:
        One message per reason of each unit that ``statement_levels``
        counts, ``<unit>: <reason>``; nothing if none of them is stale.
    """
    owners = _owners(root)
    units, _ = _units_of(root, domain, result_id, owners)
    try:
        found = freeze.read_lock(root)
    except ValueError as error:
        return [str(error)]
    return [
        f'{unit}: {reason}' for unit in units
        for reason in _stale_of(root, unit, found, owners)
    ]


def review_file(unit: Unit) -> str:
    """Returns where the reviewing role writes its review, from the root."""
    if unit.kind == SETUP:
        return f'{paths.DOMAINS_DIR}/{unit.domain}/{SETUP_REVIEW_FILE}'
    if unit.kind == CHALLENGE:
        return challenges.review_file(unit.domain, unit.question)
    return f'{paths.RESULTS_DIR}/{unit.claim}/{CLAIM_REVIEW_FILE}'


# Reads the verdict of a review file, as every check of a review reads it.
verdict = attestations.verdict


def _legacy_uncalibrated(root: pathlib.Path, unit: Unit,
                         found: str) -> str | None:
    """The rule for a challenge in the legacy layout: its JSON file lists
    its calibration, and its seal records the audit. It holds for a seal
    made before the records of evidence, which records no imports, and for
    a frozen challenge that has no seal; a seal made since then never holds
    the legacy layout (``seal``), so one that does is no calibration.
    Transitional: removed in PR C."""
    try:
        entry = freeze.read_seals(root).get(unit.name) or {}
    except ValueError as error:
        return str(error)
    if 'imports' in entry:
        return (f'{unit.name}: its JSON file lists its calibration, which no '
                'seal made since the records of evidence holds: move it to '
                f'{challenges.calibration_json(unit.domain, unit.question)}')
    try:
        challenge = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return str(error)
    problems = challenges.calibration_problems(challenge)
    if problems:
        return problems[0]
    if found == HUMAN:
        return None
    recorded = entry.get('calibration')
    if not isinstance(recorded, dict) or set(recorded) != {
            target.theorem for target in challenge.calibration
    }:
        return (f'the seal of {unit.name} records no audit of its '
                'calibration; it was sealed with the build skipped')
    return None


def _no_record(root: pathlib.Path, unit: Unit) -> str:
    """Says why a challenge in the current layout has no calibration record
    in force."""
    try:
        challenge = challenges.load(root, unit.domain, unit.question)
    except challenges.ChallengeError as error:
        return str(error)
    missing = challenges.calibration_problems(challenge)
    if missing:
        return missing[0]
    return (f'no calibration of {unit.name} is in force: its seal was made '
            'with the build skipped, the calibration was revoked, or its '
            'record attests other bytes')


def uncalibrated(root: pathlib.Path, unit_name: str) -> str | None:
    """Says why a challenge is not calibrated, or returns None.

    A challenge is calibrated if it is sealed or frozen, not stale, and has
    an effective calibration record (``attestations.effective``), whose run
    is read from the runs that the repository publishes, never from this
    machine's (``attestations.published_reader``). A frozen challenge has
    one only while its seal entry exists, as a record of origin ``seal`` or
    ``migrate`` rests on the review that the seal names: it is calibrated
    before it is frozen, and frozen without being unsealed. A challenge in
    the legacy layout is calibrated, until it is migrated, if its JSON file
    lists a calibration of every kind it needs and, if it is sealed, its
    seal records no imports and the audit of every target (transitional:
    removed in PR C).

    Args:
        root: Repository root.
        unit_name: ``<domain>@<question>``.

    Returns:
        None if it is calibrated, otherwise why not.
    """
    try:
        unit = parse_unit(unit_name)
    except SealError as error:
        return str(error)
    if unit.kind != CHALLENGE:
        return f'{unit_name} is not a challenge'
    found = level(root, unit_name)
    if found == DRAFT:
        return f'{unit_name} is a draft'
    # The legacy layout, transitional: removed in PR C.
    if challenges.legacy_calibration(root, unit.domain, unit.question):
        return _legacy_uncalibrated(root, unit, found)
    reasons = stale(root, unit_name)
    if reasons:
        return f'{unit_name} is stale: {reasons[0]}'
    try:
        lock = freeze.read_lock(root)
    except ValueError as error:
        return str(error)
    reader = attestations.published_reader(root, unit_name)
    if attestations.effective(root, lock, unit_name, attestations.CALIBRATION,
                              reader) is not None:
        return None
    problems = [
        attestations.problems(root, lock, name, record, reader)
        for name, record in attestations.records(lock, unit_name,
                                                 attestations.CALIBRATION)
        if freeze.record_in_force(root, lock, name, record)
    ]
    if not problems:
        return _no_record(root, unit)
    valid = sum(1 for found_problems in problems if not found_problems)
    if valid > 1:
        return (f'{valid} calibrations of {unit_name} are in force; one '
                'counts, two count as none')
    return next(
        found_problems[0] for found_problems in problems if found_problems)


def rests_on(root: pathlib.Path, unit_name: str, files: set[str]) -> bool:
    """Whether a unit's content rests on any of some files now, read from
    its files, not from its seal.

    Returns:
        True if it imports one of the files or rests on one besides Lean
        (module docstring, "Imports"), or if that cannot be told.
    """
    try:
        unit = parse_unit(unit_name)
        lean_files = [
            file for file in unit_files(root, unit) if file.endswith('.lean')
        ]
        reached = set(closure(root, lean_files)) | set(_beside_lean(root, unit))
    except (SealError, domains.DomainError):
        return True
    return bool(reached & files)
