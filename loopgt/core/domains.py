"""Domain packs.

A domain pack is a directory ``domains/<name>/`` that plugs one class of
games into the core. Its ``domain.json`` manifest names the Lean module that
holds the specification, the audit targets and the certificate types the
pack can check. See ``docs/domain_packs.md`` for the full contract.

Targets come from two places. The manifest lists the targets that belong to
the Setup itself: non-emptiness and calibration statements. A research
statement is a *claim*: one target in its own file
``domains/<name>/claims/<claim>.json``, with its definitions in its own Lean
file, so that it can be reviewed and made immutable on its own, after the
Setup (``docs/review_modes.md``). A claim that names a ``certificate`` and
no ``theorem``, a solution at trust level L4 (``solutions``), is no audit
target: a checker decides it, not Lean.
"""

import dataclasses
import json
import pathlib
import re

from loopgt.core import paths

MANIFEST_NAME = 'domain.json'
CHECKERS_NAME = 'checkers.py'
CLAIMS_DIR = 'claims'
FIXTURES_DIR = 'fixtures'

# Target kinds with a meaning to the core. Other kinds are free-form labels.
NONEMPTY = 'nonempty'
CALIBRATION = 'calibration'
RESEARCH = 'research'

_NAME_PATTERN = re.compile(r'[a-z][a-z0-9_]*')
# A Lean name without escapes: components separated by dots.
_LEAN_NAME_PATTERN = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
_REQUIRED_KEYS = ('name', 'title', 'lean_module', 'result_classes', 'targets')

RESULT_CLASSES = frozenset({'property', 'bound', 'complexity', 'construction'})


class DomainError(ValueError):
    """A domain pack is missing or its manifest is malformed."""


@dataclasses.dataclass(frozen=True)
class Target:
    """One audit target: a Lean theorem and the frozen statement it proves.

    Attributes:
        theorem: Fully qualified name of the theorem in a proof file.
        statement: Fully qualified name of a ``Prop`` definition in a frozen
            or sealed file, usually a ``Stmt_*``. A name, not a term: the
            audit reads it from the built modules and parses no Lean
            (``lean_audit``). A refutation is a ``Stmt_*`` defined as the
            negation.
        kind: ``nonempty``, ``calibration``, ``research`` or a free-form
            label such as ``refutation``.
        unit: The review unit the target belongs to: the domain name for a
            manifest target, ``<domain>:<claim>`` for a claim.
    """
    theorem: str
    statement: str
    kind: str = RESEARCH
    unit: str = ''


@dataclasses.dataclass(frozen=True)
class Domain:
    """A loaded domain pack.

    Attributes:
        name: Directory name of the pack, in snake_case.
        title: One-line human description.
        path: Absolute path of the pack directory.
        lean_module: Lean module that imports the pack's Setup, Statements
            and Proofs.
        result_classes: Result classes the pack states results in.
        targets: Audit targets: the manifest's, then one per claim.
    """
    name: str
    title: str
    path: pathlib.Path
    lean_module: str
    result_classes: tuple[str, ...]
    targets: tuple[Target, ...]

    @property
    def checkers_path(self) -> pathlib.Path:
        """Path of the pack's certificate checkers (may not exist)."""
        return self.path / CHECKERS_NAME

    @property
    def lean_dir(self) -> str:
        """Directory of the pack's Lean files, relative to the root."""
        return f'{paths.LEAN_DIR}/{self.lean_module.replace(".", "/")}'


def is_valid_name(name: str) -> bool:
    """Returns whether ``name`` is a legal domain name (snake_case)."""
    return _NAME_PATTERN.fullmatch(name) is not None


def _parse_target(raw: dict, manifest: pathlib.Path, unit: str) -> Target:
    if not isinstance(raw, dict):
        raise DomainError(f'{manifest}: a target must be a JSON object')
    for key in ('theorem', 'statement'):
        if not isinstance(raw.get(key), str) or not raw[key].strip():
            raise DomainError(f'{manifest}: target without a "{key}"')
    for key in ('theorem', 'statement'):
        if not _LEAN_NAME_PATTERN.fullmatch(raw[key]):
            raise DomainError(f'{manifest}: the {key} "{raw[key]}" is not '
                              'a Lean declaration name')
    return Target(theorem=raw['theorem'],
                  statement=raw['statement'],
                  kind=raw.get('kind', RESEARCH),
                  unit=unit)


def claim_ids(pack_dir: pathlib.Path) -> list[str]:
    """Lists the claims of a pack: the stems of ``claims/*.json``."""
    return sorted(path.stem for path in (pack_dir / CLAIMS_DIR).glob('*.json'))


def _load_claims(name: str, pack_dir: pathlib.Path) -> list[Target]:
    targets = []
    for claim in claim_ids(pack_dir):
        claim_file = pack_dir / CLAIMS_DIR / f'{claim}.json'
        if not is_valid_name(claim):
            raise DomainError(f'{claim_file}: claim names use snake_case')
        try:
            raw = json.loads(claim_file.read_text(encoding='utf-8'))
        except json.JSONDecodeError as error:
            raise DomainError(f'{claim_file}: {error}') from error
        if (isinstance(raw, dict) and 'theorem' not in raw and
                isinstance(raw.get('certificate'), str)):
            continue
        targets.append(_parse_target(raw, claim_file, f'{name}:{claim}'))
    return targets


def load(root: pathlib.Path, name: str) -> Domain:
    """Loads the domain pack ``name``.

    Args:
        root: Repository root.
        name: Directory name of the pack under ``domains/``.

    Returns:
        The parsed domain.

    Raises:
        DomainError: If the pack does not exist or its manifest is invalid.
    """
    if not is_valid_name(name):
        raise DomainError(f'"{name}" is not a valid domain name')
    path = root / paths.DOMAINS_DIR / name
    manifest = path / MANIFEST_NAME
    if not manifest.is_file():
        raise DomainError(f'No domain pack at {path}')
    try:
        raw = json.loads(manifest.read_text(encoding='utf-8'))
    except json.JSONDecodeError as error:
        raise DomainError(f'{manifest}: {error}') from error
    missing = [key for key in _REQUIRED_KEYS if key not in raw]
    if missing:
        raise DomainError(f'{manifest}: missing keys {missing}')
    if raw['name'] != name:
        raise DomainError(
            f'{manifest}: name "{raw["name"]}" does not match directory')
    unknown = set(raw['result_classes']) - RESULT_CLASSES
    if unknown:
        raise DomainError(
            f'{manifest}: unknown result classes {sorted(unknown)}')
    if not _LEAN_NAME_PATTERN.fullmatch(raw['lean_module']):
        raise DomainError(f'{manifest}: bad lean_module')
    return Domain(
        name=name,
        title=raw['title'],
        path=path,
        lean_module=raw['lean_module'],
        result_classes=tuple(raw['result_classes']),
        targets=tuple([
            _parse_target(target, manifest, name) for target in raw['targets']
        ] + _load_claims(name, path)))


def list_names(root: pathlib.Path) -> list[str]:
    """Lists the names of all domain packs in the repository."""
    base = root / paths.DOMAINS_DIR
    if not base.is_dir():
        return []
    return sorted(entry.name
                  for entry in base.iterdir()
                  if (entry / MANIFEST_NAME).is_file())
