"""Scaffold for new domain packs and claims.

``new_domain`` copies ``templates/domain`` to ``domains/<name>`` and
``templates/lean`` to ``lean/LoopGT/Domains/<CamelName>``, filling
in the placeholders ``__NAME__`` and ``__CAMEL__``. Certificate checkers
are scaffolded only when asked: ``templates/checkers`` then adds
``checkers.py`` and empty fixture directories to the pack. The new files
are drafts: before any research runs, a human reviews the Setup and adds
it to ``FROZEN``, or an agent reviews it and ``seal`` seals it.

``new_claim`` writes a claim of a domain from ``templates/claim``: its
``claims/<claim>.json``, its statement file ``Claims/<Claim>.lean`` and its
proof module ``Claims/<Claim>/Proof.lean``, with every name in the claim's
namespace (``claim_namespace``). ``docs/domain_packs.md`` describes the
layout.

The templates are package data, next to this module
(``loopgt/records/templates``), so that the scaffold works from
an installed package too.
"""

import json
import pathlib

from loopgt.core import domains
from loopgt.core import paths

TEMPLATES = pathlib.Path(__file__).resolve().parent / 'templates'
_NAME_PLACEHOLDER = '__NAME__'
_CAMEL_PLACEHOLDER = '__CAMEL__'
_LEAN_ROOT_FILE = 'LoopGT.lean'
_LEAN_DOMAINS = ('LoopGT', 'Domains')
_LEAN_CLAIMS = 'Claims'
_PROOF_FILE = 'Proof.lean'


def camel_case(name: str) -> str:
    """Converts a snake_case domain name to a Lean module name component."""
    return ''.join(part.capitalize() for part in name.split('_'))


def claim_namespace(domain: str, claim: str) -> str:
    """Returns the Lean namespace of a claim's declarations.

    Args:
        domain: The domain name, in snake_case.
        claim: The claim name, in snake_case.

    Returns:
        ``LoopGT.<Domain>.<Claim>``: the domain's namespace, then
        the claim's name in CamelCase.
    """
    return f'{_LEAN_DOMAINS[0]}.{camel_case(domain)}.{camel_case(claim)}'


def _render(text: str, name: str) -> str:
    return (text.replace(_NAME_PLACEHOLDER,
                         name).replace(_CAMEL_PLACEHOLDER, camel_case(name)))


def _copy_tree(source: pathlib.Path, destination: pathlib.Path,
               name: str) -> list[pathlib.Path]:
    written = []
    for path in sorted(source.rglob('*')):
        if not path.is_file():
            continue
        target = destination / _render(
            path.relative_to(source).as_posix(), name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(_render(path.read_text(encoding='utf-8'), name),
                          encoding='utf-8')
        written.append(target)
    return written


def new_domain(root: pathlib.Path,
               name: str,
               checkers: bool = False) -> list[pathlib.Path]:
    """Creates a draft domain pack.

    Args:
        root: Repository root.
        name: Name of the new pack, in snake_case.
        checkers: Also scaffold ``checkers.py`` and ``fixtures/``.

    Returns:
        The files that were written.

    Raises:
        domains.DomainError: If the name is invalid or already taken.
    """
    if not domains.is_valid_name(name):
        raise domains.DomainError(
            f'"{name}" is not a valid domain name: use snake_case')
    camel = camel_case(name)
    pack_dir = root / paths.DOMAINS_DIR / name
    lean_dir = root.joinpath(paths.LEAN_DIR, *_LEAN_DOMAINS, camel)
    if pack_dir.exists() or lean_dir.exists():
        raise domains.DomainError(f'Domain "{name}" already exists')
    written = _copy_tree(TEMPLATES / 'domain', pack_dir, name)
    if checkers:
        written += _copy_tree(TEMPLATES / 'checkers', pack_dir, name)
    written += _copy_tree(TEMPLATES / 'lean', lean_dir.parent, name)
    lean_root = root / paths.LEAN_DIR / _LEAN_ROOT_FILE
    import_line = f'public import {".".join(_LEAN_DOMAINS)}.{camel}'
    content = lean_root.read_text(encoding='utf-8')
    if import_line not in content.splitlines():
        lean_root.write_text(content.rstrip('\n') + f'\n{import_line}\n',
                             encoding='utf-8')
        written.append(lean_root)
    return written


def _claim_values(domain: domains.Domain, claim: str) -> dict[str, str]:
    """The placeholders of ``templates/claim`` and their values."""
    camel = camel_case(claim)
    theorem = camel[0].lower() + camel[1:]
    return {
        '__CLAIM_MODULE__': f'{domain.lean_module}.{_LEAN_CLAIMS}.{camel}',
        '__DOMAIN_MODULE__': domain.lean_module,
        '__NAMESPACE__': claim_namespace(domain.name, claim),
        '__STATEMENT__': f'Stmt_{theorem}',
        '__THEOREM__': theorem,
        '__CLAIM__': claim,
        '__CAMEL__': camel,
        '__DOMAIN__': domain.name,
    }


def _claim_files(root: pathlib.Path, domain: domains.Domain,
                 claim: str) -> dict[pathlib.Path, str]:
    """The files of a new claim and their contents."""
    values = _claim_values(domain, claim)
    folder = root.joinpath(domain.lean_dir, _LEAN_CLAIMS, values['__CAMEL__'])
    namespace = values['__NAMESPACE__']
    files = {
        domain.path / domains.CLAIMS_DIR / f'{claim}.json':
            json.dumps(
                {
                    'theorem': f'{namespace}.{values["__THEOREM__"]}',
                    'statement': f'{namespace}.{values["__STATEMENT__"]}'
                },
                indent=2) + '\n'
    }
    for path, template in ((folder.with_suffix('.lean'), 'Claim.lean'),
                           (folder / _PROOF_FILE, _PROOF_FILE)):
        text = (TEMPLATES / 'claim' / template).read_text(encoding='utf-8')
        for placeholder, value in values.items():
            text = text.replace(placeholder, value)
        files[path] = text
    return files


def new_claim(root: pathlib.Path, domain_name: str,
              claim: str) -> list[pathlib.Path]:
    """Creates a draft claim of a domain, with a proof module of its own.

    Args:
        root: Repository root.
        domain_name: The domain the claim is about.
        claim: The claim's name, in snake_case. It is also its result id.

    Returns:
        The files that were written: the claim file, the statement file and
        the proof module. The statement and the proof are ``sorry``.

    Raises:
        domains.DomainError: If the domain does not load, the name is
            invalid, or a file or the folder of the claim already exists.
    """
    domain = domains.load(root, domain_name)
    if not domains.is_valid_name(claim):
        raise domains.DomainError(
            f'"{claim}" is not a valid claim name: use snake_case')
    files = _claim_files(root, domain, claim)
    existing = [
        path.relative_to(root).as_posix()
        for path in (*files, next(reversed(files)).parent)
        if path.exists()
    ]
    if existing:
        raise domains.DomainError(
            f'Claim "{claim}" already exists: {", ".join(existing)}')
    for path, text in files.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')
    return list(files)
