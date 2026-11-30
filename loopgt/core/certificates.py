"""Certificate verification: the non-LLM verifier for trust level L4.

A certificate is a JSON file in which an agent claims a concrete, finitely
checkable fact, for example "this mixed profile is a Nash equilibrium of this
game". The agent finds the certificate; a frozen, human-written checker
re-checks it with exact or outward-rounded arithmetic. Finding may be hard
and may use any tool. Checking must be simple.

Certificate format::

    {
      "domain": "<domain pack name>",
      "type": "<certificate type registered by the pack>",
      "claim": "<one sentence, for humans>",
      "data": { ... }
    }

A domain pack registers its checkers in ``domains/<name>/checkers.py`` as a
module-level dict ``CHECKERS`` that maps a certificate type to a function
``data -> (valid, reason)``.

Every certificate type must ship fixtures under ``fixtures/valid/`` and
``fixtures/forged/``. ``selftest`` requires the checker to accept the former
and reject the latter, so a checker that accepts everything cannot be locked
in unnoticed.
"""

from collections.abc import Callable, Mapping
import dataclasses
import importlib.util
import json
import pathlib
from typing import Any

from loopgt.core import domains

FIXTURES_DIR = 'fixtures'
VALID_DIR = 'valid'
FORGED_DIR = 'forged'

_REQUIRED_KEYS = ('domain', 'type', 'data')

# A checker maps certificate data to (valid, reason).
Checker = Callable[[Mapping[str, Any]], tuple[bool, str]]


@dataclasses.dataclass(frozen=True)
class Verdict:
    """Outcome of checking one certificate file.

    Attributes:
        path: The certificate file.
        valid: Whether the frozen checker accepted the certificate.
        reason: Why it was accepted or rejected.
        domain: Domain named by the certificate, '' if unreadable.
        certificate_type: Type named by the certificate, '' if unreadable.
    """
    path: str
    valid: bool
    reason: str
    domain: str = ''
    certificate_type: str = ''


def load_checkers(domain: domains.Domain) -> dict[str, Checker]:
    """Loads the certificate checkers of a domain pack.

    Args:
        domain: The domain whose ``checkers.py`` to import.

    Returns:
        The pack's ``CHECKERS`` mapping, empty if the pack has no checkers.

    Raises:
        domains.DomainError: If ``checkers.py`` does not define ``CHECKERS``.
    """
    path = domain.checkers_path
    if not path.is_file():
        return {}
    spec = importlib.util.spec_from_file_location(
        f'loopgt_domain_{domain.name}_checkers', path)
    if spec is None or spec.loader is None:
        raise domains.DomainError(f'Cannot import {path}')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    checkers = getattr(module, 'CHECKERS', None)
    if not isinstance(checkers, dict):
        raise domains.DomainError(f'{path} must define a dict CHECKERS')
    return checkers


def _reject_float(text: str) -> float:
    raise ValueError(
        f'floating-point literal {text} in a certificate; use integers or '
        '"p/q" strings')


def verify_file(root: pathlib.Path, path: pathlib.Path) -> Verdict:
    """Re-checks one certificate file with its domain's frozen checker.

    This function never raises on a bad certificate: unreadable files,
    unknown domains or types, floating-point numbers and crashing checkers
    all yield an invalid verdict.

    Args:
        root: Repository root.
        path: The certificate file.

    Returns:
        The verdict.
    """
    name = str(path)
    try:
        certificate = json.loads(path.read_text(encoding='utf-8'),
                                 parse_float=_reject_float,
                                 parse_constant=_reject_float)
    except (OSError, ValueError) as error:
        return Verdict(name, False, f'unreadable certificate: {error}')
    if not isinstance(certificate, dict):
        return Verdict(name, False, 'certificate is not a JSON object')
    missing = [key for key in _REQUIRED_KEYS if key not in certificate]
    if missing:
        return Verdict(name, False, f'missing keys {missing}')
    domain_name = str(certificate['domain'])
    certificate_type = str(certificate['type'])
    try:
        checkers = load_checkers(domains.load(root, domain_name))
    except domains.DomainError as error:
        return Verdict(name, False, str(error), domain_name, certificate_type)
    checker = checkers.get(certificate_type)
    if checker is None:
        return Verdict(name, False,
                       f'domain has no checker for type "{certificate_type}"',
                       domain_name, certificate_type)
    try:
        valid, reason = checker(certificate['data'])
    except Exception as error:  # pylint: disable=broad-exception-caught
        # Isolation point: a checker that crashes must never count as
        # accepting the certificate.
        return Verdict(name, False,
                       f'checker raised {type(error).__name__}: {error}',
                       domain_name, certificate_type)
    return Verdict(name, valid is True, str(reason), domain_name,
                   certificate_type)


def _fixture_types(root: pathlib.Path, directory: pathlib.Path,
                   expect_valid: bool, problems: list[str]) -> set[str]:
    """Checks all fixtures in a directory and returns the types covered."""
    covered = set()
    for path in sorted(directory.glob('*.json')):
        verdict = verify_file(root, path)
        covered.add(verdict.certificate_type)
        if verdict.valid != expect_valid:
            expected = 'accepted' if expect_valid else 'rejected'
            problems.append(f'{path.relative_to(root)}: should be {expected} '
                            f'({verdict.reason})')
    return covered


def selftest(root: pathlib.Path, domain: domains.Domain) -> list[str]:
    """Runs a domain's checkers against its valid and forged fixtures.

    Args:
        root: Repository root.
        domain: The domain to test.

    Returns:
        One message per problem: a valid fixture that is rejected, a forged
        fixture that is accepted, or a certificate type without fixtures of
        both kinds. An empty list means the checkers passed.
    """
    problems: list[str] = []
    fixtures = domain.path / FIXTURES_DIR
    valid_types = _fixture_types(root, fixtures / VALID_DIR, True, problems)
    forged_types = _fixture_types(root, fixtures / FORGED_DIR, False, problems)
    for certificate_type in sorted(load_checkers(domain)):
        if certificate_type not in valid_types:
            problems.append(f'type "{certificate_type}": no valid fixture')
        if certificate_type not in forged_types:
            problems.append(f'type "{certificate_type}": no forged fixture')
    return problems
