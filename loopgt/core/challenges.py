"""Challenges: open questions stated in Lean, for anyone to solve.

A *challenge* turns one open question of a domain (``questions.json``) into
Lean, so that a solution can be checked by machines alone. It is a review
unit of its own, ``<domain>@<question>`` (``seal``), made of two files:

*   ``domains/<domain>/challenges/<question>.json``, which says what the
    challenge asks;
*   ``Challenges/<Question>.lean``, below the domain's Lean directory, where
    ``<Question>`` is the question's id in CamelCase. It defines what a
    solution proves, from the Setup, in the namespace
    ``LoopGT.<Domain>.Challenges.<Question>``. The domain's module does not
    import it, so a draft that does not build breaks nothing else.

The JSON file is an object:

*   ``question``: the question's id, which is also the file's name;
*   ``kind``: ``bound`` or ``conjecture``;
*   for a bound, one entry per side that the challenge has, ``lower`` and
    ``upper``, each an object with:

    *   ``predicate``: the predicate of ``lean/LoopGT/Core.lean`` that the
        side's definition states: ``RaisesLowerBound`` or
        ``RaisesLowerBoundInLimit`` for ``lower``, ``LowersUpperBound`` for
        ``upper``;
    *   ``type``: the type of a solution's value: ``Rat``, ``Int`` or
        ``Nat``;
    *   ``baseline``: the citation of the bound to beat, with a link: a DOI,
        an arXiv id or a web address. The value itself lives only in the
        Lean file, so that a baseline need not be a rational number;
    *   ``certificate``, optional, only on a ``lower`` side that states
        ``RaisesLowerBound``: an object with the ``type`` of a certificate
        that the domain's ``checkers.py`` checks, and a ``threshold``, a
        value of the side's type at or above the baseline. A solution at
        trust level L4 (``solutions``) then gives a certificate of that type
        instead of a proof: its checker decides that a valid instance has a
        value above the solution's, and the solution's value must be above
        the threshold. The review of the challenge checks that the checker
        decides exactly that, and that the threshold is at or above the
        baseline.

The Lean file defines, for each side of a bound, ``lower c`` or ``upper c``:
the value ``c`` of the JSON's ``type`` is a better bound than the baseline;
and for a conjecture, ``stmt``. A solution proves one of them
(``docs/domain_packs.md``, "Challenges").
"""

import dataclasses
import fractions
import json
import pathlib
import re

from loopgt.core import domains
from loopgt.core import paths

DIR = 'challenges'
LEAN_DIR = 'Challenges'

BOUND = 'bound'
CONJECTURE = 'conjecture'
KINDS = (BOUND, CONJECTURE)

LOWER = 'lower'
UPPER = 'upper'
SIDES = (LOWER, UPPER)
# The Core predicates that each side may state.
PREDICATES = {
    LOWER: ('RaisesLowerBound', 'RaisesLowerBoundInLimit'),
    UPPER: ('LowersUpperBound',),
}
VALUE_TYPES = ('Rat', 'Int', 'Nat')
# The definition of a conjecture.
STATEMENT = 'stmt'

# A question's id: a copy of ``frontier.ID``, since this module is frozen and
# imports no module that is not.
_QUESTION = re.compile(r'[a-z][a-z0-9_]{0,39}')
# Where a source can be read: a web address, a DOI or an arXiv id, as in
# ``questions``.
_LINK = re.compile(
    r'https?://\S|(?<![\w.])10\.\d{4,9}/\S|'
    r'(?<![\w.])(?:arXiv:\s*)?\d{4}\.\d{4,5}(?:v\d+)?(?![\w.])', re.I)
_SIDE_KEYS = frozenset({'predicate', 'type', 'baseline', 'certificate'})
_CERTIFICATE_KEYS = frozenset({'type', 'threshold'})
# The one predicate whose side a certificate can witness: an instance attains
# a value above the bound.
CERTIFIED_PREDICATE = 'RaisesLowerBound'
# A value: an integer or a fraction in lowest terms (``parse_value``).
_VALUE = re.compile(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?')
_CERTIFICATE_TYPE = re.compile(r'[a-z][a-z0-9_]*')


class ChallengeError(ValueError):
    """A challenge's file is missing or malformed."""


@dataclasses.dataclass(frozen=True)
class Certificate:
    """How a side takes a certificate in place of a proof.

    Attributes:
        certificate_type: The type of certificate that the domain's
            checkers check.
        threshold: A value at or above the baseline, which a certified
            value must exceed.
    """
    certificate_type: str
    threshold: fractions.Fraction


@dataclasses.dataclass(frozen=True)
class Side:
    """One side of a bound.

    Attributes:
        predicate: The Core predicate its definition states.
        value_type: The type of a solution's value.
        baseline: The citation of the bound to beat.
        certificate: How a solution may give a certificate instead of a
            proof, or None if it may not.
    """
    predicate: str
    value_type: str
    baseline: str
    certificate: Certificate | None = None


@dataclasses.dataclass(frozen=True)
class Challenge:
    """A challenge, as its JSON file says.

    Attributes:
        domain: The domain.
        question: The question's id.
        kind: ``bound`` or ``conjecture``.
        sides: For a bound, its sides by name; empty for a conjecture.
    """
    domain: str
    question: str
    kind: str
    sides: dict[str, Side]

    @property
    def unit(self) -> str:
        """The name of its review unit, ``<domain>@<question>``."""
        return f'{self.domain}@{self.question}'


def is_valid_question(question: str) -> bool:
    """Returns whether ``question`` is a well-formed question id."""
    return _QUESTION.fullmatch(question) is not None


def camel_case(name: str) -> str:
    """Converts a snake_case name to a Lean name component."""
    return ''.join(part.capitalize() for part in name.split('_'))


def ids(pack_dir: pathlib.Path) -> list[str]:
    """Lists the challenges of a pack: the stems of ``challenges/*.json``."""
    return sorted(path.stem for path in (pack_dir / DIR).glob('*.json'))


def json_file(domain: str, question: str) -> str:
    """Returns the path of a challenge's JSON file, from the root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{DIR}/{question}.json'


def module(domain: domains.Domain, question: str) -> str:
    """Returns the Lean module of a challenge."""
    return f'{domain.lean_module}.{LEAN_DIR}.{camel_case(question)}'


def lean_file(domain: domains.Domain, question: str) -> str:
    """Returns the path of a challenge's Lean file, from the root."""
    return f'{domain.lean_dir}/{LEAN_DIR}/{camel_case(question)}.lean'


def namespace(domain: str, question: str) -> str:
    """Returns the Lean namespace of a challenge's definitions.

    Args:
        domain: The domain name, in snake_case.
        question: The question's id.

    Returns:
        ``LoopGT.<Domain>.Challenges.<Question>``.
    """
    return f'LoopGT.{camel_case(domain)}.{LEAN_DIR}.{camel_case(question)}'


def parse_value(text: object) -> fractions.Fraction:
    """Reads a value in its one written form.

    Args:
        text: An integer or a fraction in lowest terms with a positive
            denominator, such as ``5``, ``17/12`` or ``-3/2``.

    Returns:
        The value.

    Raises:
        ChallengeError: If the text is not a value in that form.
    """
    if not isinstance(text, str) or not _VALUE.fullmatch(text):
        raise ChallengeError(f'"{text}" is not a value such as 5, 17/12 or '
                             '-3/2')
    value = fractions.Fraction(text)
    if str(value) != text:
        raise ChallengeError(f'"{text}" is not in lowest terms: write '
                             f'"{value}"')
    return value


def type_problem(value: fractions.Fraction, value_type: str) -> str | None:
    """Says why a value is not of a type of ``VALUE_TYPES``."""
    if value_type in ('Int', 'Nat') and value.denominator != 1:
        return (f'{value} is not an integer, but the side\'s type is '
                f'{value_type}')
    if value_type == 'Nat' and value < 0:
        return f'{value} is negative, but the side\'s type is Nat'
    return None


def _certificate(raw, where: str, name: str, predicate: str,
                 value_type: str) -> Certificate:
    if name != LOWER or predicate != CERTIFIED_PREDICATE:
        raise ChallengeError(
            f'{where}: only a "{LOWER}" side that states '
            f'{CERTIFIED_PREDICATE} takes a certificate: an instance attains '
            'a value above it')
    if not isinstance(raw, dict) or set(raw) != _CERTIFICATE_KEYS:
        raise ChallengeError(
            f'{where}: the certificate of "{name}" is an object with the keys '
            f'{", ".join(sorted(_CERTIFICATE_KEYS))}')
    if not isinstance(raw['type'], str) or not _CERTIFICATE_TYPE.fullmatch(
            raw['type']):
        raise ChallengeError(f'{where}: "{raw["type"]}" is not a certificate '
                             'type')
    threshold = parse_value(raw['threshold'])
    problem = type_problem(threshold, value_type)
    if problem:
        raise ChallengeError(f'{where}: the threshold: {problem}')
    return Certificate(raw['type'], threshold)


def _side(raw, where: str, name: str) -> Side:
    if not isinstance(raw, dict):
        raise ChallengeError(f'{where}: "{name}" is not an object')
    unknown = sorted(set(raw) - _SIDE_KEYS)
    if unknown:
        raise ChallengeError(f'{where}: "{name}" has unknown keys {unknown}')
    predicate = raw.get('predicate')
    if predicate not in PREDICATES[name]:
        raise ChallengeError(
            f'{where}: the predicate of "{name}" is "{predicate}", not one of '
            f'{", ".join(PREDICATES[name])}')
    value_type = raw.get('type')
    if value_type not in VALUE_TYPES:
        raise ChallengeError(
            f'{where}: the type of "{name}" is "{value_type}", not one of '
            f'{", ".join(VALUE_TYPES)}')
    baseline = raw.get('baseline')
    if not isinstance(baseline, str) or not _LINK.search(baseline):
        raise ChallengeError(
            f'{where}: the baseline of "{name}" must cite its source with a '
            'link: a DOI, an arXiv id or a web address')
    certificate = None
    if 'certificate' in raw:
        try:
            certificate = _certificate(raw['certificate'], where, name,
                                       predicate, value_type)
        except ChallengeError as error:
            if str(error).startswith(where):
                raise
            raise ChallengeError(f'{where}: {error}') from error
    return Side(predicate, value_type, baseline.strip(), certificate)


def parse(raw, domain: str, question: str) -> Challenge:
    """Checks the content of a challenge's JSON file.

    Args:
        raw: The parsed JSON.
        domain: The domain the file is in.
        question: The question's id, from the file's name.

    Returns:
        The challenge.

    Raises:
        ChallengeError: If the content breaks the form of the module
            docstring.
    """
    where = json_file(domain, question)
    if not is_valid_question(question):
        raise ChallengeError(f'{where}: "{question}" is not a question id')
    if not isinstance(raw, dict):
        raise ChallengeError(f'{where}: not a JSON object')
    if raw.get('question') != question:
        raise ChallengeError(
            f'{where}: "question" is "{raw.get("question")}", not the '
            f'file\'s name "{question}"')
    kind = raw.get('kind')
    if kind not in KINDS:
        raise ChallengeError(
            f'{where}: the kind is "{kind}", not one of {", ".join(KINDS)}')
    allowed = {'question', 'kind'} | (set(SIDES) if kind == BOUND else set())
    unknown = sorted(set(raw) - allowed)
    if unknown:
        raise ChallengeError(f'{where}: unknown keys {unknown} for a {kind}')
    sides = {
        name: _side(raw[name], where, name) for name in SIDES if name in raw
    }
    if kind == BOUND and not sides:
        raise ChallengeError(f'{where}: a bound has a "lower" or an "upper" '
                             'side, or both')
    return Challenge(domain, question, kind, sides)


def load(root: pathlib.Path, domain: str, question: str) -> Challenge:
    """Reads and checks a challenge's JSON file.

    Args:
        root: Repository root.
        domain: The domain.
        question: The question's id.

    Returns:
        The challenge.

    Raises:
        ChallengeError: If the file is missing or malformed.
    """
    path = root / json_file(domain, question)
    try:
        raw = json.loads(path.read_text(encoding='utf-8'))
    except OSError as error:
        raise ChallengeError(f'{json_file(domain, question)}: cannot be read: '
                             f'{error}') from error
    except ValueError as error:
        raise ChallengeError(
            f'{json_file(domain, question)}: not JSON: {error}') from error
    return parse(raw, domain, question)


def definitions(challenge: Challenge) -> list[str]:
    """Returns the names that a challenge's Lean file must define.

    They are relative to the challenge's namespace: ``lower`` and ``upper``
    for the sides of a bound, ``stmt`` for a conjecture.
    """
    if challenge.kind == CONJECTURE:
        return [STATEMENT]
    return [name for name in SIDES if name in challenge.sides]
