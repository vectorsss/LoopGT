"""Challenges: open questions stated in Lean, for anyone to solve.

A *challenge* turns one open question of a domain (``questions.json``) into
Lean, so that a solution can be checked by machines alone. It is a review
unit of its own, ``<domain>@<question>`` (``seal``), whose content is two
files:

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

Calibration
===========

A solution needs no review, so a challenge whose definitions do not say
what its question says would turn a wrong statement into a ``verified``
result. Its calibration tests the definitions with theorems that Lean
proves. It is evidence about the challenge, not part of its content: it is
recorded beside the seal (``attestations``), so that a sealed challenge can
get one without being unsealed, and the units that import the challenge
keep their level. Its material is two files:

*   ``domains/<domain>/challenges/<question>/calibration.json``, the list of
    the targets: an object ``{"challenge": "<domain>@<question>",
    "targets": [...]}``;
*   ``Challenges/<Question>/Calibration.lean``, below the domain's Lean
    directory, which states them.

Its review, when the challenge is calibrated after its seal, is
``<question>/calibration_review_agent.md`` next to ``calibration.json``. The
proofs are in ``Challenges/<Question>/Calibration/``, which is audited and
never sealed (``lean_audit``). ``ids`` lists only the JSON files directly in
``challenges/``, so nothing in ``<question>/`` is a challenge.

A challenge drafted before this layout listed its targets in its JSON file,
under ``calibration``. ``load`` still reads that list when
``calibration.json`` does not exist (``legacy_calibration``), and refuses a
challenge that has both. This fallback is transitional: the migration of
the seals (``migration``) moves every such list to ``calibration.json``.

Each target is an object:

*   ``theorem`` and ``statement``: full names in the namespace
    ``<challenge namespace>.Calibration``. The statement, a ``Prop``
    definition, is in ``Calibration.lean``; the theorem is in
    ``Calibration/Proof.lean``;
*   ``kind``, one of ``CALIBRATION_KINDS``:

    *   ``floor``, on an ``upper`` side: no value at or below one that an
        explicit instance attains is an upper bound, ``∀ c ≤ c₀, ¬ upper
        c``, so that the side is not empty and cannot be won with a value
        too small;
    *   ``ceiling``, on a ``lower`` side: ``∀ c ≥ c₁, ¬ lower c``;
    *   ``monotone``, on a side: its ``exceeds`` gets weaker as the bound
        decreases, without which ``floor`` and every solution mean little;
    *   ``known``: the value or the truth that a source gives for a small
        instance, in the challenge's own terms;
    *   ``baseline``, on a ``lower`` side: the published bound holds in the
        challenge's terms;
    *   ``witness``: a class that the statement quantifies over has a valid
        instance;
    *   ``distinguish``: a fact that the intended definitions satisfy and a
        likely misreading of the question would not;

*   ``side``, for ``floor``, ``ceiling``, ``monotone`` and ``baseline``:
    the side it tests;
*   ``source``, for ``floor``, ``ceiling``, ``known`` and ``baseline``: the
    citation of the instance or the value, with a link;
*   ``note``, for ``distinguish``: the misreading it rules out.

Every ``upper`` side needs a ``floor`` and every side a ``monotone``; a
conjecture needs a ``witness``; and every challenge needs a
``distinguish`` (``calibration_problems``). A challenge without a
calibration in force is not calibrated: it keeps its seal, but no solution
of it is sealed (``seal.uncalibrated``).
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

# The key of the calibration in a legacy JSON file, and the Lean names below
# the challenge's own: the namespace and file of the statements, the module
# of the proofs.
CALIBRATION = 'calibration'
# The material of a calibration and its review, in ``<question>/``, and the
# keys of ``calibration.json``.
CALIBRATION_JSON = 'calibration.json'
CALIBRATION_REVIEW = 'calibration_review_agent.md'
_CALIBRATION_KEYS = frozenset({'challenge', 'targets'})
# The review of the challenge itself, next to its JSON file:
# ``<question>_review_agent.md``.
REVIEW_SUFFIX = '_review_agent.md'
CALIBRATION_LEAN = 'Calibration'
CALIBRATION_PROOF = 'Proof'
FLOOR = 'floor'
CEILING = 'ceiling'
MONOTONE = 'monotone'
KNOWN = 'known'
BASELINE = 'baseline'
WITNESS = 'witness'
DISTINGUISH = 'distinguish'
CALIBRATION_KINDS = (FLOOR, CEILING, MONOTONE, KNOWN, BASELINE, WITNESS,
                     DISTINGUISH)
# The side that a kind tests, if it tests one: ``None`` for either side.
_KIND_SIDES = {FLOOR: UPPER, CEILING: LOWER, MONOTONE: None, BASELINE: LOWER}
# The kinds whose target needs a cited source, and the one that needs a note.
_SOURCED = (FLOOR, CEILING, KNOWN, BASELINE)
_TARGET_KEYS = frozenset(
    {'theorem', 'statement', 'kind', 'side', 'source', 'note'})
# A full Lean name, as ``domains`` checks one.
_LEAN_NAME = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")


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
class CalibrationTarget:
    """One theorem of a challenge's calibration (module docstring).

    Attributes:
        theorem: The full name of the theorem.
        statement: The full name of the ``Prop`` it proves.
        kind: One of ``CALIBRATION_KINDS``.
        side: The side it tests, or None.
        source: The citation of its instance or value, or ''.
        note: The misreading that a ``distinguish`` target rules out, or ''.
    """
    theorem: str
    statement: str
    kind: str
    side: str | None = None
    source: str = ''
    note: str = ''


@dataclasses.dataclass(frozen=True)
class Challenge:
    """A challenge, as its JSON file says.

    Attributes:
        domain: The domain.
        question: The question's id.
        kind: ``bound`` or ``conjecture``.
        sides: For a bound, its sides by name; empty for a conjecture.
        calibration: Its calibration, from ``calibration.json`` or a legacy
            JSON file, or None if it has none.
    """
    domain: str
    question: str
    kind: str
    sides: dict[str, Side]
    calibration: tuple[CalibrationTarget, ...] | None = None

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
    """Lists the challenges of a pack: the stems of ``challenges/*.json``.

    The glob does not descend into ``challenges/<question>/``, so the
    material of a calibration is no challenge.
    """
    return sorted(path.stem for path in (pack_dir / DIR).glob('*.json'))


def json_file(domain: str, question: str) -> str:
    """Returns the path of a challenge's JSON file, from the root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{DIR}/{question}.json'


def review_file(domain: str, question: str) -> str:
    """Returns where the review of a challenge's content is, from the
    root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{DIR}/{question}{REVIEW_SUFFIX}'


def calibration_json(domain_name: str, question: str) -> str:
    """Returns the path of the list of a calibration's targets, from the
    root."""
    return (f'{paths.DOMAINS_DIR}/{domain_name}/{DIR}/{question}/'
            f'{CALIBRATION_JSON}')


def calibration_review_file(domain_name: str, question: str) -> str:
    """Returns where the review of a calibration made after the challenge's
    seal is, from the root."""
    return (f'{paths.DOMAINS_DIR}/{domain_name}/{DIR}/{question}/'
            f'{CALIBRATION_REVIEW}')


def module(domain: domains.Domain, question: str) -> str:
    """Returns the Lean module of a challenge."""
    return f'{domain.lean_module}.{LEAN_DIR}.{camel_case(question)}'


def lean_file(domain: domains.Domain, question: str) -> str:
    """Returns the path of a challenge's Lean file, from the root."""
    return f'{domain.lean_dir}/{LEAN_DIR}/{camel_case(question)}.lean'


def calibration_file(domain: domains.Domain, question: str) -> str:
    """Returns the path of a challenge's calibration statements."""
    return (f'{domain.lean_dir}/{LEAN_DIR}/{camel_case(question)}/'
            f'{CALIBRATION_LEAN}.lean')


def calibration_module(domain: domains.Domain, question: str) -> str:
    """Returns the Lean module of a challenge's calibration statements."""
    return f'{module(domain, question)}.{CALIBRATION_LEAN}'


def calibration_proof_module(domain: domains.Domain, question: str) -> str:
    """Returns the Lean module of a challenge's calibration proofs."""
    return f'{calibration_module(domain, question)}.{CALIBRATION_PROOF}'


def calibration_proof_dir(domain: domains.Domain, question: str) -> str:
    """Returns the folder of a challenge's calibration proofs, with a
    slash."""
    return (f'{domain.lean_dir}/{LEAN_DIR}/{camel_case(question)}/'
            f'{CALIBRATION_LEAN}/')


def calibration_namespace(domain: str, question: str) -> str:
    """Returns the namespace of a challenge's calibration."""
    return f'{namespace(domain, question)}.{CALIBRATION_LEAN}'


def legacy_calibration(root: pathlib.Path, domain: str, question: str) -> bool:
    """Whether a challenge's JSON file has the key ``calibration``, as far
    as it can be read: a file that cannot be read has none.

    Such a challenge is in the legacy layout (module docstring), which the
    migration of the seals ends.
    """
    try:
        raw = json.loads(
            (root / json_file(domain, question)).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return False
    return isinstance(raw, dict) and CALIBRATION in raw


def declares_calibration(root: pathlib.Path, domain: str,
                         question: str) -> bool:
    """The former name of ``legacy_calibration``, for the callers outside
    the core until they move. Transitional, like the legacy layout."""
    return legacy_calibration(root, domain, question)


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


def _calibration_target(raw, where: str, prefix: str, kind_of_challenge: str,
                        sides: dict[str, Side]) -> CalibrationTarget:
    """Checks one target of a calibration (module docstring)."""
    if not isinstance(raw, dict):
        raise ChallengeError(f'{where}: a calibration target is not an object')
    unknown = sorted(set(raw) - _TARGET_KEYS)
    if unknown:
        raise ChallengeError(f'{where}: a calibration target has unknown keys '
                             f'{unknown}')
    for key in ('theorem', 'statement'):
        name = raw.get(key)
        if (not isinstance(name, str) or not _LEAN_NAME.fullmatch(name) or
                not name.startswith(prefix)):
            raise ChallengeError(
                f'{where}: the {key} of a calibration target is "{name}", not '
                f'a full name in the namespace {prefix[:-1]}')
    if raw['theorem'] == raw['statement']:
        raise ChallengeError(
            f'{where}: the calibration target {raw["theorem"]} '
            'names the same theorem and statement')
    kind = raw.get('kind')
    if kind not in CALIBRATION_KINDS:
        raise ChallengeError(
            f'{where}: the kind of {raw["theorem"]} is "{kind}", not one of '
            f'{", ".join(CALIBRATION_KINDS)}')
    side = raw.get('side')
    if kind in _KIND_SIDES:
        wanted = _KIND_SIDES[kind]
        if side not in sides or (wanted is not None and side != wanted):
            raise ChallengeError(
                f'{where}: {raw["theorem"]}, a "{kind}" target, names the side '
                f'"{side}"; it tests ' +
                (f'the "{wanted}" side' if wanted else 'a side') +
                ' that the challenge has')
    elif side is not None and (kind_of_challenge != BOUND or side not in sides):
        raise ChallengeError(f'{where}: {raw["theorem"]} names the side '
                             f'"{side}", which the challenge does not have')
    source = raw.get('source', '')
    if kind in _SOURCED and (not isinstance(source, str) or
                             not _LINK.search(source)):
        raise ChallengeError(
            f'{where}: {raw["theorem"]}, a "{kind}" target, must cite the '
            'source of its instance or value with a link')
    note = raw.get('note', '')
    if kind == DISTINGUISH and (not isinstance(note, str) or not note.strip()):
        raise ChallengeError(f'{where}: {raw["theorem"]}, a "{DISTINGUISH}" '
                             'target, must name the misreading it rules out '
                             'in its "note"')
    if not isinstance(source, str) or not isinstance(note, str):
        raise ChallengeError(f'{where}: the source and the note of '
                             f'{raw["theorem"]} are strings')
    return CalibrationTarget(raw['theorem'], raw['statement'], kind, side,
                             source.strip(), note.strip())


def _calibration(raw, where: str, domain: str, question: str, kind: str,
                 sides: dict[str, Side]) -> tuple[CalibrationTarget, ...]:
    if not isinstance(raw, list):
        raise ChallengeError(f'{where}: the calibration\'s targets are not a '
                             'list')
    prefix = f'{calibration_namespace(domain, question)}.'
    found = tuple(
        _calibration_target(entry, where, prefix, kind, sides) for entry in raw)
    theorems = [target.theorem for target in found]
    if len(set(theorems)) != len(theorems):
        raise ChallengeError(f'{where}: a calibration theorem is named twice')
    return found


def calibration_problems(challenge: Challenge) -> list[str]:
    """Says which kinds a challenge's calibration lacks (module docstring).

    Returns:
        One message per missing kind, or a single one if the challenge has
        no calibration at all; nothing if it has every kind it needs.
    """
    unit = challenge.unit
    if challenge.calibration is None:
        return [
            f'{unit} has no calibration: '
            f'{calibration_json(challenge.domain, challenge.question)} does '
            'not exist'
        ]
    have = {(target.kind, target.side) for target in challenge.calibration}
    kinds = {target.kind for target in challenge.calibration}
    wanted = []
    for side in challenge.sides:
        wanted.append((MONOTONE, side))
        if side == UPPER:
            wanted.append((FLOOR, side))
    problems = [
        f'{unit}: its calibration has no "{kind}" target on the "{side}" side'
        for kind, side in wanted
        if (kind, side) not in have
    ]
    if challenge.kind == CONJECTURE and WITNESS not in kinds:
        problems.append(f'{unit}: its calibration has no "{WITNESS}" target')
    if DISTINGUISH not in kinds:
        problems.append(f'{unit}: its calibration has no "{DISTINGUISH}" '
                        'target')
    return problems


def parse(raw, domain: str, question: str) -> Challenge:
    """Checks the content of a challenge's JSON file.

    Args:
        raw: The parsed JSON.
        domain: The domain the file is in.
        question: The question's id, from the file's name.

    Returns:
        The challenge, with the calibration of a legacy file, which lists
        it under ``calibration``, and none otherwise.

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
    allowed = {'question', 'kind', CALIBRATION
              } | (set(SIDES) if kind == BOUND else set())
    unknown = sorted(set(raw) - allowed)
    if unknown:
        raise ChallengeError(f'{where}: unknown keys {unknown} for a {kind}')
    sides = {
        name: _side(raw[name], where, name) for name in SIDES if name in raw
    }
    if kind == BOUND and not sides:
        raise ChallengeError(f'{where}: a bound has a "lower" or an "upper" '
                             'side, or both')
    calibration = None
    if CALIBRATION in raw:
        calibration = _calibration(raw[CALIBRATION], where, domain, question,
                                   kind, sides)
    return Challenge(domain, question, kind, sides, calibration)


def _read_json(root: pathlib.Path, name: str) -> object:
    """Reads a JSON file below the root.

    Raises:
        ChallengeError: If it cannot be read or is not JSON.
    """
    try:
        return json.loads((root / name).read_text(encoding='utf-8'))
    except OSError as error:
        raise ChallengeError(f'{name}: cannot be read: {error}') from error
    except ValueError as error:
        raise ChallengeError(f'{name}: not JSON: {error}') from error


def parse_calibration(raw,
                      challenge: Challenge) -> tuple[CalibrationTarget, ...]:
    """Checks the content of a challenge's ``calibration.json``.

    Args:
        raw: The parsed JSON.
        challenge: The challenge it calibrates, without its calibration.

    Returns:
        The targets.

    Raises:
        ChallengeError: If the content breaks the form of the module
            docstring or names another challenge.
    """
    where = calibration_json(challenge.domain, challenge.question)
    if not isinstance(raw, dict) or set(raw) != _CALIBRATION_KEYS:
        raise ChallengeError(f'{where}: an object with the keys '
                             f'{", ".join(sorted(_CALIBRATION_KEYS))}')
    if raw['challenge'] != challenge.unit:
        raise ChallengeError(f'{where}: "challenge" is "{raw["challenge"]}", '
                             f'not {challenge.unit}')
    return _calibration(raw['targets'], where, challenge.domain,
                        challenge.question, challenge.kind, challenge.sides)


def load_statement(root: pathlib.Path, domain: str, question: str) -> Challenge:
    """Reads and checks a challenge's JSON file alone.

    Returns:
        The challenge, with the calibration of a legacy JSON file, if it is
        one (``parse``).

    Raises:
        ChallengeError: If the file is missing or malformed.
    """
    return parse(_read_json(root, json_file(domain, question)), domain,
                 question)


def with_calibration(root: pathlib.Path, challenge: Challenge) -> Challenge:
    """Adds the targets of a challenge's ``calibration.json``, if it exists.

    Args:
        root: Repository root.
        challenge: The challenge, as ``load_statement`` reads it.

    Returns:
        The challenge with the targets of ``calibration.json``, or unchanged
        if that file does not exist.

    Raises:
        ChallengeError: If ``calibration.json`` is malformed, or exists
            while the JSON file still lists a calibration.
    """
    name = calibration_json(challenge.domain, challenge.question)
    if not (root / name).exists():
        return challenge
    if challenge.calibration is not None:
        raise ChallengeError(
            f'{json_file(challenge.domain, challenge.question)} lists a '
            f'calibration and {name} exists: keep the calibration in '
            f'{name} alone')
    return dataclasses.replace(challenge,
                               calibration=parse_calibration(
                                   _read_json(root, name), challenge))


def load(root: pathlib.Path, domain: str, question: str) -> Challenge:
    """Reads and checks a challenge and its calibration.

    The calibration comes from ``calibration.json`` if it exists, else from
    the key ``calibration`` of a legacy JSON file (module docstring).

    Args:
        root: Repository root.
        domain: The domain.
        question: The question's id.

    Returns:
        The challenge.

    Raises:
        ChallengeError: If the JSON file is missing or malformed,
            ``calibration.json`` is malformed, or both list a calibration.
    """
    return with_calibration(root, load_statement(root, domain, question))


def calibration_targets(
        root: pathlib.Path,
        domain: domains.Domain) -> tuple[list[domains.Target], list[str]]:
    """Lists the calibration targets of a domain's challenges, as ``load``
    reads them.

    They are audited like a Setup's targets (``lean_audit``), but are not
    the domain's: ``domains.load`` and the Setup's calibration never see
    them.

    Args:
        root: Repository root.
        domain: The domain.

    Returns:
        The targets, with the unit ``<domain>@<question>``; and the file of
        each challenge that cannot be read: its JSON file, or its
        ``calibration.json`` if that is what fails.
    """
    found, broken = [], []
    for question in ids(domain.path):
        try:
            challenge = load_statement(root, domain.name, question)
        except ChallengeError:
            broken.append(json_file(domain.name, question))
            continue
        try:
            challenge = with_calibration(root, challenge)
        except ChallengeError:
            broken.append(calibration_json(domain.name, question))
            continue
        found += [
            domains.Target(target.theorem, target.statement, target.kind,
                           challenge.unit)
            for target in challenge.calibration or ()
        ]
    return found, broken


def definitions(challenge: Challenge) -> list[str]:
    """Returns the names that a challenge's Lean file must define.

    They are relative to the challenge's namespace: ``lower`` and ``upper``
    for the sides of a bound, ``stmt`` for a conjecture.
    """
    if challenge.kind == CONJECTURE:
        return [STATEMENT]
    return [name for name in SIDES if name in challenge.sides]
