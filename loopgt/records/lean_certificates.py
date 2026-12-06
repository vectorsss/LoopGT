"""Certificates checked in Lean, by reflection.

A challenge whose answer is an instance (``challenges``) may come with a
*certificate module*, ``Challenges/<Question>/Certificate.lean`` below the
domain's Lean directory, in the namespace
``LoopGT.<Domain>.Challenges.<Question>.Certificate``. It holds:

*   a data type, built from ``Int``, ``Rat``, ``Nat``, ``Bool``, lists,
    products and structures;
*   ``check``, a ``Bool`` function by structural recursion, which the
    kernel can evaluate;
*   ``check_sound``, a theorem that what ``check`` accepts solves one
    direction of the challenge (``solutions.SIDES``):
    ``check_sound (c : T) (d : Data) : check c d = true → lower c`` for a
    side of a bound, ``upper c`` likewise, and
    ``check_sound (d : Data) : check d = true → ¬ stmt`` for a refutation of
    a conjecture, ``stmt`` for a proof of it.

Beside it, ``domains/<domain>/challenges/<question>/certificate.json``, the
*declaration*, says which direction it serves and how the data is written
in JSON::

    {
      "challenge": "<domain>@<question>",
      "side": "lower",
      "objects": [["game", "profile"], ["row", "column"]]
    }

Each entry of ``objects`` lists the keys of one kind of JSON object, in the
order of the fields of the Lean structure or product that it stands for; no
two list the same keys.

A solution of that direction may then give the data of an instance in
``results/<claim>/lean_certificate.json``::

    {
      "challenge": "<domain>@<question>",
      "side": "lower",
      "value": "17/12",
      "data": <the data>
    }

and ``proof_text`` writes its ``Proof.lean`` from it: ``check_sound``
applied to the value, to the data as a Lean term (``literal``) and to
``by decide +kernel``, in which the kernel evaluates ``check`` on the data.
The solution is then an ordinary proof, at trust level L1: the audit proves
its sealed statement from the three standard axioms or it does not. So
``check`` and ``check_sound`` need no review. If ``check`` accepts too much,
``check_sound`` is not proved, and if ``check_sound`` states something else,
the proof does not have the solution's type: either way no solution is
proved.

The data passes into Lean only as data, so that no code can ride in it:
JSON integers, rationals as strings ``"p/q"`` or ``"p"``, written
``(p/q : Rat)``, booleans, arrays as lists and the declared objects as
anonymous constructors. Anything else is refused: a floating-point number,
``null``, another string, an object whose keys no entry of ``objects``
lists, and nesting deeper than ``MAX_DEPTH``.
"""

import dataclasses
import json
import pathlib
import re
import textwrap

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import solutions

# The certificate module's name below the challenge's own, its theorem, and
# the files of the declaration and of a solution's data.
MODULE = 'Certificate'
SOUNDNESS = 'check_sound'
DECLARATION = 'certificate.json'
DATA_FILE = 'lean_certificate.json'
# The deepest nesting of arrays and objects in the data.
MAX_DEPTH = 32
_DECLARATION_KEYS = frozenset({'challenge', 'side', 'objects'})
_DATA_KEYS = frozenset({'challenge', 'side', 'value', 'data'})
_FIELD = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
# A rational in its written form: an integer, or a fraction with a positive
# denominator.
_RATIONAL = re.compile(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?')
# Where a line of a proof ends, and what keeps a rational on one line.
_WIDTH = 100
_INDENT = '    '
_TIGHT = '\0'
# The limits of the elaboration and of the kernel's evaluation, which grow
# with the data: Lean's defaults stop at a few thousand list elements. Per
# character of the term, and per item, which a comma separates from the
# next; never below Lean's defaults.
_HEARTBEATS_PER_CHARACTER = 10
_DEPTH_PER_ITEM = 16
_MIN_HEARTBEATS = 200000
_MIN_DEPTH = 512


class CertificateError(ValueError):
    """A declaration or a certificate's data is missing or malformed."""


@dataclasses.dataclass(frozen=True)
class Declaration:
    """What a challenge's certificate module serves, and how its data reads.

    Attributes:
        side: The direction it serves, one of ``solutions.SIDES``.
        objects: The keys of each kind of JSON object, in the order of the
            fields of the Lean value it stands for.
    """
    side: str
    objects: tuple[tuple[str, ...], ...]


def lean_file(domain: domains.Domain, question: str) -> str:
    """Returns the path of a challenge's certificate module, from the root."""
    return challenges.lean_file(domain,
                                question)[:-len('.lean')] + (f'/{MODULE}.lean')


def module(domain: domains.Domain, question: str) -> str:
    """Returns the Lean module of a challenge's certificate module."""
    return f'{challenges.module(domain, question)}.{MODULE}'


def namespace(domain_name: str, question: str) -> str:
    """Returns the namespace of a challenge's certificate module."""
    return f'{challenges.namespace(domain_name, question)}.{MODULE}'


def declaration_file(domain_name: str, question: str) -> str:
    """Returns the path of a challenge's declaration, from the root."""
    return (f'{paths.DOMAINS_DIR}/{domain_name}/{challenges.DIR}/{question}/'
            f'{DECLARATION}')


def data_file(claim: str) -> str:
    """Returns the path of a solution's certificate data, from the root."""
    return f'{paths.RESULTS_DIR}/{claim}/{DATA_FILE}'


def proof_file(domain: domains.Domain, claim: str) -> str:
    """Returns the path of a solution's ``Proof.lean``, from the root."""
    statement = solutions.statement_file(domain, claim)
    return f'{statement[:-len(".lean")]}/{solutions.PROOF_FILE}'


def directions(challenge: challenges.Challenge) -> tuple[str, ...]:
    """Returns the directions of a challenge: its sides, or a conjecture's
    proof and refutation."""
    if challenge.kind == challenges.CONJECTURE:
        return (solutions.PROOF, solutions.REFUTATION)
    return tuple(challenge.sides)


def _reject_constant(text: str) -> object:
    raise CertificateError(f'{text}: a floating-point number; write a '
                           'rational as a string "p/q"')


def _read_json(root: pathlib.Path, path: str) -> object:
    """Reads a JSON file that holds no floating-point number."""
    try:
        return json.loads((root / path).read_text(encoding='utf-8'),
                          parse_float=_reject_constant,
                          parse_constant=_reject_constant)
    except CertificateError as error:
        raise CertificateError(f'{path}: {error}') from error
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as error:
        raise CertificateError(f'{path}: unreadable: {error}') from error


def parse_declaration(raw: object, where: str,
                      challenge: challenges.Challenge) -> Declaration:
    """Reads a challenge's declaration (module docstring).

    Args:
        raw: The parsed JSON.
        where: Its path, for messages.
        challenge: The challenge it belongs to.

    Returns:
        The declaration.

    Raises:
        CertificateError: If it does not have its form, names another
            challenge or a direction that the challenge does not have.
    """
    if not isinstance(raw, dict) or set(raw) != _DECLARATION_KEYS:
        raise CertificateError(f'{where}: an object with the keys '
                               f'{", ".join(sorted(_DECLARATION_KEYS))}')
    if raw['challenge'] != challenge.unit:
        raise CertificateError(f'{where}: "challenge" is {challenge.unit}')
    if raw['side'] not in directions(challenge):
        raise CertificateError(
            f'{where}: "side" is one of {", ".join(directions(challenge))}')
    objects = raw['objects']
    if not isinstance(objects, list) or not all(
            isinstance(keys, list) and keys and all(
                isinstance(key, str) and _FIELD.fullmatch(key)
                for key in keys) and len(set(keys)) == len(keys)
            for keys in objects):
        raise CertificateError(
            f'{where}: "objects" is a list of lists of distinct field names')
    if len({frozenset(keys) for keys in objects}) != len(objects):
        raise CertificateError(f'{where}: two entries of "objects" list the '
                               'same keys')
    return Declaration(raw['side'], tuple(tuple(keys) for keys in objects))


def load_declaration(root: pathlib.Path,
                     challenge: challenges.Challenge) -> Declaration | None:
    """Reads a challenge's declaration.

    Returns:
        The declaration, or None if the challenge has none.

    Raises:
        CertificateError: As ``parse_declaration``, or if it cannot be read.
    """
    where = declaration_file(challenge.domain, challenge.question)
    if not (root / where).is_file():
        return None
    return parse_declaration(_read_json(root, where), where, challenge)


def literal(value: object, declaration: Declaration) -> str:
    """Writes certificate data as a Lean term (module docstring).

    Args:
        value: Parsed JSON.
        declaration: The order of the fields of each kind of object.

    Returns:
        The term, on one line.

    Raises:
        CertificateError: If the value holds anything but data.
    """
    return _term(value, declaration).replace(_TIGHT, ' ')


def _term(value: object, declaration: Declaration) -> str:
    """Writes data as ``literal`` does, with ``_TIGHT`` for the spaces of a
    rational, so that ``_wrap`` breaks no line inside one."""
    orders = {frozenset(keys): keys for keys in declaration.objects}
    parts: list[str] = []

    def write(item: object, depth: int, where: str) -> None:
        if depth > MAX_DEPTH:
            raise CertificateError(f'{where}: nested deeper than {MAX_DEPTH}')
        if isinstance(item, (bool, int, str)):
            parts.append(_scalar(item, where))
        elif isinstance(item, list):
            parts.append('[')
            for index, element in enumerate(item):
                if index:
                    parts.append(', ')
                write(element, depth + 1, f'{where}[{index}]')
            parts.append(']')
        elif isinstance(item, dict):
            keys = orders.get(frozenset(item))
            if keys is None:
                raise CertificateError(
                    f'{where}: no entry of "objects" lists the keys '
                    f'{", ".join(sorted(item)) or "of an empty object"}')
            parts.append('⟨')
            for index, key in enumerate(keys):
                if index:
                    parts.append(', ')
                write(item[key], depth + 1, f'{where}.{key}')
            parts.append('⟩')
        else:
            raise CertificateError(f'{where}: {json.dumps(item)[:40]} is not '
                                   'data: an integer, a rational as a string, '
                                   'a boolean, an array or a declared object')

    write(value, 0, 'data')
    return ''.join(parts)


def _scalar(item: bool | int | str, where: str) -> str:
    """Writes a boolean, an integer or a rational as Lean (``_term``)."""
    if isinstance(item, bool):
        return 'true' if item else 'false'
    if isinstance(item, int):
        return str(item) if item >= 0 else f'({item})'
    if not _RATIONAL.fullmatch(item):
        raise CertificateError(f'{where}: "{item[:40]}" is not a rational '
                               'such as "17/12" or "-3"')
    return f'({item}{_TIGHT}:{_TIGHT}Rat)'


def _wrap(term: str) -> str:
    """Breaks a term into indented lines after its commas."""
    lines = textwrap.wrap(term,
                          width=_WIDTH,
                          initial_indent=_INDENT,
                          subsequent_indent=_INDENT,
                          break_long_words=False,
                          break_on_hyphens=False)
    return '\n'.join(lines).replace(_TIGHT, ' ')


def read_data(root: pathlib.Path, solution: solutions.Solution) -> object:
    """Reads a solution's certificate data.

    Returns:
        The data, as parsed JSON.

    Raises:
        CertificateError: If the file is missing, holds a floating-point
            number, does not have its form, or names another challenge,
            direction or value than the solution.
    """
    where = data_file(solution.claim)
    raw = _read_json(root, where)
    if not isinstance(raw, dict) or set(raw) != _DATA_KEYS:
        raise CertificateError(f'{where}: an object with the keys '
                               f'{", ".join(sorted(_DATA_KEYS))}')
    value = None if solution.value is None else str(solution.value)
    if (raw['challenge'], raw['side'], raw['value']) != (solution.challenge,
                                                         solution.side, value):
        raise CertificateError(f'{where}: "challenge", "side" and "value" are '
                               f'{solution.challenge}, {solution.side} and '
                               f'{json.dumps(value)}, the solution\'s')
    if raw['data'] is None:
        raise CertificateError(f'{where}: "data" is empty: give the data of '
                               'the instance')
    return raw['data']


def data_text(solution: solutions.Solution) -> str:
    """Returns the first version of a solution's certificate data, whose
    ``data`` the solver fills in."""
    return json.dumps(
        {
            'challenge': solution.challenge,
            'side': solution.side,
            'value': None if solution.value is None else str(solution.value),
            'data': None,
        },
        indent=2) + '\n'


def _header(domain: domains.Domain, solution: solutions.Solution) -> str:
    """The lines of a proof before its theorem."""
    return (
        'module\n\n'
        f'public import {solutions.statement_module(domain, solution.claim)}'
        f'\npublic import {module(domain, solution.question)}\n\n'
        '/-!\n'
        f'# Solution `{solution.claim}`: proof\n\n')


def placeholder_text(domain: domains.Domain,
                     solution: solutions.Solution) -> str:
    """Returns a solution's ``Proof.lean`` before its data is given."""
    found = solutions.namespace(solution.domain, solution.claim)
    return (_header(domain, solution) + textwrap.fill(
        f'Give the data of the instance in `{data_file(solution.claim)}`, '
        'then run `python -m loopgt certificate-proof '
        f'{solution.claim}`: it writes the proof here.',
        width=_WIDTH,
        break_long_words=False,
        break_on_hyphens=False) + '\n-/\n\n'
            '@[expose] public section\n\n'
            f'namespace {found}\n\n'
            f'theorem {solutions.THEOREM} : {solutions.STATEMENT} := by\n'
            '  sorry\n\n'
            f'end {found}\n')


def proof_text(domain: domains.Domain, solution: solutions.Solution,
               declaration: Declaration, data: object) -> str:
    """Returns a solution's ``Proof.lean``, written from its data.

    Args:
        domain: The solution's domain.
        solution: The solution, of the direction that the declaration
            serves.
        declaration: The challenge's declaration.
        data: The data of the instance, as ``read_data`` returns it.

    Returns:
        The proof: ``check_sound`` applied to the value of a side of a
        bound, to the data as a Lean term and to ``by decide +kernel``,
        with limits of the elaboration and of the kernel's recursion that
        grow with the data.

    Raises:
        CertificateError: If the data holds anything but data.
    """
    found = solutions.namespace(solution.domain, solution.claim)
    value = ('' if solution.value is None else
             f' {solutions.lean_value(solution.value)}')
    term = _term(data, declaration)
    depth = max(_MIN_DEPTH, _DEPTH_PER_ITEM * (term.count(',') + 1))
    heartbeats = max(_MIN_HEARTBEATS, _HEARTBEATS_PER_CHARACTER * len(term))
    return (_header(domain, solution) + textwrap.fill(
        'Written by `python -m loopgt certificate-proof '
        f'{solution.claim}` from `{data_file(solution.claim)}`, and checked '
        'against what it writes, byte for byte: the data of the certificate '
        'as a Lean term, which `check` accepts when the kernel evaluates it.',
        width=_WIDTH,
        break_long_words=False,
        break_on_hyphens=False) + '\n-/\n\n'
            '@[expose] public section\n\n'
            f'namespace {found}\n\n'
            f'set_option maxRecDepth {depth} in\n'
            f'set_option maxHeartbeats {heartbeats} in\n'
            f'theorem {solutions.THEOREM} : {solutions.STATEMENT} :=\n'
            f'  {namespace(solution.domain, solution.question)}.{SOUNDNESS}'
            f'{value}\n'
            f'{_wrap(term)}\n'
            f'{_INDENT}(by decide +kernel)\n\n'
            f'end {found}\n')


def _declaration_for(root: pathlib.Path,
                     solution: solutions.Solution) -> Declaration:
    """Returns the declaration that a solution's proof is written from.

    Raises:
        CertificateError: If the solution is a reduction or gives a
            certificate at trust level L4, or if its challenge has no
            declaration of its direction.
    """
    if solution.assuming or solution.certificate:
        raise CertificateError(
            f'{solution.unit}: a reduction, or a solution with a certificate '
            'that a checker decides, has no certificate checked in Lean')
    try:
        challenge = challenges.load(root, solution.domain, solution.question)
    except challenges.ChallengeError as error:
        raise CertificateError(str(error)) from error
    declaration = load_declaration(root, challenge)
    if declaration is None or declaration.side != solution.side:
        raise CertificateError(
            f'{solution.challenge} has no certificate module of the '
            f'direction {solution.side}: '
            f'{declaration_file(solution.domain, solution.question)} '
            'does not declare it')
    return declaration


def proof(root: pathlib.Path, solution: solutions.Solution) -> str:
    """Returns the ``Proof.lean`` that a solution's data gives.

    Raises:
        CertificateError: As ``_declaration_for``, ``read_data`` and
            ``proof_text``.
    """
    declaration = _declaration_for(root, solution)
    try:
        domain = domains.load(root, solution.domain)
    except domains.DomainError as error:
        raise CertificateError(str(error)) from error
    return proof_text(domain, solution, declaration, read_data(root, solution))


def write_proof(root: pathlib.Path, claim: str) -> pathlib.Path:
    """Writes a solution's ``Proof.lean`` from its certificate data.

    Args:
        root: Repository root.
        claim: The solution's claim.

    Returns:
        The file written.

    Raises:
        CertificateError: If the claim is no solution, or as ``proof``.
    """
    try:
        solution = solutions.find(root, claim)
    except solutions.SolutionError as error:
        raise CertificateError(str(error)) from error
    if solution is None:
        raise CertificateError(f'"{claim}" is not the claim of a solution')
    text = proof(root, solution)
    path = root / proof_file(domains.load(root, solution.domain), claim)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding='utf-8')
    return path


def problems(root: pathlib.Path, solution: solutions.Solution) -> list[str]:
    """Checks a solution that gives certificate data against its proof.

    Args:
        root: Repository root.
        solution: A solution.

    Returns:
        Nothing if it has no ``lean_certificate.json``: its proof is its
        own. Otherwise one message if the data cannot give a proof (as
        ``proof``), or if its ``Proof.lean`` is not exactly what
        ``certificate-proof`` writes from it, so that the published data is
        what the audit proves.
    """
    where = data_file(solution.claim)
    if not (root / where).exists():
        return []
    try:
        expected = proof(root, solution)
        domain = domains.load(root, solution.domain)
    except (CertificateError, domains.DomainError) as error:
        return [str(error)]
    found = proof_file(domain, solution.claim)
    try:
        text = (root / found).read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError):
        text = None
    if text != expected:
        return [
            f'{found} is not what `python -m loopgt certificate-proof '
            f'{solution.claim}` writes from {where}'
        ]
    return []
