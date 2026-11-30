"""Solutions: claims that solve a challenge, written from one template.

A *solution* is a claim (``seal``) that proves what a challenge asks
(``challenges``): ``lower c`` or ``upper c`` for a value ``c``, ``stmt``, or
its negation. Its claim unit, the JSON file and the statement file, is
exactly what ``files`` writes for the challenge, the side and the value, and
says nothing but what the sealed challenge already says. So the gate can
check a solution byte for byte, the audit checks its proof, and
``seal.seal_derived`` can seal it without a review.

The JSON file of a solution is a claim's, with three more keys::

    {
      "theorem": "LoopGT.<Domain>.<Claim>.solution",
      "statement": "LoopGT.<Domain>.<Claim>.Stmt_solution",
      "challenge": "<question>",
      "side": "lower" | "upper" | "proof" | "refutation",
      "value": "<value>" | null
    }

*   ``challenge`` names a challenge of the same domain.
*   ``side`` is ``lower`` or ``upper``, a side of a bound, or ``proof`` or
    ``refutation`` of a conjecture, which proves ``stmt`` or its negation.
*   ``value`` is set for a side of a bound, and null otherwise: an integer
    or a fraction in lowest terms, such as ``5``, ``17/12`` or ``-3/2``, of
    the type that the side names.

The claim's name is ``<question>_<side>``, and for a value
``<question>_<side>_<value>``, where the value is spelled out in words, so
that no two values give the same Lean module: ``worst_ratio_lower_17_over_12``
for ``17/12`` and ``worst_ratio_upper_minus_3_over_2`` for ``-3/2``.
"""

import dataclasses
import fractions
import json
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths

PROOF = 'proof'
REFUTATION = 'refutation'
SIDES = (*challenges.SIDES, PROOF, REFUTATION)

THEOREM = 'solution'
STATEMENT = 'Stmt_solution'
PROOF_FILE = 'Proof.lean'

_KEYS = ('theorem', 'statement', 'challenge', 'side', 'value')
_VALUE = re.compile(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?')
# The Lean directory of claims and the namespace root: copies of the
# scaffold's, since this module is frozen and imports no module that is not.
_CLAIMS_LEAN_DIR = 'Claims'
_LIBRARY = 'LoopGT'


class SolutionError(ValueError):
    """A solution's JSON file is malformed."""


@dataclasses.dataclass(frozen=True)
class Solution:
    """A solution, as its JSON file says.

    Attributes:
        domain: The domain.
        claim: The claim's name, which is also the result's id.
        question: The question of the challenge it solves.
        side: One of ``SIDES``.
        value: The value of a side of a bound; None otherwise.
    """
    domain: str
    claim: str
    question: str
    side: str
    value: fractions.Fraction | None = None

    @property
    def unit(self) -> str:
        """Its claim unit, ``<domain>:<claim>``."""
        return f'{self.domain}:{self.claim}'

    @property
    def challenge(self) -> str:
        """The challenge unit it solves, ``<domain>@<question>``."""
        return f'{self.domain}@{self.question}'


def camel_case(name: str) -> str:
    """Converts a snake_case name to a Lean name component."""
    return ''.join(part.capitalize() for part in name.split('_'))


def parse_value(text: object) -> fractions.Fraction:
    """Reads a value in its one written form.

    Args:
        text: An integer or a fraction in lowest terms with a positive
            denominator, such as ``5``, ``17/12`` or ``-3/2``.

    Returns:
        The value.

    Raises:
        SolutionError: If the text is not a value in that form.
    """
    if not isinstance(text, str) or not _VALUE.fullmatch(text):
        raise SolutionError(f'"{text}" is not a value such as 5, 17/12 or '
                            '-3/2')
    value = fractions.Fraction(text)
    if str(value) != text:
        raise SolutionError(f'"{text}" is not in lowest terms: write '
                            f'"{value}"')
    return value


def type_problem(value: fractions.Fraction, value_type: str) -> str | None:
    """Says why a value is not of a type of ``challenges.VALUE_TYPES``."""
    if value_type in ('Int', 'Nat') and value.denominator != 1:
        return (f'{value} is not an integer, but the side\'s type is '
                f'{value_type}')
    if value_type == 'Nat' and value < 0:
        return f'{value} is negative, but the side\'s type is Nat'
    return None


def lean_value(value: fractions.Fraction) -> str:
    """Returns a value as a Lean argument: ``5``, ``(-5)`` or ``(17 / 12)``."""
    if value.denominator != 1:
        return f'({value.numerator} / {value.denominator})'
    return str(value.numerator) if value >= 0 else f'({value.numerator})'


def claim_name(question: str, side: str,
               value: fractions.Fraction | None) -> str:
    """Returns the claim's name of a solution (module docstring)."""
    if value is None:
        return f'{question}_{side}'
    words = ['minus'] if value < 0 else []
    words.append(str(abs(value.numerator)))
    if value.denominator != 1:
        words += ['over', str(value.denominator)]
    return f'{question}_{side}_{"_".join(words)}'


def namespace(domain: str, claim: str) -> str:
    """Returns the Lean namespace of a claim, ``LoopGT.<Domain>.<Claim>``."""
    return f'{_LIBRARY}.{camel_case(domain)}.{camel_case(claim)}'


def json_file(domain: str, claim: str) -> str:
    """Returns the path of a claim's JSON file, from the root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{domains.CLAIMS_DIR}/{claim}.json'


def statement_file(domain: domains.Domain, claim: str) -> str:
    """Returns the path of a claim's statement file, from the root."""
    return f'{domain.lean_dir}/{_CLAIMS_LEAN_DIR}/{camel_case(claim)}.lean'


def statement_module(domain: domains.Domain, claim: str) -> str:
    """Returns the Lean module of a claim's statement file."""
    return f'{domain.lean_module}.{_CLAIMS_LEAN_DIR}.{camel_case(claim)}'


def _expression(solution: Solution) -> str:
    """The proposition that a solution states, as Lean."""
    target = challenges.namespace(solution.domain, solution.question)
    if solution.side == PROOF:
        return f'{target}.{challenges.STATEMENT}'
    if solution.side == REFUTATION:
        return f'¬ {target}.{challenges.STATEMENT}'
    return f'{target}.{solution.side} {lean_value(solution.value)}'


def _what(solution: Solution) -> str:
    """What a solution states, in words."""
    if solution.side == PROOF:
        return f'The conjecture of the challenge `{solution.question}` holds.'
    if solution.side == REFUTATION:
        return (f'The conjecture of the challenge `{solution.question}` '
                'fails.')
    return (f'The challenge `{solution.question}`, side `{solution.side}`, at '
            f'the value `{solution.value}`.')


def claim_text(solution: Solution) -> str:
    """Returns the text of a solution's JSON file."""
    found = namespace(solution.domain, solution.claim)
    record = {
        'theorem': f'{found}.{THEOREM}',
        'statement': f'{found}.{STATEMENT}',
        'challenge': solution.question,
        'side': solution.side,
        'value': None if solution.value is None else str(solution.value),
    }
    return json.dumps(record, indent=2, ensure_ascii=False) + '\n'


def statement_text(domain: domains.Domain, solution: Solution) -> str:
    """Returns the text of a solution's statement file."""
    found = namespace(solution.domain, solution.claim)
    challenge_module = challenges.module(domain, solution.question)
    return ('module\n\n'
            f'public import {challenge_module}\n\n'
            '/-!\n'
            f'# Solution `{solution.claim}`\n\n'
            'Written by `python -m loopgt new-solution`, and checked against '
            'what it writes, byte for\n'
            'byte: a solution states nothing but what its challenge asks. The '
            f'proof is `{THEOREM}` in\n'
            f'`{camel_case(solution.claim)}/{PROOF_FILE}`.\n'
            '-/\n\n'
            '@[expose] public section\n\n'
            f'namespace {found}\n\n'
            f'/-- {_what(solution)} -/\n'
            f'def {STATEMENT} : Prop :=\n'
            f'  {_expression(solution)}\n\n'
            f'end {found}\n')


def files(domain: domains.Domain, solution: Solution) -> dict[str, str]:
    """Returns the claim unit of a solution: each file's path and text."""
    return {
        json_file(solution.domain, solution.claim):
            claim_text(solution),
        statement_file(domain, solution.claim):
            statement_text(domain, solution),
    }


def parse_claim(raw: object, domain: str, claim: str) -> Solution | None:
    """Reads a claim's JSON as a solution.

    Args:
        raw: The parsed JSON of the claim.
        domain: The claim's domain.
        claim: The claim's name.

    Returns:
        The solution, or None if the claim names no challenge, which makes it
        an ordinary claim.

    Raises:
        SolutionError: If it names a challenge but breaks the form of the
            module docstring.
    """
    if not isinstance(raw, dict) or 'challenge' not in raw:
        return None
    where = json_file(domain, claim)
    unknown = sorted(set(raw) - set(_KEYS))
    if unknown:
        raise SolutionError(f'{where}: unknown keys {unknown}')
    question = raw.get('challenge')
    if not isinstance(question,
                      str) or not challenges.is_valid_question(question):
        raise SolutionError(f'{where}: "{question}" is not a question id')
    side = raw.get('side')
    if side not in SIDES:
        raise SolutionError(
            f'{where}: the side is "{side}", not one of {", ".join(SIDES)}')
    if side in challenges.SIDES:
        try:
            value = parse_value(raw.get('value'))
        except SolutionError as error:
            raise SolutionError(f'{where}: {error}') from error
    elif raw.get('value') is not None:
        raise SolutionError(f'{where}: a {side} has no value')
    else:
        value = None
    return Solution(domain, claim, question, side, value)


def load(root: pathlib.Path, domain: str, claim: str) -> Solution | None:
    """Reads a claim's JSON file as a solution.

    Returns:
        The solution, or None if the file is missing, is not JSON or names
        no challenge.

    Raises:
        SolutionError: As ``parse_claim``.
    """
    try:
        raw = json.loads(
            (root / json_file(domain, claim)).read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return None
    return parse_claim(raw, domain, claim)


def check(root: pathlib.Path, domain_name: str, claim: str) -> list[str]:
    """Checks a solution against its challenge and its template.

    Args:
        root: Repository root.
        domain_name: The claim's domain.
        claim: The claim's name.

    Returns:
        One message per problem: the claim is not a solution, its challenge
        is missing, malformed or of another kind, its side or value does not
        fit the challenge, its name is not the one its side and value give,
        or a file of its claim unit is not exactly what ``files`` writes.
    """
    try:
        solution = load(root, domain_name, claim)
        domain = domains.load(root, domain_name)
    except (SolutionError, domains.DomainError) as error:
        return [str(error)]
    if solution is None:
        return [f'{json_file(domain_name, claim)} names no challenge']
    try:
        challenge = challenges.load(root, domain_name, solution.question)
    except challenges.ChallengeError as error:
        return [str(error)]
    if challenge.kind == challenges.CONJECTURE:
        if solution.side not in (PROOF, REFUTATION):
            return [
                f'{solution.unit}: a conjecture is solved by a proof or '
                f'a refutation, not a {solution.side}'
            ]
    elif solution.side not in challenge.sides:
        return [
            f'{solution.unit}: the challenge {solution.challenge} has no '
            f'side "{solution.side}"'
        ]
    else:
        problem = type_problem(solution.value,
                               challenge.sides[solution.side].value_type)
        if problem:
            return [f'{solution.unit}: {problem}']
    expected = claim_name(solution.question, solution.side, solution.value)
    if claim != expected:
        return [
            f'{solution.unit}: a solution of this side and value is '
            f'named {expected}'
        ]
    return [
        f'{path} is not what `new-solution` writes for {solution.unit}'
        for path, text in files(domain, solution).items()
        if _read(root / path) != text
    ]


def _read(path: pathlib.Path) -> str | None:
    try:
        return path.read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError):
        return None


def find(root: pathlib.Path, claim: str) -> Solution | None:
    """Finds the solution of a claim's name in any domain.

    Returns:
        The solution, or None if no domain has a claim of that name that
        names a challenge, or its JSON file is malformed.
    """
    for domain in domains.list_names(root):
        try:
            found = load(root, domain, claim)
        except SolutionError:
            return None
        if found is not None:
            return found
    return None
