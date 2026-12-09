"""Informal results: a natural-language proof of what a sealed challenge asks.

An informal result proves one side of a sealed, calibrated challenge
(``loopgt.core.challenges``) in natural language. Its statement is the
challenge's Lean definition, ``lower c``, ``upper c`` or ``stmt``; its proof
is ``results/<id>/proof.md``, which agents check and Lean does not. So it
has a trust level of its own, ``I`` (``docs/trust_levels.md``), and never a
status that says a check passed.

The unit
========

An informal result is ``results/<id>/`` alone. It has no claim unit: a claim
with a ``challenge`` key is a solution (``loopgt.core.solutions``), and the
race between the solutions of a challenge would count its value. Its record
names what it proves in a key of its own (``KEY``)::

    "informal_of": {
      "challenge": "<domain>@<question>",
      "side": "lower | upper | proof | refutation",
      "value": "<the value of a side of a bound, or null>",
      "sealed": {"<a content file of the challenge>": "<sha256>", ...}
    }

``sealed`` holds the digest of each content file of the challenge, its JSON
file and its Lean file, when the result was written: the statement that the
proof is about. The id is the name of the solution of that side and value
with ``_informal`` (``result_id``), so that an informal result never takes
the id that the solution needs.

Generated
=========

No agent words what an informal result claims. The fields ``title``,
``result_class`` and ``claim`` of its record, and its ``claim.md``, are
generated from the challenge, the side, the value and the question's
number (``record``, ``claim_text``), as a solution's are
(``loopgt.records.solution_records``), and ``problems`` compares them with
what the generator writes.

The proof
=========

``proof.md`` is a blueprint (``proof_problems``). It starts with a section
"Statement": the Lean proposition that the result proves, quoted, and then
the same in English, with every definition unfolded down to the Setup.
Numbered lemmas follow, each with its statement, the earlier lemmas it uses
and its proof. The last lemma is the statement. The checks read it lemma by
lemma, so a lemma uses the words of the section "Statement" and of the
lemmas before it, and no other.

States
======

What an informal result is, beyond its status, follows from the verified
solutions and the other informal results of its challenge (``states``): the
first row below that applies. Nothing of it is stored, and no step
withdraws a result: a proof that agents checked is sometimes wrong, and a
record that stays with what contradicts it is the one measure of the checks
on real questions.

=================  ========================================================
``rejected``       its status is ``rejected``
``unchecked``      its review has not approved it yet
``stale``          its challenge is no longer sealed or frozen on the
                   digests that ``sealed`` records, or no longer calibrated
``contradicted``   a verified solution of the other side crosses its value,
                   or settles the conjecture the other way: Lean checked
                   that solution, so the proof has an error that the checks
                   missed
``proved in Lean`` a verified solution of its side has its value or a
                   better one, or settles the conjecture the same way; the
                   solution may prove it another way
``superseded``     another informal result of its side, none of the above,
                   has a better value
``in conflict``    it crosses the best informal result of the other side,
                   none of the above: one of the two is wrong, and no agent
                   says which
``standing``       otherwise
=================  ========================================================

No published bound takes part: a paper's bound is the baseline inside the
challenge's statement. The race between solutions stays formal
(``loopgt.pipelines.solve``): it never counts an informal result, which has
no claim unit.

``prospect`` gives the state that a new result would have, were it written
and approved now: ``loopgt.records.informal_new`` refuses one that would
not stand.

Review level
============

The frozen core computes a result's review level from its specification,
and for a result without a claim unit it reads the Setup alone. An informal
result's specification is its challenge too, so ``review_level`` gives the
lower level of the two. Who compared the specification with its source and
who checked the proof are two things: the second is ``checked_by``.
"""

from collections.abc import Iterable, Mapping, Sequence
import dataclasses
import fractions
import pathlib
import re
from typing import Any

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import settled
from loopgt.core import solutions
from loopgt.records import questions

TRUST_LEVEL = 'I'
# The key of a record that names what an informal result proves.
KEY = 'informal_of'
KEYS = ('challenge', 'side', 'value', 'sealed')
# What follows the name of the solution of the same side and value in the id.
SUFFIX = '_informal'
CLAIM_NAME = 'claim.md'
PROOF_NAME = 'proof.md'
# The statuses that an informal result may have: no check of a machine
# passed, so none that says one did.
STATUSES = ('candidate', 'rejected')
# The longest title, and the statuses of a result that a machine checked:
# ``ledger.MAX_TITLE`` and ``ledger.CHECKED_STATUSES``, which this module
# cannot import, since the ledger imports it. A test keeps them equal.
MAX_TITLE = 90
CHECKED_STATUSES = frozenset({'verified', 'approved', 'accepted'})

REJECTED = 'rejected'
UNCHECKED = 'unchecked'
STALE = 'stale'
CONTRADICTED = 'contradicted'
PROVED = 'proved in Lean'
SUPERSEDED = 'superseded'
CONFLICT = 'in conflict'
STANDING = 'standing'
STATES = (REJECTED, UNCHECKED, STALE, CONTRADICTED, PROVED, SUPERSEDED,
          CONFLICT, STANDING)

AGENTS = 'agents'

_SIDE_WORDS = {
    challenges.LOWER: 'a lower bound above the published one',
    challenges.UPPER: 'an upper bound below the published one',
    solutions.PROOF: 'a proof of the conjecture',
    solutions.REFUTATION: 'a refutation of the conjecture',
}
# The lower predicate that asks for an instance above the value: a lower
# bound and an upper bound at the same value then cross.
_STRICT_LOWER = 'RaisesLowerBound'
_LEVELS = (seal.DRAFT, seal.AGENT, seal.HUMAN)

STATEMENT_HEADING = 'Statement'
_SECTION = re.compile(r'^## +(.+?)\s*$', re.M)
_LEMMA = re.compile(r'Lemma (\d+)\b')
# The labelled parts of a lemma, in their order.
LEMMA_PARTS = ('**Statement.**', '**Uses.**', '**Proof.**')
NO_LEMMA = 'none'
# What opens the comment of the file that a new result starts from.
COMMENT = '<!--'


@dataclasses.dataclass(frozen=True)
class Informal:
    """What an informal result proves, as its record says.

    Attributes:
        result_id: The result.
        domain: The domain.
        question: The question of the challenge.
        side: One of ``solutions.SIDES``.
        value: The value of a side of a bound; None for a conjecture.
        sealed: The digest of each content file of the challenge when the
            result was written.
    """
    result_id: str
    domain: str
    question: str
    side: str
    value: fractions.Fraction | None
    sealed: Mapping[str, str]

    @property
    def challenge(self) -> str:
        """The challenge unit, ``<domain>@<question>``."""
        return f'{self.domain}@{self.question}'


@dataclasses.dataclass(frozen=True)
class State:
    """What an informal result is (module docstring, "States").

    Attributes:
        name: One of ``STATES``.
        by: The results that make it so: the solution that proves or
            contradicts it, the informal result that supersedes it or that
            it is in conflict with.
        reasons: Why it is stale.
    """
    name: str
    by: tuple[str, ...] = ()
    reasons: tuple[str, ...] = ()


def result_id(question: str, side: str,
              value: fractions.Fraction | None) -> str:
    """Returns the id of the informal result of a side and value."""
    return solutions.claim_name(question, side, value) + SUFFIX


def directions(challenge: challenges.Challenge) -> tuple[str, ...]:
    """The sides that a result of a challenge may prove."""
    if challenge.kind == challenges.CONJECTURE:
        return (solutions.PROOF, solutions.REFUTATION)
    return tuple(side for side in challenges.SIDES if side in challenge.sides)


def expression(domain: str, question: str, side: str,
               value: fractions.Fraction | None) -> str:
    """The Lean proposition that a result of a side and value proves, as a
    solution states it (``solutions.statement_text``)."""
    target = challenges.namespace(domain, question)
    if side == solutions.PROOF:
        return f'{target}.{challenges.STATEMENT}'
    if side == solutions.REFUTATION:
        return f'¬ {target}.{challenges.STATEMENT}'
    return f'{target}.{side} {solutions.lean_value(value)}'


def content_files(root: pathlib.Path, domain: str, question: str) -> list[str]:
    """The content files of a challenge, from the root: its JSON file and
    its Lean file.

    Raises:
        domains.DomainError: If the domain does not load.
    """
    return [
        challenges.json_file(domain, question),
        challenges.lean_file(domains.load(root, domain), question)
    ]


def digests(root: pathlib.Path, domain: str, question: str) -> dict[str, str]:
    """The digest of each content file of a challenge in the work tree: what
    ``sealed`` holds for a result written now. A file that is missing has
    none.

    Raises:
        domains.DomainError: If the domain does not load.
    """
    found = {}
    for name in content_files(root, domain, question):
        digest = freeze.current_digest(root, name)
        if digest is not None:
            found[name] = digest
    return found


def parse(result: Any) -> tuple[Informal | None, list[str]]:
    """Reads what a record says its result proves.

    Args:
        result: The record, as the ledger reads it: its ``result_id``, its
            ``domain`` and the value of its key ``informal_of``.

    Returns:
        What it proves, and no message; or None and one message per
        violation of the form (module docstring, "The unit").
    """
    raw = result.informal_of
    if not isinstance(raw, dict) or set(raw) != set(KEYS):
        return None, [f'"{KEY}" is an object with the keys {", ".join(KEYS)}']
    found = []
    domain, _, question = str(raw['challenge']).partition('@')
    if (not isinstance(raw['challenge'], str) or domain != result.domain or
            not challenges.is_valid_question(question)):
        found.append(f'"{KEY}.challenge" is a challenge of the result\'s '
                     f'domain, "{result.domain}@<question>"')
    side = raw['side']
    if side not in solutions.SIDES:
        found.append(f'"{KEY}.side" is one of {", ".join(solutions.SIDES)}')
    value = None
    if side in challenges.SIDES:
        try:
            value = challenges.parse_value(raw['value'])
        except challenges.ChallengeError as error:
            found.append(f'"{KEY}.value": {error}')
    elif raw['value'] is not None:
        found.append(f'"{KEY}.value" is null for a conjecture')
    if not freeze.is_digests(raw['sealed']) or not raw['sealed']:
        found.append(f'"{KEY}.sealed" is an object of the challenge\'s '
                     'content files, each with its sha256')
    if found:
        return None, found
    return Informal(result.result_id, domain, question, side, value,
                    dict(raw['sealed'])), []


def _label(root: pathlib.Path, domain: str, question: str) -> str | None:
    """How the question is numbered, ``Q13``; None if it has no number."""
    try:
        entry = questions.load(root, domain).get(question)
    except questions.QuestionsError:
        return None
    if entry is None or not isinstance(entry.get('number'), int):
        return None
    return questions.label(entry['number'])


def _what(side: str, value: fractions.Fraction | None) -> str:
    what = _SIDE_WORDS[side]
    return what if value is None else f'{what}: {value}'


def _title(label: str, side: str, value: fractions.Fraction | None) -> str:
    """The title, at most ``MAX_TITLE`` long: one that the value would make
    longer leaves the value out, and the claim's sentence still gives it."""
    title = f'{label}: {_what(side, value)}, in natural language'
    short = f'{label}: {_SIDE_WORDS[side]}, in natural language'
    return title if len(title) <= MAX_TITLE else short


def record(root: pathlib.Path, domain: str, question: str, side: str,
           value: fractions.Fraction | None) -> dict | None:
    """Returns the record of an informal result written now, as an object.

    Args:
        root: Repository root.
        domain: The domain.
        question: The question of the challenge.
        side: The side, one of ``directions`` of the challenge.
        value: The value of a side of a bound; None for a conjecture.

    Returns:
        The record, with ``sealed`` as the work tree has the challenge; None
        if the question has no number in the domain's register.

    Raises:
        domains.DomainError: If the domain does not load.
    """
    label = _label(root, domain, question)
    if label is None:
        return None
    bound = side in challenges.SIDES
    return {
        'id': result_id(question, side, value),
        'title': _title(label, side, value),
        'domain': domain,
        'result_class': 'bound' if bound else 'property',
        'claim': f'Proves in natural language what the challenge '
                 f'{domain}@{question} of {label} asks for: '
                 f'{_what(side, value)}. Agents check the proof; Lean does '
                 'not.',
        'trust_level': TRUST_LEVEL,
        'status': 'candidate',
        'lean_theorem': None,
        'certificates': [],
        'review_verdict': None,
        'review_significance': None,
        'human_signoff': None,
        'research_run': None,
        'review_run': None,
        'unverified_sources': [],
        KEY: {
            'challenge': f'{domain}@{question}',
            'side': side,
            'value': None if value is None else str(value),
            'sealed': digests(root, domain, question),
        },
    }


def claim_text(root: pathlib.Path, domain: str, question: str, side: str,
               value: fractions.Fraction | None) -> str | None:
    """Returns the ``claim.md`` of an informal result, or None if the
    question has no number or its challenge does not load.

    Raises:
        domains.DomainError: If the domain does not load.
    """
    label = _label(root, domain, question)
    try:
        challenge = challenges.load(root, domain, question)
    except challenges.ChallengeError:
        return None
    if label is None:
        return None
    lean_file = challenges.lean_file(domains.load(root, domain), question)
    found = challenge.sides.get(side)
    baseline = found.baseline if found else 'none: a conjecture has no baseline'
    return (
        f'# {_title(label, side, value)}\n\n'
        f'This result proves in natural language what the challenge '
        f'`{domain}@{question}` of the question {label}, `{question}`, asks '
        f'for: {_what(side, value)}.\n\n'
        f'*   **Statement.** `{expression(domain, question, side, value)}`, '
        f'as `{lean_file}` defines it.\n'
        f'*   **Challenge.** `{lean_file}` and '
        f'`{challenges.json_file(domain, question)}`.\n'
        f'*   **Baseline.** {baseline}\n'
        f'*   **Proof.** `{PROOF_NAME}`, in natural language: agents check '
        'it, and Lean does not.\n\n'
        'This file is generated (`loopgt/records/informal.py`), and the '
        'ledger compares it with what the generator writes.\n')


def statement_part(text: str) -> str:
    """Returns a blueprint up to its first lemma: what stands before its
    second section, the section "Statement" included. A check that tests
    what the proof claims, and not how, reads this part alone."""
    sections = list(_SECTION.finditer(text))
    return text[:sections[1].start()] if len(sections) > 1 else text


def lemma_count(text: str) -> int:
    """Returns the number of the lemmas of a blueprint that has the form
    (``proof_problems``): its sections after the first."""
    return max(len(_SECTION.findall(text)) - 1, 0)


def lemma_spans(text: str) -> list[tuple[int, int]]:
    """Returns where each lemma of a blueprint stands: each section after
    the first, in order, from its heading to the next one."""
    sections = [found.start() for found in _SECTION.finditer(text)]
    return list(zip(sections[1:], [*sections[2:], len(text)]))


def proof_spans(text: str) -> list[tuple[int, int]]:
    """Returns where the proof of each lemma of a blueprint stands: for
    each section after the first, in order, where what follows its
    ``**Proof.**`` starts and ends. The two are equal for a lemma that has
    no such part."""
    sections = list(_SECTION.finditer(text))
    spans = []
    for index, section in enumerate(sections[1:], start=1):
        end = (sections[index + 1].start() if index +
               1 < len(sections) else len(text))
        found = text.find(LEMMA_PARTS[2], section.end(), end)
        spans.append((end if found < 0 else found + len(LEMMA_PARTS[2]), end))
    return spans


def _lemma_problems(number: int, body: str) -> list[str]:
    """Checks the parts of one lemma of a blueprint."""
    places = [body.find(part) for part in LEMMA_PARTS]
    if -1 in places or places != sorted(places):
        return [
            f'Lemma {number} has the parts {", ".join(LEMMA_PARTS)}, in '
            'that order'
        ]
    uses = body[places[1] + len(LEMMA_PARTS[1]):places[2]]
    named = [int(found) for found in _LEMMA.findall(uses)]
    if not named and NO_LEMMA not in uses.lower():
        return [
            f'Lemma {number} says under {LEMMA_PARTS[1]} which lemmas it '
            f'uses, or "{NO_LEMMA}"'
        ]
    later = sorted(found for found in named if found >= number)
    if later:
        return [
            f'Lemma {number} uses Lemma {later[0]}, which does not come '
            'before it'
        ]
    return []


def proof_problems(text: str, proposition: str) -> list[str]:
    """Checks the form of a blueprint (module docstring, "The proof").

    Args:
        text: What ``proof.md`` holds.
        proposition: The Lean proposition that the result proves
            (``expression``).

    Returns:
        One message per violation: the first section is not "Statement" or
        does not quote the proposition, the file still holds a comment, as
        the one that a new result starts from (``proof_start``), no lemma
        follows, the lemmas are not numbered from 1 on, or a lemma lacks a
        part or uses a lemma that does not come before it.
    """
    sections = [(found.group(1), found.start(), found.end())
                for found in _SECTION.finditer(text)]
    if not sections or sections[0][0] != STATEMENT_HEADING:
        return [f'its first section is "## {STATEMENT_HEADING}"']
    if COMMENT in text:
        return [
            'it still holds a comment, as the file that a new result starts '
            'from does: write what the comment asks for, and remove it'
        ]
    bodies = [
        text[end:(sections[index + 1][1] if index +
                  1 < len(sections) else len(text))]
        for index, (_, _, end) in enumerate(sections)
    ]
    found = []
    if f'`{proposition}`' not in bodies[0] and (f'\n{proposition}\n'
                                                not in bodies[0]):
        found.append(f'the section "{STATEMENT_HEADING}" quotes the Lean '
                     f'proposition that the result proves, `{proposition}`')
    lemmas = sections[1:]
    if not lemmas:
        found.append('lemmas follow the statement, each a section '
                     '"## Lemma <number>. <name>"')
    for index, (heading, _, _) in enumerate(lemmas, 1):
        match = _LEMMA.match(heading)
        if match is None or int(match.group(1)) != index:
            found.append(f'section {index} after the statement is '
                         f'"## Lemma {index}. <name>", not "## {heading}"')
            break
        found += _lemma_problems(index, bodies[index])
    return found


def problems(root: pathlib.Path, result: Any) -> list[str]:
    """Checks the record of a result against the rules of informal results.

    Args:
        root: Repository root.
        result: The record, as the ledger reads it (``ledger.Result``).

    Returns:
        One message per violated rule. A result at another trust level
        breaks one if it has the key ``informal_of``. An informal result
        breaks one if the key is not well formed (``parse``), its id is not
        ``result_id``, its side is none of the challenge's, its value is not
        of the side's type, it has a claim unit, a Lean theorem or a status
        outside ``STATUSES``, or its generated fields, its ``claim.md`` or
        the form of its ``proof.md`` are not as this module writes or asks
        (module docstring).
    """
    if result.trust_level != TRUST_LEVEL:
        if result.informal_of is not None:
            return [
                f'"{KEY}" is the key of an informal result, at trust level '
                f'{TRUST_LEVEL}'
            ]
        return []
    informal, found = parse(result)
    if result.status not in STATUSES:
        found.append(
            f'trust level {TRUST_LEVEL} is a proof in natural language that '
            f'agents check and Lean does not: its status is one of '
            f'{", ".join(STATUSES)}, never "{result.status}"')
    if result.lean_theorem:
        found.append(f'trust level {TRUST_LEVEL} names no lean_theorem')
    if informal is None:
        return found
    found += _unit_problems(root, result, informal)
    return found


def _unit_problems(root: pathlib.Path, result: Any,
                   informal: Informal) -> list[str]:
    """Checks a well-formed informal result against its challenge, and then
    against what the generator writes."""
    try:
        challenge = challenges.load(root, informal.domain, informal.question)
        files = content_files(root, informal.domain, informal.question)
    except (challenges.ChallengeError, domains.DomainError) as error:
        return [f'the challenge {informal.challenge} does not load: {error}']
    if informal.side not in directions(challenge):
        return [
            f'the challenge {informal.challenge} has no side '
            f'"{informal.side}"; it has {", ".join(directions(challenge))}'
        ]
    found = []
    if informal.value is not None:
        wrong = challenges.type_problem(
            informal.value, challenge.sides[informal.side].value_type)
        if wrong:
            found.append(f'"{KEY}.value": {wrong}')
    if set(informal.sealed) != set(files):
        found.append(f'"{KEY}.sealed" names the content files of the '
                     f'challenge, {" and ".join(files)}')
    expected = result_id(informal.question, informal.side, informal.value)
    if result.result_id != expected:
        found.append(f'the id of this informal result is "{expected}"')
    unit = solutions.json_file(informal.domain, result.result_id)
    if (root / unit).exists():
        found.append(f'an informal result has no claim unit: {unit} exists')
    return found + _generated_problems(root, result, informal)


def _generated_problems(root: pathlib.Path, result: Any,
                        informal: Informal) -> list[str]:
    """Compares the generated fields and ``claim.md`` of an informal result
    with what the generator writes, and checks the form of its proof."""
    where = (informal.domain, informal.question, informal.side, informal.value)
    written = record(root, *where)
    if written is None:
        return [
            f'the question "{informal.question}" has no number in '
            f'{questions.path(informal.domain)}'
        ]
    found = [
        f'"{key}" is generated, and is {written[key]!r}'
        for key in ('title', 'result_class', 'claim')
        if getattr(result, key) != written[key]
    ]
    folder = root / paths.RESULTS_DIR / result.result_id
    if _read(folder / CLAIM_NAME) != claim_text(root, *where):
        found.append(f'{CLAIM_NAME} is generated: it is not what '
                     '`loopgt.records.informal.claim_text` writes')
    proof = _read(folder / PROOF_NAME)
    if proof is None:
        return found + [f'{PROOF_NAME} is missing']
    return found + [
        f'{PROOF_NAME}: {problem}'
        for problem in proof_problems(proof, expression(*where))
    ]


def _read(path: pathlib.Path) -> str | None:
    try:
        return path.read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError):
        return None


def _better(side: str, value: fractions.Fraction,
            other: fractions.Fraction) -> bool:
    """Whether a value is strictly better than another of its side."""
    return value > other if side == challenges.LOWER else value < other


def _crosses(challenge: challenges.Challenge, lower: fractions.Fraction,
             upper: fractions.Fraction) -> bool:
    """Whether a lower and an upper bound cannot both hold, by the rule of
    the race between solutions (``loopgt.pipelines.solve.crossing``)."""
    strict = challenge.sides[challenges.LOWER].predicate == _STRICT_LOWER
    return lower > upper or (lower == upper and strict)


def _other(side: str) -> str:
    return {
        challenges.LOWER: challenges.UPPER,
        challenges.UPPER: challenges.LOWER,
        solutions.PROOF: solutions.REFUTATION,
        solutions.REFUTATION: solutions.PROOF,
    }[side]


def _opposed(challenge: challenges.Challenge, side: str,
             value: fractions.Fraction | None,
             other: fractions.Fraction | None) -> bool:
    """Whether a result of a side cannot hold with one of the other side."""
    if value is None or other is None:
        return True  # A conjecture, proved and refuted.
    if side == challenges.LOWER:
        return _crosses(challenge, value, other)
    return _crosses(challenge, other, value)


def crossed_baseline(challenge: challenges.Challenge, lean_text: str, side: str,
                     value: fractions.Fraction | None) -> str:
    """Names the published bound of the other side that a value crosses,
    or ''.

    No state asks it: the run that compares a result's statement with the
    Lean one says whether its value crosses a published bound
    (``BASELINE``), and stops a draft for it. The self-test of the checks
    asks it of a false target, which that run would stop for its value
    alone.

    Args:
        challenge: The challenge.
        lean_text: The text of its Lean file, which defines its baselines
            (``loopgt.core.settled.baselines``).
        side: The side of the value.
        value: The value; None for a side of a conjecture.
    """
    if side not in challenges.SIDES or value is None:
        return ''
    published = settled.baselines(lean_text).get(_other(side))
    if published is None or not _opposed(challenge, side, value, published):
        return ''
    return f'{published} of the side {_other(side)}'


def stale_reasons(root: pathlib.Path, informal: Informal) -> list[str]:
    """Says why the challenge of an informal result is no longer the one
    that its proof is about; nothing if it still is."""
    unit = informal.challenge
    if seal.level(root, unit) == seal.DRAFT:
        return [f'the challenge {unit} is not sealed or frozen'] + list(
            dict.fromkeys(seal.stale(root, unit)))
    try:
        current = digests(root, informal.domain, informal.question)
    except domains.DomainError as error:
        return [str(error)]
    changed = sorted(name for name in set(current) | set(informal.sealed)
                     if current.get(name) != informal.sealed.get(name))
    if changed:
        return [
            f'the challenge {unit} changed since the result was written: '
            f'{", ".join(changed)}'
        ]
    reason = seal.uncalibrated(root, unit)
    return [f'the challenge {unit} is not calibrated: {reason}'
           ] if reason else []


def _solutions(root: pathlib.Path, informal: Informal,
               checked: Iterable[str]) -> dict[str, list[solutions.Solution]]:
    """The verified solutions of an informal result's challenge, by side: a
    reduction proves its side only under a hypothesis, and does not count."""
    found: dict[str, list[solutions.Solution]] = {}
    pack = root / paths.DOMAINS_DIR / informal.domain
    verified = set(checked)
    for claim in domains.claim_ids(pack):
        try:
            solution = solutions.load(root, informal.domain, claim)
        except solutions.SolutionError:
            continue
        if (solution is not None and solution.question == informal.question and
                not solution.assuming and claim in verified):
            found.setdefault(solution.side, []).append(solution)
    return found


def _against_lean(
        challenge: challenges.Challenge, informal: Informal,
        solved: Mapping[str, Sequence[solutions.Solution]]) -> State | None:
    """The state that the verified solutions give an informal result:
    contradicted, proved in Lean, or None."""
    against = [
        solution.claim
        for solution in solved.get(_other(informal.side), ())
        if _opposed(challenge, informal.side, informal.value, solution.value)
    ]
    if against:
        return State(CONTRADICTED, tuple(sorted(against)))
    proved = [
        solution.claim
        for solution in solved.get(informal.side, ())
        if informal.value is None or solution.value == informal.value or
        _better(informal.side, solution.value, informal.value)
    ]
    return State(PROVED, tuple(sorted(proved))) if proved else None


def _settled(root: pathlib.Path, result: Any, informal: Informal,
             challenge: challenges.Challenge,
             checked: Sequence[str]) -> State | None:
    """The state that its own record, its challenge or a verified solution
    gives an informal result; None if the other informal results of its
    challenge decide."""
    if result.status == REJECTED:
        return State(REJECTED)
    if result.review_verdict != seal.APPROVE:
        return State(UNCHECKED)
    reasons = stale_reasons(root, informal)
    if reasons:
        return State(STALE, reasons=tuple(reasons))
    return _against_lean(challenge, informal,
                         _solutions(root, informal, checked))


def _settle(
    root: pathlib.Path, results: Sequence[Any]
) -> tuple[dict[str, State], dict[str, list[tuple[Informal,
                                                  challenges.Challenge]]]]:
    """Returns the states that a record, a challenge or a verified solution
    gives, by id, and by challenge the informal results that are left: the
    other informal results of their challenge decide what they are."""
    checked = [
        result.result_id
        for result in results
        if result.status in CHECKED_STATUSES
    ]
    found: dict[str, State] = {}
    live: dict[str, list[tuple[Informal, challenges.Challenge]]] = {}
    for result in results:
        informal = parse(result)[0] if (result.trust_level
                                        == TRUST_LEVEL) else None
        if informal is None:
            continue
        try:
            challenge = challenges.load(root, informal.domain,
                                        informal.question)
        except challenges.ChallengeError:
            continue
        if informal.side not in directions(challenge):
            continue
        state = _settled(root, result, informal, challenge, checked)
        if state is not None:
            found[result.result_id] = state
        else:
            live.setdefault(informal.challenge, []).append(
                (informal, challenge))
    return found, live


def states(root: pathlib.Path, results: Sequence[Any]) -> dict[str, State]:
    """Returns the state of every informal result (module docstring,
    "States").

    Args:
        root: Repository root.
        results: Every record of the ledger (``ledger.Result``).

    Returns:
        The state of each result at trust level ``I`` whose key
        ``informal_of`` is well formed and whose challenge loads and has
        its side, by id.
    """
    found, live = _settle(root, results)
    for group in live.values():
        found.update(_among_informal(group))
    return found


def prospect(root: pathlib.Path, results: Sequence[Any],
             proposed: Informal) -> State:
    """Returns the state that a new informal result would have, were it
    written and approved now, on a challenge that is not stale.

    It comes after the results on record: one of its side at its value
    supersedes it, and for a conjecture the one that stands on its side
    does.

    Args:
        root: Repository root.
        results: Every record of the ledger (``ledger.Result``).
        proposed: What it would prove. Its digests are not read.

    Raises:
        challenges.ChallengeError: If its challenge does not load.
    """
    challenge = challenges.load(root, proposed.domain, proposed.question)
    state = _against_lean(
        challenge, proposed,
        _solutions(root, proposed, [
            result.result_id
            for result in results
            if result.status in CHECKED_STATUSES
        ]))
    if state is not None:
        return state
    group = [
        *_settle(root, results)[1].get(proposed.challenge, ()),
        (proposed, challenge)
    ]
    return _among_informal(group)[proposed.result_id]


def _among_informal(
        group: Sequence[tuple[Informal,
                              challenges.Challenge]]) -> dict[str, State]:
    """The states of the informal results of one challenge that no status
    and no solution has settled: the best of each side stands unless it
    crosses the best of the other side, and the others are superseded."""
    challenge = group[0][1]
    best: dict[str, Informal] = {}
    for informal, _ in group:
        held = best.get(informal.side)
        if held is None or (informal.value is not None and
                            _better(informal.side, informal.value, held.value)):
            best[informal.side] = informal
    found = {}
    for informal, _ in group:
        winner = best[informal.side]
        other = best.get(_other(informal.side))
        if winner is not informal:
            found[informal.result_id] = State(SUPERSEDED, (winner.result_id,))
        elif other is not None and _opposed(challenge, informal.side,
                                            informal.value, other.value):
            found[informal.result_id] = State(CONFLICT, (other.result_id,))
        else:
            found[informal.result_id] = State(STANDING)
    return found


def review_level(root: pathlib.Path, informal: Informal) -> str:
    """Returns who compared the specification of an informal result with
    its source: the lower review level of its Setup and its challenge
    (module docstring, "Review level")."""
    return min(seal.level(root, informal.domain),
               seal.level(root, informal.challenge),
               key=_LEVELS.index)


def checked_by(result: Any) -> str:
    """Returns who checked the proof of an informal result: nobody yet
    (''), agents, or agents and the person who signed it off."""
    if result.review_verdict != seal.APPROVE:
        return ''
    if result.human_signoff:
        return f'{AGENTS}; signed off by {result.human_signoff}'
    return AGENTS


def specification(root: pathlib.Path, informal: Informal) -> str:
    """Returns what the index shows as the review level of an informal
    result: ``review_level``, or ``stale`` and the first reason if its
    Setup or its challenge is stale."""
    reasons = list(dict.fromkeys(seal.stale(root, informal.domain)))
    reasons += stale_reasons(root, informal)
    if not reasons:
        return review_level(root, informal)
    more = f' (and {len(reasons) - 1} more)' if len(reasons) > 1 else ''
    return f'stale: {reasons[0]}{more}'


def state_words(state: State) -> str:
    """Returns a state in a few words, with the results that make it so:
    ``contradicted (<solution>)``."""
    return state.name + (f' ({", ".join(state.by)})' if state.by else '')


def report(root: pathlib.Path, results: Sequence[Any]) -> list[str]:
    """Returns what ``status`` says of the informal results: a line for
    each, and how the agents' checks did on them.

    Args:
        root: Repository root.
        results: Every record of the ledger (``ledger.Result``).

    Returns:
        No line if the ledger has no informal result. Otherwise, for each
        one its state with what makes it so, its review level and who
        checked its proof; then how many the agents' review approved, and
        how many of those a solution has since proved in Lean or
        contradicted. A contradicted result is a proof with an error that
        the checks missed: it is listed for the owner, and fails nothing.
    """
    found = states(root, results)
    lines = []
    for result in results:
        state = found.get(result.result_id)
        if state is None:
            continue
        informal, _ = parse(result)
        said = state_words(state) + ''.join(
            f'; {reason}' for reason in state.reasons)
        lines.append(f'  {result.result_id}: {said}; review level '
                     f'{review_level(root, informal)}; proof checked by '
                     f'{checked_by(result) or "nobody yet"}')
    if not lines:
        return []
    approved = [
        state.name
        for state in found.values()
        if state.name not in (UNCHECKED, REJECTED)
    ]
    return [
        'Informal results, proofs in natural language that Lean did not '
        'check (docs/review_modes.md, "Informal results"):', *lines,
        f'  {len(approved)} approved by the agents\' review; of these, '
        f'{approved.count(PROVED)} proved in Lean since and '
        f'{approved.count(CONTRADICTED)} contradicted by a solution since.'
    ]
