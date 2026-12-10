"""A domain's register of open questions, ``domains/<d>/questions.json``.

Every question that a survey has listed (``frontier``) keeps two names for
good: its id, a slug that the survey writes into the question's ``Id`` part,
and its number, ``Q13``, which this register assigns. Both appear in links
and citations, so neither changes or is used twice, across all domains. A
question that leaves the list stays in the register with a status that says
why, so that its links keep working.

The register maps each id to a record:

*   ``number``: a positive integer, one more than the largest number of any
    domain when the question was listed;
*   ``title``: the heading of the question, as Markdown;
*   ``listed``: the day it was listed, ``YYYY-MM-DD``;
*   ``status``: ``open`` while ``frontier.md`` lists the question, or why it
    left the list: ``answered`` by a result (``answered_by``, a result id),
    ``known`` from the literature (``source``, a citation with a link: a
    DOI, an arXiv id or a web address, so that a reader can check it at its
    source), ``superseded`` by other questions (``superseded_by``, a list of
    ids), or ``withdrawn`` (``reason``).

A survey's agent retires the questions that it drops, by setting their
status; the survey pipeline then registers the new ones (``update``).
``seal_solutions`` retires a question that a sealed solution settles
(``settled``): ``answered`` by that solution, with its section taken out of
``frontier.md`` (``retire``). Who changes the register may change titles
and retire questions, and nothing else: ``changes`` lists what else a
change did.
"""

from collections.abc import Collection, Mapping
import datetime
import json
import pathlib
import re

from loopgt.core import paths
from loopgt.records import frontier

NAME = 'questions.json'
OPEN = 'open'
ANSWERED = 'answered'
KNOWN = 'known'
SUPERSEDED = 'superseded'
WITHDRAWN = 'withdrawn'
# Each status after open, with the field that says why.
RETIRED = {
    ANSWERED: 'answered_by',
    KNOWN: 'source',
    SUPERSEDED: 'superseded_by',
    WITHDRAWN: 'reason',
}
# How a number is written.
PREFIX = 'Q'

_FIELDS = ('number', 'title', 'listed', 'status')
_DAY = re.compile(r'\d{4}-\d{2}-\d{2}')
# Where the text of a source can be found: a web address, a DOI or an arXiv
# id, in the form of ``sources.py``.
_LINK = re.compile(
    r'https?://\S|(?<![\w.])10\.\d{4,9}/\S|'
    r'(?<![\w.])(?:arXiv:\s*)?\d{4}\.\d{4,5}(?:v\d+)?(?![\w.])', re.I)


class QuestionsError(ValueError):
    """A register cannot be read."""


def has_link(text: str) -> bool:
    """Whether a citation says where its source can be read: a web address,
    a DOI or an arXiv id."""
    return bool(_LINK.search(text))


def path(domain: str) -> str:
    """Returns the path of a domain's register, relative to the root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{NAME}'


def is_register(name: str) -> bool:
    """Whether a path relative to the root is some domain's register."""
    parts = name.split('/')
    return (len(parts) == 3 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == NAME)


def label(number: int) -> str:
    """Returns how a number is written: ``Q13``."""
    return f'{PREFIX}{number}'


def parse(text: str | bytes | None) -> dict[str, dict]:
    """Reads a register; no text is an empty one.

    Raises:
        QuestionsError: If the text is not a JSON object of objects.
    """
    if not text:
        return {}
    try:
        found = json.loads(text)
    except ValueError as error:
        raise QuestionsError(f'not JSON: {error}') from error
    if not isinstance(found, dict) or not all(
            isinstance(record, dict) for record in found.values()):
        raise QuestionsError('not an object of question records')
    return found


def load(root: pathlib.Path, domain: str) -> dict[str, dict]:
    """Reads a domain's register; a missing one is empty.

    Raises:
        QuestionsError: If it cannot be read.
    """
    found = root / path(domain)
    return parse(found.read_text(encoding='utf-8') if found.is_file() else '')


def dump(register: dict[str, dict]) -> str:
    """Returns a register as its file holds it, ordered by number."""
    ordered = dict(
        sorted(register.items(), key=lambda item: item[1].get('number', 0)))
    return json.dumps(ordered, indent=2, ensure_ascii=False) + '\n'


def problems(
    register: dict[str, dict], pending: Collection[str] = ()) -> list[str]:
    """Checks the form of a register.

    Args:
        register: The register.
        pending: Ids that are about to be registered, which a superseded
            question may already name.

    Returns:
        One message per id, record or field that breaks the form.
    """
    found = []
    numbers: dict[int, str] = {}
    for question_id, record in register.items():
        where = f'question "{question_id}"'
        if not frontier.ID.fullmatch(question_id):
            found.append(f'{where}: the id is not {frontier.ID_RULE}')
        missing = [field for field in _FIELDS if field not in record]
        if missing:
            found.append(f'{where}: lacks {", ".join(missing)}')
            continue
        number = record['number']
        if not isinstance(number, int) or isinstance(number, bool) or (number
                                                                       < 1):
            found.append(f'{where}: the number is not a positive integer')
        elif number in numbers:
            found.append(f'{where}: has the number of "{numbers[number]}"')
        else:
            numbers[number] = question_id
        if not isinstance(record['title'], str) or not record['title'].strip():
            found.append(f'{where}: has no title')
        if not isinstance(record['listed'], str) or not _DAY.fullmatch(
                record['listed']):
            found.append(f'{where}: "listed" is not a day, YYYY-MM-DD')
        found.extend(
            f'{where}: {problem}'
            for problem in _status_problems(record,
                                            set(register) | set(pending)))
    return found


def _status_problems(record: dict, known: Collection[str]) -> list[str]:
    status = record['status']
    if status == OPEN:
        return []
    if status not in RETIRED:
        return [
            f'the status "{status}" is none of {OPEN}, '
            f'{", ".join(RETIRED)}'
        ]
    field = RETIRED[status]
    value = record.get(field)
    if status == SUPERSEDED:
        if (not isinstance(value, list) or not value or
                not all(isinstance(v, str) and v in known for v in value)):
            return [
                f'the status "{status}" needs "{field}", a list of ids in '
                'the register'
            ]
        return []
    if not isinstance(value, str) or not value.strip():
        return [f'the status "{status}" needs "{field}"']
    if status == KNOWN and not has_link(value):
        return [
            f'the status "{status}" needs a "{field}" with a link: a DOI, an '
            'arXiv id or a web address'
        ]
    return []


def changes(before: dict[str, dict], after: dict[str, dict]) -> list[str]:
    """Lists what a change of a register did besides what it may do.

    A change may add questions with numbers larger than any before, change
    titles, retire open questions and correct why a retired one left. It
    never removes a question, changes an id, a number or a day of listing,
    or opens a question again.

    Args:
        before: The register before the change.
        after: The register after it.
    """
    found = []
    largest = max((r.get('number', 0) for r in before.values()), default=0)
    for question_id, record in before.items():
        new = after.get(question_id)
        if new is None:
            found.append(f'question "{question_id}" was removed; a question '
                         'stays in the register for good')
            continue
        for field in ('number', 'listed'):
            if new.get(field) != record.get(field):
                found.append(f'question "{question_id}": its {field} changed')
        if record.get('status') != OPEN and new.get('status') == OPEN:
            found.append(f'question "{question_id}" was opened again; list '
                         'it under a new id instead')
    for question_id, record in after.items():
        number = record.get('number')
        if question_id not in before and (not isinstance(number, int) or
                                          number <= largest):
            found.append(f'question "{question_id}" is new, but its number '
                         f'is not above {largest}')
    return found


def collisions(registers: dict[str, dict[str, dict]]) -> list[str]:
    """Lists ids and numbers that more than one domain uses.

    Args:
        registers: Each domain's register, by domain.
    """
    found = []
    ids: dict[str, str] = {}
    numbers: dict[int, str] = {}
    for domain, register in sorted(registers.items()):
        for question_id, record in register.items():
            if question_id in ids:
                found.append(f'question "{question_id}" is in the registers '
                             f'of {ids[question_id]} and {domain}')
            ids.setdefault(question_id, domain)
            number = record.get('number')
            if number in numbers:
                found.append(f'{label(number)} is in the registers of '
                             f'{numbers[number]} and {domain}')
            numbers.setdefault(number, domain)
    return found


def mismatches(frontier_text: str,
               register: dict[str, dict],
               complete: bool = False) -> list[str]:
    """Lists where a ``frontier.md`` and its register disagree.

    Every question of the file must be open in the register, and every open
    question of the register must be in the file.

    Args:
        frontier_text: The text of the ``frontier.md``.
        register: Its register.
        complete: Whether a question of the file must be in the register
            already. A survey's agent leaves that to ``update``.
    """
    found = []
    listed = {question_id for _, question_id in frontier.ids(frontier_text)}
    for question_id in sorted(listed):
        record = register.get(question_id)
        if record is None and complete:
            found.append(f'question "{question_id}" is not in the register')
        elif record is not None and record.get('status') != OPEN:
            found.append(f'question "{question_id}" is {record["status"]} in '
                         'the register; a new question needs a new id')
    for question_id, record in register.items():
        if record.get('status') == OPEN and question_id not in listed:
            fields = ', '.join(f'"{status}" with "{field}"'
                               for status, field in RETIRED.items())
            found.append(f'question "{question_id}" left the list but is open '
                         f'in the register; set its status to one of {fields}')
    return found


def update(root: pathlib.Path,
           domain: str,
           day: datetime.date,
           taken: int = 0) -> bool:
    """Adds a domain's new questions to its register and updates titles.

    A new question gets the next number of all domains and the day.

    Args:
        root: Repository root.
        domain: The domain.
        day: The day of listing for new questions.
        taken: The largest number that a register elsewhere gives out, for
            example on the branch of another paper (``pipeline``), so that
            two branches do not give one number twice.

    Returns:
        Whether the register changed.

    Raises:
        QuestionsError: If a register cannot be read.
    """
    text = (root / frontier.path(domain)).read_text(encoding='utf-8')
    own = load(root, domain)
    largest = max((r.get('number', 0)
                   for entries in all_registers(root).values()
                   for r in entries.values()),
                  default=0)
    largest = max(largest, taken)
    updated = {key: dict(record) for key, record in own.items()}
    for title, question_id in frontier.ids(text):
        record = updated.get(question_id)
        if record is None:
            largest += 1
            updated[question_id] = {
                'number': largest,
                'title': title,
                'listed': day.isoformat(),
                'status': OPEN,
            }
        else:
            record['title'] = title
    if updated == own:
        return False
    (root / path(domain)).write_text(dump(updated), encoding='utf-8')
    return True


def retire(root: pathlib.Path, domain: str,
           answered: Mapping[str, str]) -> list[str]:
    """Retires open questions that results answered: in the register, and
    out of ``frontier.md``.

    Args:
        root: Repository root.
        domain: The domain.
        answered: The result that answers each question, by the question's
            id. A question that is not open in the register is left as it
            is.

    Returns:
        The ids of the questions it retired, in the register's order.

    Raises:
        QuestionsError: If the register cannot be read.
    """
    register = load(root, domain)
    retired = [
        question_id for question_id, record in register.items()
        if question_id in answered and record.get('status') == OPEN
    ]
    if not retired:
        return []
    for question_id in retired:
        register[question_id].update(status=ANSWERED,
                                     answered_by=answered[question_id])
    (root / path(domain)).write_text(dump(register), encoding='utf-8')
    file = root / frontier.path(domain)
    if file.is_file():
        text = file.read_text(encoding='utf-8')
        file.write_text(frontier.without_questions(text, retired),
                        encoding='utf-8')
    return retired


def all_registers(root: pathlib.Path) -> dict[str, dict[str, dict]]:
    """Reads the register of every domain that has one.

    Raises:
        QuestionsError: If one cannot be read.
    """
    found = {}
    for file in sorted((root / paths.DOMAINS_DIR).glob(f'*/{NAME}')):
        found[file.parent.name] = parse(file.read_text(encoding='utf-8'))
    return found
