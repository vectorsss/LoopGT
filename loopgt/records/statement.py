"""A question as its owner states it: a statement file.

A paper may start from a question that its owner wrote down, with no source
to formalise. The owner writes the question into a Markdown file: a title,
``# <title>``, and one section, ``## <name>``, for each of ``SECTIONS``, in
any order:

*   ``Question``: the question.
*   ``Definitions``: what its words mean. Where the literature's conventions
    differ, these hold.
*   ``References``: the papers that the question relies on, if any.
*   ``Answered when``: what counts as an answer: a value in a direction, with
    a target if there is one ("an upper bound of 3"), a proof, a refutation,
    or an instance.
*   ``Hints``: ideas for a proof, if any.

The sections of ``REQUIRED`` must be there and say something. The name of the
file, without ``.md``, is the question's id (``frontier.ID``), which stays
with the question for good, and the title becomes its heading in the list of
open questions.

Hints are for those who solve the question and for no one before them. The
text that the model's and the challenge's agents read (``Statement.public``)
leaves them out, and ``register`` writes nothing of them.

``register`` puts the question into the domain's list of open questions,
``frontier.md``, as a survey would for a question that it found, and has the
register give it its number (``questions.update``). The section says that
the question comes from its owner and holds the owner's definitions and what
counts as an answer, because the agents that state the question in Lean read
it there. The bounds of the section come from the caller, who has them from
a search of the literature.

The repository keeps the statement of a question that a paper listed
(``path``): the text without its hints, as the agents read it, in the folder
``statements`` of the domain, committed with the question. The question's
section in the list can be rewritten by a later survey and leaves the list
when the question is answered; the kept statement stays as it was, so the
digest that the paper's record holds can be checked against it.
"""

import dataclasses
import datetime
import pathlib
import re

from loopgt.core import paths
from loopgt.records import formulas
from loopgt.records import frontier
from loopgt.records import questions

QUESTION = 'Question'
DEFINITIONS = 'Definitions'
REFERENCES = 'References'
ANSWERED_WHEN = 'Answered when'
HINTS = 'Hints'
# The sections of a statement file, in the order in which they are shown.
SECTIONS = (QUESTION, DEFINITIONS, REFERENCES, ANSWERED_WHEN, HINTS)
# The sections that a statement must have.
REQUIRED = (QUESTION, DEFINITIONS, ANSWERED_WHEN)
# The most characters that a statement file may have.
MAX_CHARACTERS = 20000
# What a side of the question's section says when the caller has no bound.
NO_BOUND = 'None known.'
# The folder of a domain that keeps the statements of its questions.
DIR_NAME = 'statements'
# The last line of the question's part: who asked.
OWNER_LINE = ('Asked by the owner in a statement file; no survey listed this '
              'question.')

# What the question's section says of the Setup: no survey compared the two.
_BEYOND = ('Not assessed: the question comes from a statement file, and its '
           'challenge says what it adds to the Setup.')
# How the name of a kept statement ends, after the id of its question.
_KEPT_SUFFIX = '_statement.md'
_TITLE = re.compile(r'^# +(.+?) *$')
_SECTION = re.compile(r'^## +(.+?) *$', re.MULTILINE)


class StatementError(ValueError):
    """A statement file cannot be used."""


@dataclasses.dataclass(frozen=True)
class Statement:
    """A statement file, read.

    Attributes:
        question_id: The question's id, from the name of the file.
        title: The title, as Markdown.
        question: The section ``Question``, as Markdown.
        definitions: The section ``Definitions``.
        answered_when: The section ``Answered when``.
        references: The section ``References``, or ''.
        hints: The section ``Hints``, or ''.
    """
    question_id: str
    title: str
    question: str
    definitions: str
    answered_when: str
    references: str = ''
    hints: str = ''

    def public(self) -> str:
        """Returns the statement without its hints, as a Markdown file."""
        sections = ((QUESTION, self.question), (DEFINITIONS, self.definitions),
                    (REFERENCES, self.references), (ANSWERED_WHEN,
                                                    self.answered_when))
        return '\n\n'.join(
            [f'# {self.title}'] +
            [f'## {name}\n\n{text}' for name, text in sections if text]) + '\n'


def file_name(question: str) -> str:
    """Returns the name of the file that holds a question's statement
    without its hints."""
    return f'{question}{_KEPT_SUFFIX}'


def path(domain: str, question: str) -> str:
    """Returns where a domain keeps the statement of a question, from the
    root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{DIR_NAME}/{file_name(question)}'


def folder_of(name: str) -> str | None:
    """Returns the domain whose folder of statements holds a path from the
    root, or None if none does."""
    parts = name.split('/')
    if (len(parts) > 3 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == DIR_NAME):
        return parts[1]
    return None


def kept(name: str) -> tuple[str, str] | None:
    """Returns the domain and the question of a kept statement, by its path
    from the root; None if the path is not one (``path``)."""
    parts = name.split('/')
    if folder_of(name) is None or len(parts) != 4:
        return None
    question = parts[3].removesuffix(_KEPT_SUFFIX)
    if question == parts[3] or not frontier.ID.fullmatch(question):
        return None
    return parts[1], question


def keep(root: pathlib.Path, domain: str, statement: Statement) -> str:
    """Writes a statement without its hints where its domain keeps it.

    Returns:
        The file's path, from the root.
    """
    found = path(domain, statement.question_id)
    file = root / found
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text(statement.public(), encoding='utf-8')
    return found


def question_id(name: str) -> str:
    """Returns the id that a statement file's name gives its question.

    Args:
        name: The file's name or path.

    Raises:
        StatementError: If the name does not end in ``.md`` or the rest is
            no id.
    """
    file = pathlib.PurePath(name)
    if file.suffix != '.md' or not frontier.ID.fullmatch(file.stem):
        raise StatementError(
            f'{file.name}: a statement file is named <id>.md, and the id of '
            f'its question is {frontier.ID_RULE}')
    return file.stem


def parse(name: str, text: str) -> Statement:
    """Reads a statement file.

    Args:
        name: The file's name or path, which gives the question's id.
        text: The file's text.

    Returns:
        The statement.

    Raises:
        StatementError: If the name gives no id, the file is too long, has
            no title, has text between its title and its first section, has
            a section that ``SECTIONS`` does not name or one twice, lacks a
            section of ``REQUIRED`` or has an empty one, or holds a formula
            that the site cannot show (``formulas``).
    """
    found_id = question_id(name)
    if len(text) > MAX_CHARACTERS:
        raise StatementError(
            f'{name} has {len(text)} characters, more than the '
            f'{MAX_CHARACTERS} of a statement')
    # [text before the first section, name, body, name, body, ...]
    pieces = _SECTION.split(text)
    head = [line for line in pieces[0].split('\n') if line.strip()]
    title = _TITLE.fullmatch(head[0].rstrip()) if head else None
    if title is None:
        raise StatementError(f'{name} does not start with its title, a line '
                             '"# <title>"')
    if len(head) > 1:
        raise StatementError(
            f'{name} has text between its title and its first section; put '
            f'it into one of: {", ".join(SECTIONS)}')
    sections: dict[str, str] = {}
    for section, body in zip(pieces[1::2], pieces[2::2]):
        if section not in SECTIONS:
            raise StatementError(
                f'{name} has the section "{section}"; its sections are: '
                f'{", ".join(SECTIONS)}')
        if section in sections:
            raise StatementError(f'{name} has the section "{section}" twice')
        sections[section] = body.strip()
    missing = [section for section in REQUIRED if not sections.get(section)]
    if missing:
        raise StatementError(
            f'{name} lacks the section(s) {", ".join(missing)}, or they are '
            'empty')
    statement = Statement(question_id=found_id,
                          title=title[1],
                          question=sections[QUESTION],
                          definitions=sections[DEFINITIONS],
                          answered_when=sections[ANSWERED_WHEN],
                          references=sections.get(REFERENCES, ''),
                          hints=sections.get(HINTS, ''))
    unshown = formulas.problems(statement.public())
    if unshown:
        raise StatementError(f'{name}: ' + '; '.join(unshown))
    return statement


def question_part(statement: Statement) -> str:
    """Returns the question as its section in the list states it.

    The question, then what counts as an answer, the owner's definitions,
    the references and who asked, each under a line that names it, since a
    section of a statement may be a list or several paragraphs. Hints are
    left out.
    """
    blocks = [
        statement.question, 'Answered when:', statement.answered_when,
        'Definitions, as the owner gives them:', statement.definitions
    ]
    if statement.references:
        blocks += ['References, as the owner gives them:', statement.references]
    return '\n\n'.join(blocks + [OWNER_LINE])


def _require_new(root: pathlib.Path, domain: str, name: str,
                 listed: str) -> None:
    """Refuses an id that a register, or the domain's list, has already."""
    for other, entries in sorted(questions.all_registers(root).items()):
        if name in entries:
            raise StatementError(
                f'the question `{name}` is in {questions.path(other)} '
                'already: an id names one question for good, so rename the '
                'statement file')
    if any(found == name for _, found in frontier.ids(listed)):
        raise StatementError(
            f'{frontier.path(domain)} lists a question with the id `{name}` '
            'already')


def require_new(root: pathlib.Path, domain: str, name: str) -> None:
    """Refuses an id that a register, or the domain's list, has already.

    Raises:
        StatementError: If one has it.
        QuestionsError: If a register cannot be read.
    """
    file = root / frontier.path(domain)
    _require_new(root, domain, name,
                 file.read_text(encoding='utf-8') if file.is_file() else '')


def register(root: pathlib.Path,
             domain: str,
             statement: Statement,
             lower: str,
             upper: str,
             day: datetime.date,
             taken: int = 0) -> None:
    """Puts a statement's question into a domain's list and its register.

    The question becomes the last section of ``frontier.md``, which is
    written if the domain has none, and the register gives it the next
    number of all domains. A list that an agent had reviewed is not reviewed
    any more, as its first line then says (``frontier.with_question``).

    Args:
        root: Repository root.
        domain: The domain, whose pack exists.
        statement: The statement.
        lower: The best lower bound known, as Markdown with its source and a
            link to it, or '' for none.
        upper: The best upper bound known, in the same form, or ''.
        day: The day of listing.
        taken: The largest number that a register elsewhere gives out, for
            example on the branch of another paper (``questions.update``).

    Raises:
        StatementError: If a register or the list of the domain has a
            question with this id already, or the section as written breaks
            the form of the list (``frontier.problems``); nothing is written
            then.
        QuestionsError: If a register cannot be read or written; the list is
            then left as it was.
    """
    name = statement.question_id
    file = root / frontier.path(domain)
    text = file.read_text(encoding='utf-8') if file.is_file() else ''
    _require_new(root, domain, name, text)
    parts = {
        'Id': f'`{name}`',
        'Question': question_part(statement),
        'Lower bound': lower.strip() or NO_BOUND,
        'Upper bound': upper.strip() or NO_BOUND,
        'Our claims': 'none',
        'Beyond the Setup': _BEYOND,
    }
    written = frontier.with_question(text, statement.title, parts,
                                     f'Open questions on `{domain}`')
    before = frontier.problems(text) if text else []
    found = [
        problem for problem in frontier.problems(written)
        if problem not in before
    ]
    if found:
        raise StatementError(
            f'the question `{name}` does not fit {frontier.path(domain)}: ' +
            '; '.join(found))
    file.write_text(written, encoding='utf-8')
    try:
        questions.update(root, domain, day, taken)
    except questions.QuestionsError:
        # A list with a question that no register has is left to nobody.
        if text:
            file.write_text(text, encoding='utf-8')
        else:
            file.unlink()
        raise
