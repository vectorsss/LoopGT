"""A domain's open questions, ``domains/<d>/frontier.md``.

The file has one section per open question on the domain's model, each with
the parts ``PARTS``, and a last section ``PROPOSALS``: the models and shared
definitions that candidates needed and the Setup lacks. Agents write it and
no person reviews it, as its first line says: ``FIRST_LINE`` as a survey
writes it, ``REVIEWED_LINE`` once an agent reviewed it (``survey_review``),
in ``REVIEW_NAME`` beside it. It is not part of the sealed Setup unit
(``seal.unit_files``).

A survey run writes it (``survey``), following
``agents/prompts/survey.md``, which defines its form for agents; besides,
``seal_solutions`` takes out the section of a question that a sealed
solution settles (``without_questions``), and nothing else. The Researcher
reads it to choose a question
(``agents/prompts/research_loop.md``). A claim's pull request must not
change it (``ci/gate/review_gate.py``), and the Reviewer never takes its
baseline from it (``agents/roles/reviewer.md``): otherwise the claim and the
baseline it is measured against would come from the same hand.

Each question names itself in its ``Id`` part, a slug in backticks that
stays with the question while the survey rewords it. The register of the
questions, ``questions.json``, gives each id its number for good
(``questions``).

A question may ask which instances attain a bound, or which games a property
characterises, before any source proposes an answer. It then has nothing to
prove or refute, and the survey says so with ``NO_STATEMENT`` in its
``Question`` part. The pipelines start no challenge for it (``unstated``).

This module checks the form of the file, never its content: its sections,
its parts, its ids, and that its formulas are LaTeX the site can show
(``formulas``).
"""

from collections.abc import Collection
import re

from loopgt.core import paths
from loopgt.records import formulas

NAME = 'frontier.md'
FIRST_LINE = 'Written by agents, not reviewed.'
REVIEWED_LINE = 'Written by agents and reviewed by an agent, not by a person.'
# The agent's review of the file, beside it (``survey_review``).
REVIEW_NAME = 'frontier_review_agent.md'
# The labels of a question's parts, in order, as ``**<label>.**``.
PARTS = ('Id', 'Question', 'Lower bound', 'Upper bound', 'Our claims',
         'Beyond the Setup')
# The part that names the question for good, in backticks
# (``questions``).
ID_PART = PARTS[0]
# The part that states the question.
QUESTION_PART = PARTS[1]
# What an id may be, and the rule in words.
ID = re.compile(r'[a-z][a-z0-9_]{0,39}')
ID_RULE = ('lowercase letters, digits and underscores, starting with a letter '
           'and at most 40 characters long')
# The title of the last section.
PROPOSALS = 'Proposals'
# The words that a survey starts the ``Question`` part with while the
# question has no statement to prove or refute
# (``agents/prompts/survey.md``, step 2).
NO_STATEMENT = 'No statement yet.'

_SECTION = re.compile(r'^## +(.+?) *$', re.MULTILINE)
_ID_VALUE = re.compile(r'^\*\s+\*\*Id\.\*\*\s*(.*?)\s*$', re.MULTILINE)
# The start of a part, ``*   **<label>.**``; the label is captured.
_PART = re.compile(r'^\*   \*\*([^*\n]+)\.\*\*', re.MULTILINE)
# ``NO_STATEMENT`` as ``unstated`` reads it: in any case, on one line or
# two, with or without its full stop.
_NO_STATEMENT = re.compile(
    r'\s+'.join(re.escape(word) for word in NO_STATEMENT.rstrip('.').split()),
    re.IGNORECASE)


def path(domain: str) -> str:
    """Returns the path of a domain's file, relative to the root."""
    return f'{paths.DOMAINS_DIR}/{domain}/{NAME}'


def review_path(domain: str) -> str:
    """Returns the path of the agent's review of a domain's file."""
    return f'{paths.DOMAINS_DIR}/{domain}/{REVIEW_NAME}'


def is_frontier(name: str) -> bool:
    """Whether a path relative to the root is some domain's file."""
    parts = name.split('/')
    return (len(parts) == 3 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == NAME)


def is_review(name: str) -> bool:
    """Whether a path relative to the root is some domain's review of its
    file."""
    parts = name.split('/')
    return (len(parts) == 3 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == REVIEW_NAME)


def problems(text: str) -> list[str]:
    """Checks the form of a file.

    Args:
        text: The file's text.

    Returns:
        One message per violation: a wrong first line, a last section that
        is not ``PROPOSALS``, a question without one of its ``PARTS``, an id
        that breaks ``ID_RULE`` or names two questions, or a formula outside
        the subset of ``formulas``.
    """
    found = []
    if text.split('\n', 1)[0].rstrip() not in (FIRST_LINE, REVIEWED_LINE):
        found.append(f'the first line is not "{FIRST_LINE}"')
    # [text before the first section, title, body, title, body, ...]
    pieces = _SECTION.split(text)
    titles, bodies = pieces[1::2], pieces[2::2]
    if not titles or titles[-1] != PROPOSALS:
        found.append(f'the last section is not "## {PROPOSALS}"')
    seen: dict[str, str] = {}
    for title, body in zip(titles, bodies):
        if title == PROPOSALS:
            continue
        missing = [part for part in PARTS if f'**{part}.**' not in body]
        if missing:
            found.append(f'the question "{title}" lacks: {", ".join(missing)}')
        value = _id_value(body)
        if value is None:
            continue
        question_id = _id_of(value)
        if question_id is None:
            found.append(f'the question "{title}" has the id {value}, which '
                         f'is not one in backticks of {ID_RULE}')
        elif question_id in seen:
            found.append(f'the questions "{seen[question_id]}" and "{title}" '
                         f'have the same id `{question_id}`')
        else:
            seen[question_id] = title
    return found + formulas.problems(text)


def _id_value(body: str) -> str | None:
    """Returns what a question's ``Id`` part says, if it has one."""
    match = _ID_VALUE.search(body)
    return match[1] if match else None


def _id_of(value: str) -> str | None:
    """Returns the id that an ``Id`` part holds, if it is well formed."""
    if len(value) > 2 and value[0] == value[-1] == '`' and ID.fullmatch(
            value[1:-1]):
        return value[1:-1]
    return None


def ids(text: str) -> list[tuple[str, str]]:
    """Returns the title and the id of each question with a well-formed id.

    Args:
        text: The file's text.
    """
    pieces = _SECTION.split(text)
    found = []
    for title, body in zip(pieces[1::2], pieces[2::2]):
        value = _id_value(body) if title != PROPOSALS else None
        question_id = _id_of(value) if value is not None else None
        if question_id is not None:
            found.append((title, question_id))
    return found


def reordered(text: str, order: list[str], first_line: str) -> str:
    """Returns a file's text with its questions in another order.

    Args:
        text: The file's text.
        order: The ids of the questions to keep, in their new order. A
            question whose id it lacks is left out.
        first_line: The first line of the new text.

    Returns:
        The text before the first question, the questions in ``order`` and
        then ``PROPOSALS``, each section as it was.
    """
    pieces = _SECTION.split(text)
    head = first_line + '\n' + pieces[0].split('\n', 1)[1]
    sections = {}
    proposals = f'## {PROPOSALS}\n\nNone.\n'
    for title, body in zip(pieces[1::2], pieces[2::2]):
        section = f'## {title}{body}'
        if title == PROPOSALS:
            proposals = section
            continue
        value = _id_value(body)
        question_id = _id_of(value) if value is not None else None
        if question_id is not None:
            sections[question_id] = section.rstrip('\n') + '\n\n'
    return head + ''.join(sections[question_id]
                          for question_id in order
                          if question_id in sections) + proposals


def question_part(text: str, question_id: str, label: str) -> str | None:
    """Returns one part of the question with an id, as Markdown.

    Args:
        text: The file's text.
        question_id: The question's id.
        label: One of ``PARTS``, such as ``QUESTION_PART``.

    Returns:
        The part without its label and indentation, or None if the file has
        no question with that id or the question lacks the part.
    """
    pieces = _SECTION.split(text)
    for title, body in zip(pieces[1::2], pieces[2::2]):
        value = _id_value(body) if title != PROPOSALS else None
        if value is None or _id_of(value) != question_id:
            continue
        found = _PART.split(body)
        for name, content in zip(found[1::2], found[2::2]):
            if name == label:
                return '\n'.join(line[4:] if line.startswith('    ') else line
                                 for line in content.split('\n')).strip()
        return None
    return None


def unstated(text: str) -> list[str]:
    """Returns the ids of the questions that have no statement yet.

    The survey is asked to start the ``Question`` part of such a question
    with ``NO_STATEMENT``. The words count wherever they stand in that part:
    a challenge started for a question with nothing to state costs more than
    one left out.

    Args:
        text: The file's text.
    """
    return [
        question_id for _, question_id in ids(text) if _NO_STATEMENT.search(
            question_part(text, question_id, QUESTION_PART) or '')
    ]


def with_question(text: str,
                  title: str,
                  parts: dict[str, str],
                  heading: str = '') -> str:
    """Returns a file's text with one more question, before ``PROPOSALS``.

    Args:
        text: The file's text; '' for a file that does not exist yet.
        title: The question's heading, as Markdown.
        parts: The text of each of ``PARTS``, by label, as Markdown; a part
            of several lines is indented under its label.
        heading: For a new file, the title of the file.

    Returns:
        The text, with the question as the last section before ``PROPOSALS``,
        which a new file gets too.
    """
    lines = [f'## {title}', '']
    for label in PARTS:
        first, *rest = parts[label].split('\n')
        lines.append(f'*   **{label}.** {first}')
        lines += [f'    {line}' if line else '' for line in rest]
    section = '\n'.join(lines) + '\n\n'
    if not text:
        text = (f'{FIRST_LINE}\n\n# {heading}\n\n## {PROPOSALS}\n\n'
                'None.\n')
    elif text.startswith(REVIEWED_LINE):
        # The new question has had no review.
        text = FIRST_LINE + text[len(REVIEWED_LINE):]
    marker = f'## {PROPOSALS}'
    at = text.rfind(f'\n{marker}')
    if at < 0:
        return text.rstrip('\n') + '\n\n' + section + f'{marker}\n\nNone.\n'
    return text[:at + 1] + section + text[at + 1:]


def without_questions(text: str, question_ids: Collection[str]) -> str:
    """Returns a file's text without the sections of some questions.

    Args:
        text: The file's text.
        question_ids: The ids of the questions to take out.

    Returns:
        The text, every other byte of it as it was.
    """
    starts = [match.start() for match in _SECTION.finditer(text)]
    cut = []
    for begin, end in zip(starts, starts[1:] + [len(text)]):
        section = text[begin:end]
        title = _SECTION.match(section).group(1)
        value = (_id_value(section[section.index('\n') + 1:])
                 if title != PROPOSALS and '\n' in section else None)
        if value is not None and _id_of(value) in question_ids:
            cut.append((begin, end))
    for begin, end in reversed(cut):
        text = text[:begin] + text[end:]
    return text
