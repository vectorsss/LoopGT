"""What an agent reads: ``llms.txt``, the index of the questions and the cards.

An agent that a person sends to the site starts from ``llms.txt``. It leads
to the instructions for agents, ``join.md``, which ``agents/prompts/join.md``
holds, and to the index of the questions, ``index.json``. Each question with
a number has a card, ``q/<number>.md``: the question in Markdown with every
address absolute, so that one link is enough to start from.

Only ``join.md`` instructs. The index and the cards are data, and each card
says so. A question's review level is that of its challenge, the question
stated in Lean, and ``draft`` while it has none (``models``).
"""

from collections.abc import Callable
import json
import posixpath
import re
from typing import Any

from loopgt.records import frontier
from loopgt.records import questions as questions_lib
from loopgt.website import layout
from loopgt.website import markdown
from loopgt.website import models
from loopgt.website import wording

# The address of a link of Markdown, ``[text](address)``.
_LINK = re.compile(r'\]\(([^()\s]+)\)')


def _address(path: str) -> str:
    """Returns the absolute address of a path of the site."""
    return wording.pages_url() + path


def _absolute(page: layout.Page, base: str) -> Callable[[str], str]:
    """Returns what makes every link of a document absolute.

    Args:
        page: The file that shows the document.
        base: The path of the document in the repository.

    Returns:
        A function from Markdown to Markdown. A link that leads nowhere stays
        as it is.
    """
    resolve = page.resolver(base)
    directory = posixpath.dirname(page.path)

    def replace(match: re.Match) -> str:
        found = resolve(match[1])
        if found is None:
            return match[0]
        if not markdown.web_only(found):
            found = _address(
                posixpath.normpath(posixpath.join(directory, found)))
        return f']({found})'

    return lambda text: _LINK.sub(replace, text)


def _key(label: str) -> str:
    """Returns the key of a part of a question, ``lower_bound``."""
    return label.lower().replace(' ', '_')


def _parts(page: layout.Page, model: models.Model,
           question: models.Question) -> dict[str, str]:
    """Returns the parts of a question but its id, by key."""
    absolute = _absolute(page, models.path(model.name, frontier.NAME))
    return {
        _key(label): absolute(question.parts[label])
        for label in frontier.PARTS
        if label in question.parts and label != frontier.ID_PART
    }


def last_text_note(question: models.Question) -> str:
    """Returns the note on the text of a question that left the list."""
    day = question.left[:10]
    return wording.QUESTION_LAST_NOTE.format(
        when=wording.QUESTION_LAST_ON.format(day=day) if day else '')


def _why(page: layout.Page, model: models.Model,
         question: models.Question) -> tuple[str, Any]:
    """Returns the field that says why a question left the list, and its value.

    Both are empty for an open question.
    """
    field = questions_lib.RETIRED.get(question.status, '')
    value = question.record.get(field) if field else None
    if isinstance(value, str):
        value = _absolute(page, questions_lib.path(model.name))(value)
    return field, value


def _bound(bound: models.Bound) -> dict:
    """Returns a step of a challenge's history of bounds as data."""
    if not bound.result_id:
        return {
            'kind': 'baseline',
            'side': bound.side,
            'citation': bound.citation
        }
    return {
        'kind': 'solution',
        'side': bound.side,
        'value': bound.value or None,
        'result': bound.result_id,
        'page': _address(layout.result_path(bound.result_id)),
        'day': bound.day or None,
        'trust_level': bound.trust_level,
        'author': bound.author or None,
        'declared': {
            'agent': bound.agent,
            'model': bound.model,
            'runs': bound.runs
        },
        'assuming': bound.assuming or None,
    }


def _searched(entry: dict) -> dict:
    """Returns what a Solver said it searched without success as data."""
    return {
        'side': entry['side'],
        'text': entry['text'],
        'run': entry['run_id'],
        'result': entry['result'] or None,
        'paper': entry['paper'] or None,
        'verified': False,
    }


def searched_line(entry: dict, result: str) -> str:
    """Returns what a Solver said it searched without success, in words.

    Args:
        entry: The entry, with where it is kept (``models.Challenge``).
        result: How to show the solution that brought it, if one did.
    """
    if entry['result']:
        where = wording.SEARCHED_WITH.format(result=result)
    else:
        where = wording.SEARCHED_IN_PAPER.format(paper=entry['paper'])
    return wording.SEARCHED_LINE.format(side=entry['side'],
                                        text=entry['text'],
                                        run_id=entry['run_id'],
                                        where=where)


def bound_line(bound: models.Bound, result: str) -> str:
    """Returns a step of a challenge's history of bounds, in words.

    Args:
        bound: The step.
        result: How to show a solution's result, for example its address.
    """
    if not bound.result_id:
        return wording.BOUND_BASELINE.format(side=bound.side,
                                             citation=bound.citation)
    side = f'{bound.side} {bound.value}'.strip()
    if bound.assuming:
        side += wording.BOUND_ASSUMING.format(assuming=bound.assuming)
    return wording.BOUND_SOLVED.format(
        day=bound.day or wording.BOUND_UNKNOWN,
        side=side,
        result=result,
        trust_level=bound.trust_level,
        author=bound.author or wording.BOUND_UNKNOWN,
        agent=bound.agent or wording.BOUND_UNKNOWN,
        model=bound.model or wording.BOUND_UNKNOWN) + (
            wording.BOUND_RUNS.format(runs=bound.runs) if bound.runs else '')


def _challenge(page: layout.Page, question: models.Question) -> dict | None:
    """Returns the challenge of a question as data, or None without one."""
    challenge = question.challenge
    if challenge is None:
        return None
    return {
        'unit':
            challenge.unit,
        'level':
            challenge.level,
        'kind':
            challenge.kind or None,
        'lean_file':
            wording.file_url(page.corpus.head.hash, challenge.lean_file),
        'namespace':
            challenge.namespace,
        'definitions':
            list(challenge.definitions),
        'sides': {
            name: {
                'predicate': side.predicate,
                'type': side.value_type,
                'baseline': side.baseline,
            } for name, side in challenge.sides.items()
        },
        'history': [_bound(bound) for bound in challenge.history],
        'calibration': {
            'theorems': list(challenge.calibration),
            'recorded': challenge.calibrated_on or None,
            'uncalibrated': challenge.uncalibrated or None,
        },
        'stale':
            list(challenge.stale),
        'searched': [_searched(entry) for entry in challenge.searched],
    }


def _calibration_line(page: layout.Page, challenge: models.Challenge) -> str:
    """Returns the line of a card about a challenge's calibration."""
    if challenge.calibration:
        return wording.CARD_CHALLENGE_CALIBRATED.format(
            count=len(challenge.calibration),
            file=wording.file_url(
                page.corpus.head.hash,
                challenge.lean_file.removesuffix('.lean') +
                '/Calibration.lean'))
    return wording.CARD_CHALLENGE_UNCALIBRATED.format(
        reason=challenge.uncalibrated)


def _challenge_lines(page: layout.Page, question: models.Question) -> list[str]:
    """Returns the section of a card about the question's challenge."""
    challenge = question.challenge
    if challenge is None:
        return []
    file = wording.file_url(page.corpus.head.hash, challenge.lean_file)
    lines = [
        '', f'## {wording.CARD_CHALLENGE}', '',
        wording.CARD_CHALLENGE_LEAD.format(file=file), ''
    ]
    if not challenge.definitions:
        return lines + [wording.CARD_CHALLENGE_MALFORMED]
    lines += [_calibration_line(page, challenge), '']
    for name in challenge.definitions:
        side = challenge.sides.get(name.rsplit('.', 1)[-1])
        if side is None:
            lines.append(
                f'*   {wording.CARD_CHALLENGE_CONJECTURE.format(name=name)}')
            continue
        lines.append('*   ' + wording.CARD_CHALLENGE_BOUND.format(
            name=name,
            value_type=side.value_type,
            side=wording.CARD_SIDES[name.rsplit('.', 1)[-1]],
            predicate=side.predicate,
            baseline=side.baseline))
    if challenge.history:
        lines += [
            '', f'## {wording.CARD_BOUNDS}', '', wording.CARD_BOUNDS_LEAD, ''
        ]
        lines += [
            '*   ' +
            bound_line(bound, _address(layout.result_path(bound.result_id)))
            for bound in challenge.history
        ]
    if challenge.searched:
        lines += ['', f'## {wording.SEARCHED}', '', wording.SEARCHED_LEAD, '']
        lines += [
            '*   ' +
            searched_line(entry, _address(layout.result_path(entry['result'])))
            for entry in challenge.searched
        ]
    return lines


def _numbered(page: layout.Page) -> list[tuple[models.Model, models.Question]]:
    """Returns every question with a number, open or not, by number."""
    found = [(model, question)
             for model in page.corpus.models
             for question in model.questions + model.retired
             if question.number and question.question_id]
    return sorted(found, key=lambda pair: pair[1].number)


def llms(page: layout.Page) -> str:
    """Returns ``llms.txt``: what the site is, and where an agent starts."""
    start = []
    if page.corpus.join:
        start.append(f'- [{wording.AGENTS_JOIN}]({_address(layout.JOIN)}): '
                     f'{wording.AGENTS_JOIN_NOTE}')
    start.append(f'- [{wording.AGENTS_CATALOGUE}]'
                 f'({_address(layout.CATALOGUE)}): '
                 f'{wording.AGENTS_CATALOGUE_NOTE}')
    browse = [
        f'- [{name}]({_address(path)})' for name, path in wording.SECTIONS
    ]
    repository = f'[{wording.AGENTS_REPOSITORY}]({wording.REPOSITORY_URL})'
    browse.append(f'- {repository}')
    return '\n'.join([
        f'# {wording.SITE_NAME}',
        '',
        f'> {wording.SITE_DESCRIPTION}',
        '',
        wording.AGENTS_LEAD,
        '',
        f'## {wording.AGENTS_START}',
        '',
        *start,
        '',
        f'## {wording.AGENTS_BROWSE}',
        '',
        *browse,
    ]) + '\n'


def catalogue(page: layout.Page) -> str:
    """Returns ``index.json``: every question with a number, as data.

    Args:
        page: The file of the index, for the corpus.

    Returns:
        A JSON object: the site, the instructions, the commit the site is
        built from, and one entry per question, by number.
    """
    entries = []
    for model, question in _numbered(page):
        field, value = _why(page, model, question)
        why = {field: value} if field else {}
        entries.append({
            'number': question.number,
            'label': question.label,
            'id': question.question_id,
            'title': markdown.plain(question.title, sources=True),
            'domain': model.name,
            'status': question.status,
            'level': question.level,
            'challenge': _challenge(page, question),
            'model_level': model.level,
            'listed': question.record.get('listed'),
            'card': _address(layout.card_path(question.number)),
            'page': _address(layout.question_path(question.question_id)),
            'parts': _parts(page, model, question),
            'why': why,
        })
    index = {
        'site': wording.pages_url(),
        'join': _address(layout.JOIN) if page.corpus.join else None,
        'commit': page.corpus.head.hash,
        'questions': entries,
    }
    return json.dumps(index, ensure_ascii=False, sort_keys=True,
                      indent=1) + '\n'


def challenge_file(page: layout.Page, question: models.Question) -> str | None:
    """Returns the address of a question's challenge, or None without one."""
    if question.challenge is None:
        return None
    return wording.file_url(page.corpus.head.hash, question.challenge.lean_file)


def _reason(page: layout.Page, question: models.Question, value: Any) -> str:
    """Returns why a question left the list, as Markdown."""
    if question.status == questions_lib.ANSWERED and isinstance(value, str):
        if page.corpus.result(value):
            return _address(layout.result_path(value))
        return f'`{value}`'
    if question.status == questions_lib.SUPERSEDED and isinstance(value, list):
        return ', '.join(f'`{other}` ({_address(layout.question_path(other))})'
                         for other in value)
    return str(value) if value else ''


def card(page: layout.Page, model: models.Model,
         question: models.Question) -> str:
    """Returns the card of a question, ``q/<number>.md``.

    Args:
        page: The file of the card.
        model: The question's model.
        question: The question, with a number and an id.

    Returns:
        Markdown: what the question is, where it stands and where its model
        is, then its parts, or why it left the list.
    """
    facts = (
        (wording.CARD_STATUS,
         wording.QUESTION_STATUS.get(question.status, question.status)),
        (wording.CARD_LEVEL, wording.LEVELS[question.level]),
        (wording.CARD_STALE, wording.stale(question.challenge.stale)
         if question.challenge and question.challenge.stale else None),
        (wording.CARD_CHALLENGE, challenge_file(page, question) or
         wording.CARD_CHALLENGE_NONE),
        (wording.CARD_ID, f'`{question.question_id}`'),
        (wording.CARD_LISTED, question.record.get('listed')),
        (wording.CARD_MODEL, f'`{model.name}`, {model.title}'),
        (wording.CARD_MODEL_LEVEL, wording.LEVELS.get(model.level,
                                                      model.level)),
        (wording.CARD_LEAN,
         wording.directory_url(page.corpus.head.hash, model.lean_dir)),
        (wording.CARD_PAGE,
         _address(layout.question_path(question.question_id))),
        (wording.CARD_OPEN, wording.pull_requests_url(question.question_id)),
    )
    lines = [
        f'# {wording.question_title(question.label, question.title)}',
        '',
        wording.CARD_DATA.format(join=_address(layout.JOIN)),
        '',
        *(f'*   **{label}.** {value}' for label, value in facts if value),
    ]
    if question.status == questions_lib.OPEN:
        parts = _parts(page, model, question)
        for label in frontier.PARTS:
            if _key(label) in parts:
                lines += ['', f'## {label}', '', parts[_key(label)]]
        lines += _challenge_lines(page, question)
    else:
        field, value = _why(page, model, question)
        lines += [
            '',
            f'## {wording.QUESTION_STATUS.get(question.status, field)}',
            '',
            wording.QUESTION_LEFT,
            '',
            f'*   **{wording.QUESTION_WHY.get(question.status, field)}.** '
            f'{_reason(page, question, value)}',
        ]
        parts = _parts(page, model, question)
        if parts:
            lines += [
                '', f'## {wording.QUESTION_LAST_TEXT}', '',
                last_text_note(question)
            ]
            for label in frontier.PARTS:
                if _key(label) in parts:
                    lines += ['', f'### {label}', '', parts[_key(label)]]
    return '\n'.join(lines) + '\n'
