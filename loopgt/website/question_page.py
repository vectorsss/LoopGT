"""The page of a question that a survey listed, and its short link.

A question with an id has a page of its own, ``questions/<id>.html``, open
or not. A question with a number also has a short link, ``q/<number>.html``,
a page that leads to the first at once (``layout.Page.render``). Both stay,
so that links and citations keep working after the question left the list.
"""

from loopgt.core import seal
from loopgt.records import frontier
from loopgt.records import questions
from loopgt.records import statement
from loopgt.website import agents
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import informal_view
from loopgt.website import layout
from loopgt.website import markdown
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import wording


def _base(model: models.Model) -> str:
    """Returns the file that relative links of the question start from."""
    return models.path(model.name, frontier.NAME)


def _title(question: models.Question) -> str:
    return wording.question_title(question.label,
                                  markdown.plain(question.title))


def _description(question: models.Question) -> str:
    stated = question.parts.get(frontier.QUESTION_PART)
    return markdown.plain(stated, False) if stated else _title(question)


def _head(page: layout.Page, model: models.Model,
          question: models.Question) -> markup.Html:
    tags = [
        layout.badge(question.label, 'blue') if question.label else None,
        bounds_bar.state_badge(question),
        layout.badge(wording.NOT_REVIEWED, 'amber'),
    ]
    return el('section',
              el('p',
                 page.link(wording.QUESTIONS, layout.QUESTIONS),
                 ' / ',
                 page.link(model.name, f'{layout.QUESTIONS}#{model.name}'),
                 class_='crumbs'),
              el('h1', page.inline(question.title, _base(model))),
              el('p', join(*(tag for tag in tags if tag), sep=' ')),
              class_='head')


def _challenge(page: layout.Page,
               question: models.Question) -> markup.Html | None:
    """Returns the link of a question's challenge, with its review level and
    whether it is calibrated."""
    challenge = question.challenge
    if challenge is None:
        return None
    link = el('a',
              el('code', layout.breakable(challenge.unit)),
              href=wording.file_url(page.corpus.head.hash, challenge.lean_file))
    if challenge.level == seal.DRAFT:
        return join(link, ' (', wording.LEVELS[challenge.level], ')')
    if challenge.calibration:
        calibrated = wording.CHALLENGE_CALIBRATED.format(
            count=len(challenge.calibration))
        if challenge.calibrated_on:
            calibrated += wording.CHALLENGE_RECORDED.format(
                day=challenge.calibrated_on)
    else:
        calibrated = wording.CHALLENGE_UNCALIBRATED
    stale = ([
        wording.CHALLENGE_STALE.format(reasons='; '.join(challenge.stale)), '; '
    ] if challenge.stale else [])
    return join(link, ' (', wording.LEVELS[challenge.level], '; ', *stale,
                calibrated, ')')


def _statement(page: layout.Page, model: models.Model,
               question: models.Question) -> markup.Html | None:
    """Links the statement of a question that its owner wrote down, as the
    model keeps it; None for a question that a survey listed."""
    if model.statement_of(question.question_id) is None:
        return None
    return el('a',
              wording.QUESTION_STATEMENT_LINK,
              href=wording.file_url(
                  page.corpus.head.hash,
                  statement.path(model.name, question.question_id)))


def _facts(page: layout.Page, model: models.Model,
           question: models.Question) -> markup.Html:
    link = card = None
    if question.number:
        link = page.link(wording.short_link(question.number),
                         layout.short_path(question.number))
        card = page.link(wording.QUESTION_CARD_LINK,
                         layout.card_path(question.number))
    rows = (
        (wording.QUESTION_NUMBER,
         join(question.label, ' (', link, ')') if link else None),
        (wording.QUESTION_ID, el('code', question.question_id)),
        (wording.QUESTION_CARD, card),
        (wording.QUESTION_LISTED, question.record.get('listed')),
        (wording.QUESTION_STATEMENT, _statement(page, model, question)),
        (wording.QUESTION_MODEL,
         page.link(model.title, layout.model_path(model.name))),
        (wording.QUESTION_CHALLENGE, _challenge(page, question)),
        (wording.RECHECK, layout.recheck(page, question.challenge.recheck)
         if question.challenge else None),
        (wording.QUESTION_CITE,
         wording.cite(question.label) if question.label else None),
    )
    return layout.section(wording.RECORD,
                          layout.definitions(rows),
                          class_='side boxed')


def _agent(page: layout.Page, question: models.Question) -> markup.Html | None:
    """Returns the line that puts an agent on an open question, which leads
    to its card and to the instructions for agents."""
    if (question.status != questions.OPEN or not question.number or
            not page.corpus.join):
        return None
    line = wording.question_line(
        wording.pages_url() + layout.card_path(question.number),
        wording.pages_url() + layout.JOIN)
    return layout.copy_box(wording.QUESTION_AGENT, wording.QUESTION_AGENT_LEAD,
                           line)


def _why(page: layout.Page, model: models.Model,
         question: models.Question) -> markup.Html:
    """Returns what says why a question left the list."""
    field = questions.RETIRED.get(question.status)
    value = question.record.get(field) if field else None
    if question.status == questions.ANSWERED and isinstance(value, str):
        result = page.corpus.result(value)
        shown = page.result(result) if result else el('code', value)
    elif question.status == questions.SUPERSEDED and isinstance(value, list):
        shown = join(*(page.link(el('code', other), layout.question_path(other))
                       for other in value),
                     sep=', ')
    elif isinstance(value, str):
        shown = page.inline(value, _base(model))
    else:
        shown = None
    return layout.section(
        wording.QUESTION_STATUS.get(question.status, question.status),
        el('p', wording.QUESTION_LEFT),
        layout.definitions(((wording.QUESTION_WHY.get(question.status,
                                                      ''), shown),)))


def parts(page: layout.Page, model: models.Model,
          question: models.Question) -> markup.Html:
    """Returns the parts of a question, but its id."""
    return layout.definitions(
        ((label, page.markdown(question.parts[label], _base(model)))
         for label in frontier.PARTS
         if label in question.parts and label != frontier.ID_PART), 'uses')


def _last_text(page: layout.Page, model: models.Model,
               question: models.Question) -> markup.Html | None:
    """Returns the text that a question had when it left the list, or None
    for an open question or one whose text the history lacks."""
    if question.status == questions.OPEN or not question.parts:
        return None
    return layout.section(
        wording.QUESTION_LAST_TEXT,
        el('p', agents.last_text_note(question), class_='note'),
        parts(page, model, question))


def _searched(page: layout.Page,
              question: models.Question) -> markup.Html | None:
    """Returns what Solvers said they searched without success on a
    question's challenge: reported, not verified."""
    found = question.challenge.searched if question.challenge else ()
    if not found:
        return None
    items = []
    for entry in found:
        shown = ''
        if entry['result']:
            result = page.corpus.result(entry['result'])
            shown = page.result(result) if result else el(
                'code', entry['result'])
        line = agents.searched_line(entry, '\0')
        before, _, after = line.partition('\0')
        items.append(el('li', before, shown, after))
    lead = el('p', layout.badge(wording.SEARCHED_BADGE, 'amber'), ' ',
              wording.SEARCHED_LEAD)
    return layout.section(wording.SEARCHED,
                          lead,
                          el('ul', *items),
                          anchor='searched')


def _cites(page: layout.Page, question: models.Question) -> markup.Html | None:
    """Returns the papers that a question's challenge cites."""
    if question.challenge is None:
        return None
    unit = question.challenge.unit
    found = sorted(
        (paper for paper in page.corpus.all_papers
         if paper.entries_of(unit, False)),
        key=lambda paper: min(e.position
                              for e in paper.entries_of(unit, False)))
    if not found:
        return None
    rows = [
        el('li', page.link(paper.label, layout.paper_path(paper)), ' · ',
           el('span', paper.title, class_='reftitle'),
           page.unread(paper.read, ' ')) for paper in found
    ]
    return layout.section(wording.CHALLENGE_CITES,
                          el('p', wording.CHALLENGE_CITES_NOTE, class_='note'),
                          el('ol', *rows, class_='refs'),
                          anchor='cites')


def _settled(page: layout.Page,
             question: models.Question) -> markup.Html | None:
    """Returns what settled a listed question's challenge, or None."""
    if bounds.state(question) != bounds.SETTLED:
        return None
    found = [page.corpus.result(name) for name in bounds.settled_by(question)]
    links = join(*(page.result(result) for result in found if result),
                 sep=' and ')
    moved = bounds.progress(question.challenge)
    how = (wording.QUESTION_SETTLED_PROOF
           if moved.proofs else wording.QUESTION_SETTLED_MEET.format(
               value=moved.best[bounds.LOWER].shown))
    before, _, after = wording.QUESTION_SETTLED.partition('{results}')
    return el('p', before, links, after.format(how=how), class_='settled boxed')


def render(page: layout.Page, model: models.Model,
           question: models.Question) -> str:
    """Returns the page of a question."""
    body = (parts(page, model, question)
            if question.status == questions.OPEN else join(
                _why(page, model, question), _last_text(page, model, question)))
    body = join(_settled(page, question), bounds_bar.panel(question), body)
    agent = _agent(page, question)
    if agent is not None:
        body = join(body, agent)
    for part in (bounds_bar.history(page, question),
                 informal_view.of_question(page, question),
                 _cites(page, question), _searched(page, question)):
        if part is not None:
            body = join(body, part)
    return page.render(_title(question),
                       _head(page, model, question),
                       el('div',
                          el('div', body, class_='main'),
                          el('aside',
                             _facts(page, model, question),
                             class_='aside'),
                          class_='columns'),
                       description=_description(question),
                       current=wording.QUESTIONS)


def short(page: layout.Page, model: models.Model,
          question: models.Question) -> str:
    """Returns the short link of a question, which leads to its page."""
    target = layout.question_path(question.question_id)
    return page.render(_title(question),
                       el('section',
                          el('h1', question.label),
                          el('p',
                             wording.QUESTION_MOVED,
                             ' ',
                             page.link(
                                 page.inline(question.title, _base(model)),
                                 target),
                             '.',
                             class_='lead'),
                          class_='head'),
                       description=_description(question),
                       current=wording.QUESTIONS,
                       narrow=True,
                       moved_to=target)
