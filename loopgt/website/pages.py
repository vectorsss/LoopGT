"""The overview, the lists, the open questions, the timeline and the method."""

import collections
from collections.abc import Sequence

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.website import history
from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import question_page
from loopgt.website import relations
from loopgt.website import roles_figure
from loopgt.website import results
from loopgt.website import text
from loopgt.website import wording

_CARDS = 6
_LATEST = 6
# The events that the overview shows.
_HEADLINES = frozenset({history.SEALED, history.REPRODUCED, history.SURVEYED})


def tags(page: layout.Page, paper: papers.Paper) -> list[str]:
    """Returns the tags of a paper, by which the list is filtered."""
    labels = {r.label for r in page.corpus.relations_of(paper)}
    found = []
    if page.corpus.models_of(paper):
        found.append('source')
    if wording.BOUND_ADVANCED in labels:
        found.append('advanced')
    if labels & {wording.QUESTION_ANSWERED, wording.QUESTION_ANSWERED_PART}:
        found.append('answered')
    if wording.CONTAINS in labels:
        found.append('contains')
    return found


def facts(page: layout.Page, paper: papers.Paper) -> list[tuple[str, str, str]]:
    """Returns what a card says about a paper.

    Args:
        page: The page.
        paper: The paper.

    Returns:
        Each fact as its colour, its badge and its text.
    """
    found = []
    for model in page.corpus.models_of(paper):
        if model.calibration:
            found.append(('green', wording.REPRODUCED,
                          wording.statements(model.proved,
                                             len(model.calibration))))
    starting = page.corpus.starting_from(paper)
    if starting:
        numbers = collections.Counter(
            r.grade if r.grade in ledger.GRADES else None for r in starting)
        found.append(
            ('blue', wording.NEW_RESULTS_BADGE, wording.grades(numbers)))
    seen = set()
    for relation in page.corpus.relations_of(paper):
        fact = _fact(page, relation)
        if fact is not None and fact not in seen:
            seen.add(fact)
            found.append(fact)
    for model in page.corpus.models_of(paper):
        if model.findings:
            found.append(('grey', wording.FINDINGS_BADGE,
                          wording.findings_about(model.findings)))
    return found


def _fact(page: layout.Page,
          relation: relations.Relation) -> tuple[str, str, str] | None:
    """Returns what a relation says on a card, if it is shown there."""
    label = relation.label
    if label == wording.BOUND_ADVANCED:
        return 'blue', label, relation.value
    if label in (wording.QUESTION_ANSWERED, wording.QUESTION_ANSWERED_PART):
        return 'blue', label, relation.place or ''
    if label == wording.CONTAINS:
        result = page.corpus.result(relation.result_id)
        return 'grey', label, wording.contained(result.title, result.grade)
    # The source of a model is cited for much; its card has enough to say.
    if (label in (wording.CONSTRUCTION, wording.QUESTION_CITED) and
            not page.corpus.models_of(relation.paper)):
        return 'grey', label, relation.place or ''
    return None


def card(page: layout.Page, paper: papers.Paper) -> markup.Html:
    """Returns the card of a paper."""
    byline = ' · '.join(filter(None, (', '.join(paper.names), paper.venue)))
    rows = [
        el('li', layout.badge(name, colour), ' ', words)
        for colour, name, words in facts(page, paper)
    ]
    unread = page.unread(paper.read)
    if unread:
        rows.append(el('li', unread))
    return el('article',
              el('p', byline, class_='byline'),
              page.link(paper.title, layout.paper_path(paper), class_='title'),
              el('ul', *rows, class_='plain') if rows else None,
              class_='card',
              data_tags=' '.join(tags(page, paper)))


def by_weight(page: layout.Page) -> list[papers.Paper]:
    """Returns the papers, those with the weightiest relations first."""
    order = [name for name, _ in wording.FILTERS]

    def weight(paper: papers.Paper) -> tuple:
        own = tags(page, paper)
        return ([name not in own for name in order], -(paper.year or 0),
                paper.slug)

    return sorted(page.corpus.all_papers, key=weight)


def _filters(page: layout.Page, target: str | None) -> markup.Html:
    """Returns the filters of the papers, as links or as buttons."""
    counts = collections.Counter(
        name for paper in page.corpus.all_papers for name in tags(page, paper))
    items = [('', wording.FILTER_ALL, len(page.corpus.all_papers))]
    items += [(name, words, counts[name]) for name, words in wording.FILTERS]
    found = []
    for name, words, number in items:
        content = f'{words} {number}'
        if target is not None:
            address = page.url(target) + (f'?show={name}' if name else '')
            found.append(el('a', content, href=address, class_='pill'))
        else:
            found.append(
                el('button',
                   content,
                   type='button',
                   aria_pressed='false' if name else 'true',
                   data_show=name,
                   class_='pill'))
    return el('div', *found, class_='pills', data_filters=target is None)


def _reproduced(page: layout.Page) -> int:
    """Returns how many published statements are reproduced in Lean. A
    model without a source reproduces nothing that was published."""
    corpus = page.corpus
    return sum(
        m.proved for m in corpus.models if corpus.source_of(m.name) is not None)


def _listed(page: layout.Page) -> int:
    """Returns how many open questions the surveys list."""
    return sum(len(m.questions) for m in page.corpus.models)


def _proved(page: layout.Page) -> list[results.Result]:
    """Returns the results that are proved."""
    return [r for r in page.corpus.results if r.is_proved]


def loop(page: layout.Page, counts: bool = True) -> markup.Html:
    """Returns the picture of the loop. With ``counts``, a line below it says
    how many statements are reproduced, questions listed and results proved,
    each a link to its list; the overview shows them in its numbers."""
    line = None
    if counts:
        found = zip((_reproduced(page), _listed(page), len(_proved(page))),
                    wording.LOOP_COUNTS,
                    (layout.MODELS, layout.QUESTIONS, layout.RESULTS))
        line = el('figcaption',
                  markup.join(*(page.link(f'{number} {names[number != 1]}',
                                          target)
                                for number, names, target in found),
                              sep=' · '),
                  class_='loop-counts')
    return loop_figure.picture(line)


def _counts(page: layout.Page) -> markup.Html:
    corpus = page.corpus
    proved = _proved(page)
    numbers = collections.Counter(r.grade for r in proved)
    split = ', '.join(f'{numbers[grade]} {wording.grade(grade).lower()}'
                      for grade in (ledger.INCREMENTAL, ledger.KNOWN,
                                    ledger.SUBSTANTIVE))
    statements = _reproduced(page)
    questions = _listed(page)
    boxes = [
        (len(corpus.all_papers), wording.PAPERS_ON_RECORD, ''),
        (statements, wording.REPRODUCED_STATEMENTS, ''),
        (len(proved), wording.RESULTS_PROVED, f': {split}'),
        (questions, wording.QUESTIONS_LISTED, ''),
        (len(corpus.human_units), (wording.HUMAN_REVIEWED,) * 2, ''),
    ]
    return el('section',
              *(el('div',
                   el('strong', number),
                   el('span', names[number != 1] + more),
                   class_='number') for number, names, more in boxes),
              aria_label=wording.COUNTS,
              class_='numbers')


def _result_rows(page: layout.Page,
                 found: Sequence[results.Result]) -> markup.Html:
    return el('ul',
              *(el('li', page.result_head(result)) for result in found),
              class_='rows')


def event_parts(page: layout.Page, event: history.Event) -> wording.Parts:
    """Returns an event as text and the things it names."""
    result = page.corpus.result(event.unit)
    if result is None:
        return _model_event(page, event)
    if event.kind == history.PROPOSED:
        return wording.result_event(wording.EVENT_PROPOSED, result)
    if event.kind == history.REVISED:
        return wording.result_event(wording.EVENT_REVISED, result)
    if event.kind == history.REVIEWED:
        return wording.result_reviewed(result, event.number, event.verdict,
                                       event.grade)
    source = page.corpus.source_of(result.record.domain)
    parts = wording.result_sealed(source, result, result.grade, result.rounds)
    for relation in page.corpus.relations_from(result.result_id):
        if relation.label == wording.BOUND_ADVANCED:
            parts += wording.bound_advanced(relation.paper, relation.value)
    return parts


def _model_event(page: layout.Page, event: history.Event) -> wording.Parts:
    model = page.corpus.model(event.unit)
    source = page.corpus.source_of(event.unit) or model
    if event.kind == history.REPRODUCED:
        return wording.model_reproduced(source, event.number, event.total)
    if event.kind == history.SURVEYED:
        return wording.model_surveyed(model, event.number)
    if event.kind == history.FINDINGS:
        return wording.model_findings(source, event.number)
    return wording.model_sealed(model)


def event_text(page: layout.Page, event: history.Event) -> str:
    """Returns an event as plain text."""
    return ''.join(layout.called(part) for part in event_parts(page, event))


def event_target(page: layout.Page, event: history.Event) -> str:
    """Returns the page that an event leads to."""
    if page.corpus.result(event.unit) is not None:
        return layout.result_path(event.unit)
    if event.kind == history.SURVEYED:
        return f'{layout.QUESTIONS}#{event.unit}'
    return layout.model_path(event.unit)


def _event_rows(page: layout.Page, found: Sequence[history.Event],
                minutes: bool) -> markup.Html:
    return el('ol',
              *(el('li', layout.time(event.at, minutes),
                   el('span', page.refer(event_parts(page, event))))
                for event in found),
              class_='events')


def _headlines(page: layout.Page) -> list[history.Event]:
    """Returns the events of the overview, each model's last survey only."""
    found = []
    surveyed = set()
    for event in page.corpus.events:
        if event.kind not in _HEADLINES or event.unit in surveyed and (
                event.kind == history.SURVEYED):
            continue
        if event.kind == history.SURVEYED:
            surveyed.add(event.unit)
        found.append(event)
    return found[:_LATEST]


def overview(page: layout.Page) -> str:
    """Returns the overview."""
    corpus = page.corpus
    cards = [card(page, paper) for paper in by_weight(page)[:_CARDS]]
    return page.render(
        wording.OVERVIEW,
        el('section',
           el('h1', wording.HEADLINE),
           el('p', wording.LEAD, class_='lead'),
           class_='head'),
        loop(page, counts=False),
        el('p', page.link(wording.LOOP_MORE, layout.METHOD), class_='more'),
        _counts(page),
        layout.section(
            wording.PAPERS, el('p', wording.NOT_A_DATABASE, class_='note'),
            _filters(page, layout.PAPERS), el('div', *cards, class_='cards'),
            el(
                'p',
                page.link(wording.all_papers(len(corpus.all_papers)),
                          layout.PAPERS))),
        el('div',
           layout.section(
               wording.LATEST_RESULTS,
               _result_rows(page, corpus.results[:_LATEST]),
               el('p', wording.GRADES_NOTE, class_='note'),
               el('p', page.link(wording.ALL_RESULTS, layout.RESULTS))),
           layout.section(
               wording.TIMELINE, _event_rows(page, _headlines(page), False),
               el('p', page.link(wording.FULL_TIMELINE, layout.TIMELINE))),
           class_='halves'),
        current=wording.OVERVIEW)


def paper_list(page: layout.Page) -> str:
    """Returns the list of papers, which is also the page of the search."""
    number = text.count(len(page.corpus.all_papers), 'paper')
    cards = [card(page, paper) for paper in by_weight(page)]
    listed = el('div',
                el('h1', wording.PAPERS),
                el('p',
                   wording.PAPERS_LISTED.format(papers=number),
                   class_='note'),
                el('noscript', el('p', wording.SEARCH_NEEDS_SCRIPT)),
                _filters(page, None),
                el('div', *cards, class_='cards'),
                id='listed')
    found = el('div',
               '',
               id='found',
               hidden=True,
               aria_live='polite',
               data_index=page.url(layout.INDEX),
               data_note=wording.PAPERS_SEARCHED.format(papers=number),
               data_failed=wording.SEARCH_FAILED)
    return page.render(wording.PAPERS,
                       el('section', listed, found, class_='lists'),
                       el('p', wording.IN_BROWSER, class_='note'),
                       current=wording.PAPERS)


def result_list(page: layout.Page) -> str:
    """Returns the list of results."""
    order = (*ledger.GRADES, None)
    content = []
    for grade in order:
        found = [
            r for r in page.corpus.results
            if (r.grade if r.grade in ledger.GRADES else None) == grade
        ]
        if found:
            content.append(
                layout.section(f'{wording.grade(grade)}: {len(found)}',
                               _result_rows(page, found)))
    if page.corpus.rejected:
        content.append(
            layout.section(
                f'{wording.RESULTS_REJECTED}: {len(page.corpus.rejected)}',
                _result_rows(page, page.corpus.rejected)))
    return page.render(wording.RESULTS,
                       el('section',
                          el('h1', wording.RESULTS),
                          el('p', wording.RESULTS_NOTE, class_='note'),
                          class_='head'),
                       *content,
                       current=wording.RESULTS,
                       narrow=True)


def model_list(page: layout.Page) -> str:
    """Returns the list of models."""
    cards = []
    for model in page.corpus.models:
        number = sum(r.record.domain == model.name for r in page.corpus.results)
        rows = [
            el('li', layout.badge(wording.REPRODUCED, 'green'), ' ',
               wording.statements(model.proved, len(model.calibration))),
            el('li', layout.badge(wording.RESULTS, 'blue'), ' ',
               text.count(number, 'result')),
            el('li', layout.badge(wording.QUESTIONS), ' ',
               str(len(model.questions))),
            el(
                'li',
                layout.badge(
                    f'{wording.MODEL_REVIEW}: {wording.LEVELS[model.level]}',
                    layout.level_colour(model.level))),
        ]
        cards.append(
            el('article',
               el('p', layout.model_source(page, model), class_='byline'),
               page.link(model.title,
                         layout.model_path(model.name),
                         class_='title'),
               el('ul', *rows, class_='plain'),
               class_='card'))
    return page.render(wording.MODELS,
                       el('section',
                          el('h1', wording.MODELS),
                          el('p', wording.MODELS_NOTE, class_='note'),
                          class_='head'),
                       el('div', *cards, class_='cards'),
                       current=wording.MODELS)


def _question(page: layout.Page, model: models.Model,
              question: models.Question) -> markup.Html:
    base = models.path(model.name, frontier.NAME)
    title = page.inline(question.title, base)
    if question.question_id:
        title = page.link(title, layout.question_path(question.question_id))
    return el('article',
              el('h3', f'{question.label} · ' if question.label else None,
                 title),
              question_page.parts(page, model, question),
              id=question.anchor,
              class_='card')


def _left(page: layout.Page, model: models.Model) -> markup.Html | None:
    """Returns the questions of a model that left the list."""
    if not model.retired:
        return None
    base = models.path(model.name, frontier.NAME)
    rows = [
        el(
            'li', f'{question.label} ' if question.label else None,
            page.link(page.inline(question.title, base),
                      layout.question_path(question.question_id)), ': ',
            wording.QUESTION_STATUS.get(question.status, question.status))
        for question in model.retired
    ]
    return layout.section(f'{wording.QUESTIONS_LEFT}: {len(rows)}',
                          el('ul', *rows, class_='links'),
                          level=3)


def question_list(page: layout.Page) -> str:
    """Returns the open questions."""
    content = []
    for model in page.corpus.models:
        if not model.questions and not model.retired:
            continue
        source = page.corpus.source_of(model.name)
        content.append(
            layout.section(
                page.link(model.title, layout.model_path(model.name)),
                el('p',
                   wording.open_questions(len(model.questions)),
                   *((' · ', page.paper(source, source.title)) if source else
                     ()),
                   class_='byline'),
                page.markdown(model.about, models.path(model.name,
                                                       frontier.NAME)),
                *(_question(page, model, question)
                  for question in model.questions),
                _left(page, model),
                anchor=model.name))
    total = sum(len(model.questions) for model in page.corpus.models)
    return page.render(wording.QUESTIONS,
                       el('section',
                          el('h1', f'{wording.QUESTIONS}: {total}'),
                          el('p', wording.QUESTIONS_LEAD, class_='lead'),
                          class_='head'),
                       *content,
                       description=wording.QUESTIONS_LEAD,
                       current=wording.QUESTIONS,
                       narrow=True)


def timeline(page: layout.Page) -> str:
    """Returns the timeline."""
    return page.render(wording.TIMELINE,
                       el('section',
                          el('h1', wording.TIMELINE),
                          el('p', wording.TIMELINE_NOTE, class_='note'),
                          class_='head'),
                       _event_rows(page, page.corpus.events, True),
                       el('p', page.link(wording.FEED, layout.FEED)),
                       current=wording.TIMELINE,
                       narrow=True)


def for_agents(page: layout.Page, path: str) -> str:
    """Returns the page for a person who sends an agent: the line to copy
    into it, the files an agent reads, and the instructions for agents.

    Args:
        page: The page.
        path: The path of the instructions in the repository.
    """
    content = page.corpus.join
    title = wording.AGENTS_JOIN
    if content.startswith('# '):
        title, _, content = content[2:].partition('\n')
    files = el(
        'ul',
        el('li', page.link(el('code', layout.JOIN), layout.JOIN), ': ',
           wording.FOR_AGENTS_JOIN),
        el('li', page.link(el('code', layout.LLMS), layout.LLMS), ': ',
           wording.FOR_AGENTS_LLMS),
        el('li', page.link(el('code', layout.CATALOGUE), layout.CATALOGUE),
           ': ', wording.FOR_AGENTS_CATALOGUE))
    return page.render(
        wording.FOR_AGENTS,
        el('section',
           el('h1', wording.FOR_AGENTS),
           el('p', wording.FOR_AGENTS_LEAD, class_='lead'),
           class_='head'),
        layout.copy_box(wording.COPY_LINE, wording.FOR_AGENTS_ONE,
                        wording.join_line(wording.pages_url() + layout.JOIN)),
        layout.section(wording.FOR_AGENTS_FILES, files),
        layout.section(
            title.strip(), page.markdown(content, path, level=1, anchors=True),
            el('p', wording.FOR_AGENTS_NOTE.format(path=path), class_='note')),
        description=wording.FOR_AGENTS_LEAD,
        current=wording.FOR_AGENTS,
        narrow=True)


def method(page: layout.Page, path: str) -> str:
    """Returns the page about the method: its title and first paragraph,
    the pictures of the loop and of who does what, then the rest of its
    document.

    Args:
        page: The page.
        path: The path of its document in the repository.
    """
    content = page.corpus.method
    title = wording.METHOD
    if content.startswith('# '):
        title, _, content = content[2:].partition('\n')
    lead, _, rest = content.strip().partition('\n\n')
    if lead.startswith(('#', '*', '-', '|', '1.')):
        lead, rest = '', content
    return page.render(
        wording.METHOD,
        el('section',
           el('h1', title.strip()),
           el('p', page.inline(lead, path), class_='lead') if lead else None,
           class_='head'),
        loop(page),
        layout.section(wording.ROLES, roles_figure.picture()),
        el('div',
           page.markdown(rest, path, anchors=True),
           el('p', wording.METHOD_NOTE.format(path=path), class_='note'),
           class_='measure'),
        current=wording.METHOD)
