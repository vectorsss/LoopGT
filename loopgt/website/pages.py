"""The overview, the lists, the open questions, the timeline and the method."""

import collections
from collections.abc import Sequence

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import figure_wording
from loopgt.website import history
from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import roles_figure
from loopgt.website import results
from loopgt.website import text
from loopgt.website import wording
from loopgt.website import wordmark

_CARDS = 6
_LATEST = 6
# The events that the overview shows.
_HEADLINES = frozenset({history.SEALED, history.REPRODUCED, history.SURVEYED})


def facts(page: layout.Page, paper: papers.Paper) -> list[tuple[str, str, str]]:
    """Returns what a card says about a starting paper: what was
    reproduced, where its open questions stand, its claims and what they
    cite. How each claim relates to the paper is on the paper's page.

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
        if model.questions:
            found.append(
                ('blue', wording.OPEN_QUESTIONS_BADGE, _standing(page, model)))
    starting = page.corpus.starting_from(paper)
    if starting:
        numbers = collections.Counter(
            r.grade if r.grade in ledger.GRADES else None for r in starting)
        found.append(
            ('blue', wording.NEW_RESULTS_BADGE, wording.grades(numbers)))
    for model in page.corpus.models_of(paper):
        posed, cited = page.corpus.cited_around(model)
        if posed or cited:
            found.append(('grey', wording.LITERATURE_BADGE,
                          wording.cited_around(len(posed), len(cited))))
        if model.findings:
            found.append(('grey', wording.FINDINGS_BADGE,
                          wording.findings_about(model.findings)))
    return found


def _standing(page: layout.Page, model: models.Model) -> str:
    """Returns where the open questions of a model stand."""
    found = collections.Counter(bounds.state(q) for q in model.questions)
    solved = sum(r.solution and r.record.domain == model.name
                 for r in page.corpus.results)
    said = [
        f'{found[name]} {words}' for name, words in ((bounds.SETTLED,
                                                      'settled'),
                                                     (bounds.MOVED,
                                                      'with bounds moved'))
        if found[name]
    ]
    head = f'{len(model.questions)} listed'
    if said:
        head += ': ' + ', '.join(said)
    if solved:
        head += f', by {text.count(solved, "solution")}'
    return head


def card(page: layout.Page, paper: papers.Paper) -> markup.Html:
    """Returns the card of a paper."""
    byline = ' · '.join(filter(None, (', '.join(paper.names), paper.venue)))
    rows = [
        el('li', layout.badge(name, colour), ' ', words)
        for colour, name, words in facts(page, paper)
    ]
    if paper.read != sources.FULL:
        rows.append(el('li', wording.read(paper.read), class_='unread'))
    return el('article',
              el('p', byline, class_='byline'),
              page.link(paper.title, layout.paper_path(paper), class_='title'),
              el('ul', *rows, class_='plain') if rows else None,
              class_='card')


def by_weight(page: layout.Page) -> list[papers.Paper]:
    """Returns the papers: the starting papers first, then the others, the
    latest first."""

    def weight(paper: papers.Paper) -> tuple:
        return (not page.corpus.models_of(paper), -(paper.year or 0),
                paper.slug)

    return sorted(page.corpus.all_papers, key=weight)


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
                    figure_wording.LOOP_COUNTS,
                    (layout.MODELS, layout.QUESTIONS, layout.RESULTS))
        line = el('figcaption',
                  markup.join(*(page.link(f'{number} {names[number != 1]}',
                                          target)
                                for number, names, target in found),
                              sep=' · '),
                  class_='loop-counts')
    return loop_figure.picture(line)


def _moved(page: layout.Page) -> str:
    """Returns how many questions solutions settled, whether or not they
    have left the list since, and how many listed ones they moved, in
    words."""
    found = page.corpus.models
    settled = sum(
        bool(bounds.settled_by(question))
        for model in found
        for question in model.questions + model.retired)
    moved = sum(
        bounds.state(question) == bounds.MOVED
        for model in found
        for question in model.questions)
    said = []
    if settled:
        said.append(wording.COUNT_SETTLED.format(count=settled))
    if moved:
        said.append(wording.COUNT_MOVED.format(count=moved))
    return ', '.join(said)


def _counts(page: layout.Page) -> markup.Html:
    corpus = page.corpus
    proved = _proved(page)
    numbers = collections.Counter(r.grade for r in proved)
    split = [
        f'{numbers[grade]} {wording.grade(grade).lower()}'
        for grade in ledger.GRADES
        if numbers[grade]
    ]
    solutions = sum(r.solution and r.grade is None for r in proved)
    if solutions:
        split.append(text.count(solutions, 'solution'))
    units = len(corpus.models) + len(corpus.results)
    solved = sum(r.solution for r in proved)
    moved = _moved(page)
    claims = len(proved) - solved
    # Each box: what it shows, the count that chooses its words, its words
    # for one and for more, and a line under them.
    boxes = [
        (len(corpus.all_papers), len(corpus.all_papers),
         wording.PAPERS_ON_RECORD, ''),
        (_reproduced(page), _reproduced(page), wording.REPRODUCED_STATEMENTS,
         ''),
        (claims, claims, wording.CLAIMS_PROVED,
         ', '.join(split[:-1] if solutions else split)),
        (_listed(page), _listed(page), wording.QUESTIONS_LISTED,
         wording.SOLUTIONS_SINCE.format(solutions=text.count(
             solved, 'solution'),
                                        moved=moved) if solved else ''),
        (wording.OF_ALL.format(count=len(corpus.human_units), all=units), units,
         wording.HUMAN_REVIEWED, wording.NOTHING_ELSE_FINAL),
    ]
    return el('section',
              *(el('div',
                   el('strong', shown),
                   el('span', names[count != 1]),
                   el('span', more, class_='sub') if more else None,
                   class_='number') for shown, count, names, more in boxes),
              aria_label=wording.COUNTS,
              class_='numbers')


def _solved_rows(page: layout.Page,
                 found: Sequence[results.Result]) -> markup.Html:
    """Returns solutions, each with where its question stands now."""
    rows = []
    for result in found:
        question = bounds_bar.question_of(page, result.result_id)
        rows.append(
            el(
                'li',
                el('div',
                   page.link(result.title,
                             layout.result_path(result.result_id),
                             class_='title'),
                   el('span',
                      bounds_bar.state_badge(question) if question else None,
                      ' ',
                      layout.time(result.date),
                      class_='aside'),
                   class_='row')))
    return el('ul', *rows, class_='rows')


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


def _days(page: layout.Page, found: Sequence[history.Event]) -> markup.Html:
    """Returns events under the day they happened, each with its time."""
    days = []
    for event in found:
        if not days or days[-1][0] != event.at[:10]:
            days.append((event.at[:10], []))
        days[-1][1].append(event)
    return el('div',
              *(el('section',
                   el('h2', el('time', day, datetime=day)),
                   el('ol',
                      *(el(
                          'li',
                          el('time',
                             event.at[11:16],
                             datetime=event.at,
                             class_='date'),
                          el('span', page.refer(event_parts(page, event))))
                        for event in events),
                      class_='events'),
                   class_='day')
                for day, events in days),
              class_='days')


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
    cards = [
        card(page, paper) for paper in by_weight(page) if facts(page, paper)
    ][:_CARDS]
    solved = [r for r in corpus.results if r.solution][:_LATEST]
    return page.render(
        wording.TAGLINE,
        el('section',
           el('h1', wordmark.hero()),
           el('p', wording.SITE_DESCRIPTION, class_='lead'),
           class_='head hero'),
        loop(page, counts=False),
        el('p',
           page.link(figure_wording.LOOP_MORE, layout.METHOD),
           class_='more'),
        _counts(page),
        layout.section(
            wording.START,
            el('p',
               wording.START_LEAD,
               ' ',
               wording.NOT_A_DATABASE,
               class_='note'), el('div', *cards, class_='cards fill'),
            el(
                'p',
                page.link(wording.all_papers(len(corpus.all_papers)),
                          layout.PAPERS))),
        el('div',
           layout.section(
               wording.LATEST_CLAIMS,
               claim_rows(page, [r for r in corpus.results if not r.solution
                                ][:_LATEST]),
               el('p', page.link(wording.ALL_RESULTS, layout.RESULTS))),
           layout.section(
               wording.LATEST_SOLVED, _solved_rows(page, solved),
               el('p', page.link(wording.ALL_QUESTIONS, layout.QUESTIONS)))
           if solved else None,
           class_='halves'),
        el('p',
           wording.TIMELINE_POINTER,
           page.link(wording.TIMELINE, layout.TIMELINE),
           '.',
           class_='note'),
        current=wording.HOME)


def paper_list(page: layout.Page) -> str:
    """Returns the list of papers, which is also the page of the search.

    It shows the starting papers, those with a model. Every other paper is
    on the page of what cites it, and folded in the list of all papers on
    record.
    """
    corpus = page.corpus
    number = text.count(len(corpus.all_papers), 'paper')
    starting = [paper for paper in by_weight(page) if corpus.models_of(paper)]
    others = len(corpus.all_papers) - len(starting)
    listed = el('div',
                el('h1', wording.PAPERS),
                el('p', wording.papers_lead(len(starting)), class_='lead'),
                el('noscript', el('p', wording.SEARCH_NEEDS_SCRIPT)),
                el('div',
                   *(card(page, paper) for paper in starting),
                   class_='cards fill'),
                el('details',
                   el(
                       'summary',
                       wording.all_on_record(len(corpus.all_papers),
                                             len(starting), others)),
                   el('p', wording.PAPERS_LISTED, class_='note'),
                   el('ol',
                      *(_reference(page, paper)
                        for paper in sorted(corpus.all_papers,
                                            key=lambda paper: paper.slug)),
                      class_='refs'),
                   class_='refs'),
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


def _reference(page: layout.Page, paper: papers.Paper) -> markup.Html:
    """Returns a paper as a line of the list of all papers: why it is on
    record."""
    corpus = page.corpus
    if corpus.models_of(paper):
        why = [wording.STARTING_PAPER]
    else:
        questions = [
            page.link(question.label or question.anchor,
                      layout.question_path(question.question_id),
                      title=question.title)
            for _, question in corpus.questions_citing(paper)
        ]
        claims = corpus.citing(paper)
        why = []
        if questions:
            why += [wording.FOR_QUESTIONS, markup.join(*questions, sep=', ')]
        if claims:
            if why:
                why.append('; ')
            why.append(wording.by_claims(len(claims)))
    return el(
        'li', page.link(paper.label, layout.paper_path(paper)), ' · ',
        el('span', paper.title, class_='reftitle'),
        el('span', ' · ', wording.read(paper.read), class_='unread')
        if paper.read != sources.FULL else None,
        el('span', ' — ', *why, class_='why'))


def _answers(page: layout.Page) -> dict[str, list[models.Question]]:
    """Returns the questions that each result answered, as the registers
    record them, by the result's id."""
    found = collections.defaultdict(list)
    for model in page.corpus.models:
        for question in model.retired:
            answered = question.record.get('answered_by')
            if isinstance(answered, str):
                found[answered].append(question)
    return found


def claim_rows(page: layout.Page,
               found: Sequence[results.Result]) -> markup.Html:
    """Returns claims, each with the questions it answered."""
    answers = _answers(page)
    rows = []
    for result in found:
        answered = [
            page.link(
                markup.join(f'{question.label} · ' if question.label else None,
                            page.inline(question.title)),
                layout.question_path(question.question_id))
            for question in answers.get(result.result_id, ())
        ]
        rows.append(
            el('li', page.result_head(result),
               el('p', _origin(page, result, answered), class_='note')))
    return el('ul', *rows, class_='rows')


def _origin(page: layout.Page, result: results.Result,
            answered: Sequence[markup.Html]) -> markup.Html:
    """Returns where a claim comes from: the questions it answered, or
    else the model it is new on; then each paper that contains it, at least
    in part, with the place."""
    found = page.corpus.relations_from(result.result_id)
    model = next((r.paper for r in found if r.label == wording.MODEL_CITED),
                 None) or page.corpus.source_of(result.record.domain)
    if answered:
        parts = [wording.ANSWERED_QUESTION, markup.join(*answered, sep=', ')]
    else:
        parts = [
            wording.CLAIM_NEW,
            page.paper(model) if model else page.model(result.record.domain)
        ]
    places = collections.defaultdict(list)
    for relation in found:
        if relation.label == wording.CONTAINS:
            places[relation.paper].append(', '.join(
                filter(None, (relation.value, relation.place))))
    for paper, where in places.items():
        # The paper just named is not named again.
        named = (wording.THE_PAPER
                 if paper is model and not answered else page.paper(paper))
        parts += [
            ' · ', named, wording.CLAIM_CONTAINED,
            '; '.join(filter(None, where))
        ]
    return markup.join(*parts)


def result_list(page: layout.Page) -> str:
    """Returns the claims, the best grade first. The solutions of open
    questions are on the list of questions, beside their bounds; a line
    here leads there."""
    claims = [r for r in page.corpus.results if not r.solution]
    content = []
    for grade in (*ledger.GRADES, None):
        found = [
            r for r in claims
            if (r.grade if r.grade in ledger.GRADES else None) == grade
        ]
        if found:
            content.append(
                layout.section(f'{wording.grade(grade)}: {len(found)}',
                               claim_rows(page, found)))
    if page.corpus.rejected:
        content.append(
            layout.section(
                f'{wording.RESULTS_REJECTED}: {len(page.corpus.rejected)}',
                _result_rows(page, page.corpus.rejected)))
    solved = [r for r in page.corpus.results if r.solution]
    if solved:
        questions = {
            question.question_id
            for model in page.corpus.models
            for question in model.questions + model.retired
            if question.challenge and any(
                bound.result_id for bound in question.challenge.history)
        }
        content.append(
            layout.section(wording.SOLUTIONS,
                           el(
                               'p',
                               wording.SOLUTIONS_POINTER.format(
                                   solutions=text.count(len(solved),
                                                        'solution'),
                                   questions=text.count(len(questions),
                                                        'question')), ' ',
                               page.link(wording.SOLUTIONS_LINK,
                                         layout.QUESTIONS)),
                           el('p', wording.SOLUTIONS_NOTE, class_='note'),
                           class_='part boxed pointer'))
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


def question_row(page: layout.Page, model: models.Model,
                 question: models.Question) -> markup.Html:
    """Returns a question in one row of the list: its number, its title, its
    bounds and where it stands."""
    title = page.inline(question.title, models.path(model.name, frontier.NAME))
    if question.question_id:
        title = page.link(title, layout.question_path(question.question_id))
    solved = sum(
        bool(bound.result_id)
        for bound in (question.challenge.history if question.challenge else ()))
    if solved and question.question_id:
        title = markup.join(
            title, el('br'),
            page.link(text.count(solved, 'solution'),
                      layout.question_path(question.question_id) + '#bounds',
                      class_='qsolutions'))
    answered = page.corpus.result(question.record.get('answered_by') or '')
    if answered is not None:
        title = markup.join(
            title, el('br'),
            el('span',
               wording.ANSWERED_BY,
               page.result(answered),
               class_='qsolutions'))
    return el('li',
              el('span', question.label or '', class_='qnum'),
              el('span', title, class_='qtitle'),
              el('span',
                 bounds_bar.mini(question),
                 el('span', bounds_bar.short(question), class_='qtext'),
                 class_='qbounds'),
              el('span', bounds_bar.state_badge(question), class_='qstate'),
              id=question.anchor,
              data_tags=bounds.state(question))


def listed_order(model: models.Model) -> list[models.Question]:
    """Returns a model's questions as the lists show them: the open ones in
    the order of the survey, which ranks them, then those that left the
    list, by number."""
    return list(model.questions) + sorted(model.retired,
                                          key=lambda q:
                                          (q.number or 10**9, q.anchor))


def question_list(page: layout.Page) -> str:
    """Returns the questions: one row each, by model (``listed_order``),
    with filters by where they stand. Each question's page has the rest."""
    counts = collections.Counter()
    groups = []
    for model in page.corpus.models:
        found = listed_order(model)
        if not found:
            continue
        counts.update(bounds.state(question) for question in found)
        source = page.corpus.source_of(model.name)
        groups.append(
            el('section',
               el('h2', page.link(model.title, layout.model_path(model.name))),
               el('p',
                  wording.open_questions(len(model.questions)),
                  *((' · ', page.paper(source, source.title)) if source else
                    ()),
                  class_='byline'),
               el('ol',
                  *(question_row(page, model, question) for question in found),
                  class_='qlist'),
               id=model.name,
               class_='part',
               data_group=True))
    total = sum(counts.values())
    pills = [('', wording.FILTER_ALL, total)
            ] + [(name, wording.QUESTION_STATES[name][0], counts[name])
                 for name in bounds.STATES
                 if counts[name]]
    filters = el('div',
                 *(el('button',
                      f'{words} {number}',
                      type='button',
                      aria_pressed='false' if name else 'true',
                      data_show=name,
                      class_='pill') for name, words, number in pills),
                 class_='pills')
    keys = el('dl',
              *(el('div', el('dt', state_badge_words(name)),
                   el('dd', wording.QUESTION_STATE_NOTES[name]))
                for name in bounds.STATES
                if counts[name]),
              class_='states')
    listed = total - counts[bounds.RETIRED]
    return page.render(wording.QUESTIONS,
                       el('section',
                          el('h1', f'{wording.QUESTIONS}: {listed}'),
                          el('p', wording.QUESTIONS_LEAD, class_='lead'),
                          class_='head'),
                       el('div', filters, keys, *groups, data_filtered=True),
                       description=wording.QUESTIONS_LEAD,
                       current=wording.QUESTIONS,
                       narrow=True)


def state_badge_words(name: str) -> markup.Html:
    """Returns the badge of a state, for the key of the list."""
    words, colour = wording.QUESTION_STATES[name]
    return layout.badge(words, colour)


def timeline(page: layout.Page) -> str:
    """Returns the timeline."""
    return page.render(wording.TIMELINE,
                       el('section',
                          el('h1', wording.TIMELINE),
                          el('p', wording.TIMELINE_NOTE, class_='note'),
                          class_='head'),
                       _days(page, page.corpus.events),
                       el('p', page.link(wording.FEED, layout.FEED)),
                       current=wording.TIMELINE,
                       narrow=True)


def not_found(page: layout.Page) -> str:
    """Returns the page for an address that has none, with full addresses
    (``layout.Page.absolute``); search engines do not list it."""
    return page.render(wording.NOT_FOUND,
                       el('section',
                          el('h1', wording.NOT_FOUND),
                          el('p', wording.NOT_FOUND_LEAD, class_='lead'),
                          class_='head'),
                       el(
                           'ul',
                           *(el('li', page.link(name, target))
                             for name, target in wording.PAGES)),
                       narrow=True,
                       indexed=False)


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
        layout.section(figure_wording.ROLES, roles_figure.picture()),
        el('div',
           page.markdown(rest, path, anchors=True),
           el('p', wording.METHOD_NOTE.format(path=path), class_='note'),
           class_='measure'),
        current=wording.METHOD)
