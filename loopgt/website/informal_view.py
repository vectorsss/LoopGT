"""Informal results, as the site shows them.

An informal result is a proof in natural language of what a challenge asks
(``loopgt.records.informal``; ``docs/review_modes.md``, "Informal
results"). Agents check it and Lean does not, so the site keeps it apart
from what a machine checked:

*   its badge is amber, and its page says under its heading what it is and
    what has become of it: a solution that Lean checked may have proved it
    since, or contradicted it;
*   wherever it is named, a mark beside its link says that it is in natural
    language (``layout.Page.result``), and in a list it has the badge of
    its state, not of a grade (``layout.result_badge``);
*   the lists of claims and the counts of the overview leave it out, and
    the list of results has a section of its own for it;
*   the picture of a question's bounds shows solutions only, and the
    question's page lists the informal results in a section below it.
"""

from collections.abc import Sequence

from loopgt.records import informal
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import results
from loopgt.website import trust
from loopgt.website import wording


def all_of(page: layout.Page) -> list[results.Result]:
    """Returns the informal results that were not rejected, the newest
    first."""
    return [r for r in page.corpus.results if r.informal is not None]


def badge(result: results.Result) -> markup.Html | None:
    """Returns the badge of an informal result's state, if the state has
    one of its own."""
    found = trust.state_badge(result.state)
    return layout.badge(*found) if found else None


def _named(page: layout.Page, names: Sequence[str]) -> markup.Html:
    """Returns links to results, or their ids where the site has no page."""
    found = []
    for name in names:
        result = page.corpus.result(name)
        found.append(page.result(result) if result else el('code', name))
    return join(*found, sep=' and ')


def banner(page: layout.Page, result: results.Result) -> markup.Html | None:
    """Returns what an informal result's page says under its heading: that
    Lean did not check the proof, and what has become of it."""
    if result.informal is None or result.state is None:
        return None
    before, _, after = trust.STATE_NOTES[result.state.name].partition('{by}')
    colour = 'red' if result.state.name == informal.CONTRADICTED else 'amber'
    return el('p',
              before,
              _named(page, result.state.by) if after else None,
              after,
              class_=f'informal {colour}')


def question_of(page: layout.Page,
                result: results.Result) -> models.Question | None:
    """Returns the question whose challenge an informal result is about."""
    proved = result.informal
    for model in page.corpus.models:
        if proved is None or model.name != proved.domain:
            continue
        for question in model.questions + model.retired:
            if question.question_id == proved.question:
                return question
    return None


def statement(page: layout.Page, result: results.Result) -> list[markup.Html]:
    """Returns what the section "Statement" of an informal result's page
    adds to its claim: its question, and the Lean proposition that the
    proof in natural language is of."""
    proved = result.informal
    if proved is None:
        return []
    found = []
    question = question_of(page, result)
    if question is not None:
        found.append(
            el('p',
               trust.QUESTION,
               page.link(
                   join(f'{question.label} · ' if question.label else None,
                        page.inline(question.title)),
                   layout.question_path(question.question_id)),
               class_='note'))
    found.append(
        el(
            'pre',
            el(
                'code',
                informal.expression(proved.domain, proved.question, proved.side,
                                    proved.value))))
    lean_file = (question.challenge.lean_file
                 if question is not None and question.challenge else None)
    found.append(
        el('p',
           trust.PROPOSITION_NOTE,
           ' ',
           el('a',
              trust.CHALLENGE_FILE,
              href=wording.file_url(page.corpus.head.hash, lean_file))
           if lean_file else None,
           class_='note'))
    return found


def rows(page: layout.Page,
         result: results.Result) -> list[tuple[object, object]]:
    """Returns the rows that an informal result adds to the facts of its
    page: who checked the proof, and its state with what makes it so."""
    if result.informal is None:
        return []
    state = result.state
    said = None
    if state is not None:
        said = join(state.name, ': ' if state.by else None,
                    _named(page, state.by) if state.by else None)
    return [(trust.CHECKED_BY, informal.checked_by(result.record) or
             trust.NOBODY), (trust.STATE, said)]


def others(page: layout.Page,
           result: results.Result) -> tuple[str, list[results.Result]]:
    """Returns the heading and the results that the page of an informal
    result lists beside it: the solutions and the other informal results of
    its question."""
    proved = result.informal
    question = question_of(page, result)
    solved = {
        bound.result_id for bound in
        (question.challenge.history if question and question.challenge else ())
    }
    found = [
        other for other in page.corpus.results if other is not result and
        (other.result_id in solved or (other.informal is not None and other.
                                       informal.challenge == proved.challenge))
    ]
    label = (question.label if question and question.label else proved.question)
    return trust.OTHERS.format(question=label), found


def _rows(page: layout.Page, found: Sequence[results.Result]) -> markup.Html:
    """Returns informal results as rows: what each proves, its state and its
    date."""
    items = []
    for result in found:
        items.append(
            el(
                'li',
                el('div',
                   page.link(result.title,
                             layout.result_path(result.result_id),
                             class_='title'),
                   el('span',
                      layout.result_badge(result),
                      ' ',
                      layout.time(result.date),
                      class_='aside'),
                   class_='row'),
                el('p',
                   trust.side(result.informal),
                   ' · ',
                   trust.CHECKED_BY.lower(),
                   ' ', (informal.checked_by(result.record) or
                         trust.NOBODY).lower(),
                   class_='note')))
    return el('ul', *items, class_='rows')


def of_question(page: layout.Page,
                question: models.Question) -> markup.Html | None:
    """Returns the section of a question's page that lists the informal
    results of its challenge, rejected ones included; None if it has none."""
    if question.challenge is None:
        return None
    found = [
        r for r in page.corpus.results + page.corpus.rejected
        if r.informal is not None and
        r.informal.challenge == question.challenge.unit
    ]
    if not found:
        return None
    return layout.section(f'{trust.SECTION}: {len(found)}',
                          el('p', trust.SECTION_NOTE, class_='note'),
                          _rows(page, found),
                          anchor='informal')


def counts(page: layout.Page) -> str | None:
    """Returns how the agents' checks did on the informal results: how many
    their reviews approved, and how many of those a solution has since
    proved in Lean or contradicted. None if there is no informal result."""
    found = all_of(page)
    if not found:
        return None
    states = [
        r.state.name
        for r in found
        if r.state and r.state.name != informal.UNCHECKED
    ]
    return trust.COUNTS.format(approved=len(states),
                               proved=states.count(informal.PROVED),
                               contradicted=states.count(informal.CONTRADICTED))


def in_list(page: layout.Page) -> markup.Html | None:
    """Returns the section of the list of results that holds the informal
    results; None if there is none."""
    found = all_of(page)
    if not found:
        return None
    return layout.section(f'{trust.SECTION}: {len(found)}',
                          el('p', trust.LIST_NOTE, class_='note'),
                          el('p', counts(page), class_='note'),
                          _rows(page, found),
                          anchor='informal')


def in_overview(page: layout.Page) -> markup.Html | None:
    """Returns the line of the overview about the informal results; None if
    there is none."""
    found = all_of(page)
    if not found:
        return None
    return el('p',
              page.link(f'{trust.SECTION}: {len(found)}',
                        f'{layout.RESULTS}#informal'),
              '. ',
              counts(page),
              class_='note informal-counts')
