"""The chain from a model's questions to its results.

The lists of the site show the questions by where they stand and the claims
by their grade, and a solution is a number beside its question. The chain
shows what happened to each question of one model: under a question come
the results on it, oldest first, which are the solutions of its challenge
and the claim that answered it. The claims on no listed question follow.
Every result has one line of the same form: what it did, how it was checked
(its trust level, once its checks passed), how it was judged (its grade, or
that it has none) and when.

A proof in natural language is not in the chain: no machine checked it, so
it is counted with no claim and no solution, and the page of its question
lists it apart (``informal_view``).
"""

import collections
from collections.abc import Iterable
from collections.abc import Sequence
import dataclasses

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import chain_wording
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import results
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording


@dataclasses.dataclass(frozen=True)
class Link:
    """A result on a question.

    Attributes:
        result: The result.
        did: What a solution did to its question: the bound that it moved,
            or how it settled the conjecture. None for the claim that
            answered the question, which has its title.
    """
    result: results.Result
    did: str | None = None


def answers(page: layout.Page) -> dict[str, list[models.Question]]:
    """Returns the questions that each result answered, as the registers
    record them, by the result's id."""
    found = collections.defaultdict(list)
    for model in page.corpus.models:
        for question in model.retired:
            answered = question.record.get('answered_by')
            if isinstance(answered, str):
                found[answered].append(question)
    return found


def contained(page: layout.Page,
              result: results.Result,
              the_paper: papers.Paper | None = None) -> list[list[object]]:
    """Returns each paper that contains a claim, at least in part, with the
    place: the parts of one phrase for each paper.

    Args:
        page: The page.
        result: The claim.
        the_paper: A paper that the line has just named, which the phrase
            then calls "the paper".
    """
    places = collections.defaultdict(list)
    for relation in page.corpus.relations_from(result.result_id):
        if relation.label == wording.CONTAINS:
            places[relation.paper].append(', '.join(
                filter(None, (relation.value, relation.place))))
    return [[
        wording.THE_PAPER if paper is the_paper else page.paper(paper),
        wording.CLAIM_CONTAINED, '; '.join(filter(None, where))
    ] for paper, where in places.items()]


def _checked(result: results.Result) -> markup.Html:
    """Returns the badge of how a result was checked: its trust level once
    the checks of that level passed, and before that, that it is not
    verified yet. A stale result says so beside its level."""
    if not result.is_proved:
        return layout.badge(wording.NOT_VERIFIED, 'amber')
    level = result.record.trust_level
    found = layout.badge(trust.short(level) or level, trust.colour(level))
    if result.stale:
        return markup.join(found, ' ', layout.badge(wording.STALE, 'amber'))
    return found


def _judged(result: results.Result) -> markup.Html:
    """Returns the badge of how a result was judged: the grade of a claim,
    or that a solution has none."""
    if result.solution:
        return layout.badge(chain_wording.NOT_GRADED)
    return layout.grade_badge(result)


def head(page: layout.Page,
         result: results.Result,
         title: str | None = None) -> markup.Html:
    """Returns a result in one row: what it did, how it was checked, how it
    was judged and when.

    Args:
        page: The page.
        result: The result.
        title: What it did to its question, in place of its title
            (``Link``).
    """
    return el('div',
              page.link(title or result.title,
                        layout.result_path(result.result_id),
                        class_='title'),
              el('span',
                 _checked(result),
                 ' ',
                 _judged(result),
                 ' ',
                 layout.time(result.date),
                 class_='aside'),
              class_='row')


def line(page: layout.Page,
         result: results.Result,
         did: str | None = None) -> markup.Html:
    """Returns a result in one line of the chain: its row (``head``) and,
    under a claim, the papers that already have a part of it."""
    found = [markup.join(*phrase) for phrase in contained(page, result)
            ] if result.is_claim else []
    return markup.join(
        head(page, result, did),
        el('p', markup.join(*found, sep=' · '), class_='note')
        if found else None)


def on_question(page: layout.Page, question: models.Question) -> list[Link]:
    """Returns the results on a question: the solutions of its challenge as
    its history has them, then the claim that answered it."""
    found = []
    if question.challenge is not None:
        for result_id, did in bounds.moves(question.challenge).items():
            result = page.corpus.result(result_id)
            if result is not None:
                found.append(Link(result, did))
    answered = page.corpus.result(question.record.get('answered_by') or '')
    if answered is not None and all(
            link.result is not answered for link in found):
        found.append(Link(answered))
    return found


def unlisted(page: layout.Page, model: models.Model) -> list[results.Result]:
    """Returns the claims on a model that answered no listed question, the
    best grade first."""
    answered = answers(page)
    grades = (*ledger.GRADES, None)
    found = [
        result for result in page.corpus.results
        if result.record.domain == model.name and result.is_claim and
        result.result_id not in answered
    ]
    return sorted(found,
                  key=lambda result: grades.index(result.grade if result.grade
                                                  in ledger.GRADES else None))


def _kinds(found: Sequence[results.Result]) -> str:
    """Returns how many of some results are claims and how many solutions."""
    solved = sum(1 for result in found if result.solution)
    return ' and '.join(
        text.count(number, kind)
        for number, kind in ((len(found) - solved, 'claim'), (solved,
                                                              'solution'))
        if number)


def counted(shown: Iterable[results.Result], words: str, none: str) -> str:
    """Returns how many of the results that a list shows count, by kind:
    those whose checks passed (``results.Result.is_proved``). What is not
    verified yet is said after them, and counted with none.

    Args:
        shown: The claims and the solutions of the list.
        words: The sentence, with ``{results}`` and ``{kinds}``.
        none: The sentence where none counts.
    """
    shown = list(shown)
    proved = [result for result in shown if result.is_proved]
    waiting = [result for result in shown if not result.is_proved]
    said = [
        words.format(results=text.count(len(proved), 'result'),
                     kinds=_kinds(proved)) if proved else none
    ]
    if waiting:
        said.append(chain_wording.WAITING.format(kinds=_kinds(waiting)))
    return ' '.join(said)


def listed_order(model: models.Model) -> list[models.Question]:
    """Returns a model's questions as the lists show them: the open ones in
    the order of the survey, which ranks them, then those that left the
    list, by number."""
    return list(model.questions) + sorted(model.retired,
                                          key=lambda q:
                                          (q.number or 10**9, q.anchor))


def _with_results(page: layout.Page, question: models.Question,
                  title: markup.Html) -> markup.Html:
    """Returns the title of a question with, under it, how many solutions
    it has and the claim that answered it, each a link."""
    found = [
        bound.result_id
        for bound in (question.challenge.history if question.challenge else ())
        if bound.result_id
    ]
    solved = len(found)
    if solved and question.question_id:
        title = markup.join(
            title, el('br'),
            page.link(text.count(solved, 'solution'),
                      layout.question_path(question.question_id) + '#bounds',
                      class_='qsolutions'))
    # One of those solutions that answered it is counted there already.
    answered = page.corpus.result(question.record.get('answered_by') or '')
    if answered is not None and answered.result_id not in found:
        title = markup.join(
            title, el('br'),
            el('span',
               wording.ANSWERED_BY,
               page.result(answered),
               class_='qsolutions'))
    return title


def question_row(page: layout.Page,
                 model: models.Model,
                 question: models.Question,
                 links: Sequence[Link] | None = None) -> markup.Html:
    """Returns a question in one row of a list: its number, its title, its
    bounds and where it stands.

    Args:
        page: The page.
        model: The question's model.
        question: The question.
        links: The results on it (``on_question``), which the row then
            shows under the question, one line each. None for the number of
            its solutions and the claim that answered it, each a link.
    """
    title = page.inline(question.title, models.path(model.name, frontier.NAME))
    if question.question_id:
        title = page.link(title, layout.question_path(question.question_id))
    if links is None:
        title = _with_results(page, question, title)
    return el(
        'li',
        el('span', question.label or '', class_='qnum'),
        el('span', title, class_='qtitle'),
        el('span',
           *(() if bounds_bar.left_unsettled(question) else
             (bounds_bar.mini(question),
              el('span', bounds_bar.short(question), class_='qtext'))),
           class_='qbounds'),
        el('span', bounds_bar.state_badge(question), class_='qstate'),
        el('ul',
           *(el('li', line(page, link.result, link.did)) for link in links),
           class_='qresults') if links else None,
        id=question.anchor,
        data_tags=' '.join(bounds.tags(question)))


def section(page: layout.Page, model: models.Model) -> markup.Html | None:
    """Returns the chain of a model, the section of its page, or None if it
    has no question and no claim."""
    questions = listed_order(model)
    claims = unlisted(page, model)
    if not questions and not claims:
        return None
    links = {
        question.anchor: on_question(page, question) for question in questions
    }
    shown = {
        link.result.result_id: link.result for found in links.values()
        for link in found
    }
    shown.update((result.result_id, result) for result in claims)
    content = [
        el('p', bounds_bar.standing(page, [model]), ' ',
           layout.badge(wording.NOT_REVIEWED, 'amber')) if questions else None,
        el(
            'p',
            counted(shown.values(), chain_wording.RESULTS,
                    chain_wording.NO_RESULTS)),
        el('p', chain_wording.NOTE, class_='note'),
    ]
    if questions:
        content.append(
            el('ol',
               *(question_row(page, model, question, links[question.anchor])
                 for question in questions),
               class_='qlist'))
    if claims:
        content += [
            el('h3', f'{chain_wording.UNLISTED}: {len(claims)}', id='unlisted'),
            el('p', chain_wording.UNLISTED_NOTE, class_='note'),
            el('ul',
               *(el('li', line(page, result)) for result in claims),
               class_='rows'),
        ]
    return layout.section(chain_wording.TITLE, *content, anchor='questions')
