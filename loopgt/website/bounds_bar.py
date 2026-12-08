"""The picture of a challenge's bounds, and their history as a table.

The picture is a number line: the published bounds as a grey band, the best
bounds now as a green one inside it, each end with its value. A published
bound that cannot be read (``bounds.parse``) is an open end at the edge of the
line; with neither, only a line of text says what moved. Its coordinates are
percentages of its width, so that it fits any column without scaling its
text.
"""

import collections
from collections.abc import Callable
from collections.abc import Sequence
import re
from urllib import parse as urlparse

from loopgt.website import bounds
from loopgt.website import figure_wording
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import text
from loopgt.website import wording

# The share of the width left free at each end of the line, in percent.
_MARGIN = 7.0
# Where a value's words start or end rather than stand centred, in percent.
_EDGE = 16.0
_HEIGHT = 96
_URL = re.compile(r'https?://[^\s;,]+')


def _interval(found: dict[str, bounds.Value]) -> str:
    lower = found.get(bounds.LOWER)
    upper = found.get(bounds.UPPER)
    return (f'[{lower.shown if lower else "?"}, '
            f'{upper.shown if upper else "?"}]')


def summary(moved: bounds.Progress,
            unmoved: str = figure_wording.BOUNDS_UNMOVED) -> markup.Html | None:
    """Returns one line on the bounds: published, now, and how far the gap
    closed, or ``unmoved`` if no solution moved them; None if no value can
    be read."""
    if not moved.published and not moved.moved:
        return None
    parts = [
        el('span', figure_wording.BOUNDS_PUBLISHED,
           el('strong', _interval(moved.published)))
    ]
    if moved.meet:
        parts.append(
            el('span',
               figure_wording.BOUNDS_MEET,
               el('strong', moved.best[bounds.LOWER].shown),
               class_='now'))
    elif moved.moved:
        parts.append(
            el('span',
               figure_wording.BOUNDS_BEST,
               el('strong', _interval(moved.best)),
               class_='now'))
        before, after = moved.gap(moved.published), moved.gap(moved.best)
        if before and after is not None and before > 0:
            parts.append(
                el(
                    'span',
                    figure_wording.BOUNDS_NARROWER.format(
                        share=100 * (1 - after / before))))
    else:
        parts.append(el('span', unmoved))
    return el('p', join(*parts, sep=' · '), class_='bounds-line')


def _place(number: float, low: float, span: float) -> float:
    return _MARGIN + (100 - 2 * _MARGIN) * (number - low) / span


def _anchor(x: float) -> str:
    if x < _EDGE:
        return 'start'
    if x > 100 - _EDGE:
        return 'end'
    return 'middle'


def _label(x: float, y: int, words: object, class_: str) -> markup.Html:
    return el('text',
              words,
              x=f'{x:.2f}%',
              y=y,
              text_anchor=_anchor(x),
              class_=class_)


def _words(value: bounds.Value, more: str = '') -> markup.Html:
    """Returns a value with its decimals and what else it says, which a
    narrow screen leaves out (``site.css``)."""
    near = value.approximate
    return join(value.shown,
                el('tspan', f' ≈ {near}', class_='more') if near else None,
                el('tspan', more, class_='more') if more else None)


def _scale(moved: bounds.Progress) -> Callable[[str, dict], float]:
    """Returns where each side of some bounds stands on the line, in
    percent of its width. A side whose value is not known is an open end
    at the edge of the line, and the values leave room for it."""
    numbers = [
        value.number
        for value in (*moved.published.values(), *moved.best.values())
    ]
    low, high = min(numbers), max(numbers)
    room = (high - low) or max(abs(high), 1.0) / 2
    if bounds.LOWER not in moved.published:
        low -= room
    if bounds.UPPER not in moved.published:
        high += room
    span = (high - low) or 1.0
    edges = {bounds.LOWER: 0.0, bounds.UPPER: 100.0}

    def x(side: str, found: dict[str, bounds.Value]) -> float:
        value = found.get(side)
        return edges[side] if value is None else _place(value.number, low, span)

    return x


def picture(moved: bounds.Progress, mine: str = '') -> markup.Html | None:
    """Returns the number line of a challenge's bounds, or None if no
    published bound can be read. A side that cannot be read is an open end.

    Args:
        moved: The bounds.
        mine: The result whose page shows the line, whose bound it marks.
    """
    published, best = moved.published, moved.best
    if not published:
        return None
    x = _scale(moved)
    left, right = x(bounds.LOWER, published), x(bounds.UPPER, published)
    shapes = [
        el('line', x1='0%', x2='100%', y1=44, y2=44, class_='track'),
        el('rect',
           x=f'{left:.2f}%',
           width=f'{right - left:.2f}%',
           y=34,
           height=20,
           rx=3,
           class_='published'),
    ]
    for side in (bounds.LOWER, bounds.UPPER):
        at = x(side, published)
        if side not in published:
            shapes.append(_label(at, 20, figure_wording.BOUNDS_UNKNOWN, 'old'))
            continue
        shapes.append(
            el('line',
               x1=f'{at:.2f}%',
               x2=f'{at:.2f}%',
               y1=28,
               y2=60,
               class_='tick'))
        shapes.append(_label(at, 20, published[side].shown, 'old'))
    if moved.meet:
        at = x(bounds.LOWER, best)
        shapes.append(el('circle', cx=f'{at:.2f}%', cy=44, r=7, class_='meet'))
        shapes.append(
            _label(at, 84, _words(best[bounds.LOWER],
                                  figure_wording.BOUNDS_MET), 'new'))
    else:
        left, right = x(bounds.LOWER, best), x(bounds.UPPER, best)
        shapes.append(
            el('rect',
               x=f'{left:.2f}%',
               width=f'{right - left:.2f}%',
               y=37,
               height=14,
               rx=2,
               class_='best'))
        for side in (bounds.LOWER, bounds.UPPER):
            if side not in best or best[side] == published.get(side):
                continue
            at = x(side, best)
            shapes.append(
                el('line',
                   x1=f'{at:.2f}%',
                   x2=f'{at:.2f}%',
                   y1=30,
                   y2=62,
                   class_='tick-new'))
            this = mine and moved.best_from.get(side) == mine
            shapes.append(
                _label(
                    at, 84,
                    _words(best[side],
                           figure_wording.BOUNDS_THIS if this else ''), 'new'))
    return el('svg',
              *shapes,
              width='100%',
              height=_HEIGHT,
              role='img',
              aria_label=figure_wording.BOUNDS_PICTURE.format(
                  published=_interval(published), best=_interval(best)),
              class_='bounds-bar')


def short(question: models.Question) -> str:
    """Returns a question's bounds in a few characters, for the list:
    published, then now if a solution moved them."""
    challenge = question.challenge
    if challenge is None:
        return ''
    moved = bounds.progress(challenge)
    if moved.proofs:
        return (figure_wording.CONJECTURE_REFUTED if moved.proofs[-1].side
                == 'refutation' else figure_wording.CONJECTURE_PROVED)
    if challenge.kind != 'bound':
        return figure_wording.CONJECTURE
    if not moved.published and not moved.moved:
        return ''
    if moved.meet:
        return (f'{_interval(moved.published)} → '
                f'{moved.best[bounds.LOWER].shown}')
    if moved.moved:
        return f'{_interval(moved.published)} → {_interval(moved.best)}'
    return _interval(moved.published)


def mini(question: models.Question) -> markup.Html | None:
    """Returns a small number line of a question's bounds, without words,
    or None where ``picture`` draws none."""
    if question.challenge is None:
        return None
    moved = bounds.progress(question.challenge)
    published, best = moved.published, moved.best
    if not published:
        return None
    x = _scale(moved)

    def band(found: dict[str, bounds.Value]) -> dict[str, str]:
        left, right = x(bounds.LOWER, found), x(bounds.UPPER, found)
        return {'x': f'{left:.2f}%', 'width': f'{right - left:.2f}%'}

    shapes = [
        el('rect', **band(published), y=3, height=10, rx=2, class_='published')
    ]
    if moved.meet:
        shapes.append(
            el('circle',
               cx=f'{x(bounds.LOWER, best):.2f}%',
               cy=8,
               r=4.5,
               class_='meet'))
    elif moved.moved:
        shapes.append(
            el('rect', **band(best), y=5, height=6, rx=1, class_='best'))
    return el('svg',
              *shapes,
              width='100%',
              height=16,
              aria_hidden='true',
              focusable='false',
              class_='bounds-bar mini')


def panel(question: models.Question,
          title: str | None = figure_wording.BOUNDS_NOW,
          mine: str = '') -> markup.Html | None:
    """Returns the bounds of a question's challenge, as a line of text and,
    where it can, a picture; None if it has no bound challenge. A question
    that left the list unsettled shows them as they were then."""
    challenge = question.challenge
    if challenge is None or challenge.kind != 'bound':
        return None
    moved = bounds.progress(challenge)
    unmoved = figure_wording.BOUNDS_UNMOVED
    if left_unsettled(question):
        unmoved = figure_wording.BOUNDS_UNMOVED_LEFT
        title = title and figure_wording.BOUNDS_LEFT
    line = summary(moved, unmoved)
    if line is None:
        return None
    figure = picture(moved, mine)
    keys = None
    if figure is not None:
        keys = el('ul',
                  el('li', el('i', class_='swatch published'),
                     figure_wording.BOUNDS_KEY_PUBLISHED),
                  el('li', el('i', class_='swatch best'),
                     figure_wording.BOUNDS_KEY_BEST),
                  class_='keys')
    return el('section',
              el('h2', title) if title else None,
              line,
              figure,
              keys,
              class_='bounds boxed')


def question_of(page: layout.Page, result_id: str) -> models.Question | None:
    """Returns the question whose challenge a result solves, or None."""
    for model in page.corpus.models:
        for question in model.questions + model.retired:
            challenge = question.challenge
            if challenge and any(bound.result_id == result_id
                                 for bound in challenge.history):
                return question
    return None


def _link_text(url: str) -> str:
    found = urlparse.urlsplit(url)
    if found.netloc.endswith('doi.org'):
        return 'doi:' + found.path.lstrip('/')
    return found.netloc


def linked(words: str) -> markup.Html:
    """Returns text with each web address in it as a short link."""
    parts = []
    start = 0
    for found in _URL.finditer(words):
        url = found.group(0).rstrip('.)')
        parts.append(words[start:found.start()])
        parts.append(el('a', _link_text(url), href=url))
        start = found.start() + len(url)
    parts.append(words[start:])
    return join(*parts)


def history(page: layout.Page, question: models.Question) -> markup.Html | None:
    """Returns the history of the bounds of a question's challenge as a
    table: the baselines, then each verified solution, oldest first."""
    challenge = question.challenge
    if challenge is None or not challenge.history:
        return None
    moved = bounds.progress(challenge)
    rows = []
    for bound in challenge.history:
        if not bound.result_id:
            value = moved.published.get(bound.side)
            rows.append(
                el(
                    'tr',
                    el('th',
                       wording.BOUND_PUBLISHED.format(side=bound.side),
                       scope='row'),
                    el('td', value.shown if value else '–', class_='value'),
                    el('td', linked(bound.citation), class_='cite')))
            continue
        result = page.corpus.result(bound.result_id)
        shown = (page.link(bound.result_id, layout.result_path(bound.result_id))
                 if result else el('code', bound.result_id))
        who = '; '.join(
            filter(None, (
                wording.BOUND_ASSUMING.format(
                    assuming=bound.assuming).lstrip(', ')
                if bound.assuming else '',
                wording.BOUND_TRUST.format(trust_level=bound.trust_level),
                wording.BOUND_ADDED.format(
                    author=bound.author) if bound.author else '',
                ', '.join(filter(None, (bound.agent, bound.model))),
            )))
        value = bounds.parse(bound.value)
        day = bound.day or wording.BOUND_UNKNOWN
        rows.append(
            el(
                'tr', el('th', f'{day}, {bound.side}', scope='row'),
                el('td',
                   value.shown if value else bound.value or '–',
                   class_='value'),
                el('td', shown, el('br'), el('span', who, class_='cite'))))
    return layout.section(wording.QUESTION_BOUNDS,
                          el('p', wording.CARD_BOUNDS_LEAD, class_='note'),
                          layout.table(wording.BOUNDS_COLUMNS, rows),
                          anchor='bounds')


def left_unsettled(question: models.Question) -> bool:
    """Whether a question left the list without a solution that settled
    it: its bounds are then those it left with, not a gap still open."""
    return (bounds.state(question) == bounds.RETIRED and
            not bounds.settled_by(question))


def standing(page: layout.Page, found: Sequence[models.Model]) -> str:
    """Returns where the questions of some models stand, in the words that
    every count of them uses. The parts add up: of those the surveys listed,
    the open ones, by the state that each one's badge shows in the list, and
    those that left the list, by why; then how many verified solutions there
    are. For example: "9 listed: 6 open (4 with bounds moved, 2 with no
    solution yet), 3 answered · 8 solutions".

    Args:
        page: The page.
        found: The models.
    """
    still = [question for model in found for question in model.questions]
    left = [question for model in found for question in model.retired]
    parts = []
    if still:
        states = collections.Counter(
            bounds.state(question) for question in still)
        parts.append(
            wording.COUNT_OPEN.format(count=len(still),
                                      states=', '.join(
                                          words.format(count=states[name])
                                          for name, words in _OPEN_STATES
                                          if states[name])))
    why = collections.Counter(question.status for question in left)
    parts += [
        f'{why[status]} {_status_words(status)}'
        for status in sorted(why, key=_status_order)
    ]
    shown = wording.COUNT_LISTED.format(count=len(still) + len(left))
    if parts:
        shown += ': ' + ', '.join(parts)
    names = {model.name for model in found}
    solved = sum(
        result.solution and result.is_proved and result.record.domain in names
        for result in page.corpus.results)
    if solved:
        shown += f' · {text.count(solved, "solution")}'
    return shown


# The states of an open question, in the order the list's filters show them,
# each with the words that count it.
_OPEN_STATES = ((bounds.SETTLED, wording.COUNT_SETTLED),
                (bounds.MOVED, wording.COUNT_MOVED), (bounds.UNSOLVED,
                                                      wording.COUNT_UNSOLVED))


def _status_order(status: str) -> int:
    order = list(wording.QUESTION_STATUS)
    return order.index(status) if status in order else len(order)


def _status_words(status: str) -> str:
    return wording.QUESTION_STATUS.get(status, status).lower()


def state_badge(question: models.Question) -> markup.Html:
    """Returns the badges of where a question stands: its group, open or
    left the list, then its state in it; for one that left the list, why
    it left."""
    found = bounds.state(question)
    group = bounds.RETIRED if found == bounds.RETIRED else bounds.OPEN
    words, colour = wording.QUESTION_STATES[found]
    if found == bounds.RETIRED:
        words = wording.QUESTION_STATUS.get(question.status, question.status)
        colour = 'grey'
    return join(layout.badge(*wording.QUESTION_STATES[group]),
                layout.badge(words, colour),
                sep=' ')
