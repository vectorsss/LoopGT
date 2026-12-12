"""Who does what: the stages of a paper in columns, and in rows who does
the work of each, drawn as by hand. It stands on the page about the method,
below the loop (``loop_figure``).

The top row is the steps: the executor runs a task as steps from a menu that
code gives, and the fixed order or an Orchestrator picks each one; its two
boxes run across the columns. Below it, agents propose, machines verify and
people judge. Solid arrows carry the work on; dashed ones are a person's
check, which raises a review level to human, a person's merge of a paper, or
the texts a person fetches. After the seal comes the write-up, a paper about
sealed results; the last column comes later: the recheck against the
fetched texts, and the correction of prose that they contradict. The words
stand in ``figure_wording``; this module only places them.
"""

from loopgt.website import figure_wording
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import sketch

_LABEL = 92  # The width of the column of the rows' names.
_COLUMN, _GAP = 150, 16
_LEFT = _LABEL + 10
_COLUMNS = 9
# Room right of the last column for the way of the fetched texts.
_RIGHT = 22
_WIDTH = _LEFT + _COLUMNS * _COLUMN + (_COLUMNS - 1) * _GAP + _RIGHT
_BOX = 78  # The height of a box.
_TOP = 40  # Above it: the outer loop and its words.
_STAGES = 34  # The height of the row of the stages' names.
_SEED = 11
_STEPS, _AGENTS, _MACHINES, _PEOPLE = 'steps', 'agent', 'machine', 'people'
# Each row: its kind and its height. The agents' row has two boxes above
# each other in some columns; the row of the steps has two wide boxes.
_ROWS = ((_STEPS, _BOX + 20), (_AGENTS, 26 + 2 * _BOX + 3 * 14),
         (_MACHINES, _BOX + 28), (_PEOPLE, _BOX + 28))
# Each box: its row, its column, and in the agents' row whether it is the
# lower one.
_BOXES = {
    'modeler': (_AGENTS, 0, 0),
    'setup_reviewer': (_AGENTS, 0, 1),
    'setup_sealed': (_MACHINES, 0, 0),
    'freeze': (_PEOPLE, 0, 0),
    'prover': (_AGENTS, 1, 0),
    'audit': (_MACHINES, 1, 0),
    'survey': (_AGENTS, 2, 0),
    'survey_reviewer': (_AGENTS, 2, 1),
    'challenge': (_AGENTS, 3, 0),
    'challenge_reviewer': (_AGENTS, 3, 1),
    'challenge_sealed': (_MACHINES, 3, 0),
    'challenge_review': (_PEOPLE, 3, 0),
    'claim': (_AGENTS, 4, 0),
    'solver': (_AGENTS, 4, 1),
    'solution_audit': (_MACHINES, 4, 0),
    'review': (_AGENTS, 5, 0),
    'sealed': (_MACHINES, 6, 0),
    'judge': (_PEOPLE, 6, 0),
    'writer': (_AGENTS, 7, 0),
    'verifier': (_AGENTS, 7, 1),
    'built': (_MACHINES, 7, 0),
    'merge': (_PEOPLE, 7, 0),
    'recheck': (_AGENTS, 8, 0),
    'correct': (_AGENTS, 8, 1),
    'fetch': (_PEOPLE, 8, 0),
}
# The boxes of the steps: their kind of box, and the first and the last
# column that each spans.
_STEP_BOXES = {
    'executor': (_MACHINES, 0, 3),
    'orchestrator': (_AGENTS, 4, 8),
}
# The work, from box to box; then what a person does: the checks, and the
# texts fetched for a recheck, whose way goes round the correction.
_FLOW = (('modeler', 'setup_reviewer'), ('setup_reviewer', 'setup_sealed'),
         ('setup_sealed', 'prover'), ('prover', 'audit'), ('audit', 'survey'),
         ('survey', 'survey_reviewer'), ('survey_reviewer', 'challenge'),
         ('challenge', 'challenge_reviewer'), ('challenge_reviewer',
                                               'challenge_sealed'),
         ('challenge_sealed', 'claim'), ('challenge_sealed',
                                         'solver'), ('claim', 'review'),
         ('review', 'sealed'), ('solver', 'solution_audit'), ('solution_audit',
                                                              'sealed'),
         ('sealed', 'writer'), ('writer', 'verifier'), ('verifier', 'built'),
         ('sealed', 'recheck'), ('recheck', 'correct'))
_CHECKS = (('freeze', 'setup_sealed'), ('challenge_review', 'challenge_sealed'),
           ('fetch', 'recheck'), ('judge', 'sealed'), ('merge', 'built'))


def _rows() -> dict[str, tuple[float, float]]:
    """Returns the top and the height of each row."""
    found = {}
    top = _TOP + _STAGES
    for kind, height in _ROWS:
        found[kind] = (top, height)
        top += height + 8
    return found


_ROW_PLACES = _rows()
_HEIGHT = max(top + height for top, height in _ROW_PLACES.values()) + 4


def _column(column: int) -> float:
    return _LEFT + column * (_COLUMN + _GAP)


def _box(name: str) -> tuple[float, float]:
    """Returns the upper left corner of a box."""
    row, column, lower = _BOXES[name]
    top, height = _ROW_PLACES[row]
    if row == _AGENTS:
        return _column(column), top + 34 + lower * (_BOX + 14)
    return _column(column), top + (height - _BOX) / 2


def _side(name: str, side: str) -> sketch.Point:
    x, y = _box(name)
    return {
        'top': (x + _COLUMN / 2, y),
        'bottom': (x + _COLUMN / 2, y + _BOX),
        'left': (x, y + _BOX / 2),
        'right': (x + _COLUMN, y + _BOX / 2),
    }[side]


def _route(start: str, end: str) -> list[sketch.Point]:
    """Returns the way from one box to another: straight down or up in one
    column, otherwise out to the right, along the gap and in from the
    left; the fetched texts go up the right edge to the recheck, and the
    seal reaches the recheck past the write-up, between its rows."""
    if (start, end) == ('sealed', 'recheck'):
        # Up from the seal, right between the agents' row and the
        # machines' one, and up the gap after the write-up.
        out, into = _side(start, 'top'), _side(end, 'left')
        top, height = _ROW_PLACES[_AGENTS]
        between = top + height + 4
        gap = into[0] - _GAP / 2
        return [out, (out[0], between), (gap, between), (gap, into[1]), into]
    if (start, end) == ('fetch', 'recheck'):
        # Up the right edge, past the correction below the recheck.
        out, into = _side(start, 'right'), _side(end, 'right')
        edge = out[0] + _RIGHT / 2
        return [out, (edge, out[1]), (edge, into[1]), into]
    (sx, sy), (ex, ey) = _box(start), _box(end)
    if abs(sx - ex) < 1:
        if ey > sy:
            return [_side(start, 'bottom'), _side(end, 'top')]
        return [_side(start, 'top'), _side(end, 'bottom')]
    out, into = _side(start, 'right'), _side(end, 'left')
    if abs(out[1] - into[1]) < 1:
        return [out, into]
    middle = out[0] + _GAP / 2
    return [out, (middle, out[1]), (middle, into[1]), into]


def _text(x: float,
          y: float,
          words: str,
          class_: str,
          anchor: str = 'start') -> markup.Html:
    return el('text',
              words,
              x=sketch.number(x),
              y=sketch.number(y),
              text_anchor=anchor,
              class_=class_)


def _path(d: str, class_: str) -> markup.Html:
    return el('path', d=d, class_=class_)


def _bands(pen: sketch.Pen) -> list[markup.Html]:
    """Returns a band for each row, with its name, and the names of the
    stages above them."""
    found = []
    for (kind, (top, height)), (name, does) in zip(_ROW_PLACES.items(),
                                                   figure_wording.ROLES_LANES):
        found += [
            el('rect',
               x='2',
               y=sketch.number(top),
               width=str(_WIDTH - 4),
               height=sketch.number(height),
               rx='12',
               class_='band'),
            _path(
                pen.rectangle(2,
                              top,
                              _WIDTH - 4,
                              height,
                              12,
                              passes=1,
                              jitter=0.8,
                              overshoot=(0.01, 0.03)), 'band-edge'),
            _text(16, top + height / 2 - 2, name, f'lane lane-{kind}'),
            _text(16, top + height / 2 + 18, does, 'lane-does'),
        ]
    for column, stage in enumerate(figure_wording.ROLES_STAGES):
        x, y = _column(column) + 12, _TOP + 15
        found += [
            el('circle', cx=str(x), cy=str(y), r='11', class_='number-fill'),
            _path(pen.ellipse((x, y), 11, 11, points=12, passes=1, jitter=0.4),
                  'number'),
            _text(x, y + 5, str(column + 1), 'number-text', 'middle'),
            _text(_column(column) + 30, y + 5, stage, 'stage'),
        ]
    return found


def _loops(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the rounds of review, above the claim and its review, and the
    loop from the seal back to the survey, above the stages."""
    claim_x, claim_y = _box('claim')
    start = _box('review')[0] + _COLUMN * 0.35
    end = claim_x + _COLUMN * 0.65
    found = [
        _path(pen.through(_curve(start, end, claim_y, claim_y - 26)),
              'arrow dashed'),
        _path(pen.head((end, claim_y - 1), (0, 1)), 'arrow'),
        _text((start + end) / 2, claim_y - 24, figure_wording.ROLES_ROUNDS,
              'arrow-words', 'middle'),
    ]
    start = _column(6) + _COLUMN / 2
    end = _column(2) + _COLUMN / 2
    found += [
        _path(pen.through(_curve(start, end, _TOP + 2, 6), step=40),
              'arrow dashed'),
        _path(pen.head((end, _TOP + 2), (0, 1)), 'arrow'),
        el('rect',
           x=sketch.number((start + end) / 2 - 190),
           y='2',
           width='380',
           height='20',
           class_='words-ground'),
        _text((start + end) / 2, 17, figure_wording.ROLES_NEXT, 'arrow-words',
              'middle'),
    ]
    return found


def _curve(start: float, end: float, y: float,
           top: float) -> list[sketch.Point]:
    """Returns points along an arch from (start, y) to (end, y) that rises
    to top."""
    found = []
    for i in range(11):
        t = i / 10
        u = 1 - t
        found.append(
            (u**3 * start + 3 * u * u * t * start + 3 * u * t * t * end +
             t**3 * end, (u**3 + t**3) * y + 3 * u * t * top))
    return found


def _arrows(pen: sketch.Pen) -> list[markup.Html]:
    found = []
    for pairs, class_ in ((_FLOW, 'arrow'), (_CHECKS, 'arrow check dashed')):
        for start, end in pairs:
            way = _route(start, end)
            (x1, y1), (x2, y2) = way[-2], way[-1]
            found += [
                _path(pen.through(way, jitter=0.7), class_),
                _path(pen.head((x2, y2), (x2 - x1, y2 - y1)),
                      class_.replace(' dashed', '')),
            ]
    return found


def _boxes(pen: sketch.Pen) -> list[markup.Html]:
    found = []
    for name, (row, _, _) in _BOXES.items():
        x, y = _box(name)
        title, lines = figure_wording.ROLES_BOXES[name]
        found += [
            el('rect',
               x=sketch.number(x),
               y=sketch.number(y),
               width=str(_COLUMN),
               height=str(_BOX),
               rx='10',
               class_=f'box-fill box-fill-{row}'),
            _path(pen.rectangle(x, y, _COLUMN, _BOX, 10, jitter=0.7),
                  f'box box-{row}'),
            _text(x + 11, y + 22, title, f'box-title box-title-{row}'),
        ]
        found += [
            _text(x + 11, y + 41 + i * 15, line, 'box-line')
            for i, line in enumerate(lines)
        ]
    return found


def _steps(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the two wide boxes of the steps: the executor and the one
    that picks each step."""
    top, height = _ROW_PLACES[_STEPS]
    found = []
    for name, (kind, first, last) in _STEP_BOXES.items():
        x = _column(first)
        width = _column(last) + _COLUMN - x
        y = top + (height - _BOX) / 2
        title, lines = figure_wording.ROLES_STEPS[name]
        found += [
            el('rect',
               x=sketch.number(x),
               y=sketch.number(y),
               width=sketch.number(width),
               height=str(_BOX),
               rx='10',
               class_=f'box-fill box-fill-{kind}'),
            _path(pen.rectangle(x, y, width, _BOX, 10, jitter=0.7),
                  f'box box-{kind}'),
            _text(x + 11, y + 22, title, f'box-title box-title-{kind}'),
        ]
        found += [
            _text(x + 11, y + 41 + i * 15, line, 'box-line')
            for i, line in enumerate(lines)
        ]
    return found


def svg() -> markup.Html:
    """Returns who does what as one picture."""
    pen = sketch.Pen(_SEED)
    drawn = (_bands(pen) + _loops(pen) + _arrows(pen) + _boxes(pen) +
             _steps(pen))
    return el('svg',
              el('title', figure_wording.ROLES, id='roles-title'),
              el('desc',
                 figure_wording.ROLES_DESCRIPTION,
                 id='roles-description'),
              *drawn,
              viewBox=f'0 0 {_WIDTH} {sketch.number(_HEIGHT)}',
              role='img',
              aria_labelledby='roles-title roles-description',
              class_='sketch roles')


def picture() -> markup.Html:
    """Returns who does what, with a note on its arrows."""
    return el('figure',
              el('div', svg(), class_='scroll-figure'),
              el('p', figure_wording.ROLES_NOTE, class_='note'),
              class_='figure')
