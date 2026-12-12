"""The loop: the picture of the method at the top of the overview and of
the page about the method, drawn as by hand and animated.

Nine stations stand on a track, from the source, a paper or a question, to
the seal and the paper written about what is sealed. Dots, each a statement
or a claim, ride the track and wait at each station up to the seal; one goes
back from the review to the proof once. The agents' loop circles the proof
and the review; the survey's questions are reviewed and ranked by an agent
too. Below the track a solution goes from the proof to the seal past the
review, since the audit alone checks it. The people's loop goes from the
seal back to the model, and lower down the next survey starts from what is
sealed. Below the first stations, a note says who picks each step: a fixed
order or an Orchestrator, from a menu that code gives. Green badges mark
what a machine checks. The numbers of the records stand in a line below the
picture, which the page writes (``picture``).

The motion is SMIL and the colours are classes of the style sheet, so the
picture needs no script and no style of its own, as the content security
policy wants (``layout``). A reader who asks for less motion sees it still.
"""

import math

from loopgt.website import figure_wording
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import sketch

_WIDTH, _HEIGHT = 1140, 422
_TOP = 44  # The top of the picture: the people's loop is above it.
_TRACK = 178
_FIRST, _STEP = 62, 125  # Where the first station is, and the next ones.
_RADIUS = 30
# The stations, by their place on the track.
(_SOURCE, _MODEL, _REPRODUCE, _SURVEY, _CHALLENGE, _PROVE, _REVIEW, _SEALED,
 _WRITEUP) = range(9)
# How long a dot takes from the paper to the seal, in seconds, and which
# share of the way between two stations it waits.
_PERIOD = 16
_WAIT = 0.55
_SEED = 7


def _x(station: int) -> float:
    return _FIRST + station * _STEP


def _text(x: float, y: float, words: str, class_: str) -> markup.Html:
    return el('text',
              words,
              x=sketch.number(x),
              y=sketch.number(y),
              text_anchor='middle',
              class_=class_)


def _path(d: str, class_: str) -> markup.Html:
    return el('path', d=d, class_=class_)


def _track(pen: sketch.Pen) -> list[markup.Html]:
    """Returns two rails from the source to the write-up, and an arrow
    between each two stations."""
    first, last = _x(_SOURCE), _x(_WRITEUP)
    found = [
        _path(
            pen.line(
                (first, _TRACK - 8), (last, _TRACK - 8), bow=2.5) + pen.line(
                    (first, _TRACK + 8), (last, _TRACK + 8), bow=2.5), 'rail')
    ]
    for station in range(_WRITEUP):
        middle = _x(station) + _STEP / 2
        found.append(
            _path(
                pen.line((middle - 4, _TRACK - 5), (middle + 3, _TRACK),
                         passes=1,
                         bow=0.5) + pen.line((middle + 3, _TRACK),
                                             (middle - 4, _TRACK + 5),
                                             passes=1,
                                             bow=0.5), 'chevron'))
    return found


def _loops(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the agents' loop around the proof and the review, the words on
    the survey's review, the people's loop from the seal back to the model,
    the next survey's way back from the seal, with their words, and the note
    on the steps."""
    centre = (_x(_PROVE) + _x(_REVIEW)) / 2
    rx, ry = 114, 54
    found = [
        _path(
            pen.ellipse((centre, _TRACK),
                        rx,
                        ry,
                        points=30,
                        passes=1,
                        jitter=1.2,
                        overshoot=(0.02, 0.05)), 'loop loop-agent'),
        _path(
            pen.head((centre + 2, _TRACK - ry), (1, 0)) + pen.head(
                (centre - 2, _TRACK + ry), (-1, 0)), 'head-agent'),
        _text(centre, _TRACK - ry - 12, figure_wording.LOOP_AGENTS,
              'label label-agent'),
        _text(_x(_SURVEY), _TRACK - _RADIUS - 22, figure_wording.LOOP_SURVEY,
              'label label-agent'),
    ]
    found += _solutions(pen) + _next_survey(pen) + _steps(pen)
    top = 48
    start, end = _x(_SEALED), _x(_MODEL)
    arc = []
    for i in range(13):
        t = i / 12
        u = 1 - t
        arc.append((u**3 * start + 3 * u * u * t * start + 3 * u * t * t * end +
                    t**3 * end, u**3 * (_TRACK - _RADIUS - 8) +
                    3 * u * t * top + t**3 * (_TRACK - _RADIUS - 10)))
    middle = (start + end) / 2
    # The pill fits its words: about seven units a letter, and a margin.
    width = max(380, 7 * len(figure_wording.LOOP_PEOPLE) + 40)
    found += [
        _path(pen.through(arc, jitter=1, step=40), 'loop loop-people'),
        _path(pen.head((end, _TRACK - _RADIUS - 10), (0, 1)), 'head-people'),
        _path(
            pen.rectangle(middle - width / 2,
                          top + 12,
                          width,
                          30,
                          15,
                          passes=1,
                          jitter=0.5), 'pill-fill-people'),
        _path(
            pen.rectangle(middle - width / 2,
                          top + 12,
                          width,
                          30,
                          15,
                          jitter=0.7), 'pill-people'),
        _text(middle, top + 32, figure_wording.LOOP_PEOPLE,
              'label label-people'),
    ]
    return found


def _mark(pen: sketch.Pen, x: float, sealed: bool) -> list[markup.Html]:
    """Returns a green badge at the foot of a station: a lock for a seal,
    a check for a proof."""
    y = _TRACK + _RADIUS + 3
    if sealed:
        sign = (pen.rectangle(x - 5, y - 1, 10, 7, 1, passes=1, jitter=0.3) +
                f'M{x - 3} {y - 1}V{y - 3.5}A3 3 0 0 1 {x + 3} {y - 3.5}'
                f'V{y - 1}')
    else:
        sign = (pen.line(
            (x - 5, y), (x - 1.5, y + 4), passes=1, bow=0.3) + pen.line(
                (x - 1.5, y + 4), (x + 5.5, y - 5), passes=1, bow=0.6))
    return [
        el('circle', cx=str(x), cy=str(y), r='11', class_='mark-fill'),
        _path(pen.ellipse((x, y), 11, 11, points=14, passes=1, jitter=0.4),
              'mark-ring'),
        _path(sign, 'mark'),
    ]


def _below(start: float, end: float, high: float,
           low: float) -> list[tuple[float, float]]:
    """Returns the points of a bend below the words of the stations, from
    start to end, at the height high at its ends and low between."""
    arc = []
    for i in range(13):
        t = i / 12
        u = 1 - t
        arc.append((u**3 * start + 3 * u * u * t * start + 3 * u * t * t * end +
                    t**3 * end, u**3 * high + 3 * u * u * t * low +
                    3 * u * t * t * low + t**3 * high))
    return arc


def _solutions(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the way of a solution from the proof to the seal, past the
    review: the audit alone checks it."""
    start, end = _x(_PROVE), _x(_SEALED)
    high, low = _TRACK + 122, _TRACK + 146
    return [
        _path(pen.through(_below(start, end, high, low), jitter=1, step=40),
              'loop loop-agent'),
        _path(pen.head((end, high), (0, -1)), 'head-agent'),
        _text((start + end) / 2, low + 20, figure_wording.LOOP_SOLUTIONS,
              'label label-agent'),
    ]


def _steps(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the note on the steps, in a pill below the first stations:
    a fixed order or an Orchestrator picks each step from a menu."""
    first, second = figure_wording.LOOP_STEPS
    left, right = _x(_SOURCE) - 30, _x(_REPRODUCE) + 40
    top = _TRACK + 128
    return [
        _path(pen.rectangle(left, top, right - left, 52, 16, jitter=0.6),
              'pill'),
        _text((left + right) / 2, top + 22, first, 'does'),
        _text((left + right) / 2, top + 40, second, 'does'),
    ]


def _next_survey(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the way back from the seal to the survey, below the way of
    the solutions: the next survey starts from what is sealed."""
    start, end = _x(_SEALED), _x(_SURVEY)
    high, low = _TRACK + 182, _TRACK + 210
    arc = _below(start, end, high, low)
    return [
        _path(pen.through(arc, jitter=1, step=40), 'loop loop-agent'),
        _path(pen.head((end, high), (0, -1)), 'head-agent'),
        _text((start + end) / 2, low + 20, figure_wording.LOOP_NEXT,
              'label label-agent'),
    ]


def _stations(pen: sketch.Pen) -> list[markup.Html]:
    """Returns the stations, with their names and what they do."""
    found = []
    for station, (name, does) in enumerate(figure_wording.LOOP_STATIONS):
        x = _x(station)
        kind = {
            _SOURCE: 'paper',
            _SEALED: 'sealed',
            _WRITEUP: 'paper'
        }.get(station, 'stage')
        found.append(
            el('circle',
               cx=str(x),
               cy=str(_TRACK),
               r=str(_RADIUS),
               class_=f'station-fill station-fill-{kind}'))
        if station == _SEALED:
            found.append(_path(pen.hatch((x, _TRACK), _RADIUS), 'hatch'))
        found.append(
            _path(pen.ellipse((x, _TRACK), _RADIUS, _RADIUS),
                  f'station station-{kind}'))
        # The ring turns about the centre of its group.
        found.append(
            el('g',
               _path(
                   pen.ellipse((0, 0),
                               _RADIUS + 7,
                               _RADIUS + 7,
                               points=26,
                               passes=1,
                               jitter=0.8,
                               overshoot=(0.06, 0.12)), f'ring ring-{kind}'),
               transform=f'translate({x} {_TRACK})'))
        width = 22 + 9.5 * len(name)
        found += [
            _path(
                pen.rectangle(x - width / 2,
                              _TRACK + 58,
                              width,
                              30,
                              15,
                              jitter=0.6), 'pill'),
            _text(x, _TRACK + 79, name, 'name'),
            _text(x, _TRACK + 108, does, 'does'),
        ]
    for station, sealed in ((_MODEL, True), (_REPRODUCE, False),
                            (_CHALLENGE, True), (_PROVE, False), (_SEALED,
                                                                  True)):
        found += _mark(pen, _x(station), sealed)
    # A sheet with a folded corner at the source, above where the dots wait,
    # and one at the write-up.
    for station in (_SOURCE, _WRITEUP):
        x = _x(station)
        corners = [(x - 7, _TRACK - 21), (x + 3, _TRACK - 21),
                   (x + 7, _TRACK - 17), (x + 7, _TRACK - 4),
                   (x - 7, _TRACK - 4), (x - 7, _TRACK - 21)]
        found.append(
            _path(
                ''.join(
                    pen.line(a, b, passes=1, bow=0.4, jitter=0.3)
                    for a, b in zip(corners, corners[1:])), 'paper'))
    return found


def _motion(stops: list[float], length: float) -> tuple[str, str]:
    """Returns keyPoints and keyTimes that wait at each stop, a distance
    along the path, and move between them."""
    step = 1 / len(stops)
    points, times = [], []
    for i, stop in enumerate(stops):
        points += [stop / length] * 2
        times += [i * step, (i + _WAIT) * step]
    points.append(stops[-1] / length)
    times.append(1)
    return (';'.join(f'{p:.4f}' for p in points),
            ';'.join(f'{t:.4f}' for t in times))


def _dot(path: str, stops: list[float], length: float,
         begin: float) -> markup.Html:
    """Returns a dot that rides the path, waits at each stop, and turns
    green once it reaches the last one."""
    points, times = _motion(stops, length)
    sealed = float(times.split(';')[-3])
    timing = {
        'dur': f'{_PERIOD}s',
        'begin': f'{begin:g}s',
        'repeatCount': 'indefinite'
    }
    return el('g',
              el('animateMotion',
                 path=path,
                 keyPoints=points,
                 keyTimes=times,
                 calcMode='linear',
                 **timing),
              el('animate',
                 attributeName='opacity',
                 values='0;1;1;0',
                 keyTimes='0;0.03;0.96;1',
                 **timing),
              el('circle', r='7', class_='dot dot-agent'),
              el('circle',
                 el('animate',
                    attributeName='opacity',
                    values='0;0;1;1',
                    keyTimes=f'0;{sealed:.4f};{sealed + 0.02:.4f};1',
                    **timing),
                 r='7',
                 opacity='0',
                 class_='dot dot-sealed'),
              class_='rider')


def _dots() -> list[markup.Html]:
    """Returns three dots on the straight way and one that goes back from
    the review to the proof once."""
    first = _x(_SOURCE)
    stops = [_x(station) - first for station in range(_SEALED + 1)]
    straight = f'M{first} {_TRACK}H{_x(_SEALED)}'
    found = [
        _dot(straight, stops,
             _x(_SEALED) - first, -k * _PERIOD / 4) for k in range(3)
    ]
    depth = 64
    review, prove = _x(_REVIEW), _x(_PROVE)
    back = (f'M{first} {_TRACK}H{review}C{review} {_TRACK + depth} {prove} '
            f'{_TRACK + depth} {prove} {_TRACK}H{_x(_SEALED)}')
    bend = _length(review, prove, depth)
    stops = stops[:_REVIEW + 1]
    stops += [stops[-1] + bend + step for step in (0, _STEP, 2 * _STEP)]
    found.append(_dot(back, stops, stops[-1], -3 * _PERIOD / 4))
    return found


def _length(start: float, end: float, depth: float) -> float:
    """Returns the length of the bend below the track from start to end."""
    points = []
    for i in range(201):
        t = i / 200
        u = 1 - t
        points.append(
            (u**3 * start + 3 * u * u * t * start + 3 * u * t * t * end +
             t**3 * end, _TRACK + 3 * u * t * depth))
    return sum(math.dist(a, b) for a, b in zip(points, points[1:]))


def svg() -> markup.Html:
    """Returns the loop as one picture, the same on the site and in the
    README."""
    pen = sketch.Pen(_SEED)
    drawn = _track(pen) + _loops(pen) + _stations(pen)
    return el('svg',
              el('title', figure_wording.LOOP_TITLE, id='loop-title'),
              el('desc', figure_wording.LOOP_DESCRIPTION,
                 id='loop-description'),
              *drawn,
              el('g', *_dots(), class_='moving'),
              viewBox=f'0 {_TOP} {_WIDTH} {_HEIGHT - _TOP + 30}',
              role='img',
              aria_labelledby='loop-title loop-description',
              class_='sketch loop')


def picture(counts: markup.Html | None = None) -> markup.Html:
    """Returns the loop, a line below it with the numbers of the records if
    the page gives one, and the colours it uses."""
    return el('figure',
              el('div', svg(), class_='scroll-figure'),
              counts,
              el('ul',
                 *(el('li', el('i', class_=f'key key-{kind}'), words)
                   for kind, words in figure_wording.LOOP_LEGEND),
                 class_='keys'),
              class_='figure')
