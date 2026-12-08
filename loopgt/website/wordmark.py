"""The name of the site, L∞pGT, drawn as one picture.

Every letter is a stroke of one width with round ends, on one grid, in
units of the picture: the capitals L, G and T are 20 high, the x-height is
14 and the descender of the p 6 more. The two letters o are one infinity:
two circles as large as the bowl of the p, joined by the two tangents that
cross between them. The icon of the site, ``static/favicon.svg``, is the
same infinity, and the picture at the top of the README draws the name
letter by letter (``readme``), as the top of the overview does (``hero``).
"""

import math

from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import wording

# The width of every stroke.
STROKE = 3
# From the top of the picture down: the cap height, the x-height, the
# baseline and the foot of the descender.
_CAP, _X, _BASE, _DESC = 4, 10, 24, 30
# The middle of the x-height, and the radius of the bowl of the p and of
# the loops of the infinity.
_MID = (_X + _BASE) / 2
_RADIUS = (_BASE - _X) / 2
# How far the centre of a loop is from the centre of the infinity, in radii.
# The tangents cross more steeply the closer the loops are.
_SPREAD = 1.3
# The space between two letters, and how much less of it the L takes, whose
# right side is open.
_GAP = 4.6
_L_KERN = 1.2
_L_WIDTH = 11
_T_WIDTH = 14
# Where the arc of the G starts, above its middle, in degrees, and how far
# its bar reaches left of its centre.
_G_OPENING = 42
_G_BAR = 1.5
# The height of the picture in the header, in pixels.
_HEIGHT = 22


def _number(value: float) -> str:
    """Returns a coordinate with at most two decimals."""
    return f'{value:.2f}'.rstrip('0').rstrip('.')


def infinity(x: float, y: float, radius: float = _RADIUS) -> str:
    """Returns the path of an infinity centred at (x, y).

    It starts at the centre, goes up the tangent to the left loop, around
    it, down the other tangent through the centre to the right loop, around
    that one and back up to the centre.

    Args:
        x: The centre, from the left.
        y: The centre, from the top.
        radius: The radius of each loop.
    """
    n = _number
    distance = _SPREAD * radius
    tangent = math.sqrt(distance * distance - radius * radius)
    angle = math.asin(radius / distance)
    dx, dy = tangent * math.cos(angle), tangent * math.sin(angle)
    return (f'M{n(x)} {n(y)}L{n(x - dx)} {n(y - dy)}'
            f'A{n(radius)} {n(radius)} 0 1 0 {n(x - dx)} {n(y + dy)}'
            f'L{n(x + dx)} {n(y - dy)}'
            f'A{n(radius)} {n(radius)} 0 1 1 {n(x + dx)} {n(y + dy)}Z')


def _paths() -> tuple[list[str], float]:
    """Returns the path of each letter, and the width of the picture."""
    n = _number
    x = STROKE / 2 + 0.5
    paths = [f'M{n(x)} {_CAP}V{_BASE}H{n(x + _L_WIDTH)}']
    x += _L_WIDTH + _GAP - _L_KERN
    loop = _SPREAD * _RADIUS + _RADIUS  # from the centre to either end
    paths.append(infinity(x + loop, _MID))
    x += 2 * loop + _GAP
    # The p: a stem from the x-height to the descender, and a round bowl.
    paths.append(f'M{n(x)} {_X}V{_DESC}')
    paths.append(f'M{n(x)} {n(_MID)}'
                 f'A{n(_RADIUS)} {n(_RADIUS)} 0 1 1 {n(x + 2 * _RADIUS)} '
                 f'{n(_MID)}'
                 f'A{n(_RADIUS)} {n(_RADIUS)} 0 1 1 {n(x)} {n(_MID)}')
    x += 2 * _RADIUS + _GAP
    # The G: a circle as high as a capital, open at the upper right, with a
    # bar from its right side towards its centre.
    radius = (_BASE - _CAP) / 2
    centre, middle = x + radius, (_CAP + _BASE) / 2
    opening = math.radians(_G_OPENING)
    paths.append(f'M{n(centre + radius * math.cos(opening))} '
                 f'{n(middle - radius * math.sin(opening))}'
                 f'A{n(radius)} {n(radius)} 0 1 0 {n(centre + radius)} '
                 f'{n(middle)}H{n(centre + _G_BAR)}')
    x += 2 * radius + _GAP
    paths.append(f'M{n(x)} {_CAP}H{n(x + _T_WIDTH)}'
                 f'M{n(x + _T_WIDTH / 2)} {_CAP}V{_BASE}')
    return paths, x + _T_WIDTH + STROKE / 2 + 0.5


def letters() -> list[str]:
    """Returns the path of each letter, left to right: L, the infinity, the
    stem and the bowl of the p, G and T."""
    return _paths()[0]


def svg() -> markup.Html:
    """Returns the name of the site as one picture, in the colour of the
    text around it. It is not read aloud: its link names the site."""
    paths, width = _paths()
    top = _CAP - STROKE / 2 - 0.5
    height = _DESC + STROKE / 2 + 0.5 - top
    return el('svg',
              *(el('path', d=path) for path in paths),
              viewBox=f'0 {_number(top)} {_number(width)} {_number(height)}',
              width=_number(_HEIGHT * width / height),
              height=str(_HEIGHT),
              fill='none',
              stroke='currentColor',
              stroke_width=str(STROKE),
              stroke_linecap='round',
              stroke_linejoin='round',
              aria_hidden='true',
              focusable='false',
              class_='wordmark')


# The colours of the picture at the top of the README, as GitHub shows it
# in each theme: the letters, the line below them and the light that runs
# around the infinity.
_README_COLOURS = {
    'light': ('#1f2328', '#59636e', '#0969da'),
    'dark': ('#f0f6fc', '#9198a1', '#4493f8'),
}
# When each letter is drawn, in seconds from the start: L, the infinity,
# the stem and the bowl of the p, G, T; then the line fades in, and the
# light starts to run around the infinity, once every _LOOP seconds.
_DRAWN = ((0.1, 0.55), (0.45, 1.65), (1.35, 1.6), (1.5, 1.95), (1.75, 2.35),
          (2.1, 2.6))
_LINE_SHOWN = 2.4
_LOOP_START = 2.7
_LOOP = 2.6
_INTRO = 3.0

# How the picture at the top of the README is set out: its size, how much
# larger than in the header the name is, where the name starts and how far
# below the name the line is.
_README_SIZE = (720, 250)
_README_SCALE = 4.6
_README_TOP = 18
_README_LINE_GAP = 56
# The style of the picture: the light's tail is fainter than its head, and
# a reader who asks for less motion sees everything at once, without it.
# The site's style sheet has the same rules for ``hero``, since the pages
# may not carry a style of their own.
_README_STYLE = """
.run-tail { stroke-opacity: 0.4; }
@media (prefers-reduced-motion: reduce) {
  .draw { stroke-dashoffset: 0 !important; opacity: 1 !important; }
  .line { opacity: 1 !important; }
  .run { display: none; }
}
"""
# How much of the README's picture the overview shows, around the name and
# the line below it, in its units: from the left, from the top, the width
# and the height.
_HERO_VIEW = (92, 10, 536, 214)
# How wide the overview shows it, in pixels, at most.
_HERO_WIDTH = 420
_SANS = ('-apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, '
         'sans-serif')


def _at(seconds: float) -> str:
    """Returns a moment of the drawing as a fraction of its length."""
    return _number(seconds / _INTRO)


def _drawn(path: str, start: float, end: float) -> markup.Html:
    """Returns a letter that appears at start and is drawn by end.

    Its own attributes show it whole, so that a viewer that does not
    animate shows it; the animations hide it until start.
    """
    return el('path',
              el('animate',
                 attributeName='stroke-dashoffset',
                 values='1;1;0;0',
                 keyTimes=f'0;{_at(start)};{_at(end)};1',
                 dur=f'{_INTRO}s',
                 fill='freeze'),
              el('animate',
                 attributeName='opacity',
                 values='0;0;1;1',
                 keyTimes=f'0;{_at(start)};{_at(start + 0.02)};1',
                 dur=f'{_INTRO}s',
                 fill='freeze'),
              class_='draw',
              d=path,
              pathLength='1',
              stroke_dasharray='1 1')


def _light(loop: str, colour: str) -> markup.Html:
    """Returns the light that runs around the infinity: a bright head in
    front of a fainter tail. It shows once the letters are drawn."""
    runs = []
    for name, dash, ahead in (('tail', 0.22, 0.0), ('head', 0.07, 0.15)):
        # Not .head and .tail alone, which the site's style sheet may use.
        runs.append(
            el('path',
               el('animate',
                  attributeName='stroke-dashoffset',
                  from_=_number(-ahead),
                  to=_number(-ahead - 1),
                  dur=f'{_LOOP}s',
                  begin=f'{_LOOP_START}s',
                  repeatCount='indefinite'),
               class_=f'run run-{name}',
               d=loop,
               pathLength='1',
               stroke_dasharray=f'{dash} {_number(1 - dash)}',
               stroke_dashoffset=_number(-ahead)))
    return el('g',
              *runs,
              el('set',
                 attributeName='opacity',
                 to='1',
                 begin=f'{_LOOP_START}s'),
              stroke=colour,
              opacity='0',
              class_='light')


def _drawing(ink: str, line: str, light: str) -> tuple[markup.Html, ...]:
    """Returns the name, drawn letter by letter, and the line below it, set
    out on the README's picture.

    Args:
        ink: The colour of the letters.
        line: The colour of the line.
        light: The colour of the light that runs around the infinity.
    """
    paths, width = _paths()
    top = _CAP - STROKE / 2 - 0.5
    height = _DESC + STROKE / 2 + 0.5 - top
    canvas_width = _README_SIZE[0]
    left = (canvas_width - width * _README_SCALE) / 2
    name = el('g',
              *(_drawn(path, *times) for path, times in zip(paths, _DRAWN)),
              _light(paths[1], light),
              transform=(f'translate({_number(left)} '
                         f'{_number(_README_TOP - top * _README_SCALE)}) '
                         f'scale({_README_SCALE})'),
              fill='none',
              stroke=ink,
              stroke_width=str(STROKE),
              stroke_linecap='round',
              stroke_linejoin='round')
    below = el('text',
               wording.TAGLINE,
               el('animate',
                  attributeName='opacity',
                  values='0;0;1',
                  keyTimes=f'0;{_at(_LINE_SHOWN)};1',
                  dur=f'{_INTRO}s',
                  fill='freeze'),
               class_='line',
               x=_number(canvas_width / 2),
               y=_number(_README_TOP + height * _README_SCALE +
                         _README_LINE_GAP),
               text_anchor='middle',
               fill=line,
               font_family=_SANS,
               font_size='28',
               letter_spacing='0.3')
    return name, below


def readme(theme: str) -> str:
    """Returns the animated picture at the top of the README, one file for
    each theme of GitHub (``docs/images/loopgt-<theme>.svg``).

    The letters are drawn one after the other, then the line below them
    fades in and a light runs around the infinity for good. A viewer that
    does not animate shows the name and the line, still; one that asks for
    less motion shows them at once, without the light.

    Args:
        theme: ``light`` or ``dark``.
    """
    canvas_width, canvas_height = _README_SIZE
    title = f'{wording.SITE_NAME}: {wording.TAGLINE}'
    return el('svg',
              el('title', title),
              el('style', markup.Html(_README_STYLE)),
              *_drawing(*_README_COLOURS[theme]),
              xmlns='http://www.w3.org/2000/svg',
              viewBox=f'0 0 {canvas_width} {canvas_height}',
              width=str(canvas_width),
              height=str(canvas_height),
              role='img',
              aria_label=title) + '\n'


def hero() -> markup.Html:
    """Returns the README's picture for the top of the overview, drawn and
    animated the same, in the colours of the site's theme.

    It is part of the page, so that the theme that the reader chooses on the
    site colours it, and the site's style sheet styles it (``.hero-name``):
    the pages may load no picture and carry no style of their own. It names
    the site, as the heading of the page.
    """
    left, top, width, height = _HERO_VIEW
    return el('svg',
              *_drawing('currentColor', 'currentColor', 'currentColor'),
              viewBox=f'{left} {top} {width} {height}',
              width=str(_HERO_WIDTH),
              height=_number(_HERO_WIDTH * height / width),
              role='img',
              aria_label=f'{wording.SITE_NAME}: {wording.TAGLINE}',
              class_='hero-name')
