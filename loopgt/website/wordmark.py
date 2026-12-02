"""The name of the site, L∞pGT, drawn as one picture.

Every letter is a stroke of one width with round ends, on one grid, in
units of the picture: the capitals L, G and T are 20 high, the x-height is
14 and the descender of the p 6 more. The two letters o are one infinity:
two circles as large as the bowl of the p, joined by the two tangents that
cross between them. The icon of the site, ``static/favicon.svg``, is the
same infinity.
"""

import math

from loopgt.website import markup
from loopgt.website.markup import el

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
