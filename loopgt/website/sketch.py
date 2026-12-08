"""Shapes drawn as by hand, for the pictures of the method.

A ``Pen`` draws every line twice, a little apart and a little bowed, and
lets a closed shape overshoot where it started, as a hand does. Its jitter
comes from a random generator with a fixed seed, so a picture is the same
at every build. Each function returns the ``d`` of an SVG path.
"""

from collections.abc import Callable, Sequence
import math
import random

Point = tuple[float, float]


def number(value: float) -> str:
    """Returns a coordinate with at most one decimal."""
    return f'{value:.1f}'.rstrip('0').rstrip('.')


def _tenths(point: Point) -> tuple[int, int]:
    """Returns a point in tenths, rounded exactly as ``number`` rounds it."""
    return (round(float(f'{point[0]:.1f}') * 10),
            round(float(f'{point[1]:.1f}') * 10))


def _relative(tenths: Sequence[int]) -> str:
    """Returns numbers given in tenths, each after the one before it, with
    no space before a minus sign."""
    found = ''
    for value in tenths:
        word = number(value / 10)
        found += word if not found or word[0] == '-' else f' {word}'
    return found


def smooth(points: Sequence[Point]) -> str:
    """Returns a path through the points, with no corner at any of them.

    Between two points it is the cubic Bézier curve of a Catmull-Rom spline,
    written relative to where it starts, ``c``, which halves the bytes of a
    picture. Every point is rounded where it is, as ``number`` rounds it,
    and only then made relative, so that no error adds up along the path.
    """
    padded = [points[0], *points, points[-1]]
    here = _tenths(padded[1])
    path = [f'M{number(here[0] / 10)} {number(here[1] / 10)}']
    for i in range(1, len(padded) - 2):
        before, start, end, after = padded[i - 1:i + 3]
        first = _tenths((start[0] + (end[0] - before[0]) / 6,
                         start[1] + (end[1] - before[1]) / 6))
        second = _tenths((end[0] - (after[0] - start[0]) / 6,
                          end[1] - (after[1] - start[1]) / 6))
        last = _tenths(end)
        path.append('c' + _relative([
            coordinate - origin
            for found in (first, second, last)
            for coordinate, origin in zip(found, here)
        ]))
        here = last
    return ''.join(path)


def _rounded_rectangle(x: float, y: float, width: float, height: float,
                       radius: float) -> Callable[[float], Point]:
    """Returns the outline of a rectangle with round corners, as a point for
    each fraction of its length, clockwise from the top left."""
    radius = min(radius, width / 2, height / 2)
    across, down = width - 2 * radius, height - 2 * radius
    arc = math.pi * radius / 2
    # Each side: its length and the point at a distance s along it; each
    # corner: its length and the point at an angle along it.
    sides = (
        (across, lambda s: (x + radius + s, y)),
        (arc,
         lambda s: _corner(x + width - radius, y + radius, radius, -90, s / arc)
        ),
        (down, lambda s: (x + width, y + radius + s)),
        (arc, lambda s: _corner(x + width - radius, y + height - radius, radius,
                                0, s / arc)),
        (across, lambda s: (x + width - radius - s, y + height)),
        (arc,
         lambda s: _corner(x + radius, y + height - radius, radius, 90, s / arc)
        ),
        (down, lambda s: (x, y + height - radius - s)),
        (arc, lambda s: _corner(x + radius, y + radius, radius, 180, s / arc)),
    )
    total = sum(length for length, _ in sides)

    def point(fraction: float) -> Point:
        s = fraction * total
        for length, at in sides[:-1]:
            if s <= length:
                return at(s)
            s -= length
        return sides[-1][1](min(s, sides[-1][0]))

    return point


def _corner(x: float, y: float, radius: float, start: float,
            fraction: float) -> Point:
    """Returns the point a fraction along a quarter circle about (x, y)
    that starts at an angle in degrees, clockwise on the screen."""
    angle = math.radians(start) + min(max(fraction, 0), 1) * math.pi / 2
    return (x + radius * math.cos(angle), y + radius * math.sin(angle))


class Pen:
    """Draws as by hand, the same way every time for one seed."""

    def __init__(self, seed: int):
        self._random = random.Random(seed)

    def _jitter(self, amount: float) -> float:
        return self._random.uniform(-amount, amount)

    def line(self,
             start: Point,
             end: Point,
             passes: int = 2,
             bow: float = 1.4,
             jitter: float = 0.9) -> str:
        """Returns a straight line drawn as by hand.

        Args:
            start: Where it starts.
            end: Where it ends.
            passes: How many times it is drawn.
            bow: How far its middle may stray to either side, for a line
                60 long or more.
            jitter: How far its ends may stray.
        """
        path = []
        for _ in range(passes):
            a = (start[0] + self._jitter(jitter),
                 start[1] + self._jitter(jitter))
            b = (end[0] + self._jitter(jitter), end[1] + self._jitter(jitter))
            length = math.dist(a, b) or 1
            normal = (-(b[1] - a[1]) / length, (b[0] - a[0]) / length)
            side = self._jitter(bow) * min(1, length / 60)
            middle = ((a[0] + b[0]) / 2 + normal[0] * side,
                      (a[1] + b[1]) / 2 + normal[1] * side)
            path.append(f'M{number(a[0])} {number(a[1])}'
                        f'Q{number(middle[0])} {number(middle[1])} '
                        f'{number(b[0])} {number(b[1])}')
        return ''.join(path)

    def closed(
        self,
        outline: Callable[[float], Point],
        points: int = 22,
        passes: int = 2,
        jitter: float = 0.9,
        overshoot: tuple[float, float] = (0.04, 0.1)) -> str:
        """Returns a closed shape drawn as by hand: each pass starts
        somewhere along it and goes a little past where it started.

        Args:
            outline: The point at each fraction of the shape's length.
            points: How many points each pass goes through.
            passes: How many times it is drawn.
            jitter: How far each point may stray.
            overshoot: The least and the most that a pass goes on, as a
                fraction of the length.
        """
        path = []
        for _ in range(passes):
            start = self._random.random()
            length = 1 + self._random.uniform(*overshoot)
            found = []
            for i in range(points + 1):
                x, y = outline((start + length * i / points) % 1)
                found.append(
                    (x + self._jitter(jitter), y + self._jitter(jitter)))
            path.append(smooth(found))
        return ''.join(path)

    def ellipse(self, centre: Point, rx: float, ry: float, **options) -> str:
        """Returns an ellipse drawn as by hand (options as for ``closed``)."""
        return self.closed(
            lambda t: (centre[0] + rx * math.cos(2 * math.pi * t), centre[1] +
                       ry * math.sin(2 * math.pi * t)), **options)

    def rectangle(self, x: float, y: float, width: float, height: float,
                  radius: float, **options) -> str:
        """Returns a rectangle with round corners drawn as by hand (options
        as for ``closed``)."""
        options.setdefault('points', max(16, int((width + height) / 9)))
        return self.closed(_rounded_rectangle(x, y, width, height, radius),
                           **options)

    def through(self,
                points: Sequence[Point],
                jitter: float = 0.8,
                step: float = 14) -> str:
        """Returns a line through the points, drawn once as by hand: each
        stretch is cut into pieces of about step, whose ends stray."""
        found = [points[0]]
        for a, b in zip(points, points[1:]):
            pieces = max(1, int(math.dist(a, b) / step))
            for i in range(1, pieces + 1):
                t = i / pieces
                found.append((a[0] + (b[0] - a[0]) * t + self._jitter(jitter),
                              a[1] + (b[1] - a[1]) * t + self._jitter(jitter)))
        found[-1] = points[-1]
        return smooth(found)

    def head(self, tip: Point, towards: Point, size: float = 6) -> str:
        """Returns an open arrowhead at the tip, pointing along towards."""
        length = math.hypot(*towards) or 1
        ux, uy = towards[0] / length, towards[1] / length
        back = (tip[0] - ux * size, tip[1] - uy * size)
        wing = (-uy * size * 0.6, ux * size * 0.6)
        return (self.line(
            (back[0] + wing[0], back[1] + wing[1]),
            tip,
            passes=1,
            bow=0.2,
            jitter=0.3) + self.line(tip, (back[0] - wing[0], back[1] - wing[1]),
                                    passes=1,
                                    bow=0.2,
                                    jitter=0.3))

    def hatch(self, centre: Point, radius: float, gap: float = 5.5) -> str:
        """Returns lines at 45 degrees that fill a circle, as by hand."""
        path = []
        steps = int(radius / gap)
        for i in range(-steps, steps + 1):
            offset = i * gap
            half = math.sqrt(max(radius * radius - offset * offset, 0)) - 2
            if half < 3:
                continue
            middle = (centre[0] + offset / math.sqrt(2),
                      centre[1] + offset / math.sqrt(2))
            along = (half / math.sqrt(2), -half / math.sqrt(2))
            path.append(
                self.line((middle[0] - along[0], middle[1] - along[1]),
                          (middle[0] + along[0], middle[1] + along[1]),
                          passes=1,
                          bow=0.8,
                          jitter=0.8))
        return ''.join(path)
