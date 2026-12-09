"""The picture at the top of a paper's page, as one inline SVG.

Left the paper; in the middle what was reproduced of it and each result that
cites it; right the other papers that each result advances, answers or is
contained in. Text in an SVG does not wrap, so lines are broken here by the
approximate width of their letters.
"""

from collections.abc import Sequence
import dataclasses

from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import papers
from loopgt.website import relations
from loopgt.website import results
from loopgt.website import trust
from loopgt.website import wording

_WIDTHS = (240, 320, 304)
_LEFT = (0, 336, 752)
_TOTAL = _LEFT[2] + _WIDTHS[2]
_BEND = 288  # Where the lines from the paper fan out.
_GAP = 24
_PADDING = 14
_LINE = 20
_BASELINE = 15  # From the top of a line to the foot of its letters.
_MAX_LINES = 4
_FONT = 14
_NARROW = frozenset('iljtfrI.,:;\'|!()[] -')
_WIDE = frozenset('mwMW@%—')


@dataclasses.dataclass(frozen=True)
class Box:
    """A box of the picture.

    Attributes:
        title: Its first line, in bold.
        detail: What stands under it.
        colour: A colour of the style sheet.
        url: Where it leads, or None.
    """
    title: str
    detail: str
    colour: str
    url: str | None = None


def _width(text: str, bold: bool) -> float:
    """Estimates the width of a text in pixels."""
    units = sum(_letter(char) for char in text)
    return units * _FONT * (1.06 if bold else 1)


def _letter(char: str) -> float:
    """Estimates the width of a letter, as a share of the font's size."""
    if char in _NARROW:
        return 0.34
    if char in _WIDE:
        return 0.92
    return 0.68 if char.isupper() or char.isdigit() else 0.56


def wrap(text: str, width: float, bold: bool) -> list[str]:
    """Breaks a text into lines, at most ``_MAX_LINES`` of them."""
    lines: list[str] = []
    for word in text.split():
        if lines and _width(f'{lines[-1]} {word}', bold) <= width:
            lines[-1] += f' {word}'
        else:
            lines.append(word)
    if len(lines) > _MAX_LINES:
        lines = lines[:_MAX_LINES]
        while _width(f'{lines[-1]}…', bold) > width and ' ' in lines[-1]:
            lines[-1] = lines[-1].rsplit(' ', 1)[0]
        lines[-1] += '…'
    return lines


class _Placed:
    """A box with its lines and its place."""

    def __init__(self, box: Box, column: int):
        self.box = box
        self.left = _LEFT[column]
        self.width = _WIDTHS[column]
        inner = self.width - 2 * _PADDING
        self.lines = [(line, 'strong') for line in wrap(box.title, inner, True)]
        self.lines += [(line, '') for line in wrap(box.detail, inner, False)]
        self.height = len(self.lines) * _LINE + 2 * _PADDING
        self.top = 0

    @property
    def right(self) -> int:
        """Where the box ends on the right."""
        return self.left + self.width

    @property
    def middle(self) -> int:
        """Where a line meets the box."""
        return self.top + self.height // 2

    def render(self) -> markup.Html:
        """Returns the box as SVG."""
        lines = [
            el('tspan',
               line,
               x=self.left + _PADDING,
               y=self.top + _PADDING + number * _LINE + _BASELINE,
               class_=kind or None)
            for number, (line, kind) in enumerate(self.lines)
        ]
        shape = el('g',
                   el('rect',
                      x=self.left,
                      y=self.top,
                      width=self.width,
                      height=self.height,
                      rx=10),
                   el('text', *lines),
                   class_=f'box {self.box.colour}')
        return shape if self.box.url is None else el(
            'a', shape, href=self.box.url)


def _line(path: str, arrow: bool = False) -> markup.Html:
    return el('path', d=path, marker_end='url(#arrow)' if arrow else None)


# A box in the middle with the boxes to its right.
_Row = tuple[_Placed, list[_Placed]]


def _place(rows: Sequence[tuple[Box, Sequence[Box]]]) -> tuple[list[_Row], int]:
    """Places the boxes of the rows.

    Args:
        rows: The boxes in the middle, each with the boxes to its right.

    Returns:
        The placed boxes and the height they take.
    """
    placed = []
    top = 0
    for box, others in rows:
        middle = _Placed(box, 1)
        right = [_Placed(other, 2) for other in others]
        stack = sum(other.height + _GAP for other in right) - _GAP
        height = max(middle.height, stack)
        middle.top = top + (height - middle.height) // 2
        at = top + (height - stack) // 2
        for other in right:
            other.top = at
            at += other.height + _GAP
        placed.append((middle, right))
        top += height + _GAP
    return placed, top - _GAP


def _connect(left: _Placed, rows: Sequence[_Row]) -> list[markup.Html]:
    """Returns the lines between the boxes."""
    middles = [middle.middle for middle, _ in rows] + [left.middle]
    lines = [
        _line(f'M{left.right} {left.middle}H{_BEND}'),
        _line(f'M{_BEND} {min(middles)}V{max(middles)}'),
    ]
    for middle, others in rows:
        lines.append(_line(f'M{_BEND} {middle.middle}H{middle.left - 6}', True))
        for other in others:
            turn = (middle.right + other.left) // 2
            lines.append(
                _line(
                    f'M{middle.right} {middle.middle}H{turn}V{other.middle}'
                    f'H{other.left - 6}', True))
    return lines


def draw(label: str, paper: Box,
         rows: Sequence[tuple[Box, Sequence[Box]]]) -> markup.Html:
    """Draws the picture.

    Args:
        label: What the picture shows, for readers that do not see it.
        paper: The paper.
        rows: The boxes in the middle, each with the boxes to its right.

    Returns:
        The SVG element.
    """
    left = _Placed(paper, 0)
    placed, height = _place(rows)
    height = max(height, left.height)
    left.top = (height - left.height) // 2
    boxes = [left]
    for middle, others in placed:
        boxes += [middle, *others]
    arrow = el('marker',
               el('path', d='M0 0L6 3L0 6Z'),
               id='arrow',
               viewBox='0 0 6 6',
               refX=0,
               refY=3,
               markerWidth=4,
               markerHeight=4,
               orient='auto')
    return el('svg',
              el('defs', arrow),
              el('g', *_connect(left, placed), class_='lines'),
              *(box.render() for box in boxes),
              viewBox=f'-1 -1 {_TOTAL + 2} {height + 2}',
              width=_TOTAL + 2,
              height=height + 2,
              role='group',
              aria_label=label,
              class_='graph')


def _others(page: layout.Page, paper: papers.Paper,
            result: results.Result) -> list[Box]:
    """Returns the boxes of the papers that a result reaches."""
    boxes = []
    for label in relations.REACHING:
        found = [
            relation
            for relation in page.corpus.relations_from(result.result_id)
            if relation.label == label and relation.paper is not paper
        ]
        reached = list(dict.fromkeys(relation.paper for relation in found))
        if not reached:
            continue
        first = reached[0]
        detail = label
        if label == wording.CONTAINS:
            detail = wording.GRAPH_CONTAINS[len(reached) > 1]
        elif label == wording.BOUND_ADVANCED:
            detail = f'{label}: {found[0].value}'
        if any(other.read != sources.FULL for other in reached):
            detail = f'{detail} · {wording.NOT_READ_IN_FULL}'
        boxes.append(
            Box(wording.and_others(first.label,
                                   len(reached) - 1), detail, 'white',
                page.url(layout.paper_path(first))))
    return boxes


def of_paper(page: layout.Page, paper: papers.Paper) -> markup.Html | None:
    """Draws the picture of a paper; None if nothing came from it."""
    rows: list[tuple[Box, list[Box]]] = []
    for model in page.corpus.models_of(paper):
        if model.calibration:
            rows.append((Box(
                wording.GRAPH_REPRODUCED.format(statements=wording.statements(
                    model.proved, len(model.calibration))),
                wording.GRAPH_REPRODUCED_DETAIL, 'green',
                page.url(f'{layout.model_path(model.name)}#reproduced')), []))
    for result in page.corpus.citing(paper):
        # An informal result is not drawn as new: no machine checked it.
        is_new = result.informal is None and result.grade in (
            ledger.SUBSTANTIVE, ledger.INCREMENTAL)
        detail = ' · '.join((wording.grade(result.grade),
                             trust.short(result.record.trust_level)))
        rows.append((Box(result.title, detail, 'blue' if is_new else 'grey',
                         page.url(layout.result_path(result.result_id))),
                     _others(page, paper, result)))
    if not rows:
        return None
    return draw(wording.GRAPH_LABEL.format(paper=paper.label),
                Box(paper.label, paper.title, 'black'), rows)
