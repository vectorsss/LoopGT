"""Renders the Markdown of the repository's documents as HTML.

It covers what ``docs/style.md`` uses: headings, paragraphs, nested lists,
tables, block quotes, code, bold and italic text and links, and formulas in
LaTeX between dollar signs, which become MathML (``records/formulas.py``).
Everything else is shown as text. HTML in a document is text too, and a link
leads only to an ``http`` or ``https`` address or to where the caller resolves
it, so a document cannot put markup or scripts on a page.
"""

from collections.abc import Callable, Sequence
import html
import re
import string

from loopgt.records import formulas
from loopgt.website import markup
from loopgt.website import mathml
from loopgt.website import text as text_lib

# Returns where a link leads, or None to show its text only.
Resolver = Callable[[str], str | None]

_HEADING = re.compile(r' {0,3}(#{1,6})\s+(.*?)\s*#*\s*$')
_RULE = re.compile(r' {0,3}(?:(?:\*\s*){3,}|(?:-\s*){3,}|(?:_\s*){3,})$')
_ITEM = re.compile(r'( {0,3})([*+-]|\d{1,9}[.)])( +)(?=\S)')
_FENCE = re.compile(r' {0,3}(`{3,}|~{3,})')
_QUOTE = re.compile(r' {0,3}> ?')
_TABLE_RULE = re.compile(r'\s*\|?\s*:?-+:?\s*(?:\|\s*:?-+:?\s*)*\|?\s*$')
_CODE_INDENT = 4
_CELL_END = re.compile(r'(?<!\\)\|')
_ADDRESS = re.compile(r'https?://[^\s<>]+')
# A tag of the rendered text, where every other "<" is escaped.
_TAG = re.compile(r'<[^>]*>')
_LINK = re.compile(r'<a [^>]*>.*?</a>')
_AUTOLINK = re.compile(r'<(https?://[^\s<>]+)>')


def web_only(address: str) -> str | None:
    """Resolves links to web addresses only."""
    return address if re.match(r'https?://', address) else None


def _source(source: str) -> str:
    """Returns a formula as it is written."""
    return source


class _Inline:
    """Renders the text inside a block."""

    def __init__(self,
                 text: str,
                 resolve: Resolver,
                 formula: Callable[[str], object] = mathml.formula):
        self._text = text
        self._resolve = resolve
        # Renders a formula, given without its dollar signs: as MathML, or
        # as text for plain text.
        self._render_formula = formula
        self._out: list[markup.Html] = []
        self._at = 0

    def render(self) -> markup.Html:
        """Returns the text as HTML."""
        while self._at < len(self._text):
            char = self._text[self._at]
            step = {
                '\\': self._escape,
                '`': self._code,
                '$': self._formula,
                '[': self._link,
                '*': self._emphasis,
                '_': self._emphasis,
                '<': self._autolink,
                'h': self._address,
            }.get(char)
            if step is None or not step():
                self._out.append(markup.escape(char))
                self._at += 1
        return markup.join(*self._out)

    def _escape(self) -> bool:
        following = self._text[self._at + 1:self._at + 2]
        if not following or following not in string.punctuation:
            return False
        self._out.append(markup.escape(following))
        self._at += 2
        return True

    def _code(self) -> bool:
        end = _code_end(self._text, self._at)
        if end is None:
            return False
        run = _run(self._text, self._at, '`')
        code = self._text[self._at + run:end - run]
        if code.strip() and code[0] == code[-1] == ' ':
            code = code[1:-1]
        self._out.append(markup.el('code', code))
        self._at = end
        return True

    def _formula(self) -> bool:
        end = formulas.end(self._text, self._at)
        if end is None:
            return False
        source = self._text[self._at + 1:end - 1]
        self._out.append(markup.escape(self._render_formula(source)))
        self._at = end
        return True

    def _link(self) -> bool:
        closing = _closing(self._text, self._at, '[', ']')
        if closing is None or self._text[closing + 1:closing + 2] != '(':
            return False
        end = _closing(self._text, closing + 1, '(', ')')
        if end is None:
            return False
        words = self._text[closing + 2:end].split(maxsplit=1)
        target = self._resolve(words[0].strip('<>')) if words else None
        label = _Inline(self._text[self._at + 1:closing], self._resolve,
                        self._render_formula).render()
        self._out.append(label if target is
                         None else markup.el('a', label, href=target))
        self._at = end + 1
        return True

    def _emphasis(self) -> bool:
        text, start = self._text, self._at
        marker = text[start] * 2 if text[start:start +
                                         2] == '**' else (text[start])
        inside = start + len(marker)
        if not text[inside:inside + 1].strip():
            return False
        # An underscore inside a word is an underscore.
        word = marker == '_' and start and text[start - 1].isalnum()
        end = None if word else _emphasis_end(text, inside, marker)
        if end is None:
            return False
        content = _Inline(text[inside:end], self._resolve,
                          self._render_formula).render()
        self._out.append(
            markup.el('strong' if len(marker) == 2 else 'em', content))
        self._at = end + len(marker)
        return True

    def _autolink(self) -> bool:
        match = _AUTOLINK.match(self._text, self._at)
        if match is None:
            return False
        self._out.append(markup.el('a', match[1], href=match[1]))
        self._at = match.end()
        return True

    def _address(self) -> bool:
        match = _ADDRESS.match(self._text, self._at)
        if match is None or self._text[self._at - 1:self._at].isalnum():
            return False
        address = match[0].rstrip('.,;:!?\'"*`')
        while address.endswith(')') and address.count(')') > address.count('('):
            address = address[:-1].rstrip('.,;:!?')
        self._out.append(markup.el('a', address, href=address))
        self._at += len(address)
        return True


def _run(text: str, start: int, char: str) -> int:
    """Counts how often a character stands from a position on."""
    end = start
    while end < len(text) and text[end] == char:
        end += 1
    return end - start


def _code_end(text: str, start: int) -> int | None:
    """Returns the position after the code that starts with a backtick."""
    length = _run(text, start, '`')
    at = start + length
    while at < len(text):
        if text[at] != '`':
            at += 1
            continue
        run = _run(text, at, '`')
        at += run
        if run == length:
            return at
    return None


def _skip(text: str, at: int) -> int:
    """Returns the position after a character, escape, code or formula."""
    if text[at] == '\\':
        return at + 2
    if text[at] == '$':
        return formulas.end(text, at) or at + 1
    if text[at] == '`':
        end = _code_end(text, at)
        return at + _run(text, at, '`') if end is None else end
    return at + 1


def _closing(text: str, start: int, opening: str, closing: str) -> int | None:
    """Returns where the bracket that opens at a position is closed."""
    depth = 0
    at = start
    while at < len(text):
        if text[at] == opening:
            depth += 1
        elif text[at] == closing:
            depth -= 1
            if not depth:
                return at
        at = _skip(text, at)
    return None


def _emphasis_end(text: str, start: int, marker: str) -> int | None:
    """Returns where emphasis ends that starts before a position."""
    at = start
    while at < len(text):
        if text.startswith(marker, at) and not text[at - 1].isspace():
            after = text[at + len(marker):at + len(marker) + 1]
            run = _run(text, at, marker[0])
            whole = run == len(marker) or len(marker) == 2
            if whole and not (marker == '_' and after.isalnum()):
                return at
            at += run
            continue
        at = _skip(text, at)
    return None


def inline(text: str, resolve: Resolver = web_only) -> markup.Html:
    """Renders text without blocks.

    Args:
        text: The text.
        resolve: Where its links lead.
    """
    return _Inline(text_lib.one_line(text), resolve).render()


def plain(text: str, links: bool = True, sources: bool = False) -> str:
    """Returns text without blocks and without its markup.

    A formula is written in Unicode (``mathml.text``), as in ``N ≥ 5``.

    Args:
        text: The text.
        links: Whether to keep the text of links.
        sources: Whether a formula stays as it is written instead, without
            its dollar signs, as in ``N \\ge 5``: for agents, who read LaTeX.
    """
    rendered = str(
        _Inline(text_lib.one_line(text),
                web_only,
                formula=_source if sources else mathml.text).render())
    if not links:
        rendered = _LINK.sub('', rendered)
    return text_lib.one_line(html.unescape(_TAG.sub('', rendered)))


class _Blocks:
    """Renders lines as blocks."""

    def __init__(self, lines: Sequence[str], resolve: Resolver, level: int,
                 anchors: bool):
        self._lines = list(lines)
        self._resolve = resolve
        self._level = level
        self._anchors = anchors
        self._at = 0

    def render(self, tight: bool = False) -> markup.Html:
        """Returns the blocks as HTML.

        Args:
            tight: Whether paragraphs get no element of their own, as in a
                list whose items are not separated by empty lines.
        """
        out = []
        while self._at < len(self._lines):
            line = self._lines[self._at]
            if not line.strip():
                self._at += 1
            elif _FENCE.match(line):
                out.append(self._fence())
            elif _HEADING.match(line):
                out.append(self._heading())
            elif _RULE.match(line):
                self._at += 1
                out.append(markup.el('hr'))
            elif _QUOTE.match(line):
                out.append(self._quote())
            elif _ITEM.match(line):
                out.append(self._list())
            elif line.startswith(' ' * _CODE_INDENT):
                out.append(self._indented())
            elif self._is_table():
                out.append(self._table())
            else:
                content = inline(self._paragraph(), self._resolve)
                out.append(content if tight else markup.el('p', content))
        return markup.join(*out, sep='\n')

    def _nested(self, lines: Sequence[str]) -> '_Blocks':
        return _Blocks(lines, self._resolve, self._level, self._anchors)

    def _fence(self) -> markup.Html:
        fence = _FENCE.match(self._lines[self._at])[1]
        indent = len(self._lines[self._at]) - len(
            self._lines[self._at].lstrip())
        self._at += 1
        code = []
        while self._at < len(self._lines):
            line = self._lines[self._at]
            self._at += 1
            if line.strip().startswith(fence) and not line.strip().strip(
                    fence[0]):
                break
            code.append(line[min(indent, len(line) - len(line.lstrip())):])
        return _code_block(code)

    def _indented(self) -> markup.Html:
        code = []
        while self._at < len(self._lines):
            line = self._lines[self._at]
            if line.strip() and not line.startswith(' ' * _CODE_INDENT):
                break
            code.append(line[_CODE_INDENT:])
            self._at += 1
        while code and not code[-1].strip():
            code.pop()
        return _code_block(code)

    def _heading(self) -> markup.Html:
        match = _HEADING.match(self._lines[self._at])
        self._at += 1
        level = min(len(match[1]) + self._level, 6)
        anchor = text_lib.slug(match[2]) if self._anchors else ''
        return markup.el(f'h{level}',
                         inline(match[2], self._resolve),
                         id=anchor or None)

    def _quote(self) -> markup.Html:
        lines = []
        while (self._at < len(self._lines) and
               _QUOTE.match(self._lines[self._at])):
            lines.append(_QUOTE.sub('', self._lines[self._at], count=1))
            self._at += 1
        return markup.el('blockquote', self._nested(lines).render())

    def _list(self) -> markup.Html:
        first = _ITEM.match(self._lines[self._at])
        ordered = first[2][0].isdigit()
        marker = first[2][-1]
        items = []
        loose = False
        while self._at < len(self._lines):
            match = _ITEM.match(self._lines[self._at])
            if (match is None or match[2][-1] != marker or
                    _RULE.match(self._lines[self._at])):
                break
            lines, gap = self._item(match.end())
            items.append(lines)
            blank = [number for number, line in enumerate(lines) if not line]
            loose = loose or bool(blank) and _breaks(lines)
            following = (self._lines[self._at]
                         if self._at < len(self._lines) else '')
            loose = loose or (gap and bool(_ITEM.match(following)) and
                              _ITEM.match(following)[2][-1] == marker)
        rendered = [
            markup.el('li',
                      self._nested(lines).render(tight=not loose))
            for lines in items
        ]
        start = first[2][:-1] if ordered and first[2][:-1] != '1' else None
        return markup.el('ol' if ordered else 'ul', *rendered, start=start)

    def _item(self, offset: int) -> tuple[list[str], bool]:
        """Reads an item: its lines, and whether an empty line follows."""
        lines = [self._lines[self._at][offset:]]
        self._at += 1
        gap = False
        while self._at < len(self._lines):
            line = self._lines[self._at]
            if not line.strip():
                gap = True
                lines.append('')
            elif line.startswith(' ' * offset):
                gap = False
                lines.append(line[offset:])
            elif gap or _starts_block(line) or _ITEM.match(line):
                break
            else:
                lines.append(line.lstrip())
            self._at += 1
        while lines and not lines[-1]:
            lines.pop()
        return lines, gap

    def _is_table(self) -> bool:
        following = self._lines[self._at + 1:self._at + 2]
        return ('|' in self._lines[self._at] and bool(following) and
                '|' in following[0] and bool(_TABLE_RULE.match(following[0])))

    def _cells(self, line: str, tag: str) -> markup.Html:
        line = line.strip()
        line = line[1:] if line.startswith('|') else line
        line = line[:-1] if line.endswith('|') else line
        return markup.el(
            'tr',
            *(markup.el(tag, inline(cell.replace('\\|', '|'), self._resolve))
              for cell in _CELL_END.split(line)))

    def _table(self) -> markup.Html:
        head = self._cells(self._lines[self._at], 'th')
        self._at += 2
        rows = []
        while (self._at < len(self._lines) and '|' in self._lines[self._at]):
            rows.append(self._cells(self._lines[self._at], 'td'))
            self._at += 1
        return markup.el('div',
                         markup.el('table', markup.el('thead', head),
                                   markup.el('tbody', *rows)),
                         class_='scroll')

    def _paragraph(self) -> str:
        lines = [self._lines[self._at]]
        self._at += 1
        while self._at < len(self._lines):
            line = self._lines[self._at]
            if not line.strip() or _starts_block(line):
                break
            lines.append(line)
            self._at += 1
        return ' '.join(lines)


def _code_block(lines: Sequence[str]) -> markup.Html:
    return markup.el('pre', markup.el('code', '\n'.join(lines)))


def _breaks(lines: Sequence[str]) -> bool:
    """Whether an empty line of an item separates two of its blocks."""
    fenced = False
    for number, line in enumerate(lines):
        if _FENCE.match(line):
            fenced = not fenced
        following = lines[number + 1] if number + 1 < len(lines) else ''
        if not line and not fenced and not following.startswith(' '):
            return True
    return False


def _starts_block(line: str) -> bool:
    """Whether a line ends the paragraph before it."""
    item = _ITEM.match(line)
    return bool(
        _HEADING.match(line) or _FENCE.match(line) or _QUOTE.match(line) or
        _RULE.match(line) or
        (item and (not item[2][0].isdigit() or item[2][:-1] == '1')))


def render(text: str,
           resolve: Resolver = web_only,
           level: int = 0,
           anchors: bool = False) -> markup.Html:
    """Renders a document.

    Args:
        text: The Markdown text.
        resolve: Where its links lead.
        level: How much deeper its headings stand on the page.
        anchors: Whether its headings get ids.

    Returns:
        The document as HTML.
    """
    return _Blocks(text.expandtabs(4).splitlines(), resolve, level,
                   anchors).render()
