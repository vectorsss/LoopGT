r"""Formulas in the Markdown of the records: LaTeX between dollar signs.

A formula is ``$…$`` around a subset of LaTeX, so that any renderer of LaTeX
reads it the same way. The opening ``$`` is followed by a character that is
not a space; the closing one follows such a character and is not followed by
a digit. ``\$`` is a dollar sign, and a ``$`` that opens no formula is a
mistake (``problems``). Code, in backticks or in a fenced block, holds no
formulas.

The subset:

*   Letters, digits and signs. A letter is a variable, set in italics; a
    number is a run of digits with at most one decimal point.
*   ``_`` and ``^``, for one character or a group in braces: ``A_{-i}``,
    ``(4/3)^{k-1}``.
*   Greek letters, relations, arrows, signs of sets and logic, brackets and
    big operators as LaTeX names them (``\theta``, ``\le``, ``\to``, ``\in``,
    ``\langle``, ``\sum``), or as Unicode characters.
*   ``\frac``, ``\sqrt``, ``\left`` and ``\right``, and the accents ``\hat``,
    ``\bar``, ``\tilde``, ``\overline``, ``\vec`` and ``\dot``.
*   Names: ``\max`` and the other functions that LaTeX names,
    ``\operatorname``, ``\mathrm``, ``\text`` and ``\mathbb``.
*   The spaces ``\,``, ``\:``, ``\;``, ``\!``, ``\quad``, ``\qquad`` and ``~``.

Some LaTeX is refused although it is valid, because it is almost always a
mistake: a script of an opening bracket, as in ``2^(k-1)``, and a script of one
digit followed by another, as in ``x_10``.

``parse`` turns a formula into a tree, which the site renders as MathML
(``loopgt.website.mathml``).
"""

from collections.abc import Iterator
import dataclasses
import re
import unicodedata

# The kinds of a token.
IDENTIFIER = 'identifier'
NUMBER = 'number'
OPERATOR = 'operator'
TEXT = 'text'
SPACE = 'space'

# Function application: what stands between a function's name and its
# argument.
APPLY = '⁡'


class FormulaError(ValueError):
    """A formula is outside the subset."""


@dataclasses.dataclass(frozen=True)
class Token:
    """A leaf of the tree.

    Attributes:
        kind: ``IDENTIFIER``, ``NUMBER``, ``OPERATOR``, ``TEXT`` or ``SPACE``.
        text: Its characters; for a space, its width.
        upright: For an identifier of one character: set upright, as LaTeX
            sets a capital Greek letter, not in italics.
        large: For an operator: a big one, such as a sum.
        stretchy: For an operator: whether it grows with what it encloses;
            None leaves that to the renderer.
    """
    kind: str
    text: str
    upright: bool = False
    large: bool = False
    stretchy: bool | None = None


@dataclasses.dataclass(frozen=True)
class Row:
    """Nodes side by side."""
    items: tuple['Node', ...]


@dataclasses.dataclass(frozen=True)
class Scripts:
    """A base with a subscript, a superscript or both."""
    base: 'Node'
    sub: 'Node | None'
    sup: 'Node | None'


@dataclasses.dataclass(frozen=True)
class Fraction:
    """A numerator over a denominator."""
    numerator: 'Node'
    denominator: 'Node'


@dataclasses.dataclass(frozen=True)
class Root:
    """A square root, or a root of another index."""
    body: 'Node'
    index: 'Node | None'


@dataclasses.dataclass(frozen=True)
class Accent:
    """A mark over a base."""
    base: 'Node'
    mark: str
    stretchy: bool


Node = Token | Row | Scripts | Fraction | Root | Accent

_LETTERS = {
    'alpha': 'α', 'beta': 'β', 'gamma': 'γ', 'delta': 'δ', 'epsilon': 'ϵ',
    'varepsilon': 'ε', 'zeta': 'ζ', 'eta': 'η', 'theta': 'θ',
    'vartheta': 'ϑ', 'iota': 'ι', 'kappa': 'κ', 'lambda': 'λ', 'mu': 'μ',
    'nu': 'ν', 'xi': 'ξ', 'pi': 'π', 'varpi': 'ϖ', 'rho': 'ρ',
    'varrho': 'ϱ', 'sigma': 'σ', 'varsigma': 'ς', 'tau': 'τ',
    'upsilon': 'υ', 'phi': 'ϕ', 'varphi': 'φ', 'chi': 'χ', 'psi': 'ψ',
    'omega': 'ω', 'ell': 'ℓ', 'partial': '∂'
}  # yapf: disable
# Identifiers that LaTeX sets upright.
_UPRIGHT = {
    'Gamma': 'Γ', 'Delta': 'Δ', 'Theta': 'Θ', 'Lambda': 'Λ', 'Xi': 'Ξ',
    'Pi': 'Π', 'Sigma': 'Σ', 'Upsilon': 'Υ', 'Phi': 'Φ', 'Psi': 'Ψ',
    'Omega': 'Ω', 'infty': '∞', 'emptyset': '∅', 'varnothing': '∅',
    'nabla': '∇', 'aleph': 'ℵ'
}  # yapf: disable
_OPERATORS = {
    'le': '≤', 'leq': '≤', 'ge': '≥', 'geq': '≥', 'ne': '≠', 'neq': '≠',
    'lt': '<', 'gt': '>', 'approx': '≈', 'sim': '∼', 'simeq': '≃',
    'equiv': '≡', 'cong': '≅', 'propto': '∝', 'll': '≪', 'gg': '≫',
    'prec': '≺', 'succ': '≻', 'preceq': '⪯', 'succeq': '⪰', 'to': '→',
    'rightarrow': '→', 'leftarrow': '←', 'gets': '←', 'leftrightarrow': '↔',
    'Rightarrow': '⇒', 'Leftarrow': '⇐', 'Leftrightarrow': '⇔',
    'implies': '⟹', 'iff': '⟺', 'mapsto': '↦', 'in': '∈', 'notin': '∉',
    'ni': '∋', 'subset': '⊂', 'subseteq': '⊆', 'supset': '⊃',
    'supseteq': '⊇', 'cup': '∪', 'cap': '∩', 'setminus': '∖', 'times': '×',
    'cdot': '⋅', 'div': '÷', 'pm': '±', 'mp': '∓', 'ast': '∗', 'star': '⋆',
    'circ': '∘', 'bullet': '∙', 'oplus': '⊕', 'otimes': '⊗', 'cdots': '⋯',
    'ldots': '…', 'dots': '…', 'vdots': '⋮', 'ddots': '⋱', 'forall': '∀',
    'exists': '∃', 'neg': '¬', 'lnot': '¬', 'land': '∧', 'wedge': '∧',
    'lor': '∨', 'vee': '∨', 'mid': '∣', 'parallel': '∥', 'perp': '⊥',
    'colon': ':', '%': '%', '$': '$', '#': '#', '&': '&', '_': '_'
}  # yapf: disable
# Brackets keep their size unless \left or \right sizes them.
_BRACKETS = {
    'langle': '⟨', 'rangle': '⟩', 'lfloor': '⌊', 'rfloor': '⌋',
    'lceil': '⌈', 'rceil': '⌉', 'vert': '|', 'lvert': '|', 'rvert': '|',
    'Vert': '‖', 'lVert': '‖', 'rVert': '‖', '{': '{', '}': '}', '|': '‖'
}  # yapf: disable
_BRACKET_CHARACTERS = '()[]{}|/‖⟨⟩⌊⌋⌈⌉'
_LARGE = {
    'sum': '∑', 'prod': '∏', 'coprod': '∐', 'int': '∫', 'oint': '∮',
    'bigcup': '⋃', 'bigcap': '⋂'
}  # yapf: disable
_FUNCTIONS = {
    name: name
    for name in ('arg', 'cos', 'cosh', 'cot', 'deg', 'det', 'dim', 'exp', 'gcd',
                 'inf', 'ker', 'lg', 'lim', 'ln', 'log', 'max', 'min', 'Pr',
                 'sin', 'sinh', 'sup', 'tan', 'tanh')
} | {
    'liminf': 'lim inf',
    'limsup': 'lim sup'
}
_SPACES = {
    ',': '0.1667em', ':': '0.2222em', '>': '0.2222em', ';': '0.2778em',
    '!': '0em', ' ': '0.25em', 'quad': '1em', 'qquad': '2em'
}  # yapf: disable
# An accent: its mark, and whether the mark spans the whole base.
_ACCENTS = {
    'hat': ('^', False), 'bar': ('ˉ', False), 'tilde': ('~', False),
    'vec': ('→', False), 'dot': ('˙', False), 'overline': ('‾', True)
}  # yapf: disable
# What a character stands for, where it is not itself.
_CHARACTERS = {'-': '−', '*': '∗', "'": '′'}
# Characters that LaTeX reads as commands in a formula.
_RESERVED = '%#&'
# The double-struck capitals that are not at their place in the block of
# mathematical letters, which starts at 𝔸.
_DOUBLE_STRUCK = {
    'C': 'ℂ', 'H': 'ℍ', 'N': 'ℕ', 'P': 'ℙ', 'Q': 'ℚ', 'R': 'ℝ', 'Z': 'ℤ'
}  # yapf: disable
_DIGITS = '0123456789'
_NUMBER = re.compile(r'[0-9]+(?:\.[0-9]+)?')
_COMMAND = re.compile(r'\\([A-Za-z]+|.)', re.S)
_NORMAL_SPACE = _SPACES[' ']
_FENCE = re.compile(r' {0,3}(`{3,}|~{3,})')
# How much text around a stray dollar sign a message quotes.
_CONTEXT = 20


def _simple(name: str) -> Token | None:
    """Returns the token that a command without arguments stands for."""
    if name in _LETTERS:
        return Token(IDENTIFIER, _LETTERS[name])
    if name in _UPRIGHT:
        return Token(IDENTIFIER, _UPRIGHT[name], upright=True)
    if name in _OPERATORS:
        return Token(OPERATOR, _OPERATORS[name])
    if name in _BRACKETS:
        return Token(OPERATOR, _BRACKETS[name], stretchy=False)
    if name in _LARGE:
        return Token(OPERATOR, _LARGE[name], large=True)
    if name in _SPACES:
        return Token(SPACE, _SPACES[name])
    return None


def _is_capital_greek(char: str) -> bool:
    return unicodedata.name(char, '').startswith('GREEK CAPITAL')


def _double_struck(text: str) -> str:
    found = []
    for char in text:
        if char in _DOUBLE_STRUCK:
            found.append(_DOUBLE_STRUCK[char])
        elif 'A' <= char <= 'Z':
            found.append(chr(ord('𝔸') + ord(char) - ord('A')))
        else:
            raise FormulaError(f'"\\mathbb" of "{char}", which is not a '
                               'capital letter')
    return ''.join(found)


class _Parser:
    """Reads one formula."""

    def __init__(self, source: str):
        self._source = source
        self._at = 0

    def formula(self) -> Row:
        """Returns the tree of the whole formula."""
        return self._row(None)

    def _peek(self) -> str:
        return self._source[self._at:self._at + 1]

    def _skip_spaces(self) -> None:
        while self._peek() and self._peek().isspace():
            self._at += 1

    def _command_at(self) -> str | None:
        match = _COMMAND.match(self._source, self._at)
        return match[1] if match else None

    def _row(self, closing: str | None) -> Row:
        """Reads nodes up to a closing brace, a \\right or the end."""
        items: list[Node] = []
        # Whether the last item is the name of a function, which is followed
        # by its application once its scripts are read.
        function = False
        while True:
            self._skip_spaces()
            char = self._peek()
            ends = (not char or char == '}' or
                    char == '\\' and self._command_at() == 'right')
            if ends:
                return self._close(closing, char, items)
            if char in '_^':
                self._at += 1
                self._script(items, char)
                continue
            node, is_function = self._atom()
            if function:
                items.append(Token(OPERATOR, APPLY))
            items.append(node)
            function = is_function

    def _close(self, closing: str | None, char: str, items: list) -> Row:
        found = '\\right' if char == '\\' else char or None
        if found != closing:
            if found is None:
                raise FormulaError(f'a missing "{closing}"')
            if found == '\\right':
                raise FormulaError('a "\\right" without "\\left"')
            raise FormulaError('a "}" that closes nothing')
        if found == '}':
            self._at += 1
        return Row(tuple(items))

    def _script(self, items: list, mark: str) -> None:
        """Attaches a subscript or a superscript to the last item."""
        base = items.pop() if items else Row(())
        script = self._argument(script=True)
        slot = 'sub' if mark == '_' else 'sup'
        if isinstance(base, Scripts):
            if getattr(base, slot) is not None:
                kind = 'subscript' if mark == '_' else 'superscript'
                raise FormulaError(f'a double {kind}')
            items.append(dataclasses.replace(base, **{slot: script}))
        else:
            items.append(
                Scripts(base, **{
                    'sub': None,
                    'sup': None,
                    slot: script
                }))

    def _argument(self, script: bool = False) -> Node:
        """Reads the argument of a command or of a script."""
        self._skip_spaces()
        char = self._peek()
        if not char or char in '}_^':
            raise FormulaError('a missing argument')
        if char == '{':
            self._at += 1
            return self._row('}')
        if script and char in '([':
            raise FormulaError(f'a script of a single "{char}": put the script '
                               'in braces')
        if char in _DIGITS:
            self._at += 1
            if script and self._peek() and self._peek() in _DIGITS:
                raise FormulaError('a script of one digit followed by another: '
                                   'put the number in braces')
            return Token(NUMBER, char)
        node, _ = self._atom()
        return node

    def _atom(self) -> tuple[Node, bool]:
        """Reads one node; also whether it is the name of a function."""
        char = self._peek()
        if char == '{':
            self._at += 1
            return self._row('}'), False
        if char == '\\':
            return self._command()
        if char in _DIGITS:
            match = _NUMBER.match(self._source, self._at)
            self._at = match.end()
            return Token(NUMBER, match[0]), False
        self._at += 1
        if char in _RESERVED:
            raise FormulaError(f'a "{char}", which LaTeX reads as a command: '
                               f'write "\\{char}"')
        if char == '~':
            return Token(SPACE, _NORMAL_SPACE), False
        if char.isalpha():
            return Token(IDENTIFIER, char,
                         upright=_is_capital_greek(char)), False
        if char in '∞∅∇ℵ':
            return Token(IDENTIFIER, char, upright=True), False
        char = _CHARACTERS.get(char, char)
        stretchy = False if char in _BRACKET_CHARACTERS else None
        return Token(OPERATOR, char, stretchy=stretchy), False

    def _command(self) -> tuple[Node, bool]:
        name = self._command_at()
        if name is None:
            raise FormulaError('a "\\" at the end')
        self._at += 1 + len(name)
        token = _simple(name)
        if token is not None:
            return token, False
        if name in _FUNCTIONS:
            return Token(IDENTIFIER, _FUNCTIONS[name]), True
        if name in ('frac', 'dfrac', 'tfrac'):
            return Fraction(self._argument(), self._argument()), False
        if name == 'sqrt':
            index = self._index()
            return Root(self._argument(), index), False
        if name in _ACCENTS:
            mark, stretchy = _ACCENTS[name]
            return Accent(self._argument(), mark, stretchy), False
        if name == 'left':
            return self._fenced(), False
        named = {
            'text': lambda text: Token(TEXT, text),
            'mathrm': lambda text: Token(IDENTIFIER, text, upright=True),
            'operatorname': lambda text: Token(IDENTIFIER, text, upright=True),
            'mathbb': lambda text: Token(IDENTIFIER, _double_struck(text)),
        }.get(name)
        if named is not None:
            return named(self._braced_text()), name == 'operatorname'
        raise FormulaError(f'an unknown command "\\{name}"')

    def _braced_text(self) -> str:
        """Reads an argument that is text in braces."""
        self._skip_spaces()
        if self._peek() != '{':
            raise FormulaError('a command whose text is not in braces')
        close = self._source.find('}', self._at)
        if close < 0:
            raise FormulaError('a missing "}"')
        text = self._source[self._at + 1:close]
        if '{' in text or '\\' in text:
            raise FormulaError('text in braces that holds "{" or "\\"')
        self._at = close + 1
        return text

    def _index(self) -> Node | None:
        """Reads the index of a root in brackets, if there is one."""
        self._skip_spaces()
        if self._peek() != '[':
            return None
        close = self._source.find(']', self._at)
        if close < 0:
            raise FormulaError('a missing "]"')
        index = _Parser(self._source[self._at + 1:close]).formula()
        self._at = close + 1
        return index

    def _delimiter(self, command: str) -> Token | None:
        """Reads what follows \\left or \\right; None for "."."""
        self._skip_spaces()
        char = self._peek()
        if char == '\\':
            name = self._command_at() or ''
            self._at += 1 + len(name)
            if name not in _BRACKETS:
                raise FormulaError(f'"\\{name}" after "\\{command}", which '
                                   'is not a delimiter')
            return Token(OPERATOR, _BRACKETS[name], stretchy=True)
        self._at += 1
        if char == '.':
            return None
        if not char or char not in '()[]|/':
            raise FormulaError(f'a "\\{command}" without a delimiter')
        return Token(OPERATOR, char, stretchy=True)

    def _fenced(self) -> Row:
        """Reads what \\left opens, up to its \\right."""
        opening = self._delimiter('left')
        inner = self._row('\\right')
        self._at += len('\\right')
        closing = self._delimiter('right')
        return Row(
            tuple(
                item for item in (opening, inner, closing) if item is not None))


def parse(source: str) -> Row:
    """Returns the tree of a formula.

    Args:
        source: The formula, without its dollar signs.

    Raises:
        FormulaError: The formula is outside the subset.
    """
    return _Parser(source).formula()


def end(text: str, start: int) -> int | None:
    """Returns the position after the formula that a dollar sign opens.

    Args:
        text: Text whose escapes are not resolved yet.
        start: The position of a "$".

    Returns:
        The position after the closing "$", or None if the "$" opens no
        formula. A formula holds no backtick, so that it never ends inside
        code.
    """
    first = text[start + 1:start + 2]
    if not first or first.isspace() or first == '$':
        return None
    at = start + 1
    while at < len(text):
        if text[at] == '\\':
            at += 2
            continue
        if text[at] == '`':
            return None
        if text[at] == '$':
            after = text[at + 1:at + 2]
            if text[at - 1].isspace() or after and after in _DIGITS:
                return None
            return at + 1
        at += 1
    return None


def _paragraphs(text: str) -> Iterator[str]:
    """Yields each paragraph outside fenced code, on one line."""
    lines: list[str] = []
    fence = None
    for line in text.splitlines():
        match = _FENCE.match(line)
        if fence is not None:
            if match and match[1][0] == fence[0] and len(
                    match[1]) >= len(fence) and not line[match.end():].strip():
                fence = None
            continue
        if match:
            fence = match[1]
        elif line.strip():
            lines.append(line.strip())
            continue
        if lines:
            yield ' '.join(lines)
            lines = []
    if lines:
        yield ' '.join(lines)


def _after_code(text: str, start: int) -> int:
    """Returns the position after the code that backticks open."""
    length = len(text[start:]) - len(text[start:].lstrip('`'))
    at = start + length
    while at < len(text):
        run = len(text[at:]) - len(text[at:].lstrip('`'))
        if run == length:
            return at + run
        at += max(run, 1)
    return start + length


def problems(text: str) -> list[str]:
    """Checks the formulas of a Markdown text.

    Args:
        text: The text.

    Returns:
        One message per formula outside the subset and per "$" that opens
        no formula.
    """
    found = []
    for paragraph in _paragraphs(text):
        at = 0
        while at < len(paragraph):
            char = paragraph[at]
            if char == '\\':
                at += 2
            elif char == '`':
                at = _after_code(paragraph, at)
            elif char != '$':
                at += 1
            elif (stop := end(paragraph, at)) is None:
                context = paragraph[max(at - _CONTEXT, 0):at + _CONTEXT]
                found.append(f'a "$" that opens no formula, in "{context}": '
                             'write "\\$" for a dollar sign')
                at += 1
            else:
                source = paragraph[at + 1:stop - 1]
                try:
                    parse(source)
                except FormulaError as error:
                    found.append(f'the formula "${source}$" has {error}')
                at = stop
    return found
