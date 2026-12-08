"""Renders a formula of the records as MathML, or as plain text.

Browsers lay MathML out themselves, so the site loads no script and no font
for formulas. ``loopgt.records.formulas`` defines what a formula may
hold. Where markup cannot stand, as in a page's title or its description,
``text`` writes a formula in Unicode: ``N \\ge 5`` as ``N ≥ 5``.
"""

import re

from loopgt.records import formulas
from loopgt.website import markup
from loopgt.website.markup import el

# Says that the annotation of a formula is its LaTeX.
_LATEX = 'application/x-tex'
# Operators that LaTeX sets without space around them, as in 27/19.
_ORDINARY = frozenset('/')


def formula(source: str) -> markup.Html:
    """Returns a formula as MathML, or as code if it is outside the subset.

    Args:
        source: The formula, without its dollar signs.
    """
    try:
        tree = formulas.parse(source)
    except formulas.FormulaError:
        return el('code', f'${source}$')
    return el(
        'math',
        el('semantics', _node(tree), el('annotation', source, encoding=_LATEX)))


def _node(node: formulas.Node) -> markup.Html:
    if isinstance(node, formulas.Token):
        return _token(node)
    if isinstance(node, formulas.Row):
        return el('mrow', *(_node(item) for item in node.items))
    if isinstance(node, formulas.Scripts):
        base = _node(node.base)
        if node.sub is None:
            return el('msup', base, _node(node.sup))
        if node.sup is None:
            return el('msub', base, _node(node.sub))
        return el('msubsup', base, _node(node.sub), _node(node.sup))
    if isinstance(node, formulas.Fraction):
        return el('mfrac', _node(node.numerator), _node(node.denominator))
    if isinstance(node, formulas.Root):
        if node.index is None:
            return el('msqrt', _node(node.body))
        return el('mroot', _node(node.body), _node(node.index))
    return el('mover',
              _node(node.base),
              el('mo', node.mark, stretchy=_flag(node.stretchy)),
              accent='true')


def _token(token: formulas.Token) -> markup.Html:
    if token.kind == formulas.IDENTIFIER:
        # An identifier of several characters is upright anyway.
        upright = token.upright and len(token.text) == 1
        return el('mi', token.text, mathvariant='normal' if upright else None)
    if token.kind == formulas.NUMBER:
        return el('mn', token.text)
    if token.kind == formulas.TEXT:
        return el('mtext', token.text)
    if token.kind == formulas.SPACE:
        return el('mspace', width=token.text)
    space = '0em' if token.text in _ORDINARY else None
    return el(
        'mo',
        token.text,
        lspace=space,
        rspace=space,
        largeop='true' if token.large else None,
        stretchy=None if token.stretchy is None else _flag(token.stretchy))


def _flag(value: bool) -> str:
    return 'true' if value else 'false'


# Plain text: the scripts that Unicode has, for scripts of these alone.
_SUPERSCRIPTS = dict(zip('0123456789+−=()ni∗', '⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱ*'))
_SUBSCRIPTS = dict(
    zip('0123456789+−=()aehijklmnoprstuvx', '₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ'))
# The combining character of each accent.
_COMBINING = {
    '^': '\u0302',
    'ˉ': '\u0304',
    '~': '\u0303',
    '→': '\u20d7',
    '˙': '\u0307',
    '‾': '\u0305'
}
_OPENING = frozenset('([{⟨⌊⌈')
_CLOSING = frozenset(')]}⟩⌋⌉')
# Operators with no space around them, and those with a space after only.
_TIGHT = frozenset('/|‖′!')
_TRAILING = frozenset(',;')
# What a group needs no brackets around: a name, a number or a bracket.
_ATOM = re.compile(r'[\w.′]+|\(.*\)')


def text(source: str) -> str:
    """Returns a formula as plain text, or as it is written if it is
    outside the subset.

    Args:
        source: The formula, without its dollar signs.
    """
    try:
        tree = formulas.parse(source)
    except formulas.FormulaError:
        return source
    return _plain(tree)


def _plain(node: formulas.Node) -> str:
    if isinstance(node, formulas.Token):
        return _row((node,))
    if isinstance(node, formulas.Row):
        return _row(node.items)
    if isinstance(node, formulas.Scripts):
        found = _plain(node.base)
        if node.sub is not None:
            found += _script(_plain(node.sub), _SUBSCRIPTS, '_')
        if node.sup is not None:
            found += _script(_plain(node.sup), _SUPERSCRIPTS, '^')
        return found
    if isinstance(node, formulas.Fraction):
        return (f'{_grouped(_plain(node.numerator))}/'
                f'{_grouped(_plain(node.denominator))}')
    if isinstance(node, formulas.Root):
        found = '√' + _grouped(_plain(node.body))
        if node.index is not None:
            found = _script(_plain(node.index), _SUPERSCRIPTS, '^') + found
        return found
    mark = _COMBINING.get(node.mark, '')
    return ''.join(
        char + mark if char.strip() else char for char in _plain(node.base))


def _grouped(found: str) -> str:
    """Returns a group of a fraction or a root, in brackets unless it is
    one name, one number or already in brackets."""
    return found if _ATOM.fullmatch(found) else f'({found})'


def _script(found: str, table: dict[str, str], sign: str) -> str:
    """Returns a script, without spaces, in Unicode where each of its
    characters has one, else after its sign: ``^(k−1)``."""
    found = found.replace(' ', '')
    if found and all(char in table for char in found):
        return ''.join(table[char] for char in found)
    return sign + (found if len(found) == 1 else f'({found})')


def _row(items: tuple[formulas.Node, ...]) -> str:
    """Returns a row as text: a space around a binary operator, none after
    a unary one or inside brackets."""
    out = ''
    # Whether what comes next starts a term: at the start, after an
    # opening bracket or after an operator.
    starts = True
    # Whether a term that follows is set apart by a space: after a script,
    # as in ``xᵢ yⱼ``, or after a function's name, as in ``max x``.
    apart = False
    for item in items:
        opens = isinstance(item, formulas.Token) and (item.kind
                                                      == formulas.OPERATOR)
        if apart and not opens:
            out += ' '
        apart = False
        if not isinstance(item, formulas.Token):
            out += _plain(item)
            starts = False
            apart = isinstance(item, formulas.Scripts)
            continue
        word = item.text
        if item.kind == formulas.SPACE:
            out += ' '
        elif item.kind != formulas.OPERATOR:
            out += word
            starts = False
        elif word == formulas.APPLY:
            apart = True
        elif word in _OPENING or word in _TIGHT:
            out += word
            starts = word != '′'
        elif word in _CLOSING:
            out = out.rstrip() + word
            starts = False
        elif word in _TRAILING:
            out = out.rstrip() + word + ' '
            starts = True
        elif starts or item.large:
            out += word
            starts = True
        else:
            out = out.rstrip() + f' {word} '
            starts = True
    return ' '.join(out.split())
