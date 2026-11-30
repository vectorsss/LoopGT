"""Renders a formula of the records as MathML.

Browsers lay MathML out themselves, so the site loads no script and no font
for formulas. ``loopgt.records.formulas`` defines what a formula may
hold.
"""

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
