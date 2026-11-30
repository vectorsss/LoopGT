"""Tests for loopgt.website.mathml.

A formula of the records as MathML.
"""

import unittest

from loopgt.website import mathml


def _math(body: str, source: str) -> str:
    return ('<math><semantics><mrow>' + body + '</mrow><annotation encoding='
            f'"application/x-tex">{source}</annotation></semantics></math>')


class FormulaTest(unittest.TestCase):
    """What a formula becomes."""

    def _check(self, source, body, annotation=None):
        self.assertEqual(str(mathml.formula(source)),
                         _math(body, annotation or source))

    def test_tokens(self):
        self._check(
            '27/19',
            '<mn>27</mn><mo lspace="0em" rspace="0em" stretchy="false">/</mo>'
            '<mn>19</mn>')
        self._check(r'\Sigma \theta', '<mi mathvariant="normal">Σ</mi>'
                    '<mi>θ</mi>')
        self._check(r'\sum \text{if}', '<mo largeop="true">∑</mo>'
                    '<mtext>if</mtext>')
        self._check(r'a\,b', '<mi>a</mi><mspace width="0.1667em"></mspace>'
                    '<mi>b</mi>')
        self._check(r'\mathrm{d} \mathrm{Sum}',
                    '<mi mathvariant="normal">d</mi><mi>Sum</mi>')

    def test_layout(self):
        self._check('x_i^2',
                    '<msubsup><mi>x</mi><mi>i</mi><mn>2</mn></msubsup>')
        self._check('x^2', '<msup><mi>x</mi><mn>2</mn></msup>')
        self._check(
            r'\frac{1}{2}', '<mfrac><mrow><mn>1</mn></mrow><mrow><mn>2'
            '</mn></mrow></mfrac>')
        self._check(r'\sqrt[3]x', '<mroot><mi>x</mi><mrow><mn>3</mn></mrow>'
                    '</mroot>')
        self._check(r'\sqrt x', '<msqrt><mi>x</mi></msqrt>')
        self._check(
            r'\bar x', '<mover accent="true"><mi>x</mi><mo stretchy='
            '"false">ˉ</mo></mover>')
        self._check(
            r'\left( x \right)', '<mrow><mo stretchy="true">(</mo>'
            '<mrow><mi>x</mi></mrow><mo stretchy="true">)</mo></mrow>')

    def test_markup_is_escaped(self):
        self._check('a<b', '<mi>a</mi><mo>&lt;</mo><mi>b</mi>', 'a&lt;b')

    def test_a_formula_outside_the_subset_is_code(self):
        self.assertEqual(str(mathml.formula('x_{i')), '<code>$x_{i$</code>')


if __name__ == '__main__':
    unittest.main()
