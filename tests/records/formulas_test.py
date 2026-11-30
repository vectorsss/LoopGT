"""Tests for loopgt.records.formulas.

Formulas in LaTeX between dollar signs.
"""

import re
import unittest

from loopgt.records import formulas
from loopgt.records.formulas import Accent
from loopgt.records.formulas import Fraction
from loopgt.records.formulas import Root
from loopgt.records.formulas import Row
from loopgt.records.formulas import Scripts
from loopgt.records.formulas import Token


def _i(text, **fields):
    return Token(formulas.IDENTIFIER, text, **fields)


def _n(text):
    return Token(formulas.NUMBER, text)


def _o(text, **fields):
    return Token(formulas.OPERATOR, text, **fields)


def _row(*items):
    return Row(tuple(items))


class EndTest(unittest.TestCase):
    """Which dollar sign opens a formula, and where it ends."""

    def test_a_formula(self):
        for text, expected in (('$x$', 3), ('$x$ and $y$', 3), ('a $x_i$.', 7),
                               (r'$a\$b$ c', 6)):
            with self.subTest(text=text):
                self.assertEqual(formulas.end(text, text.index('$')), expected)

    def test_no_formula(self):
        for text in ('$', '$x', '$ x$', '$x $', '$5 and $6', '$x$2', '$$x$$',
                     '$a `b$ c`'):
            with self.subTest(text=text):
                self.assertIsNone(formulas.end(text, 0))


class ParseTest(unittest.TestCase):
    """The tree of a formula."""

    def _check(self, source, *items):
        self.assertEqual(formulas.parse(source), _row(*items))

    def test_letters_numbers_and_signs(self):
        self._check('27/19', _n('27'), _o('/', stretchy=False), _n('19'))
        self._check('1.4131 - x*y', _n('1.4131'), _o('−'), _i('x'), _o('∗'),
                    _i('y'))
        self._check("f'(x)", _i('f'), _o('′'), _o('(', stretchy=False), _i('x'),
                    _o(')', stretchy=False))
        self._check('5N', _n('5'), _i('N'))

    def test_scripts(self):
        self._check('a_e k + b_e', Scripts(_i('a'), _i('e'), None), _i('k'),
                    _o('+'), Scripts(_i('b'), _i('e'), None))
        self._check('A_{-i}', Scripts(_i('A'), _row(_o('−'), _i('i')), None))
        for source in ('x_i^2', 'x^2_i'):
            with self.subTest(source=source):
                self._check(source, Scripts(_i('x'), _i('i'), _n('2')))
        self._check('x_1 0', Scripts(_i('x'), _n('1'), None), _n('0'))
        self._check('_2', Scripts(_row(), _n('2'), None))

    def test_greek_letters(self):
        self._check(r'\theta \le \Sigma', _i('θ'), _o('≤'), _i('Σ',
                                                               upright=True))
        self._check('θ Σ_i', _i('θ'),
                    Scripts(_i('Σ', upright=True), _i('i'), None))
        self._check(r'\infty', _i('∞', upright=True))

    def test_commands_with_arguments(self):
        self._check(r'\frac{a}{b}', Fraction(_row(_i('a')), _row(_i('b'))))
        self._check(r'\frac12', Fraction(_n('1'), _n('2')))
        self._check(r'\sqrt{2}', Root(_row(_n('2')), None))
        self._check(r'\sqrt[3]{x}', Root(_row(_i('x')), _row(_n('3'))))
        self._check(r'\hat{x}', Accent(_row(_i('x')), '^', False))
        self._check(r'\overline x', Accent(_i('x'), '‾', True))

    def test_names(self):
        self._check(r'\max_i x', Scripts(_i('max'), _i('i'), None),
                    _o(formulas.APPLY), _i('x'))
        self._check(r'\operatorname{PoA}(G)', _i('PoA', upright=True),
                    _o(formulas.APPLY), _o('(', stretchy=False), _i('G'),
                    _o(')', stretchy=False))
        self._check(r'\mathrm{Sum}(A)', _i('Sum', upright=True),
                    _o('(', stretchy=False), _i('A'), _o(')', stretchy=False))
        self._check(r'\mathbb{R} \mathbb{A}', _i('ℝ'), _i('𝔸'))
        self._check(r'x \text{if } y', _i('x'), Token(formulas.TEXT, 'if '),
                    _i('y'))

    def test_brackets(self):
        self._check(
            r'\left( \frac{a}{b} \right]',
            _row(_o('(', stretchy=True),
                 _row(Fraction(_row(_i('a')), _row(_i('b')))),
                 _o(']', stretchy=True)))
        self._check(r'\left. x \right\rangle',
                    _row(_row(_i('x')), _o('⟩', stretchy=True)))
        self._check(r'\langle x \rangle \to y', _o('⟨', stretchy=False),
                    _i('x'), _o('⟩', stretchy=False), _o('→'), _i('y'))

    def test_spaces_and_escapes(self):
        space = formulas.SPACE
        self._check(r'a\,b~c', _i('a'), Token(space, '0.1667em'), _i('b'),
                    Token(space, '0.25em'), _i('c'))
        self._check(r'\% \$ \{', _o('%'), _o('$'), _o('{', stretchy=False))

    def test_what_is_refused(self):
        for source, message in (
            ('x_{i', 'a missing "}"'),
            ('x}', 'a "}" that closes nothing'),
            (r'\foo', r'an unknown command "\foo"'),
            ('x_i_j', 'a double subscript'),
            ('x^2^3', 'a double superscript'),
            ('2^(k-1)', 'a script of a single "("'),
            ('x_10', 'a script of one digit followed by another'),
            ('50%', r'write "\%"'),
            ('x^', 'a missing argument'),
            (r'\frac{a}', 'a missing argument'),
            (r'\left( x', r'a missing "\right"'),
            (r'x \right)', r'a "\right" without "\left"'),
            (r'\left< x \right>', r'a "\left" without a delimiter'),
            (r'\mathbb{x}', 'not a capital letter'),
            (r'\text x', 'a command whose text is not in braces'),
            ('x\\', r'a "\" at the end'),
        ):
            with self.subTest(source=source):
                with self.assertRaisesRegex(formulas.FormulaError,
                                            re.escape(message)):
                    formulas.parse(source)


class ProblemsTest(unittest.TestCase):
    """The formulas of a Markdown text."""

    def test_good_text(self):
        text = ('A bound $27/19$ and `$code$` and \\$5.\n\n'
                '*   **Lower bound.** $x +\n    y$, above $1$.\n\n'
                '```\n$not a formula\n```\n')
        self.assertEqual(formulas.problems(text), [])

    def test_a_formula_outside_the_subset(self):
        self.assertEqual(formulas.problems('It is $x_{i$.'),
                         ['the formula "$x_{i$" has a missing "}"'])

    def test_a_dollar_sign_that_opens_no_formula(self):
        found = formulas.problems('It costs $5.')
        self.assertEqual(len(found), 1)
        self.assertIn('a "$" that opens no formula, in "It costs $5."',
                      found[0])
        self.assertIn(r'write "\$"', found[0])


if __name__ == '__main__':
    unittest.main()
