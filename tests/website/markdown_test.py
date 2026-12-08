"""Tests for the Markdown and the HTML of loopgt.website."""

import unittest

from loopgt.website import markdown
from loopgt.website import markup
from loopgt.website import text


class InlineTest(unittest.TestCase):
    """Text inside a block."""

    def _check(self, source, expected, resolve=markdown.web_only):
        self.assertEqual(str(markdown.inline(source, resolve)), expected)

    def test_emphasis_and_code(self):
        for source, expected in (('**a** and *b*',
                                  '<strong>a</strong> and <em>b</em>'),
                                 ('_b_ a_i b_j', '<em>b</em> a_i b_j'),
                                 ('`a*b*c` `` a`b ``',
                                  '<code>a*b*c</code> <code>a`b</code>'),
                                 ('**a `**` b**', '<strong>a <code>**'
                                  '</code> b</strong>'),
                                 ('2 * 3 * 4', '2 * 3 * 4'), ('a ` b', 'a ` b'),
                                 ('**a', '**a'), (r'\*a\* \`',
                                                  '*a* `'), ('a\n  b', 'a b')):
            with self.subTest(source=source):
                self._check(source, expected)

    def test_links(self):
        self._check('[a `b`](https://x.y/z)',
                    '<a href="https://x.y/z">a <code>b</code></a>')
        self._check('[a](b.md)', 'a')
        self._check('[a](b(c).md) d', '<a href="/b(c).md">a</a> d',
                    lambda address: f'/{address}')
        self._check(
            '<https://x.y> https://x.y/z.',
            '<a href="https://x.y">https://x.y</a> '
            '<a href="https://x.y/z">https://x.y/z</a>.')
        self._check('(https://x.y/(a))',
                    '(<a href="https://x.y/(a)">https://x.y/(a)</a>)')
        self._check('[a] (b)', '[a] (b)')
        self._check('[a](https://x.y "title")', '<a href="https://x.y">a</a>')

    def test_a_document_cannot_add_markup(self):
        for source in ('<script>x</script>', '[a](javascript:alert(1))',
                       '[a](data:text/html,x)', '`<b>`', '&lt;b&gt;',
                       '[<img src=x>](b.md)', '[a](https://x.y/"onclick="z)'):
            with self.subTest(source=source):
                shown = str(markdown.inline(source))
                self.assertNotIn('<script', shown)
                self.assertNotIn('<img', shown)
                self.assertNotIn('<b>', shown)
                self.assertNotIn('javascript:', shown)
                self.assertNotIn('"onclick', shown)
        self.assertEqual(str(markdown.inline('&lt;')), '&amp;lt;')

    def test_plain(self):
        self.assertEqual(markdown.plain('**a** < `b` [c](https://x.y) & d'),
                         'a < b c & d')
        self.assertEqual(
            markdown.plain('a? [c](https://x.y), [d](https://x.z)', False),
            'a? ,')


class FormulaTest(unittest.TestCase):
    """Formulas inside text."""

    def test_a_formula_becomes_mathml(self):
        found = str(markdown.inline('The bound $27/19$.'))
        self.assertTrue(found.startswith('The bound <math><semantics><mrow>'))
        self.assertTrue(found.endswith('</semantics></math>.'))
        self.assertNotIn('$', found)

    def test_markup_inside_a_formula_is_not_markdown(self):
        found = str(markdown.inline('*a $x_i * y_j$ b* [c $]$](http://d.e)'))
        self.assertTrue(found.startswith('<em>a <math>'))
        self.assertIn('<msub><mi>x</mi><mi>i</mi></msub>', found)
        self.assertIn('</math> b</em> <a href="http://d.e">c <math>', found)

    def test_text_that_holds_no_formula(self):
        for source, expected in (('$5 and $6',
                                  '$5 and $6'), ('`$x$`', '<code>$x$</code>'),
                                 (r'\$x$', '$x$'), ('$ x $', '$ x $')):
            with self.subTest(source=source):
                self.assertEqual(str(markdown.inline(source)), expected)

    def test_a_formula_outside_the_subset_is_code(self):
        self.assertEqual(str(markdown.inline('It is $x_{i$.')),
                         'It is <code>$x_{i$</code>.')

    def test_plain_text_writes_the_formula_in_unicode(self):
        self.assertEqual(markdown.plain('Bound $a_e k$, *now* [$x$](y)'),
                         'Bound aₑ k, now x')
        self.assertEqual(markdown.plain('$N \\ge 5$ players'), 'N ≥ 5 players')

    def test_plain_text_for_agents_keeps_the_formula(self):
        self.assertEqual(
            markdown.plain('Bound $a_e k$, *now* [$x$](y)', sources=True),
            'Bound a_e k, now x')


class BlockTest(unittest.TestCase):
    """Blocks of a document."""

    def _check(self, source, expected, **options):
        self.assertEqual(
            str(markdown.render(source, **options)).replace('\n', ''), expected)

    def test_headings(self):
        self._check('# A `b`\n\n## C', '<h1>A <code>b</code></h1><h2>C</h2>')
        self._check('# A\ntext',
                    '<h3 id="a">A</h3><p>text</p>',
                    level=2,
                    anchors=True)

    def test_lists(self):
        self._check('*   a\n    b\n*   c', '<ul><li>a b</li><li>c</li></ul>')
        self._check('1.  a\n2.  b', '<ol><li>a</li><li>b</li></ol>')
        self._check('3.  a', '<ol start="3"><li>a</li></ol>')
        self._check('*   a\n    *   b\n        c\n    *   d',
                    '<ul><li>a<ul><li>b c</li><li>d</li></ul></li></ul>')
        self._check('*   a\n\n*   b',
                    '<ul><li><p>a</p></li><li><p>b</p></li></ul>')
        self._check('*   a\n\n    b', '<ul><li><p>a</p><p>b</p></li></ul>')
        self._check('*   a\nlazy\n\nafter', '<ul><li>a lazy</li></ul>'
                    '<p>after</p>')
        self._check('text\n*   a', '<p>text</p><ul><li>a</li></ul>')
        self._check('in\n1994. It', '<p>in 1994. It</p>')

    def test_code(self):
        self._check('```lean\na < b\n  c\n```\nd',
                    '<pre><code>a &lt; b  c</code></pre><p>d</p>')
        self._check('    a\n    b\n\nc', '<pre><code>ab</code></pre><p>c</p>')
        self._check('*   a\n\n    ```\n    b\n    ```',
                    '<ul><li><p>a</p><pre><code>b</code></pre></li></ul>')
        self._check('```\nno end', '<pre><code>no end</code></pre>')

    def test_tables_quotes_and_rules(self):
        self._check(
            '| a | b |\n|---|---|\n| `c` \\| d | e |\n\nf',
            '<div class="scroll"><table><thead><tr><th>a</th><th>b</th></tr>'
            '</thead><tbody><tr><td><code>c</code> | d</td><td>e</td></tr>'
            '</tbody></table></div><p>f</p>')
        self._check('> a\n> b', '<blockquote><p>a b</p></blockquote>')
        self._check('a\n\n---\n\nb', '<p>a</p><hr><p>b</p>')
        self._check('a | b', '<p>a | b</p>')


class MarkupTest(unittest.TestCase):
    """HTML that is escaped unless it was built here."""

    def test_elements(self):
        self.assertEqual(
            markup.el('a',
                      '<',
                      markup.el('b', '&'),
                      None, ['x', ('y',)],
                      href='"',
                      class_='c',
                      aria_label='l',
                      hidden=True,
                      title=None,
                      open=False),
            '<a href="&quot;" class="c" aria-label="l" hidden>&lt;'
            '<b>&amp;</b>xy</a>')
        self.assertEqual(markup.el('meta', name='a'), '<meta name="a">')

    def test_join(self):
        self.assertEqual(markup.join('<', markup.Html('<b>'), sep='>'),
                         '&lt;&gt;<b>')
        self.assertIsInstance(markup.join('a'), markup.Html)


class TextTest(unittest.TestCase):
    """Small helpers."""

    def test_fold(self):
        self.assertEqual(text.fold('  Bilò & Schäfer: 5/(2+3s) “PoA”'),
                         'bilo schafer 5 2 3s poa')
        self.assertEqual(text.fold('ε-Ωψ'), 'ε ωψ')

    def test_slug(self):
        self.assertEqual(text.slug('Bilò: A “tool” (2)'), 'bilo-a-tool-2')

    def test_listing_and_count(self):
        self.assertEqual(text.listing([]), '')
        self.assertEqual(text.listing(['a', 'b', 'c']), 'a, b and c')
        self.assertEqual(text.count(1, 'result'), '1 result')
        self.assertEqual(text.count(0, 'result'), '0 results')


if __name__ == '__main__':
    unittest.main()
