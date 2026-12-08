"""Tests for what the site says about agents: once, on the method page."""

import pathlib
import re

from loopgt.website import build
from loopgt.website import wording
from tests import website_fixture as fixture

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]


def _text(html: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', html).split())


class StatementsTest(fixture.SiteTestCase):
    """Agents are named once on each page, and explained on the method page."""

    def setUp(self):
        super().setUp()
        self.files = build.files(self.corpus())

    def test_no_page_has_a_banner(self):
        for path, content in self.files.items():
            if path.endswith(('.html', '.css')):
                with self.subTest(path=path):
                    self.assertNotIn('banner', content)

    def test_the_footer_links_to_the_method(self):
        # The page for a missing address has full addresses.
        sentence = re.compile(
            re.escape(wording.AGENTS_WROTE) +
            f'<a href="(?:(?:\\.\\./)*|{re.escape(wording.pages_url())})'
            r'method\.html">the method</a>\.')
        for path, content in self.files.items():
            if path.endswith('.html'):
                with self.subTest(path=path):
                    footer = content[content.index('<footer'):]
                    self.assertRegex(footer, sentence)
                    self.assertEqual(
                        _text(footer).lower().count('agent'), 1, footer)

    def test_the_method_explains_what_agents_judge(self):
        method = ' '.join(
            (_REPO_ROOT / 'docs' / 'method.md').read_text().split())
        for words in ('## What agents judge', '**Faithfulness.**',
                      'a bound in an open question is a lead, not a baseline',
                      'The summary of each result', 'The badges beside each '
                      'model and each result say whether that has happened'):
            self.assertIn(words, method)
        self.assertIn('How it works', _text(self.files['method.html']))

    def test_badges_and_labels_stay(self):
        result = _text(self.files['results/better_bound.html'])
        self.assertIn('Statement reviewed by an agent, not a human', result)
        self.assertNotIn(wording.NOT_REVIEWED, result)
        model = _text(self.files['models/toy.html'])
        self.assertEqual(model.count(wording.NOT_REVIEWED), 2)
        self.assertIn('Model review: Agent', model)
        questions = _text(self.files['questions.html'])
        self.assertNotIn(wording.NOT_REVIEWED + '.', questions)
