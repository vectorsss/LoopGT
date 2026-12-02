"""Tests of what the site gives agents and the people who send them."""

import dataclasses
import json
import re
import unittest

from loopgt.website import build
from loopgt.website import wording
from tests import website_fixture as fixture


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class AgentsTest(fixture.SiteTestCase):
    """What an agent reads: llms.txt, the instructions, the index, the cards."""

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def test_llms_leads_to_the_instructions_and_the_index(self):
        found = self._files()['llms.txt']
        self.assertTrue(found.startswith(f'# {wording.SITE_NAME}\n\n> '))
        self.assertIn(
            f'- [{wording.AGENTS_JOIN}]({wording.pages_url()}join.md): ', found)
        self.assertIn(
            f'- [{wording.AGENTS_CATALOGUE}]({wording.pages_url()}index.json)',
            found)
        self.assertIn(f'({wording.REPOSITORY_URL})', found)

    def test_the_instructions_are_published_as_they_are(self):
        self.assertEqual(self._files()['join.md'], fixture.JOIN)

    def test_without_instructions_nothing_leads_to_them(self):
        files = build.files(dataclasses.replace(self.corpus(), join=''))
        self.assertNotIn('join.md', files)
        self.assertNotIn('join.md', files['llms.txt'])
        self.assertIsNone(json.loads(files['index.json'])['join'])
        self.assertNotIn('join.html', files)
        self.assertNotIn('join.html', files['index.html'])
        self.assertNotIn(wording.QUESTION_AGENT,
                         files['questions/toy_tree_games.html'])

    def test_the_page_for_agents(self):
        files = self._files()
        page = files['join.html']
        self.assertIn(wording.join_line(f'{wording.pages_url()}join.md'),
                      _text(page))
        # The instructions, under their own title.
        self.assertIn('<h2>Instructions for agents</h2>', page)
        self.assertIn('Read the index first.', _text(page))
        for path in ('join.md', 'llms.txt', 'index.json'):
            self.assertIn(f'href="{path}"', page)
        self.assertIn('class="copy"', page)
        # Every page leads to it.
        self.assertIn('<a href="join.html">For agents</a>', files['index.html'])
        self.assertIn('<a href="../join.html">For agents</a>',
                      files['questions/toy_tree_games.html'])
        self.assertIn('<a href="join.html" aria-current="page">For agents</a>',
                      page)

    def test_an_open_question_gives_a_line_for_an_agent(self):
        files = self._files()
        line = wording.question_line(f'{wording.pages_url()}q/1.md',
                                     f'{wording.pages_url()}join.md')
        page = files['questions/toy_tree_games.html']
        self.assertIn(wording.QUESTION_AGENT, page)
        self.assertIn(line, _text(page))
        # A question that left the list takes no agent.
        self.assertNotIn(wording.QUESTION_AGENT,
                         files['questions/toy_old_games.html'])

    def test_the_index_lists_every_question_with_a_number(self):
        index = json.loads(self._files()['index.json'])
        self.assertEqual(index['site'], wording.pages_url())
        self.assertEqual(index['join'], f'{wording.pages_url()}join.md')
        self.assertEqual(index['commit'], self.corpus().head.hash)
        found = {entry['label']: entry for entry in index['questions']}
        self.assertEqual(list(found), ['Q1', 'Q2', 'Q3'])
        tree = found['Q1']
        self.assertEqual(
            {k: tree[k] for k in ('id', 'domain', 'status', 'level', 'listed')},
            {
                'id': 'toy_tree_games',
                'domain': 'toy',
                'status': 'open',
                'level': 'draft',
                'listed': '2026-11-24',
            })
        self.assertEqual(tree['card'], f'{wording.pages_url()}q/1.md')
        self.assertEqual(tree['page'],
                         f'{wording.pages_url()}questions/toy_tree_games.html')
        self.assertEqual(sorted(tree['parts']), [
            'beyond_the_setup', 'lower_bound', 'our_claims', 'question',
            'upper_bound'
        ])
        self.assertEqual(tree['parts']['lower_bound'], '`13/9`.')
        self.assertIsNone(tree['challenge'])
        self.assertEqual(tree['why'], {})
        self.assertEqual(found['Q3']['status'], 'superseded')
        self.assertEqual(found['Q3']['parts'], {})
        self.assertEqual(found['Q3']['why'],
                         {'superseded_by': ['toy_tree_games']})

    def test_the_card_of_an_open_question(self):
        card = self._files()['q/1.md']
        site = wording.pages_url()
        self.assertTrue(card.startswith('# Q1 · Tree games\n\n'))
        self.assertIn(f'instructions for agents: {site}join.md', card)
        for line in ('*   **Status.** Open',
                     '*   **Review level.** Draft, nobody has reviewed it',
                     '*   **Id.** `toy_tree_games`',
                     f'*   **Page.** {site}questions/toy_tree_games.html',
                     '*   **Open pull requests that name it.** '
                     f'{wording.pull_requests_url("toy_tree_games")}'):
            self.assertIn(line + '\n', card)
        self.assertIn('\n## Lower bound\n\n`13/9`.\n', card)
        self.assertNotIn('## Id', card)
        # Every link is absolute.
        self.assertIn('[P, Section 6](https://example.org/p)', card)
        self.assertIn(f'[Result]({site}results/better_bound.html)', card)
        self.assertNotIn('](../', card)

    def test_the_card_of_a_question_that_left_the_list(self):
        card = self._files()['q/3.md']
        self.assertIn('\n## Superseded\n\n' + wording.QUESTION_LEFT, card)
        self.assertIn(
            '*   **Replaced by.** `toy_tree_games` '
            f'({wording.pages_url()}questions/toy_tree_games.html)', card)
        self.assertNotIn('## Question', card)

    def test_the_page_of_a_question_leads_to_its_card(self):
        page = self._files()['questions/toy_tree_games.html']
        self.assertIn('href="../q/1.md"', page)
        self.assertIn(f'{wording.QUESTION_CARD} {wording.QUESTION_CARD_LINK}',
                      _text(page))


if __name__ == '__main__':
    unittest.main()
