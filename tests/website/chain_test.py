"""Tests for loopgt.website.chain: a model's questions with their results."""

import json
import re
import unittest

from loopgt.website import build
from loopgt.website import chain_wording
from loopgt.website import wording
from tests import website_fixture as fixture


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class ChainTest(fixture.SiteTestCase):
    """The section of a model's page that leads from each question to the
    results on it."""

    def _section(self) -> str:
        page = build.files(self.corpus())['models/toy.html']
        start = page.index('<section id="questions"')
        return page[start:page.index('</section>', start)]

    def test_the_claims_on_no_question_follow_the_questions(self):
        section = self._section()
        shown = _text(section)
        # Where the questions stand, as every list says it, then the results
        # by kind.
        self.assertIn(
            f'{chain_wording.TITLE} 3 listed: 2 open (2 with no solution '
            f'yet), 1 superseded {wording.NOT_REVIEWED} 2 results on this '
            f'model: 2 claims. Not verified yet: 1 claim. {chain_wording.NOTE} '
            'Q1 Tree games', shown)
        # No question has a result, so no row has lines under it.
        self.assertNotIn('class="qresults"', section)
        # The best grade first; each says how it was checked, then how it
        # was judged, and the papers that already have a part of it. A claim
        # that no check has passed yet does not show the level it aims at.
        self.assertIn(
            f'Q3 Old games Left the list Superseded {chain_wording.UNLISTED}: '
            f'3 {chain_wording.UNLISTED_NOTE} Trees: a better bound Lean, L1 '
            'Incremental 2026-11-23 Épsilon (2010) Abstract only was read '
            'already has a part of it: Example 5.4 known_bound Lean, L1 Known '
            f'2026-11-24 new_claim {wording.NOT_VERIFIED} Not graded yet',
            shown)
        # A rejected claim is no result.
        self.assertNotIn('bad_claim', section)

    def test_a_claim_is_under_the_question_that_it_answered(self):
        register = json.loads(json.dumps(fixture.REGISTER))
        register['toy_tree_games'].update(status='answered',
                                          answered_by='better_bound')
        tree = fixture.FRONTIER.index('## Tree games')
        star = fixture.FRONTIER.index('## Star games')
        self.commit({
            'domains/toy/frontier.md':
                fixture.FRONTIER[:tree] + fixture.FRONTIER[star:],
            'domains/toy/questions.json':
                json.dumps(register),
        })
        section = self._section()
        row = section[section.index('id="toy_tree_games"'):section.
                      index('<li id="toy_old_games"')]
        self.assertIn('<ul class="qresults"><li><div class="row">', row)
        self.assertEqual(
            _text(row[row.index('>') + 1:]),
            'Q1 Tree games Left the list Answered Trees: a better bound Lean, '
            'L1 Incremental 2026-11-23 Épsilon (2010) Abstract only was read '
            'already has a part of it: Example 5.4')
        # It is counted once, and the group of the others no longer has it.
        shown = _text(section)
        self.assertIn(
            '2 results on this model: 2 claims. Not verified yet: 1 claim.',
            shown)
        self.assertIn(
            f'{chain_wording.UNLISTED}: 2 {chain_wording.UNLISTED_NOTE} '
            'known_bound Lean, L1 Known', shown)

    def test_a_stale_result_says_so_beside_its_level(self):
        lock = json.loads((self.root / 'sealed.lock').read_text())
        # Sealed on a Setup that changed after its seal.
        lock['units']['toy:better_bound']['imports'] = {
            fixture.SETUP_FILES[1]: '0' * 64
        }
        self.commit({'sealed.lock': json.dumps(lock)})
        shown = _text(self._section())
        self.assertIn(
            f'Trees: a better bound Lean, L1 {wording.STALE} Incremental',
            shown)
        self.assertIn('known_bound Lean, L1 Known', shown)


class ListsTest(fixture.SiteTestCase):
    """The lists of the site have a result as the chain has it."""

    def test_the_list_of_results_counts_what_is_verified(self):
        files = build.files(self.corpus())
        shown = _text(files['results.html'])
        self.assertIn(
            f'Results 2 results: 2 claims. Not verified yet: 1 claim. '
            f'{wording.RESULTS_NOTE} Incremental: 1 Trees: a better bound '
            'Lean, L1 Incremental 2026-11-23 New on the model of', shown)
        self.assertIn(
            f'Not graded yet: 1 new_claim {wording.NOT_VERIFIED} Not graded '
            'yet', shown)
        # No solution: no section of them.
        self.assertNotIn(wording.SOLUTIONS, shown)
        self.assertNotIn('id="solutions"', files['results.html'])

    def test_the_overview_says_what_checked_the_results(self):
        shown = _text(build.files(self.corpus())['index.html'])
        self.assertIn(
            f'2 {wording.RESULTS_PROVED[1]} 2 claims (1 incremental, 1 known)',
            shown)
        # A result that a checker of certificates verified is not proved in
        # Lean.
        self.commit(
            fixture.claim('certified',
                          trust_level='L4',
                          status='verified',
                          review_verdict='APPROVE',
                          review_significance='INCREMENTAL'))
        shown = _text(build.files(self.corpus())['index.html'])
        self.assertIn(
            f'3 {wording.RESULTS_CHECKED[1]} 3 claims (2 incremental, 1 '
            'known)', shown)
        self.assertIn('certified Certificate, L4 Incremental', shown)


if __name__ == '__main__':
    unittest.main()
