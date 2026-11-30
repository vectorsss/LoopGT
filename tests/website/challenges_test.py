"""Tests of the site: a question's challenge, in its card and the index."""

import json
import re
import unittest

from loopgt.website import build
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture

_CHALLENGE_JSON = 'domains/toy/challenges/toy_tree_games.json'
_CHALLENGE_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/ToyTreeGames.lean'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class ChallengeTest(fixture.SiteTestCase):
    """A question's challenge decides its review level."""

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def _add_challenge(self, sealed: bool) -> None:
        """Adds a challenge of Q1, sealed or a draft."""
        files = {
            _CHALLENGE_JSON:
                json.dumps(fake_repo.challenge_record('toy_tree_games')),
            _CHALLENGE_LEAN:
                'namespace LoopGT.Toy.Challenges.ToyTreeGames\n',
        }
        if sealed:
            seals = json.loads((self.root / 'sealed.lock').read_text())
            seals['units']['toy@toy_tree_games'] = {
                'kind': 'challenge',
                'sealed_at': '2026-11-30T10:00:00+00:00',
                'files': {
                    name: 'aa' for name in files
                },
                'review': {
                    'file': 'domains/toy/challenges/'
                            'toy_tree_games_review_agent.md',
                    'run_id': fixture.REVIEW_RUN,
                    'backend': 'claude-code',
                    'model': 'some-model',
                },
            }
            files['sealed.lock'] = json.dumps(seals)
        self.commit(files)

    def test_a_question_takes_the_level_of_its_challenge(self):
        self._add_challenge(sealed=False)
        found = {
            entry['label']: entry
            for entry in json.loads(self._files()['index.json'])['questions']
        }
        self.assertEqual(found['Q1']['level'], 'draft')
        self.assertEqual(found['Q1']['challenge']['level'], 'draft')
        self._add_challenge(sealed=True)
        files = self._files()
        found = {
            entry['label']: entry
            for entry in json.loads(files['index.json'])['questions']
        }
        tree = found['Q1']
        self.assertEqual(tree['level'], 'agent')
        head = self.corpus().head.hash
        self.assertEqual(
            tree['challenge'], {
                'unit': 'toy@toy_tree_games',
                'level': 'agent',
                'kind': 'bound',
                'lean_file': wording.file_url(head, _CHALLENGE_LEAN),
                'namespace': 'LoopGT.Toy.Challenges.ToyTreeGames',
                'definitions': ['LoopGT.Toy.Challenges.ToyTreeGames.lower'],
                'sides': {
                    'lower': {
                        'predicate': 'RaisesLowerBound',
                        'type': 'Rat',
                        'baseline': fake_repo.BASELINE,
                    }
                },
            })
        self.assertEqual(found['Q2']['level'], 'draft')
        self.assertIsNone(found['Q2']['challenge'])
        card = files['q/1.md']
        self.assertIn('*   **Review level.** Agent\n', card)
        self.assertIn(
            f'*   **Challenge.** {wording.file_url(head, _CHALLENGE_LEAN)}\n',
            card)
        self.assertIn('\n## Challenge\n\n', card)
        self.assertIn(
            '*   `LoopGT.Toy.Challenges.ToyTreeGames.lower c`, with '
            '`c : Rat`: a lower bound above the published one through '
            f'`RaisesLowerBound`. It beats {fake_repo.BASELINE}\n', card)
        self.assertIn('toy@toy_tree_games',
                      _text(files['questions/toy_tree_games.html']))
        self.assertIn(f'**Challenge.** {wording.CARD_CHALLENGE_NONE}',
                      files['q/2.md'])

    def test_a_challenge_that_does_not_have_its_form_is_shown_as_such(self):
        self.commit({
            _CHALLENGE_JSON: '{}',
            _CHALLENGE_LEAN: 'namespace X\n',
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertIsNone(entry['challenge']['kind'])
        self.assertEqual(entry['challenge']['definitions'], [])
        self.assertIn(wording.CARD_CHALLENGE_MALFORMED, files['q/1.md'])


if __name__ == '__main__':
    unittest.main()
