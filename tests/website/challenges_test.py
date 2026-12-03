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
_CHALLENGE_CALIBRATION = (
    'lean/LoopGT/Domains/Toy/Challenges/ToyTreeGames/Calibration.lean')
_THEOREMS = tuple(target['theorem']
                  for target in fake_repo.calibration_record('toy_tree_games'))


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class ChallengeTest(fixture.SiteTestCase):
    """A question's challenge decides its review level."""

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def _add_challenge(self, sealed: bool, calibrated: bool = True) -> None:
        """Adds a challenge of Q1, sealed or a draft, whose seal records the
        audit of its calibration unless told otherwise."""
        files = {
            _CHALLENGE_JSON:
                json.dumps(fake_repo.challenge_record('toy_tree_games')),
            _CHALLENGE_LEAN:
                'namespace LoopGT.Toy.Challenges.ToyTreeGames\n',
            _CHALLENGE_CALIBRATION:
                'namespace LoopGT.Toy.Challenges.ToyTreeGames.Calibration\n',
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
            if calibrated:
                seals['units']['toy@toy_tree_games']['calibration'] = {
                    name: [] for name in _THEOREMS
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
                'history': [{
                    'kind': 'baseline',
                    'side': 'lower',
                    'citation': fake_repo.BASELINE
                }],
                'calibration': {
                    'theorems': list(_THEOREMS),
                    'uncalibrated': None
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
        self.assertIn('Its calibration: 2 theorem(s) about its definitions',
                      card)
        page = _text(files['questions/toy_tree_games.html'])
        self.assertIn('toy@toy_tree_games', page)
        self.assertIn('calibrated: 2 theorem(s) that Lean proves', page)
        self.assertIn(f'**Challenge.** {wording.CARD_CHALLENGE_NONE}',
                      files['q/2.md'])

    def test_a_challenge_sealed_without_its_calibration_says_so(self):
        self._add_challenge(sealed=True, calibrated=False)
        files = self._files()
        card = files['q/1.md']
        self.assertIn('It is not calibrated (', card)
        self.assertIn('so no solution of it is sealed', card)
        self.assertIn(wording.CHALLENGE_UNCALIBRATED,
                      _text(files['questions/toy_tree_games.html']))

    def test_the_history_of_bounds_lists_verified_solutions(self):
        self._add_challenge(sealed=True)
        solved = {
            'id': 'tree_lower_7_over_4',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound.',
            'trust_level': 'L1',
            'status': 'verified',
            'lean_theorem': 'LoopGT.Toy.TreeLower7Over4.solution',
            'solves': {
                'challenge': 'toy@toy_tree_games',
                'side': 'lower',
                'value': '7/4'
            },
            'declared': {
                'agent': 'some agent 1.0',
                'model': 'some-model'
            },
        }
        open_one = {
            **solved, 'id': 'tree_lower_2',
            'status': 'candidate',
            'solves': {
                **solved['solves'], 'value': '2'
            }
        }
        seals = json.loads((self.root / 'sealed.lock').read_text())
        seals['units']['toy:tree_lower_7_over_4'] = {
            'kind': 'claim',
            'sealed_at': '2026-12-01T10:00:00+00:00',
            'files': {},
            'derived': {}
        }
        self.commit({
            'results/tree_lower_7_over_4/result.json': json.dumps(solved),
            'results/tree_lower_2/result.json': json.dumps(open_one),
            'sealed.lock': json.dumps(seals),
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        site = wording.pages_url()
        self.assertEqual(entry['challenge']['history'], [{
            'kind': 'baseline',
            'side': 'lower',
            'citation': fake_repo.BASELINE
        }, {
            'kind': 'solution',
            'side': 'lower',
            'value': '7/4',
            'result': 'tree_lower_7_over_4',
            'page': f'{site}results/tree_lower_7_over_4.html',
            'day': '2026-12-01',
            'trust_level': 'L1',
            'author': 'Test',
            'declared': {
                'agent': 'some agent 1.0',
                'model': 'some-model'
            },
            'assuming': None,
        }])
        card = files['q/1.md']
        self.assertIn(f'\n## {wording.CARD_BOUNDS}\n', card)
        self.assertIn(
            '*   2026-12-01, lower 7/4: '
            f'{site}results/tree_lower_7_over_4.html, trust level L1, added '
            'by Test; declared: some agent 1.0, some-model\n', card)
        self.assertNotIn('tree_lower_2', card)
        page = _text(files['questions/toy_tree_games.html'])
        self.assertIn(wording.QUESTION_BOUNDS, page)
        self.assertIn('2026-12-01, lower 7/4:', page)

    def test_a_reduction_is_shown_with_its_hypothesis(self):
        self._add_challenge(sealed=True)
        reduction = {
            'id': 'tree_lower_2_assuming_big_conjecture',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A lower bound under a hypothesis.',
            'trust_level': 'L1',
            'status': 'verified',
            'solves': {
                'challenge': 'toy@toy_tree_games',
                'side': 'lower',
                'value': '2',
                'assuming': 'toy@big_conjecture'
            },
        }
        self.commit({
            'results/tree_lower_2_assuming_big_conjecture/result.json':
                json.dumps(reduction),
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertEqual(entry['challenge']['history'][-1]['assuming'],
                         'toy@big_conjecture')
        self.assertIn('lower 2, assuming the conjecture toy@big_conjecture:',
                      files['q/1.md'])
        self.assertIn('lower 2, assuming the conjecture toy@big_conjecture:',
                      _text(files['questions/toy_tree_games.html']))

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
