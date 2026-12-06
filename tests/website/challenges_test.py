"""Tests of the site: a question's challenge, in its card and the index."""

import json
import pathlib
import re
import unittest

from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.website import build
from loopgt.website import wording
from tests import fake_repo
from tests import website_fixture as fixture

_UNIT = 'toy@toy_tree_games'
_CHALLENGE_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/ToyTreeGames.lean'
_SETUP_LEAN = 'lean/LoopGT/Domains/Toy/Setup.lean'
_THEOREMS = tuple(target['theorem']
                  for target in fake_repo.calibration_record('toy_tree_games'))
_SEALED_AT = '2026-11-30T10:00:00+00:00'
_ATTESTED_AT = '2026-12-01T09:00:00+00:00'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


def review_run(root: pathlib.Path,
               unit_name: str,
               review_kind: str = 'content') -> str:
    """Writes an approving review of a unit and the record of the run that
    wrote it, as the launcher records one (``seal.review_scope``).

    Returns:
        The run's id.
    """
    unit = seal.parse_unit(unit_name)
    review = root / (seal.review_file(unit) if review_kind == 'content'
                     else challenges.calibration_review_file(
                         unit.domain, unit.question))
    review.parent.mkdir(parents=True, exist_ok=True)
    review.write_text('Looks right.\n\nVERDICT: APPROVE\n')
    files, imports = seal.review_scope(root, unit, review_kind)
    return fake_repo.write_run(root,
                               unit_name,
                               review_kind=review_kind,
                               reviewed_files=files,
                               reviewed_imports=imports,
                               review_sha256=freeze.digest(review))


class ChallengeTest(fixture.SiteTestCase):
    """A question's challenge decides its review level."""

    def setUp(self):
        super().setUp()
        # A seal and an audit start with ``freeze check``, which wants the
        # review that each seal names, with its digest, and ``frozen.lock``.
        lock = json.loads((self.root / 'sealed.lock').read_text())
        for entry in lock['units'].values():
            review = entry.get('review')
            if review is None:
                continue
            path = self.root / review['file']
            if not path.is_file():
                path.write_text(fixture.review('APPROVE', 'KNOWN'))
            review['sha256'] = freeze.digest(path)
        (self.root / 'sealed.lock').write_text(json.dumps(lock))
        freeze.lock(self.root)
        self.commit({})
        self.assertEqual(freeze.check(self.root), [])

    def _files(self) -> dict[str, str]:
        return build.files(self.corpus())

    def _question(self) -> dict:
        """The entry of Q1 in the index of the questions."""
        return json.loads(self._files()['index.json'])['questions'][0]

    def _add_challenge(self,
                       sealed: bool,
                       calibrated: bool = True,
                       lean: str | None = None) -> None:
        """Adds a challenge of Q1, sealed or a draft, whose seal records its
        calibration unless told otherwise, and whose Lean file is ``lean``
        if it is given."""
        fake_repo.write_challenge(
            self.root,
            question='toy_tree_games',
            record=fake_repo.challenge_record('toy_tree_games'))
        if lean is not None:
            (self.root / _CHALLENGE_LEAN).write_text(lean)
        if sealed:
            with fake_repo.at(_SEALED_AT):
                seal.seal(self.root,
                          _UNIT,
                          review_run(self.root, _UNIT),
                          skip_build=not calibrated,
                          runner=fake_repo.lean_from_proved_file)
        self.commit({})

    def _attest(self) -> str:
        """Records the calibration of the sealed challenge after its seal;
        returns the record's key."""
        with fake_repo.at(_ATTESTED_AT):
            key, _ = seal.attest(self.root,
                                 _UNIT,
                                 review_run(self.root, _UNIT, 'calibration'),
                                 runner=fake_repo.lean_from_proved_file)
        self.commit({})
        return key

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
                'unit': _UNIT,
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
                    'recorded': '2026-11-30',
                    'uncalibrated': None
                },
                'stale': [],
            })
        self.assertEqual(found['Q2']['level'], 'draft')
        self.assertIsNone(found['Q2']['challenge'])
        card = files['q/1.md']
        self.assertIn('*   **Review level.** Agent\n', card)
        self.assertNotIn(f'**{wording.CARD_STALE}.**', card)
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
        self.assertIn(_UNIT, page)
        self.assertIn(
            'calibrated: 2 theorem(s) that Lean proves, recorded 2026-11-30',
            page)
        self.assertIn(f'**Challenge.** {wording.CARD_CHALLENGE_NONE}',
                      files['q/2.md'])

    def test_a_challenge_sealed_without_its_calibration_says_so(self):
        self._add_challenge(sealed=True, calibrated=False)
        files = self._files()
        card = files['q/1.md']
        self.assertIn('It is not calibrated (no calibration of', card)
        self.assertIn('so no solution of it is sealed', card)
        self.assertIn(wording.CHALLENGE_UNCALIBRATED,
                      _text(files['questions/toy_tree_games.html']))
        self.assertEqual(
            self._question()['challenge']['calibration'], {
                'theorems': [],
                'recorded': None,
                'uncalibrated': seal.uncalibrated(self.root, _UNIT)
            })

    def test_a_calibration_attested_after_the_seal_comes_from_its_record(self):
        self._add_challenge(sealed=True, calibrated=False)
        key = self._attest()
        calibration = self._question()['challenge']['calibration']
        self.assertEqual(
            calibration, {
                'theorems': list(_THEOREMS),
                'recorded': '2026-12-01',
                'uncalibrated': None
            })
        self.assertIn(
            'calibrated: 2 theorem(s) that Lean proves, recorded 2026-12-01',
            _text(self._files()['questions/toy_tree_games.html']))
        # Withdrawn, the record no longer counts, whatever the files say.
        seal.revoke(self.root, key, 'Its distinguishing target is wrong.')
        self.commit({})
        calibration = self._question()['challenge']['calibration']
        self.assertEqual((calibration['theorems'], calibration['recorded']),
                         ([], None))
        self.assertIn('no calibration of', calibration['uncalibrated'])

    def test_the_legacy_layout_shows_the_list_of_its_seal(self):
        fake_repo.write_challenge(
            self.root,
            question='toy_tree_games',
            record=fake_repo.challenge_record('toy_tree_games'),
            legacy=True)
        fake_repo.legacy_seal(self.root, _UNIT)
        self.commit({})
        self.assertEqual(
            self._question()['challenge']['calibration'], {
                'theorems': list(_THEOREMS),
                'recorded': '2026-12-01',
                'uncalibrated': None
            })

    def test_a_stale_challenge_keeps_its_level_and_says_why(self):
        self._add_challenge(
            sealed=True,
            lean=('module\n\npublic import LoopGT.Domains.Toy.Setup\n\n'
                  'namespace LoopGT.Toy.Challenges.ToyTreeGames\n'))
        self.assertEqual(self._question()['challenge']['stale'], [])
        self.commit({_SETUP_LEAN: 'def setup := 2\n'})
        entry = self._question()
        reasons = seal.stale(self.root, _UNIT)
        self.assertIn(
            f'{_SETUP_LEAN}, which it imports, changed after its seal', reasons)
        self.assertEqual(entry['challenge']['level'], 'agent')
        self.assertEqual(entry['challenge']['stale'], reasons)
        self.assertIn('is stale',
                      entry['challenge']['calibration']['uncalibrated'])
        files = self._files()
        self.assertIn(f'*   **{wording.CARD_STALE}.** {wording.stale(reasons)}',
                      files['q/1.md'])
        self.assertIn(
            wording.CHALLENGE_STALE.format(reasons='; '.join(reasons)),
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
                'challenge': _UNIT,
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
                'challenge': _UNIT,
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
            'domains/toy/challenges/toy_tree_games.json': '{}',
            _CHALLENGE_LEAN: 'namespace X\n',
        })
        files = self._files()
        entry = json.loads(files['index.json'])['questions'][0]
        self.assertIsNone(entry['challenge']['kind'])
        self.assertEqual(entry['challenge']['definitions'], [])
        self.assertIn(wording.CARD_CHALLENGE_MALFORMED, files['q/1.md'])


if __name__ == '__main__':
    unittest.main()
