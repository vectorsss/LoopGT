"""Tests for loopgt.core.challenges."""

import json
import unittest

from loopgt.core import challenges
from loopgt.core import domains
from tests import fake_repo


class ParseTest(unittest.TestCase):
    """The form of a challenge's JSON file."""

    def _parse(self, record: dict, question: str = 'worst_ratio'):
        return challenges.parse(record, 'toy', question)

    def test_a_bound_with_one_side(self):
        found = self._parse(fake_repo.challenge_record())
        self.assertEqual(found.kind, challenges.BOUND)
        self.assertEqual(list(found.sides), ['lower'])
        self.assertEqual(found.sides['lower'].value_type, 'Rat')
        self.assertEqual(found.unit, 'toy@worst_ratio')
        self.assertEqual(challenges.definitions(found), ['lower'])

    def test_a_bound_with_both_sides(self):
        record = fake_repo.challenge_record()
        record['upper'] = {
            'predicate': 'LowersUpperBound',
            'type': 'Int',
            'baseline': 'arXiv:2101.01234, Theorem 2',
        }
        found = self._parse(record)
        self.assertEqual(challenges.definitions(found), ['lower', 'upper'])

    def test_a_conjecture(self):
        found = self._parse(fake_repo.challenge_record(kind='conjecture'))
        self.assertEqual(found.sides, {})
        self.assertEqual(challenges.definitions(found), ['stmt'])

    def test_malformed_records_are_refused(self):
        good = fake_repo.challenge_record()
        side = good['lower']
        cases = {
            'not an object': [],
            'other question': {
                **good, 'question': 'other'
            },
            'unknown kind': {
                **good, 'kind': 'theorem'
            },
            'unknown key': {
                **good, 'note': 'x'
            },
            'a bound without sides': {
                'question': 'worst_ratio',
                'kind': 'bound'
            },
            'a conjecture with a side': {
                **good, 'kind': 'conjecture'
            },
            'a predicate of the other side': {
                **good, 'lower': {
                    **side, 'predicate': 'LowersUpperBound'
                }
            },
            'an upper side that raises': {
                **good, 'upper': {
                    **side, 'predicate': 'RaisesLowerBound'
                }
            },
            'a real value type': {
                **good, 'lower': {
                    **side, 'type': 'Real'
                }
            },
            'a baseline without a link': {
                **good, 'lower': {
                    **side, 'baseline': 'Smith (2010), Theorem 1'
                }
            },
            'a side with an unknown key': {
                **good, 'lower': {
                    **side, 'value': '3/2'
                }
            },
        }
        for name, record in cases.items():
            with self.subTest(name=name):
                with self.assertRaises(challenges.ChallengeError):
                    self._parse(record)

    def test_a_malformed_question_id_is_refused(self):
        for question in ('Worst', '1st', 'a-b', 'x' * 41):
            with self.subTest(question=question):
                with self.assertRaises(challenges.ChallengeError):
                    self._parse(fake_repo.challenge_record(question), question)


class FilesTest(fake_repo.TestCase):
    """Where a challenge's files are, and their names in Lean."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        self.domain = domains.load(self.root, 'toy')

    def test_paths_and_names(self):
        self.assertEqual(challenges.json_file('toy', 'worst_ratio'),
                         'domains/toy/challenges/worst_ratio.json')
        self.assertEqual(challenges.lean_file(self.domain, 'worst_ratio'),
                         'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean')
        self.assertEqual(challenges.module(self.domain, 'worst_ratio'),
                         'LoopGT.Domains.Toy.Challenges.WorstRatio')
        self.assertEqual(challenges.namespace('demo_nfg', 'worst_ratio'),
                         'LoopGT.DemoNfg.Challenges.WorstRatio')

    def test_ids_and_load(self):
        self.assertEqual(challenges.ids(self.domain.path), [])
        fake_repo.write_challenge(self.root)
        fake_repo.write_challenge(self.root, question='another_one')
        self.assertEqual(challenges.ids(self.domain.path),
                         ['another_one', 'worst_ratio'])
        found = challenges.load(self.root, 'toy', 'worst_ratio')
        self.assertEqual(found.question, 'worst_ratio')

    def test_load_reports_a_missing_or_broken_file(self):
        with self.assertRaisesRegex(challenges.ChallengeError,
                                    'cannot be read'):
            challenges.load(self.root, 'toy', 'worst_ratio')
        fake_repo.write_challenge(self.root)
        file = self.root / challenges.json_file('toy', 'worst_ratio')
        file.write_text('{')
        with self.assertRaisesRegex(challenges.ChallengeError, 'not JSON'):
            challenges.load(self.root, 'toy', 'worst_ratio')
        file.write_text(json.dumps({'question': 'worst_ratio'}))
        with self.assertRaisesRegex(challenges.ChallengeError, 'kind'):
            challenges.load(self.root, 'toy', 'worst_ratio')


class CertificateSideTest(unittest.TestCase):
    """A lower side that takes a certificate in place of a proof."""

    def _record(self, **certificate) -> dict:
        record = fake_repo.challenge_record()
        record['lower']['certificate'] = {
            'type': 'big_instance',
            'threshold': '4/3',
            **certificate
        }
        return record

    def test_a_certificate_side(self):
        side = challenges.parse(self._record(), 'toy',
                                'worst_ratio').sides['lower']
        self.assertEqual(side.certificate.certificate_type, 'big_instance')
        self.assertEqual(str(side.certificate.threshold), '4/3')

    def test_malformed_certificates_are_refused(self):
        for change, message in (
            ({
                'threshold': '8/6'
            }, 'lowest terms'),
            ({
                'threshold': 1
            }, 'not a value'),
            ({
                'type': 'Big'
            }, 'not a certificate type'),
            ({
                'extra': 'x'
            }, 'keys threshold, type'),
        ):
            with self.subTest(change=change):
                with self.assertRaisesRegex(challenges.ChallengeError, message):
                    challenges.parse(self._record(**change), 'toy',
                                     'worst_ratio')

    def test_only_a_strict_lower_side_takes_one(self):
        record = self._record()
        record['lower']['predicate'] = 'RaisesLowerBoundInLimit'
        with self.assertRaisesRegex(challenges.ChallengeError,
                                    'only a "lower" side'):
            challenges.parse(record, 'toy', 'worst_ratio')
        record = fake_repo.challenge_record()
        record['upper'] = {
            'predicate': 'LowersUpperBound',
            'type': 'Rat',
            'baseline': fake_repo.BASELINE,
            'certificate': {
                'type': 'big_instance',
                'threshold': '2'
            }
        }
        with self.assertRaisesRegex(challenges.ChallengeError,
                                    'only a "lower" side'):
            challenges.parse(record, 'toy', 'worst_ratio')

    def test_the_threshold_has_the_sides_type(self):
        record = self._record()
        record['lower']['type'] = 'Int'
        with self.assertRaisesRegex(challenges.ChallengeError,
                                    'not an integer'):
            challenges.parse(record, 'toy', 'worst_ratio')


if __name__ == '__main__':
    unittest.main()
