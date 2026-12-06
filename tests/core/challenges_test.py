"""Tests for loopgt.core.challenges."""

import dataclasses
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
        found = self._parse(fake_repo.challenge_record(calibrated=False))
        self.assertEqual(found.kind, challenges.BOUND)
        self.assertEqual(list(found.sides), ['lower'])
        self.assertEqual(found.sides['lower'].value_type, 'Rat')
        self.assertEqual(found.unit, 'toy@worst_ratio')
        self.assertEqual(challenges.definitions(found), ['lower'])

    def test_a_bound_with_both_sides(self):
        record = fake_repo.challenge_record(calibrated=False)
        record['upper'] = {
            'predicate': 'LowersUpperBound',
            'type': 'Int',
            'baseline': 'arXiv:2101.01234, Theorem 2',
        }
        found = self._parse(record)
        self.assertEqual(challenges.definitions(found), ['lower', 'upper'])

    def test_a_conjecture(self):
        found = self._parse(
            fake_repo.challenge_record(kind='conjecture', calibrated=False))
        self.assertEqual(found.sides, {})
        self.assertEqual(challenges.definitions(found), ['stmt'])

    def test_malformed_records_are_refused(self):
        good = fake_repo.challenge_record(calibrated=False)
        side = good['lower']
        cases = {
            'not an object': [],
            # The calibration is in calibration.json, never in this file.
            'a calibration': {
                **good, 'calibration': fake_repo.calibration_record()
            },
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
                    self._parse(
                        fake_repo.challenge_record(question, calibrated=False),
                        question)


class CalibrationTest(unittest.TestCase):
    """The form of a challenge's calibration, and the kinds it needs."""

    _SPACE = fake_repo.calibration_namespace()

    def _parse(self, record: dict):
        """Parses the JSON file of a challenge, and the targets under
        ``calibration`` as its ``calibration.json``, if it has any."""
        record = dict(record)
        targets = record.pop('calibration', None)
        found = challenges.parse(record, 'toy', 'worst_ratio')
        if targets is None:
            return found
        return dataclasses.replace(found,
                                   calibration=challenges.parse_calibration(
                                       {
                                           'challenge': found.unit,
                                           'targets': targets
                                       }, found))

    def _with(self, *targets: dict, **record) -> dict:
        found = fake_repo.challenge_record()
        found.update(record)
        found['calibration'] = list(targets)
        return found

    def _target(self, name: str, kind: str, **fields) -> dict:
        return {
            'theorem': f'{self._SPACE}.{name}',
            'statement': f'{self._SPACE}.Stmt_{name}',
            'kind': kind,
            **fields
        }

    def test_a_calibration_of_every_kind_it_needs(self):
        found = self._parse(fake_repo.challenge_record())
        self.assertEqual([target.kind for target in found.calibration],
                         ['monotone', 'distinguish'])
        self.assertEqual(found.calibration[0].side, 'lower')
        self.assertEqual(found.calibration[1].note,
                         'a bound that every instance attains')
        self.assertEqual(challenges.calibration_problems(found), [])

    def test_the_kinds_that_each_challenge_needs(self):
        both = fake_repo.challenge_record()
        both['upper'] = dict(both['lower'], predicate='LowersUpperBound')
        both['calibration'] = fake_repo.calibration_record(sides=('lower',
                                                                  'upper'))
        self.assertEqual(challenges.calibration_problems(self._parse(both)), [])
        both['calibration'] = fake_repo.calibration_record()
        self.assertEqual(challenges.calibration_problems(self._parse(both)), [
            'toy@worst_ratio: its calibration has no "monotone" target on '
            'the "upper" side',
            'toy@worst_ratio: its calibration has no "floor" target on the '
            '"upper" side'
        ])
        conjecture = fake_repo.challenge_record(kind='conjecture')
        conjecture['calibration'] = conjecture['calibration'][1:]
        self.assertEqual(
            challenges.calibration_problems(self._parse(conjecture)),
            ['toy@worst_ratio: its calibration has no "witness" target'])
        self.assertEqual(
            challenges.calibration_problems(
                self._parse(fake_repo.challenge_record(calibrated=False))), [
                    'toy@worst_ratio has no calibration: '
                    'domains/toy/challenges/worst_ratio/calibration.json does '
                    'not exist'
                ])
        empty = self._parse(self._with())
        self.assertEqual(len(challenges.calibration_problems(empty)), 2)

    def test_malformed_calibrations_are_refused(self):
        floor = self._target('floor', 'floor', side='upper', source='x')
        cases = (
            (self._with('x'), 'not an object'),
            (dict(fake_repo.challenge_record(), calibration={}), 'not a list'),
            (self._with(self._target('a', 'witness', extra=1)), 'unknown keys'),
            (self._with(
                dict(self._target('a', 'witness'), theorem='LoopGT.Toy.a')),
             'not a full name in the namespace'),
            (self._with(
                dict(self._target('a', 'witness'),
                     statement=f'{self._SPACE}.a')), 'the same theorem'),
            (self._with(self._target('a', 'guess')), 'not one of'),
            (self._with(self._target('a', 'monotone')), 'names the side'),
            (self._with(self._target('a', 'monotone',
                                     side='upper')), 'names the side'),
            (self._with(self._target('a', 'ceiling', side='lower',
                                     source='x')), 'with a link'),
            (self._with(floor), 'names the side'),
            (self._with(self._target('a', 'distinguish')), 'misreading'),
            (self._with(self._target('a', 'distinguish',
                                     note=' ')), 'misreading'),
            (self._with(self._target('a', 'witness',
                                     side='upper')), 'does not have'),
            (self._with(self._target('a', 'witness'),
                        self._target('a', 'witness')), 'named twice'),
        )
        for record, words in cases:
            with self.subTest(words=words):
                with self.assertRaisesRegex(challenges.ChallengeError, words):
                    self._parse(record)

    def test_the_files_of_a_calibration(self):
        domain = domains.Domain(name='toy',
                                path=None,
                                title='Toy',
                                lean_module='LoopGT.Domains.Toy',
                                result_classes=(),
                                targets=())
        self.assertEqual(
            challenges.calibration_file(domain, 'worst_ratio'),
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean')
        self.assertEqual(
            challenges.calibration_proof_dir(domain, 'worst_ratio'),
            'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/')
        self.assertEqual(
            challenges.calibration_proof_module(domain, 'worst_ratio'),
            'LoopGT.Domains.Toy.Challenges.WorstRatio.Calibration.Proof')
        self.assertEqual(challenges.calibration_namespace('toy', 'worst_ratio'),
                         self._SPACE)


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

    def test_the_paths_of_a_calibration_and_the_reviews(self):
        self.assertEqual(challenges.calibration_json('toy', 'worst_ratio'),
                         'domains/toy/challenges/worst_ratio/calibration.json')
        self.assertEqual(
            challenges.calibration_review_file('toy', 'worst_ratio'),
            'domains/toy/challenges/worst_ratio/calibration_review_agent.md')
        self.assertEqual(challenges.review_file('toy', 'worst_ratio'),
                         'domains/toy/challenges/worst_ratio_review_agent.md')

    def test_the_calibration_is_read_from_its_own_file(self):
        fake_repo.write_challenge(self.root)
        raw = json.loads(
            (self.root /
             challenges.json_file('toy', 'worst_ratio')).read_text())
        self.assertNotIn('calibration', raw)
        found = challenges.load(self.root, 'toy', 'worst_ratio')
        self.assertEqual([target.kind for target in found.calibration],
                         ['monotone', 'distinguish'])
        self.assertIsNone(
            challenges.load_statement(self.root, 'toy',
                                      'worst_ratio').calibration)
        # Nothing in the question's folder is a challenge.
        self.assertEqual(challenges.ids(self.domain.path), ['worst_ratio'])

    def test_a_calibration_in_the_json_file_is_refused(self):
        # As challenges listed it before the migration of the seals, with
        # calibration.json or without it.
        fake_repo.write_challenge(self.root)
        file = self.root / challenges.json_file('toy', 'worst_ratio')
        file.write_text(
            json.dumps({
                **json.loads(file.read_text()), 'calibration':
                    fake_repo.calibration_record()
            }))
        listed = self.root / challenges.calibration_json('toy', 'worst_ratio')
        for exists in (True, False):
            with self.subTest(exists=exists):
                if not exists:
                    listed.unlink()
                with self.assertRaisesRegex(challenges.ChallengeError,
                                            "unknown keys \\['calibration'\\]"):
                    challenges.load(self.root, 'toy', 'worst_ratio')
                targets, broken = challenges.calibration_targets(
                    self.root, self.domain)
                self.assertEqual(
                    (targets, broken),
                    ([], ['domains/toy/challenges/worst_ratio.json']))

    def test_a_malformed_calibration_file_is_refused(self):
        fake_repo.write_challenge(self.root)
        name = challenges.calibration_json('toy', 'worst_ratio')
        good = json.loads((self.root / name).read_text())
        for raw, words in (([], 'an object with the keys challenge, targets'),
                           ({
                               **good, 'note': 'x'
                           }, 'with the keys'), ({
                               **good, 'challenge': 'toy@other'
                           }, 'not toy@worst_ratio'), ({
                               **good, 'targets': {}
                           }, 'not a list'), ({
                               **good, 'targets': [{
                                   'theorem': 'x'
                               }]
                           }, 'not a full name')):
            with self.subTest(words=words):
                (self.root / name).write_text(json.dumps(raw))
                with self.assertRaisesRegex(challenges.ChallengeError,
                                            f'{name}: .*{words}'):
                    challenges.load(self.root, 'toy', 'worst_ratio')
        (self.root / name).write_text('{')
        with self.assertRaisesRegex(challenges.ChallengeError, 'not JSON'):
            challenges.load(self.root, 'toy', 'worst_ratio')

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
        record = fake_repo.challenge_record(calibrated=False)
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
        record = fake_repo.challenge_record(calibrated=False)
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
