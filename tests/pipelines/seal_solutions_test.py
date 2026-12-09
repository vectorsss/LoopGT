"""Tests for loopgt.pipelines.seal_solutions."""

import json
import pathlib
import unittest

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_solutions
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import scaffold
from tests import fake_repo

_CLAIM = 'worst_ratio_lower_17_over_12'
_UNIT = f'toy:{_CLAIM}'
_THEOREM = 'LoopGT.Toy.WorstRatioLower17Over12.solution'
_RECORD = f'results/{_CLAIM}/result.json'


class SealSolutionsTest(fake_repo.TestCase):
    """Sealing the merged solutions that the audit proves."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self.environments = []

    def _commit(self, proved: bool = True) -> None:
        (self.root /
         fake_repo.PROVED_FILE).write_text(f'{_THEOREM}\n' if proved else '')
        fake_repo.init_git(self.root)

    def _runner(self, env):
        self.environments.append(dict(env))
        return fake_repo.lean_from_proved_file

    def _seal(self, deliver: str = delivery.NONE, claims=None):
        return seal_solutions.seal_solutions(self.root,
                                             deliver,
                                             runner_factory=self._runner,
                                             git_runner=fake_repo.git_runner,
                                             environ={
                                                 'PATH': '/usr/bin',
                                                 'HOME': '/home/someone',
                                                 'GH_TOKEN': 'secret'
                                             },
                                             log=lambda message: None,
                                             claims=claims)

    def _status(self) -> str:
        return json.loads((self.root / _RECORD).read_text())['status']

    def test_only_the_solutions_named_are_sealed(self):
        self._commit()
        outcome = self._seal(claims=['toy:another_solution'])
        self.assertEqual(outcome.sealed, ())
        self.assertEqual(seal.level(self.root, _UNIT), seal.DRAFT)
        outcome = self._seal(claims=[_UNIT])
        self.assertEqual(outcome.sealed, (_UNIT,))

    def test_a_proved_solution_is_sealed_and_verified(self):
        self._commit()
        outcome = self._seal(delivery.COMMIT)
        self.assertEqual(outcome.sealed, (_UNIT,))
        self.assertEqual(outcome.failed, {})
        self.assertEqual(seal.level(self.root, _UNIT), seal.AGENT)
        self.assertIn('derived', freeze.read_seals(self.root)[_UNIT])
        self.assertEqual(self._status(), 'verified')
        self.assertIn('| verified |',
                      (self.root / ledger.INDEX_PATH).read_text())
        delivered = outcome.delivered
        self.assertTrue(delivered.branch.startswith('seal/solutions-'))
        files = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              delivered.commits[0]).split()
        self.assertEqual(sorted(files),
                         sorted([_RECORD, ledger.INDEX_PATH, 'sealed.lock']))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(
            fake_repo.git(self.root, 'worktree', 'list').count('\n'), 0)
        found, _ = ledger.load_all(self.root)
        self.assertEqual([
            problem for r in found for problem in ledger.validate(self.root, r)
        ], [])

    def test_the_audit_sees_no_credentials(self):
        self._commit()
        self._seal()
        env = self.environments[0]
        self.assertEqual(env['PATH'], '/usr/bin')
        self.assertNotIn('GH_TOKEN', env)
        self.assertEqual(env['ELAN_HOME'], '/home/someone/.elan')
        self.assertNotEqual(env['HOME'], '/home/someone')
        self.assertFalse(pathlib.Path(env['HOME']).exists())

    def test_an_unproved_solution_stays_a_candidate(self):
        self._commit(proved=False)
        outcome = self._seal(delivery.COMMIT)
        self.assertEqual(outcome.sealed, ())
        self.assertIn('sorry', outcome.failed[_UNIT])
        self.assertEqual(seal.level(self.root, _UNIT), seal.DRAFT)
        self.assertEqual(self._status(), 'candidate')
        # Nothing is sealed. The index lacked the solution, so the delivery
        # holds the index alone.
        self.assertTrue(outcome.index)
        self.assertIn('| candidate |',
                      (self.root / ledger.INDEX_PATH).read_text())
        commit = outcome.delivered.commits[0]
        self.assertEqual(
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          commit).split(), [ledger.INDEX_PATH])
        self.assertEqual(
            fake_repo.git(self.root, 'show', '-s', '--format=%s', commit),
            'Regenerate the index of the results')
        # The index is now up to date, and a second run delivers nothing.
        outcome = self._seal(delivery.COMMIT)
        self.assertFalse(outcome.index)
        self.assertEqual(outcome.delivered, delivery.Delivered())

    def test_a_run_on_some_solutions_leaves_the_index_alone(self):
        self._commit(proved=False)
        outcome = self._seal(delivery.COMMIT, claims=[_UNIT])
        self.assertEqual(outcome.sealed, ())
        self.assertFalse(outcome.index)
        self.assertFalse((self.root / ledger.INDEX_PATH).exists())
        self.assertEqual(outcome.delivered, delivery.Delivered())

    def test_other_solutions_are_skipped_with_a_reason(self):
        path = self.root / _RECORD
        record = json.loads(path.read_text())
        record['status'] = 'rejected'
        path.write_text(json.dumps(record))
        self._commit()
        outcome = self._seal()
        self.assertEqual(outcome.sealed, ())
        self.assertEqual(outcome.skipped, {_UNIT: 'its status is rejected'})

    def test_a_dirty_work_tree_is_refused(self):
        self._commit()
        (self.root / 'stray.txt').write_text('x')
        with self.assertRaisesRegex(pipeline.PipelineError, 'not clean'):
            self._seal()


class SealCertificatesTest(fake_repo.TestCase):
    """Sealing a merged solution that gives a certificate."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, certified=True)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)

    def _seal(self, number: str):
        (self.root / 'results' / _CLAIM / 'certificate.json').write_text(
            json.dumps(fake_repo.certificate('17/12', number)))
        fake_repo.init_git(self.root)
        return seal_solutions.seal_solutions(
            self.root,
            # A certificate takes no proof, but the challenge's calibration
            # is audited again.
            runner_factory=lambda env: fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            environ={'PATH': '/usr/bin'},
            log=lambda message: None)

    def test_an_accepted_certificate_is_sealed(self):
        outcome = self._seal('2')
        self.assertEqual(outcome.sealed, (_UNIT,))
        record = json.loads((self.root / _RECORD).read_text())
        self.assertEqual((record['status'], record['trust_level']),
                         ('verified', 'L4'))

    def test_a_rejected_certificate_is_not_sealed(self):
        outcome = self._seal('1')
        self.assertIn('the checker rejects', outcome.failed[_UNIT])
        self.assertEqual(seal.level(self.root, _UNIT), seal.DRAFT)


class SealReductionsTest(fake_repo.TestCase):
    """A reduction waits for its hypothesis."""

    _CLAIM = 'worst_ratio_lower_17_over_12_assuming_big_conjecture'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        (self.root / fake_repo.PROVED_FILE).write_text(
            'LoopGT.Toy.WorstRatioLower17Over12AssumingBigConjecture.'
            'solution\n')

    def _seal(self):
        return seal_solutions.seal_solutions(
            self.root,
            runner_factory=lambda env: fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            environ={'PATH': '/usr/bin'},
            log=lambda message: None)

    def test_it_is_skipped_until_its_hypothesis_is_sealed(self):
        fake_repo.init_git(self.root)
        outcome = self._seal()
        self.assertEqual(
            outcome.skipped, {
                f'toy:{self._CLAIM}':
                    'the conjecture toy@big_conjecture that it assumes is not '
                    'calibrated: toy@big_conjecture is a draft'
            })
        fake_repo.calibrate(self.root, 'big_conjecture')
        seal.seal(self.root,
                  'toy@big_conjecture',
                  fake_repo.review(self.root, 'toy@big_conjecture').run_id,
                  runner=fake_repo.lean_from_proved_file)
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Seal the hypothesis')
        self.assertEqual(self._seal().sealed, (f'toy:{self._CLAIM}',))


class RetireSettledTest(fake_repo.TestCase):
    """Retiring the questions that the sealed solutions settle."""

    _LOWER = 'worst_ratio_lower_17_over_12'
    _UPPER = 'worst_ratio_upper_17_over_12'
    _REGISTER = 'domains/toy/questions.json'
    _FRONTIER = 'domains/toy/frontier.md'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, lower='RaisesLowerBoundInLimit')
        fake_repo.write_question(self.root, 'toy', 'other', number=2)
        parts = {label: 'Some text.' for label in frontier.PARTS}
        text = ''
        for question in ('worst_ratio', 'other'):
            text = frontier.with_question(text, f'The question {question}', {
                **parts, 'Id': f'`{question}`'
            }, 'Open questions on `toy`')
        (self.root / self._FRONTIER).write_text(text)
        for side in ('lower', 'upper'):
            scaffold.new_solution(self.root, 'worst_ratio', side, '17/12')
        (self.root / fake_repo.PROVED_FILE).write_text(''.join(
            f'LoopGT.Toy.WorstRatio{side}17Over12.solution\n'
            for side in ('Lower', 'Upper')))
        fake_repo.init_git(self.root)

    def _seal(self):
        return seal_solutions.seal_solutions(
            self.root,
            delivery.COMMIT,
            runner_factory=lambda env: fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            environ={'PATH': '/usr/bin'},
            log=lambda message: None)

    def _register(self) -> dict:
        return questions.parse((self.root / self._REGISTER).read_text())

    def _listed(self) -> list[str]:
        return [
            question
            for _, question in frontier.ids((self.root /
                                             self._FRONTIER).read_text())
        ]

    def _files(self, commit: str) -> list[str]:
        return sorted(
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          commit).split())

    def test_the_seal_that_closes_the_gap_retires_the_question(self):
        outcome = self._seal()
        self.assertEqual(outcome.retired, {'toy@worst_ratio': self._UPPER})
        found = self._register()
        self.assertEqual((found['worst_ratio']['status'],
                          found['worst_ratio']['answered_by']),
                         (questions.ANSWERED, self._UPPER))
        self.assertEqual(found['other']['status'], questions.OPEN)
        self.assertEqual(self._listed(), ['other'])
        self.assertEqual(
            questions.mismatches((self.root / self._FRONTIER).read_text(),
                                 found), [])
        commit = outcome.delivered.commits[0]
        self.assertIn(self._REGISTER, self._files(commit))
        self.assertIn(self._FRONTIER, self._files(commit))

    def test_a_question_settled_earlier_is_retired_without_a_seal(self):
        self._seal()
        fake_repo.git(self.root, 'checkout', 'HEAD^', '--', self._REGISTER,
                      self._FRONTIER)
        fake_repo.git(self.root, 'commit', '-qm', 'Before the retirement.')
        outcome = self._seal()
        self.assertEqual(outcome.sealed, ())
        self.assertEqual(outcome.retired, {'toy@worst_ratio': self._UPPER})
        commit = outcome.delivered.commits[0]
        self.assertEqual(self._files(commit),
                         sorted([self._FRONTIER, self._REGISTER]))
        self.assertTrue(
            fake_repo.git(self.root, 'log', '-1', '--format=%s',
                          commit).startswith('Retire 1 question'))
        # Once retired, it stays as it is.
        self.assertEqual(self._seal().retired, {})


if __name__ == '__main__':
    unittest.main()
