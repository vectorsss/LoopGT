"""Tests for seal_claim: sealing an approved claim after its merge."""

import json
import shutil
import unittest

from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import seal_claim
from tests import fake_repo

_CLAIM = 'better_bound'
_RESULT = f'results/{_CLAIM}'
_OLD_RESEARCH_RUN = '20261121T000000Z-researcher-fake-0000'


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SealClaimTest(fake_repo.TestCase):
    """Sealing an approved claim after its pull request was merged."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        review_run = fake_repo.review(self.root, 'toy').run_id
        seal.seal(self.root, 'toy', review_run, skip_build=True)
        fake_repo.write_claim(self.root)
        (self.root / _RESULT).mkdir(parents=True)
        self._review('SUBSTANTIVE')
        fake_repo.init_git(self.root)

    def _review(self, grade, recorded=None):
        """Writes an approving review with this grade, and the record."""
        self.review_run = fake_repo.review(self.root,
                                           f'toy:{_CLAIM}',
                                           significance=grade).run_id
        (self.root / _RESULT / 'result.json').write_text(
            fake_repo.result_record('APPROVE', _OLD_RESEARCH_RUN,
                                    self.review_run,
                                    grade if recorded is None else recorded))

    def _seal_claim(self, deliver=delivery.NONE):
        return seal_claim.seal_claim(
            self.root,
            _CLAIM,
            deliver,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)

    def _status(self):
        record = json.loads((self.root / _RESULT / 'result.json').read_text())
        return record['status']

    def _prove(self):
        (self.root /
         fake_repo.PROVED_FILE).write_text('LoopGT.Toy.better_bound\n')

    def test_proved_claim_is_sealed_approved_and_committed(self):
        self._prove()
        outcome = self._seal_claim(delivery.PR)
        self.assertTrue(outcome.holds)
        self.assertEqual(outcome.review_run, self.review_run)
        self.assertEqual(outcome.significance, 'SUBSTANTIVE')
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.AGENT)
        self.assertEqual(self._status(), 'approved')
        delivered = outcome.delivered
        self.assertTrue(delivered.branch.startswith('seal/better-bound-'))
        self.assertEqual(len(delivered.commits), 1)
        files = fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              delivered.commits[0]).split()
        self.assertEqual(
            sorted(files),
            ['results/README.md', f'{_RESULT}/result.json', 'sealed.lock'])
        self.assertIn(
            '| approved | SUBSTANTIVE | agent |',
            fake_repo.git(self.root, 'show',
                          f'{delivered.commits[0]}:results/README.md'))
        self.assertEqual(delivered.pull_request,
                         'https://github.com/o/r/pull/9')

    def test_claim_graded_below_substantive_is_verified(self):
        for grade in ('INCREMENTAL', 'KNOWN'):
            with self.subTest(grade=grade):
                self._review(grade)
                self._prove()
                outcome = self._seal_claim()
                self.assertTrue(outcome.holds)
                self.assertEqual(outcome.significance, grade)
                self.assertEqual(self._status(), 'verified')
                seal.unseal(self.root, f'toy:{_CLAIM}')

    def test_unproved_claim_is_sealed_but_stays_a_candidate(self):
        outcome = self._seal_claim()
        self.assertFalse(outcome.holds)
        self.assertIn('reports: sorry', outcome.reason)
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.AGENT)
        self.assertEqual(self._status(), 'candidate')
        self.assertIn('| candidate | SUBSTANTIVE | agent |',
                      (self.root / 'results' / 'README.md').read_text())

    def test_a_claim_on_a_draft_challenge_keeps_its_status(self):
        # Its seal records the bytes of the challenge it imports, which is
        # still a draft, so what it rests on is stale until that is sealed.
        fake_repo.write_challenge(self.root)
        (self.root /
         'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean').write_text(
             'module\n\npublic import '
             'LoopGT.Domains.Toy.Challenges.WorstRatio\n\n'
             'def Stmt_claim : Prop := True\n')
        self._review('SUBSTANTIVE')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Import the challenge.')
        self._prove()
        outcome = self._seal_claim()
        self.assertFalse(outcome.holds)
        self.assertIn(
            'its specification is stale, so its status stays: '
            'toy:better_bound: toy@worst_ratio, which it imports, is not '
            'sealed or frozen', outcome.reason)
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.AGENT)
        self.assertEqual(self._status(), 'candidate')

    def test_the_record_does_not_choose_the_theorem_that_is_audited(self):
        # The record names a target of the Setup, which is proved; the
        # theorem that the claim names is not. Nothing is sealed.
        path = self.root / _RESULT / 'result.json'
        record = json.loads(path.read_text())
        (self.root /
         fake_repo.PROVED_FILE).write_text('LoopGT.Toy.calibration\n')
        for name in ('LoopGT.Toy.calibration', 'better_bound'):
            with self.subTest(name=name):
                path.write_text(json.dumps({**record, 'lean_theorem': name}))
                with self.assertRaisesRegex(
                        pipeline.PipelineError,
                        f'lean_theorem "{name}" is not the theorem that the '
                        'claim names, LoopGT.Toy.better_bound. Correct '
                        'result.json before the seal'):
                    self._seal_claim()
                self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'),
                                 seal.DRAFT)
        # A record that names no theorem is audited by its claim's.
        path.write_text(json.dumps({**record, 'lean_theorem': None}))
        outcome = self._seal_claim()
        self.assertEqual(outcome.reason,
                         'the audit of LoopGT.Toy.better_bound reports: sorry')
        self.assertEqual(self._status(), 'candidate')

    def test_the_trust_level_does_not_switch_the_audit_off(self):
        # The claim names a theorem, so it is audited: at L4 as at L1, and
        # whether or not the record names it. A claim that a certificate
        # alone decides names no theorem in its own file.
        path = self.root / _RESULT / 'result.json'
        record = json.loads(path.read_text())
        for fields in ({
                'trust_level': 'L4'
        }, {
                'trust_level': 'L4',
                'lean_theorem': None
        }, {
                'lean_theorem': None
        }):
            with self.subTest(fields=fields):
                path.write_text(json.dumps({**record, **fields}))
                outcome = self._seal_claim()
                self.assertEqual(
                    outcome.reason,
                    'the audit of LoopGT.Toy.better_bound reports: sorry')
                self.assertEqual(self._status(), 'candidate')
                seal.unseal(self.root, f'toy:{_CLAIM}')

    def test_review_without_a_grade_needs_a_new_review(self):
        self._review('', recorded='SUBSTANTIVE')
        with self.assertRaisesRegex(pipeline.PipelineError, 'earlier rubric'):
            self._seal_claim()
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.DRAFT)

    def test_grade_that_differs_from_the_record_is_refused(self):
        self._review('KNOWN', recorded='SUBSTANTIVE')
        with self.assertRaisesRegex(pipeline.PipelineError, 'grades KNOWN'):
            self._seal_claim()

    def test_missing_record_points_to_the_unmerged_pull_request(self):
        (self.root / _RESULT / 'result.json').unlink()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'probably not merged yet'):
            self._seal_claim()
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.DRAFT)

    def test_missing_run_record_needs_a_new_review(self):
        shutil.rmtree(self.root / 'runs' / self.review_run)
        with self.assertRaisesRegex(pipeline.PipelineError, 'new review'):
            self._seal_claim()

    def test_claim_under_revision_is_refused(self):
        (self.root / _RESULT / 'result.json').write_text(
            fake_repo.result_record('REVISE', _OLD_RESEARCH_RUN,
                                    self.review_run, 'SUBSTANTIVE'))
        with self.assertRaisesRegex(pipeline.PipelineError, 'not approved'):
            self._seal_claim()

    def test_agent_branch_cannot_take_the_seal(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/x')
        with self.assertRaisesRegex(pipeline.PipelineError, 'agent/'):
            self._seal_claim(delivery.COMMIT)
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.DRAFT)


if __name__ == '__main__':
    unittest.main()
