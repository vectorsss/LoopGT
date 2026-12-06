"""Tests for loopgt.pipelines.correct with scripted agents."""

import json
import unittest

from ci.gate import review_gate
from loopgt.core import freeze
from loopgt.pipelines import correct
from loopgt.pipelines import delivery
from tests import fake_repo

_RESULT = 'results/better_bound'
_CLAIM = f'{_RESULT}/claim.md'
_REVIEW = f'{_RESULT}/review_correction.md'


def _recheck(finding='WORDING', verdict='INCONSISTENT'):
    return ('The claim says Smith is numerical; the text is analytic.\n\n'
            f'READ: 1\nFINDING: {finding}\nRECHECK: {verdict}\n')


class _Agents:
    """Plays the Researcher, who corrects the claim, and the Reviewer.

    Attributes:
        calls: The roles played, in order.
        prompts: Their prompts.
    """

    def __init__(self, verdicts=('APPROVE',), edit=None):
        """Gives the verdicts in turn; a verdict None writes no review."""
        self._verdicts = list(verdicts)
        self._edit = edit
        self.calls = []
        self.prompts = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        role = env['LOOPGT_ROLE']
        self.calls.append(role)
        self.prompts.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if role == 'researcher':
            if self._edit:
                self._edit(cwd)
            else:
                claim = cwd / _CLAIM
                claim.write_text(claim.read_text().replace(
                    'numerical', 'analytic'))
        else:
            verdict = self._verdicts.pop(0)
            if verdict:
                (cwd / _REVIEW).write_text(
                    f'It corrects the sentence.\n\nVERDICT: {verdict}\n')
        return 0


class CorrectTest(fake_repo.TestCase):
    """A sealed claim whose recheck found a sentence wrong."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_claim(self.root)
        result = self.root / _RESULT
        result.mkdir(parents=True)
        (result / 'result.json').write_text(
            fake_repo.result_record('APPROVE', grade='INCREMENTAL'))
        (result / 'claim.md').write_text('Smith gives a numerical bound.\n')
        (result / 'evidence.md').write_text('Evidence.\n')
        (result / 'review_recheck.md').write_text(_recheck())

    def _start(self, sealed=True):
        if sealed:
            entry = fake_repo.hand_seal(self.root, 'toy:better_bound')
            # A review with its grade, as the gate wants of a result.
            review = self.root / _RESULT / 'review.md'
            review.write_text('Looks right.\n\nSIGNIFICANCE: INCREMENTAL\n'
                              'VERDICT: APPROVE\n')
            entry['review']['sha256'] = freeze.digest(review)
            found = freeze.read_lock(self.root)
            freeze.write_lock(
                self.root,
                freeze.Lock(freeze.SCHEMA, {
                    **found.units, 'toy:better_bound': entry
                }, found.attestations))
        fake_repo.init_git(self.root)

    def _correct(self, agents, **options):
        return correct.correct(self.root,
                               'better_bound',
                               environ=fake_repo.ENVIRON,
                               executor=agents,
                               git_runner=fake_repo.git_runner,
                               log=lambda message: None,
                               **options)

    def test_an_approved_correction_is_two_commits_that_the_gate_takes(self):
        self._start()
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD').strip()
        agents = _Agents()
        outcome = self._correct(agents, deliver=delivery.COMMIT)
        self.assertEqual(agents.calls, ['researcher', 'reviewer'])
        self.assertIn('+Smith gives a analytic bound.', agents.prompts[1])
        self.assertEqual(outcome.changed, (_CLAIM,))
        self.assertTrue(
            outcome.delivered.branch.startswith('correct/better-bound-'))
        self.assertEqual(len(outcome.delivered.commits), 2)
        files = [
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          commit).split()
            for commit in outcome.delivered.commits
        ]
        self.assertEqual(files[0], [_CLAIM])
        self.assertIn(_REVIEW, files[1])
        self.assertIn(f'{_RESULT}/runs.json', files[1])
        runs = json.loads((self.root / _RESULT / 'runs.json').read_text())
        # After the run of the seal's review.
        self.assertEqual([run['run_id'] for run in runs['runs']][-2:],
                         list(outcome.run_ids))
        report = review_gate.check(self.root, base, 'HEAD')
        self.assertEqual(report.problems, [])

    def test_the_gate_wants_the_review_after_the_correction(self):
        self._start()
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD').strip()
        (self.root / _CLAIM).write_text('Smith gives an analytic bound.\n')
        fake_repo.git(self.root, 'commit', '-qam', 'A correction.')
        problems = review_gate.check(self.root, base, 'HEAD').problems
        self.assertTrue(any(_REVIEW in problem for problem in problems),
                        problems)
        self.assertTrue(
            any('no completed run of the Reviewer' in problem
                for problem in problems), problems)

    def test_the_gate_keeps_a_correction_to_the_prose(self):
        self._start()
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD').strip()

        def edit(root):
            (root / _CLAIM).write_text('Changed.\n')
            record = json.loads((root / _RESULT / 'result.json').read_text())
            record['claim'] = 'Another claim.'
            (root / _RESULT / 'result.json').write_text(json.dumps(record))

        with self.assertRaisesRegex(correct.CorrectError, 'result.json'):
            self._correct(_Agents(edit=edit))
        fake_repo.git(self.root, 'commit', '-qam', 'More than prose.')
        (self.root / _REVIEW).write_text('Fine.\n\nVERDICT: APPROVE\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-qm', 'Its review.')
        problems = review_gate.check(self.root, base, 'HEAD').problems
        # More than prose: the rule of every review holds.
        self.assertTrue(
            any('review.md must be changed in a later commit' in problem
                for problem in problems), problems)

    def test_revise_goes_back_once(self):
        self._start()
        agents = _Agents(verdicts=('REVISE', 'APPROVE'))
        outcome = self._correct(agents)
        self.assertEqual(agents.calls,
                         ['researcher', 'reviewer', 'researcher', 'reviewer'])
        self.assertIn(_REVIEW, agents.prompts[2])
        self.assertEqual(outcome.verdict, 'APPROVE')

    def test_reject_or_a_second_revise_stops(self):
        self._start()
        for verdicts in (('REJECT',), ('REVISE', 'REVISE')):
            with self.subTest(verdicts=verdicts):
                with self.assertRaisesRegex(correct.CorrectError, verdicts[-1]):
                    self._correct(_Agents(verdicts=verdicts))
                fake_repo.git(self.root, 'checkout', '-q', '--', '.')
                fake_repo.git(self.root, 'clean', '-qfd', 'results')

    def test_a_review_left_elsewhere_is_not_read_from_the_round_before(self):
        self._start()
        # The second Reviewer writes its review outside the work tree.
        with self.assertRaisesRegex(correct.CorrectError, 'in this work tree'):
            self._correct(_Agents(verdicts=('REVISE', None)))

    def test_a_content_finding_starts_no_run(self):
        (self.root / _RESULT / 'review_recheck.md').write_text(
            _recheck(finding='CONTENT'))
        self._start()
        agents = _Agents()
        with self.assertRaisesRegex(correct.CorrectError, 'CONTENT'):
            self._correct(agents)
        self.assertEqual(agents.calls, [])

    def test_a_consistent_recheck_has_nothing_to_correct(self):
        (self.root / _RESULT / 'review_recheck.md').write_text(
            _recheck(finding='NONE', verdict='CONSISTENT'))
        self._start()
        with self.assertRaisesRegex(correct.CorrectError, 'nothing'):
            self._correct(_Agents())

    def test_an_unsealed_result_is_revised_in_its_rounds(self):
        self._start(sealed=False)
        with self.assertRaisesRegex(correct.CorrectError, 'neither sealed'):
            self._correct(_Agents())


if __name__ == '__main__':
    unittest.main()
