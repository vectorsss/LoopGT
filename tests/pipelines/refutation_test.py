"""Tests of the refuter that runs before each Reviewer of a research round."""

import pathlib
import shutil
import unittest

from loopgt.core import domains
from loopgt.core import solutions
from loopgt.pipelines import claim_review
from loopgt.pipelines import pipeline
from tests import fake_repo
from tests import fake_research

_CLAIM = fake_research.CLAIM
_RESULT = fake_research.RESULT


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RefuterTest(fake_research.ReviewTestCase):
    """The refuter's run before each Reviewer, and its report."""

    _REPORT = f'{_RESULT}/{claim_review.REFUTATION_FILE}'

    def _assert_waits_cleanly(self, outcome):
        """Expects the branch at its research commit, with a clean tree."""
        self.assertEqual(self.current_branch(), outcome.branch)
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.assertEqual(self.subjects(), ['Research.'])

    def test_refuter_reads_the_claim_and_the_reviewer_its_report(self):
        agent = fake_research.ScriptedResearcher('APPROVE')
        outcome = self.research_one(agent)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(len(agent.refutations), 1)
        self.assertIn(f'{_RESULT}/claim.md', agent.refutations[0])
        self.assertIn(claim_review.REFUTATION_PROMPT, agent.refutations[0])
        self.assertIn(f'Write nothing but {self._REPORT}', agent.refutations[0])
        self.assertIn(self._REPORT, agent.reviews[0])
        self.assertIn('Do not change that file', agent.reviews[0])
        record = pipeline.read_record(self.root,
                                      fake_research.refuter_run(self.root))
        self.assertEqual(outcome.refutation_run,
                         fake_research.refuter_run(self.root))
        self.assertEqual(record['role'], claim_review.REFUTER_ROLE)
        self.assertEqual(record['base_commit'], outcome.commits[0])
        self.assertTrue(record['headless'])
        repository = pathlib.Path(__file__).resolve().parents[2]
        self.assertTrue((repository / claim_review.REFUTATION_PROMPT).is_file())

    def test_the_refuter_sees_the_claim_but_not_how_it_was_proved(self):
        statement = solutions.statement_file(domains.load(self.root, 'toy'),
                                             _CLAIM)
        proof = statement.removesuffix('.lean') + '/Proof.lean'
        seen = {}

        def prove(root):
            (root / proof).parent.mkdir(parents=True, exist_ok=True)
            (root / proof).write_text('-- The proof.\n')
            (root / _RESULT / 'evidence.md').write_text('How it was found.\n')
            fake_repo.git(root, 'add', '-A')
            fake_repo.git(root, 'commit', '-q', '--amend', '--no-edit')

        def look(tree):
            seen['tree'] = tree
            seen['result'] = sorted(
                path.name for path in (tree / _RESULT).iterdir())
            seen['lean'] = [(tree / statement).exists(),
                            (tree / proof).exists()]

        agent = fake_research.ScriptedResearcher('APPROVE',
                                                 during_research=prove,
                                                 during_refutation=look)
        outcome = self.research_one(agent)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})
        self.assertNotEqual(seen['tree'], self.root)
        self.assertEqual(seen['result'],
                         ['claim.md', claim_review.REFUTATION_FILE])
        self.assertEqual(seen['lean'], [False, False])
        # After the review, the review files are hidden too.
        hidden = claim_review.hidden(self.root, 'toy', _CLAIM)
        for name in (statement, proof, f'{_RESULT}/evidence.md',
                     f'{_RESULT}/result.json', self._REPORT,
                     f'{_RESULT}/review.md'):
            self.assertIn(name, hidden)
        self.assertNotIn(f'{_RESULT}/claim.md', hidden)
        # Its report and the files of its run came back; its tree is gone.
        self.assertEqual(self.git('show', f'HEAD:{self._REPORT}'),
                         fake_research.REFUTATION.strip())
        run = self.root / 'runs' / fake_research.refuter_run(self.root)
        self.assertTrue((run / claim_review.REFUTATION_FILE).is_file())
        self.assertEqual(self.git('worktree', 'list').count('\n'), 0)
        self.assertTrue((self.root / proof).is_file())

    def test_a_refuter_that_commits_is_not_recorded(self):

        def commit(tree):
            fake_repo.git(tree, 'add', '-A')
            fake_repo.git(tree, 'commit', '-q', '-m', 'Mine.')

        agent = fake_research.ScriptedResearcher('APPROVE',
                                                 during_refutation=commit)
        outcome = self.wait(agent, 'committed in its work tree')
        self.assertEqual(agent.reviews, [])
        self._assert_waits_cleanly(outcome)

    def test_a_round_whose_refuter_leaves_no_report_waits(self):
        for options, reason in (
            ({
                'refutation': ''
            }, f'The refuter run .* wrote no {self._REPORT}'),
            ({
                'refutation': 'No idea.\n'
            }, 'does not end with "HYPOTHESES: satisfied" or "unknown"'),
            ({
                'refutation': 'HYPOTHESES: maybe\nREFUTATION: none\n'
            }, 'does not end with'),
            ({
                'refutation': 'HYPOTHESES: satisfied\nREFUTATION: perhaps\n'
            }, 'does not end with'),
            ({
                'refuter_exit_code': 1
            }, r'The refuter run .* ended with status "failed"'),
        ):
            with self.subTest(options=options):
                agent = fake_research.ScriptedResearcher('APPROVE', **options)
                outcome = self.wait(agent, reason)
                self.assertEqual(agent.reviews, [])
                self._assert_waits_cleanly(outcome)
        finished = self.finish(fake_research.ScriptedResearcher('APPROVE'))
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})

    def test_a_refuter_that_changes_other_files_stops_the_review(self):
        agent = fake_research.ScriptedResearcher(
            'APPROVE',
            during_refutation=lambda root:
            (root / 'scratch.txt').write_text('x\n'))
        self.wait(agent, 'changed files that are not its report: scratch.txt')
        self.assertEqual(agent.reviews, [])
        # The change was in the refuter's own work tree, which is gone.
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_a_reviewer_that_changes_the_report_is_not_recorded(self):
        report = self.root / self._REPORT
        agent = fake_research.ScriptedResearcher(
            'APPROVE', during_review=lambda root: report.write_text('Mine.\n'))
        outcome = self.wait(
            agent, "changed .*review_refutation.md, the "
            "refuter's report")
        self._assert_waits_cleanly(outcome)

    def test_what_a_person_should_read_after_an_approval(self):
        found = 'HYPOTHESES: satisfied\nREFUTATION: found\n'
        unknown = 'HYPOTHESES: unknown\nREFUTATION: none\n'
        for refutation, verdict, words in (
            (found, 'APPROVE', 'reports a counterexample in'),
            (unknown, 'APPROVE', 'reports no instance that satisfies the '
             'hypotheses in'),
            (found, 'REVISE', None),
        ):
            with self.subTest(refutation=refutation, verdict=verdict):
                self.setUp()
                outcome = self.research_one(
                    fake_research.ScriptedResearcher(verdict,
                                                     refutation=refutation))
                self.assertEqual(outcome.verdicts, {_CLAIM: verdict})
                if words:
                    self.assertEqual(len(outcome.problems), 1)
                    self.assertIn(words, outcome.problems[0])
                    self.assertIn('a person should read both',
                                  outcome.problems[0])
                else:
                    self.assertEqual(outcome.problems, ())
                self.assertIn(
                    f'`{refutation.splitlines()[0]}`, '
                    f'`{refutation.splitlines()[1]}`', self.summary())

    def test_each_round_has_a_report_of_its_own(self):
        first = 'Round 1.\n\nHYPOTHESES: satisfied\nREFUTATION: none\n'
        self.research_one(
            fake_research.ScriptedResearcher('REVISE', refutation=first))
        report = self.root / self._REPORT
        self.assertEqual(report.read_text(), first)
        # A refuter that writes nothing does not pass the earlier report off
        # as its own, and the earlier report comes back.
        outcome = self.wait(
            fake_research.ScriptedResearcher('REVISE', refutation=''),
            'wrote no')
        self.assertEqual(report.read_text(), first)
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.assertEqual(self.current_branch(), outcome.branch)
        # The same report again is this round's report too.
        finished = self.finish(
            fake_research.ScriptedResearcher(reviews=[('REVISE', 'INCREMENTAL')
                                                     ],
                                             refutation=first))
        self.assertEqual(finished.verdicts, {_CLAIM: 'REVISE'})
        self.assertNotIn(
            self._REPORT,
            self.git('diff', '--name-only', 'HEAD^', 'HEAD').splitlines())
        second = 'Round 2.\n\nHYPOTHESES: satisfied\nREFUTATION: none\n'
        self.research_one(
            fake_research.ScriptedResearcher('APPROVE', refutation=second))
        self.assertEqual(report.read_text(), second)
        self.assertIn(
            self._REPORT,
            self.git('diff', '--name-only', 'HEAD^', 'HEAD').splitlines())


if __name__ == '__main__':
    unittest.main()
