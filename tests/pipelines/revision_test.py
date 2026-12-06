"""Tests for loopgt.pipelines.revision.

Revisions that the operator asks for.
"""

import json
import pathlib
import shutil
import tempfile
import unittest

from loopgt.core import freeze
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import research_outcome
from loopgt.pipelines import revision
from ci.gate import review_gate
from tests import fake_repo
from tests import fake_research

_CLAIM = fake_research.CLAIM
_RESULT = fake_research.RESULT
_CHANGES = ('1.  [wording] Name the assumption.\n'
            '    Done when: the title names it.\n'
            '\n'
            '2.  [proof] Close the case n = 1.\n'
            '    Done when: the audit reports it proved.')
_REVIEW = (f'# Second review\n\n## Required changes\n\n{_CHANGES}\n\n'
           '## Suggestions\n\nA stronger claim.\n\n'
           '## Unverified sources\n\nnone\n\n'
           'SIGNIFICANCE: INCREMENTAL\nVERDICT: REVISE\n')


class _Reviser(fake_research.ScriptedResearcher):
    """Revises the claim and writes the given files next to it."""

    def __init__(self, files=None, **options):
        super().__init__(**options)
        self._files = files
        if files is None:
            self._files = {
                'response.md': 'Both changes are made.\n',
                'summary.md': '# Better bound, with its assumption\n'
            }

    def research(self, cwd, run_id):
        for name, text in self._files.items():
            (cwd / _RESULT / name).write_text(text)
        return super().research(cwd, run_id)


class ReadTest(fake_repo.TestCase):
    """Reading the review that a revision answers."""

    def _read(self, text, name='runs/r1/review.md'):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return revision.read(self.root, _CLAIM, path)

    def test_required_changes_are_quoted_word_for_word(self):
        asked = self._read(_REVIEW)
        self.assertEqual(
            asked, revision.Revision(_CLAIM, 'runs/r1/review.md', _CHANGES))
        self.assertEqual(
            asked.quotation(),
            'The required changes, word for word from runs/r1/review.md:\n\n'
            '> 1.  [wording] Name the assumption.\n'
            '>     Done when: the title names it.\n'
            '>\n'
            '> 2.  [proof] Close the case n = 1.\n'
            '>     Done when: the audit reports it proved.')
        instruction = asked.instruction('toy')
        self.assertIn('Domain: toy.', instruction)
        self.assertIn(f'revision of the claim {_CLAIM}', instruction)
        self.assertIn('runs/r1/review.md, whatever', instruction)
        self.assertIn('"A revision the operator asked for"', instruction)

    def test_named_round_is_in_the_research_loop(self):
        loop = (pathlib.Path(__file__).parents[2] /
                'agents/prompts/research_loop.md')
        self.assertIn('\n### A revision the operator asked for\n',
                      loop.read_text(encoding='utf-8'))

    def test_review_without_required_changes_is_refused(self):
        for changes in ('none', 'None.', '', 'Name the assumption.'):
            with self.subTest(changes=changes):
                with self.assertRaisesRegex(pipeline.PipelineError,
                                            'lists no required change'):
                    self._read(f'## Required changes\n\n{changes}\n\n'
                               '## Suggestions\n\n1.  x\n\n'
                               'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n')
        for text in ('1.  [wording] Name it.\n',
                     '**Required changes**\n\n1.  [wording] Name it.\n'):
            with self.assertRaisesRegex(pipeline.PipelineError,
                                        'a section "Required changes"'):
                self._read(f'{text}\nVERDICT: REVISE\n')

    def test_missing_file_is_refused(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'there is no review file .*review.md'):
            revision.read(self.root, _CLAIM, self.root / 'notes' / 'review.md')

    def test_file_outside_the_repository_is_refused(self):
        # pylint: disable-next=consider-using-with
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        path = pathlib.Path(outside.name) / 'review.md'
        path.write_text(_REVIEW)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'outside the repository'):
            revision.read(self.root, _CLAIM, path)


class _RevisionTestCase(fake_research.TestCase):
    """A branch with a claim that its last review approved."""

    def setUp(self):
        super().setUp()
        self.first = self.research_one(
            fake_research.ScriptedResearcher(reviews=[('APPROVE', 'INCREMENTAL')
                                                     ],
                                             summary='# Better bound\n'))
        path = self.root / 'runs' / 'second' / 'review.md'
        path.parent.mkdir()
        path.write_text(_REVIEW)
        self.asked = revision.read(self.root, _CLAIM, path)

    def git(self, *args):
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def record(self):
        """Returns the claim's result.json."""
        return json.loads((self.root / _RESULT / 'result.json').read_text())

    def revise(self, agent, deliver=delivery.NONE, **options):
        """Runs a round that revises the claim."""
        return self.research_one(agent, deliver, revise=self.asked, **options)

    def assert_refused(self, message, **options):
        """Expects a refusal before any agent starts."""
        agent = _Reviser()
        with self.assertRaisesRegex(pipeline.PipelineError, message):
            self.revise(agent, **options)
        self.assertEqual((agent.tasks, agent.reviews), ([], []))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RevisionRoundTest(_RevisionTestCase):
    """The round, and what its research lacks."""

    def test_approved_claim_gets_a_later_round(self):
        agent = _Reviser(reviews=[('REVISE', 'KNOWN')])
        outcome = self.revise(agent, delivery.PR)
        self.assertEqual(outcome.branch, self.first.branch)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.verdicts, {_CLAIM: 'REVISE'})
        self.assertEqual(len(outcome.commits), 2)
        self.assertEqual(len(outcome.delivered.commits), 4)
        task = agent.tasks[0]
        self.assertIn(self.asked.instruction('toy'), task)
        self.assertIn('Stop after the round\'s research commit', task)
        self.assertIn('> 1.  [wording] Name the assumption.\n', task)
        self.assertNotIn('develop one new claim', task)
        # The Reviewer reviews it as any later round.
        self.assertEqual(len(agent.reviews), 1)
        self.assertIn(f'Review {_RESULT}.', agent.reviews[0])
        self.assertNotIn('[wording]', agent.reviews[0])
        record = self.record()
        self.assertEqual(record['research_run'], outcome.run_id)
        self.assertEqual(record['review_run'], outcome.review_run)
        self.assertEqual(record['review_verdict'], 'REVISE')
        summary = (self.root / _RESULT / 'summary.md').read_text()
        self.assertTrue(summary.startswith('# Better bound, with its'))
        self.assertIn('*   Round 2: `SIGNIFICANCE: KNOWN`', summary)
        report = review_gate.check(self.root,
                                   self.git('rev-parse', 'main'),
                                   self.git('rev-parse', 'HEAD'),
                                   strict=True)
        # The claim of fake_repo is not declared in the claim's namespace.
        found = [
            problem for problem in report.problems if 'namespace' not in problem
        ]
        self.assertEqual(len(found), 1, found)
        self.assertIn('the claim is still under review', found[0])
        # The next round is an ordinary one again.
        later = fake_research.ScriptedResearcher('APPROVE')
        self.research_one(later)
        self.assertNotIn('[wording]', later.tasks[0])

    def test_response_and_summary_are_expected(self):
        response = f'{_CLAIM}: the revision did not rewrite {_RESULT}/response'
        summary = f'{_CLAIM}: the revision did not rewrite {_RESULT}/summary'

        def revise(files):
            # Like a real review, each round's review differs from the last.
            body = f'{len(files)} {files}\n\n{fake_research.REVIEW_BODY}'
            return self.revise(_Reviser(files, review_body=body))

        outcome = revise({})
        self.assertEqual(outcome.problems, (f'{response}.md', f'{summary}.md'))
        # The claim is reviewed all the same.
        self.assertIsNotNone(outcome.review_run)
        self.assertFalse(research_outcome.goes_on(outcome))
        # A change of the section that the pipeline writes is no rewriting.
        text = (self.root / _RESULT / 'summary.md').read_text()
        outcome = revise({
            'response.md': 'Done.\n',
            'summary.md': text.replace('Round 2:', 'Round 3:')
        })
        self.assertEqual(outcome.problems, (f'{summary}.md',))
        # The same response does not answer a new review.
        outcome = revise({
            'response.md': 'Done.\n',
            'summary.md': '# A third\n'
        })
        self.assertEqual(outcome.problems, (f'{response}.md',))

    def test_stale_research_run_is_a_problem(self):
        outcome = self.revise(_Reviser(own_run=False))
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn('not this run', outcome.problems[0])

    def test_other_claim_is_a_problem_and_not_reviewed(self):

        class Wanderer(_Reviser):
            """Develops another claim instead."""

            def research(self, cwd, run_id):
                fake_repo.write_claim(cwd, claim='other_bound')
                directory = cwd / 'results' / 'other_bound'
                directory.mkdir()
                record = json.loads((cwd / _RESULT / 'result.json').read_text())
                record.update(id='other_bound',
                              research_run=run_id,
                              review_verdict=None,
                              review_significance=None,
                              review_run=None)
                (directory / 'result.json').write_text(json.dumps(record))
                fake_repo.git(cwd, 'add', '-A')
                fake_repo.git(cwd, 'commit', '-q', '-m', 'Wander.')
                return 0

        agent = Wanderer()
        outcome = self.revise(agent)
        self.assertEqual(agent.reviews, [])
        self.assertIsNone(outcome.review_run)
        self.assertTrue(
            any(f'was to revise {_CLAIM} but changed other_bound, so no '
                'Reviewer was started' in problem
                for problem in outcome.problems), outcome.problems)

    def test_rejected_claim_can_be_revised(self):
        record = self.record()
        record['status'] = 'rejected'
        (self.root / _RESULT / 'result.json').write_text(json.dumps(record))
        self.git('commit', '-q', '-a', '-m', 'Reject it.')
        outcome = self.revise(_Reviser(verdict='APPROVE'))
        self.assertEqual(outcome.statuses, {_CLAIM: 'candidate'})

    def test_merged_claim_gets_a_branch_of_its_own(self):
        self.git('switch', '-q', 'main')
        self.git('merge', '-q', '--ff-only', self.first.branch)
        self.git('branch', '-q', '-m', self.first.branch, 'agent/earlier')
        outcome = self.revise(_Reviser(verdict='APPROVE'))
        self.assertTrue(outcome.branch.startswith('agent/toy-research-'))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(len(outcome.delivered.commits), 2)

    def test_only_the_first_candidate_is_the_revision(self):
        reviser = _Reviser(reviews=[('APPROVE', 'KNOWN')])
        researcher = fake_research.ScriptedResearcher('APPROVE')
        outcomes = self.research(fake_research.InOrder(reviser, researcher),
                                 revise=self.asked,
                                 candidates=2)
        self.assertEqual(len(outcomes), 2)
        self.assertEqual(outcomes[0].branch, self.first.branch)
        self.assertNotIn('[wording]', researcher.tasks[0])
        self.assertIn('develop one new claim', researcher.tasks[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RefusedRevisionTest(_RevisionTestCase):
    """Claims that cannot be revised."""

    def test_unknown_claim(self):
        self.asked = revision.Revision('other_bound', 'x', _CHANGES)
        self.assert_refused('toy:other_bound is not a claim on this branch')

    def test_sealed_claim(self):
        lock = json.loads((self.root / 'sealed.lock').read_text())
        names = [
            f'domains/toy/claims/{_CLAIM}.json',
            'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean'
        ]
        lock['units'][f'toy:{_CLAIM}'] = {
            'files': {
                name: freeze.digest(self.root / name) for name in names
            },
            'imports': {}
        }
        (self.root / 'sealed.lock').write_text(json.dumps(lock))
        self.assert_refused('is at review level "agent"')

    def test_claim_without_a_round_left(self):
        # An approved claim gets a later round only by a revision; after it,
        # its rounds go on as any other's, up to the fifth.
        self.revise(_Reviser(reviews=[('REVISE', 'KNOWN')]))
        agent = fake_research.ScriptedResearcher('REVISE')
        for _ in range(claim_review.MAX_ROUNDS - 2):
            self.research_one(agent)
        self.assert_refused('has had 5 review rounds on this branch, and a '
                            'claim has at most 5')

    def test_claim_that_waits_for_its_review(self):
        outcome = self.revise(_Reviser(review_exit_code=1))
        self.assertEqual(outcome.waiting, _CLAIM)
        self.assert_refused(f'{_CLAIM} waits for its review on '
                            f'{self.first.branch}; run that first, without '
                            '--revise')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class UnfinishedRevisionTest(_RevisionTestCase):
    """Revisions that were interrupted or wait for their review."""

    def test_waiting_revision_keeps_its_problems_and_is_only_reviewed(self):
        outcome = self.revise(_Reviser(files={}, review_exit_code=1))
        self.assertEqual(outcome.waiting, _CLAIM)
        self.assertEqual(len(outcome.problems), 2, outcome.problems)
        self.assertIn('`python -m loopgt auto-research toy`',
                      outcome.next_steps[0])
        agent = _Reviser(verdict='APPROVE')
        finished = self.research_one(agent)
        self.assertEqual(agent.tasks, [])
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})

    def test_interrupted_revision_is_resumed_as_one(self):
        outcome = self.revise(fake_research.InterruptedResearcher())
        left = outcome.interrupted
        self.assertEqual(left.revise, _CLAIM)
        self.assertIsNone(left.re_review)
        self.assertIn(
            'from its checkpoint: `python -m loopgt '
            'auto-research toy`', outcome.next_steps[0])
        self.assert_refused('continue it without --re-review and --revise')
        agent = _Reviser(files={}, verdict='APPROVE')
        finished = self.research_one(agent)
        self.assertIn('> > 1.  [wording] Name the assumption.', agent.tasks[0])
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(len(finished.problems), 2, finished.problems)

    def test_other_interruptions_are_no_revisions(self):
        # A run on the approved claim's branch starts no Researcher, so the
        # interrupted round is a new candidate's.
        self.git('switch', '-q', 'main')
        outcome = self.research_one(fake_research.InterruptedResearcher())
        self.assertIsNone(outcome.interrupted.revise)

    def test_an_approved_claim_without_a_revision_runs_no_agent(self):
        agent = _Reviser()
        outcome = self.research_one(agent)
        self.assertEqual((agent.tasks, agent.reviews), ([], []))
        self.assertEqual(outcome.branch, self.first.branch)
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})


if __name__ == '__main__':
    unittest.main()
