"""Tests for loopgt.pipelines.paper_research: the revision of a merged
claim whose seal stays aside (``auto-paper --revise``), and the second
Reviewer that its seal needs."""

import unittest

from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from tests import fake_repo
from tests import fake_research
from tests.pipelines import paper_test

CLAIM = paper_test.CLAIM
_SECOND_REVIEW = ('# Second review\n\n## Required changes\n\n'
                  '1.  [wording] Name the assumption.\n'
                  '    Done when: the title names it.\n\n'
                  'SIGNIFICANCE: SUBSTANTIVE\nVERDICT: REVISE\n')


class _Reviser(fake_research.ScriptedResearcher):
    """A Researcher whose every round also answers a review, as a revision
    must."""

    def research(self, cwd, run_id):
        folder = cwd / fake_research.RESULT
        folder.mkdir(parents=True, exist_ok=True)
        (folder / 'response.md'
        ).write_text(f'The changes are made, round {len(self.tasks)}.\n')
        (folder / 'summary.md'
        ).write_text(f'# A better bound, round {len(self.tasks)}\n')
        return super().research(cwd, run_id)


class ReviseTest(paper_test.PaperTestCase):
    """A claim whose second review does not agree, revised in the paper."""

    def test_a_claim_whose_seal_stays_aside_is_revised_and_sealed(self):
        researcher = _Reviser(reviews=[('APPROVE', 'SUBSTANTIVE'),
                                       ('REVISE', 'SUBSTANTIVE'),
                                       ('APPROVE', 'SUBSTANTIVE')],
                              namespaced=True)
        self.agents = paper_test.Agents(researcher=researcher)
        self.agents.second_reviewer = paper_test.SecondReviewer('REVISE')
        first = self.run_paper()
        self.assertNotIn(f'seal toy:{CLAIM}', first.merged)
        review = self.root / 'runs' / 'second' / 'review.md'
        review.parent.mkdir(parents=True)
        review.write_text(_SECOND_REVIEW)
        self.agents.second_reviewer = paper_test.SecondReviewer('APPROVE')
        outcome = self.run_paper(revise=(CLAIM, 'runs/second/review.md'))
        self.assertTrue(outcome.complete, outcome.stopped)
        stages = self.stages(outcome.branch)
        self.assertEqual(stages.count(f'research toy:{CLAIM}'), 2)
        self.assertEqual(stages.count(f'seal toy:{CLAIM}'), 1)
        self.assertEqual(self.status(), 'approved')
        self.assertEqual(self.agents.second_reviewer.calls, 1)
        # The revision's review asked for more, so it took a later round.
        self.assertEqual(len(researcher.reviews), 3)
        # The Researcher of the revision was given the required changes.
        self.assertIn('Name the assumption.', researcher.tasks[-2])
        self.assertNotIn('Name the assumption.', researcher.tasks[-1])
        base = self.git('merge-base', 'main', outcome.branch)
        self.assertEqual(
            paper_test.gate(self.root, base, 'HEAD', outcome.branch,
                            paper_record.GATE_MODULES), [])
        # A revision is done once per review file.
        roles = len(self.agents.roles)
        again = self.run_paper(revise=(CLAIM, 'runs/second/review.md'))
        self.assertTrue(again.complete, again.stopped)
        self.assertEqual(len(self.agents.roles), roles)

    def test_a_revision_needs_a_merged_claim(self):
        self.agents = paper_test.Agents(
            researcher=fake_research.ScriptedResearcher(
                reviews=[('APPROVE', 'KNOWN')], namespaced=True))
        self.run_paper()
        outcome = self.run_paper(revise=(CLAIM, 'runs/second/review.md'))
        self.assertIn(f'merged no claim {CLAIM}', outcome.stopped)

    def test_a_paper_without_a_second_reviewer_starts_no_run(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'LOOPGT_BACKEND_SECOND_REVIEWER'):
            paper.auto_paper(self.root,
                             'toy',
                             paper.PaperOptions(source='papers/toy.pdf'),
                             environ=fake_repo.ENVIRON,
                             executor=paper_test.executor_of(self.agents),
                             git_runner=fake_repo.git_runner,
                             log=self.lines.append)
        self.assertEqual(self.agents.roles, [])
        self.assertEqual(self.git('branch', '--format=%(refname:short)'),
                         'main')


if __name__ == '__main__':
    unittest.main()
