"""Tests for the questions of a paper that get no challenge.

As in ``paper_test``, the pipelines and git are real and the gate runs
in-process after every merge; the agents and Lean are stand-ins.
"""

import unittest

from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.records import frontier
from tests import fake_paper
from tests.pipelines import paper_test

QUESTION = paper_test.QUESTION


class NoStatementTest(paper_test.PaperTestCase):
    """A survey that lists its question with no statement yet."""

    def test_the_question_gets_no_challenge(self):
        self.agents.surveyor = fake_paper.Surveyor(
            f'{frontier.NO_STATEMENT} Which instances attain the ratio?')
        outcome = self.run_paper(until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn('survey toy', outcome.merged)
        self.assertNotIn(f'challenge toy@{QUESTION}', outcome.merged)
        # No agent worked on a challenge, and nothing was set aside.
        self.assertEqual(self.agents.challenge.roles, [])
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual((state.skipped, state.left), ([], []))
        self.assertTrue(
            any(f'toy@{QUESTION}: no challenge' in line for line in self.lines),
            self.lines)
        self.assertIn(f'Question `{QUESTION}`: no challenge', outcome.report)
        self.assertEqual(
            self.paper_record(outcome.branch)['questions_not_sealed'], [])


if __name__ == '__main__':
    unittest.main()
