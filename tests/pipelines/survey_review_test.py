"""Tests for loopgt.pipelines.survey_review: the review of a survey."""

import json
import shutil
import unittest

from loopgt.pipelines import survey_review
from loopgt.records import frontier
from loopgt.records import questions
from ci.gate import review_gate
from tests import fake_repo
from tests import fake_survey
from tests.pipelines import survey_test
from tests.records import frontier_test

_FILE = frontier.path('toy')
_REVIEW = frontier.review_path('toy')
_REGISTER = questions.path('toy')


def listing(*ids: str) -> str:
    """A survey's file with these questions, in this order."""
    return (f'{frontier.FIRST_LINE}\n\n# Open questions on `toy`\n\n'
            'The model.\n\n' +
            ''.join(f'## The question {found}\n\n{frontier_test.entry(found)}\n'
                    for found in ids) +
            f'## {frontier.PROPOSALS}\n\n*   None.\n')


def _keep(*ids: str) -> list[dict]:
    return [{'id': found, 'verdict': survey_review.KEEP} for found in ids]


class OrderTest(unittest.TestCase):
    """Reading a review's order, and merging it with the survey's."""

    def test_blind_lists_the_questions_by_id(self):
        text = listing('gamma', 'alpha', 'beta')
        given = survey_review.blind(text)
        self.assertEqual([found for _, found in frontier.ids(given)],
                         ['alpha', 'beta', 'gamma'])
        self.assertEqual(frontier.problems(given), [])

    def test_a_well_formed_order(self):
        review = (f'# Review\n\n### Order\n\nSee below.\n\n## Order\n\n'
                  f'```json\n{json.dumps(_keep("b", "a"))}\n```\n')
        entries, problems = survey_review.parse(review, ['a', 'b'], set())
        self.assertEqual(problems, [])
        self.assertEqual([entry['id'] for entry in entries], ['b', 'a'])

    def test_orders_out_of_form(self):
        drop = {'id': 'b', 'verdict': survey_review.DROP}
        cases = (
            ('# Review\n', 'no section "## Order"'),
            ('## Order\n\n```json\n{\n```\n', 'not JSON'),
            ('## Order\n\n```json\n{"a": 1}\n```\n', 'not a list'),
            (_keep('a', 'a', 'b'), 'names `a` twice'),
            (_keep('a', 'b', 'c'), 'names `c`, which the survey'),
            (_keep('a'), 'leaves out `b`'),
            (_keep('a') + [{
                'id': 'b'
            }], '`b` has no verdict'),
            (_keep('a') + [drop], '`b` is dropped without a reason'),
            (_keep('b') + [{
                'id': 'a',
                'verdict': survey_review.DROP,
                'reason': 'Known.'
            }], '`a` is in the register'),
        )
        for review, words in cases:
            with self.subTest(words=words):
                if not isinstance(review, str):
                    review = f'## Order\n\n```json\n{json.dumps(review)}\n```\n'
                _, problems = survey_review.parse(review, ['a', 'b'], {'a'})
                self.assertTrue(any(words in problem for problem in problems),
                                problems)

    def test_the_merge_sums_the_places_and_breaks_ties_by_the_survey(self):
        order, dropped, ranked, apart = survey_review.merge(['a', 'b', 'c'],
                                                            _keep(
                                                                'c', 'a', 'b'))
        self.assertEqual(order, ['a', 'c', 'b'])
        # c is last for the survey and first for the review.
        self.assertEqual((dropped, ranked, apart), ([], ['c', 'a', 'b'], ['c']))
        # The same order twice is that order.
        self.assertEqual(
            survey_review.merge(['a', 'b'], _keep('a', 'b'))[0], ['a', 'b'])
        # Ties go the survey's way.
        self.assertEqual(
            survey_review.merge(['a', 'b'], _keep('b', 'a'))[0], ['a', 'b'])

    def test_drops_and_places_far_apart(self):
        entries = _keep('d', 'c', 'b', 'a') + [{
            'id': 'e',
            'verdict': survey_review.DROP,
            'reason': ' Known since 1990. '
        }]
        order, dropped, _, apart = survey_review.merge(
            ['a', 'b', 'c', 'd', 'e'], entries)
        self.assertEqual(dropped, [('e', 'Known since 1990.')])
        self.assertNotIn('e', order)
        self.assertEqual(apart, ['a', 'd'])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SurveyReviewTest(survey_test._SurveyTestCase):  # pylint: disable=protected-access
    """A survey with its review, from a scripted Researcher and Reviewer."""

    def survey_with(self, reviewer, text=None, register=None):
        """Runs a survey that writes ``text``, reviewed by ``reviewer``."""
        contents = {_FILE: text or listing('alpha', 'beta', 'gamma')}
        commits = ((_FILE,),)
        if register is not None:
            contents[_REGISTER] = register
            commits = ((_FILE, _REGISTER),)
        surveyor = survey_test.ScriptedSurveyor(contents=contents,
                                                commits=commits)
        # pylint: disable-next=protected-access
        return self._survey(fake_survey.with_review(surveyor, reviewer))

    def at_branch(self, outcome, path):
        """Returns a file on the survey's branch."""
        return self._git('show', f'{outcome.branch}:{path}')

    def test_the_reviewer_ranks_blind_and_the_orders_are_merged(self):
        reviewer = fake_survey.SurveyReviewer(order=['gamma', 'alpha', 'beta'])
        text = listing('beta', 'gamma', 'alpha')
        outcome = self.survey_with(reviewer, text)
        self.assertEqual(outcome.problems, ())
        # It saw the questions in the order of their ids, in a work tree of
        # its own, which is gone.
        self.assertEqual(reviewer.given, [['alpha', 'beta', 'gamma']])
        self.assertNotEqual(reviewer.trees[0], self.root)
        self.assertFalse(reviewer.trees[0].exists())
        self.assertIn(survey_review.PROMPT, reviewer.tasks[0])
        # The survey: beta, gamma, alpha; the review: gamma, alpha, beta.
        merged = self.at_branch(outcome, _FILE)
        self.assertEqual([found for _, found in frontier.ids(merged)],
                         ['gamma', 'beta', 'alpha'])
        self.assertTrue(merged.startswith(frontier.REVIEWED_LINE))
        self.assertEqual(frontier.problems(merged + '\n'), [])
        # The new questions are numbered in the merged order.
        register = questions.parse(self.at_branch(outcome, _REGISTER))
        self.assertEqual(
            sorted(register, key=lambda found: register[found]['number']),
            ['gamma', 'beta', 'alpha'])
        review = self.at_branch(outcome, _REVIEW)
        self.assertIn(f'## {survey_review.MERGE_HEADING}', review)
        self.assertIn('| `gamma` | 2 | 1 | 1 |', review)
        self.assertEqual(outcome.review.order, ('gamma', 'beta', 'alpha'))
        # The survey's pull request passes the gate under the strict rules.
        problems = review_gate.check(self.root,
                                     'main',
                                     outcome.branch,
                                     strict=True).problems
        self.assertEqual(problems, [])

    def test_a_dropped_question_is_not_numbered(self):
        reviewer = fake_survey.SurveyReviewer(
            drop={'beta': 'A standard argument settles it.'})
        outcome = self.survey_with(reviewer)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.review.dropped,
                         (('beta', 'A standard argument settles it.'),))
        merged = self.at_branch(outcome, _FILE)
        self.assertEqual([found for _, found in frontier.ids(merged)],
                         ['alpha', 'gamma'])
        register = questions.parse(self.at_branch(outcome, _REGISTER))
        self.assertNotIn('beta', register)
        self.assertIn('*   `beta`: A standard argument settles it.',
                      self.at_branch(outcome, _REVIEW))

    def test_a_question_of_the_register_is_not_dropped(self):
        listed = {
            'alpha': survey_test._record(1, 'The question alpha'),  # pylint: disable=protected-access
        }
        (self.root / _REGISTER).write_text(questions.dump(listed))
        (self.root / _FILE).write_text(listing('alpha'))
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'An earlier survey.')
        reviewer = fake_survey.SurveyReviewer(drop={'alpha': 'Not open.'})
        outcome = self.survey_with(reviewer, listing('alpha', 'beta'))
        self.assertEqual(len(outcome.problems), 1)
        self.assertIn('`alpha` is in the register', outcome.problems[0])
        self.assertIsNone(outcome.review)
        self.assertTrue(outcome.review_run)
        self.assertFalse(
            self._git('ls-tree', '--name-only', outcome.branch, _REVIEW))

    def test_reviews_that_are_not_recorded(self):

        def commit(tree):
            fake_repo.git(tree, 'add', '-A')
            fake_repo.git(tree, 'commit', '-q', '-m', 'Mine.')

        cases = (
            ({
                'text': '# Review\n\nAll good.\n'
            }, 'no section "## Order"'),
            ({
                'exit_code': 1
            }, 'ended with status "failed"'),
            ({
                'during': lambda tree: (tree / 'scratch.txt').write_text('x')
            }, 'changed files that are not its review: scratch.txt'),
            ({
                'during':
                    lambda tree: (tree / _FILE).write_text(listing('alpha'))
            }, f'changed files that are not its review: {_FILE}'),
            ({
                'during': commit
            }, 'committed in its work tree'),
        )
        for options, words in cases:
            with self.subTest(words=words):
                self.setUp()
                outcome = self.survey_with(
                    fake_survey.SurveyReviewer(**options))
                self.assertEqual(len(outcome.problems), 1, outcome.problems)
                self.assertIn(words, outcome.problems[0])
                self.assertIsNone(outcome.review)
                # Nothing was delivered, and the work tree is clean.
                self.assertIsNone(outcome.delivered.pull_request)
                self.assertEqual(self._git('status', '--porcelain'), '')


if __name__ == '__main__':
    unittest.main()
