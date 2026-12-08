"""Tests for loopgt.records.frontier.

The form of the open questions.
"""

import pathlib
import unittest

from loopgt.records import frontier

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]


def entry(question_id: str) -> str:
    """Returns the parts of a question with an id."""
    return ''.join(f'*   **{part}.** `{question_id}`\n' if part ==
                   frontier.ID_PART else f'*   **{part}.** Text.\n'
                   for part in frontier.PARTS)


GOOD = (f'{frontier.FIRST_LINE}\n\n# Open questions on `toy`\n\nThe model.\n\n'
        f'## The gap\n\n{entry("the_gap")}\n## Another gap\n\n'
        f'{entry("another_gap")}\n## {frontier.PROPOSALS}\n\n*   None.\n')


class FrontierTest(unittest.TestCase):
    """What the form of the file requires, and which path it has."""

    def test_good_file_has_no_problem(self):
        self.assertEqual(frontier.problems(GOOD), [])

    def test_formulas_are_checked(self):
        self.assertEqual(
            frontier.problems(GOOD.replace('Text.', 'Text $x_{i$.', 1)),
            ['the formula "$x_{i$" has a missing "}"'])

    def test_no_open_question_is_allowed(self):
        self.assertEqual(
            frontier.problems(f'{frontier.FIRST_LINE}\n\n## Proposals\n'), [])

    def test_first_line_is_fixed(self):
        for text in (f'\n{GOOD}', f'# Title\n{GOOD}', ''):
            self.assertIn(f'the first line is not "{frontier.FIRST_LINE}"',
                          frontier.problems(text))

    def test_a_reviewed_file_says_so(self):
        reviewed = GOOD.replace(frontier.FIRST_LINE, frontier.REVIEWED_LINE)
        self.assertEqual(frontier.problems(reviewed), [])

    def test_reordered(self):
        text = frontier.reordered(GOOD, ['another_gap', 'the_gap'],
                                  frontier.REVIEWED_LINE)
        self.assertEqual(frontier.problems(text), [])
        self.assertEqual([found for _, found in frontier.ids(text)],
                         ['another_gap', 'the_gap'])
        self.assertTrue(text.startswith(f'{frontier.REVIEWED_LINE}\n\n# '))
        self.assertTrue(
            text.endswith(f'## {frontier.PROPOSALS}\n\n*   None.\n'))
        # A question that the order lacks is left out; the same order is the
        # same text.
        self.assertEqual(
            frontier.ids(
                frontier.reordered(GOOD, ['the_gap'], frontier.FIRST_LINE)),
            [('The gap', 'the_gap')])
        self.assertEqual(
            frontier.reordered(GOOD, ['the_gap', 'another_gap'],
                               frontier.FIRST_LINE), GOOD)

    def test_proposals_is_the_last_section(self):
        expected = ['the last section is not "## Proposals"']
        self.assertEqual(
            frontier.problems(GOOD.replace('## Proposals', '### Proposals')),
            expected)
        self.assertEqual(
            frontier.problems(f'{GOOD}\n## More\n\n{entry("more")}'), expected)

    def test_question_needs_every_part(self):
        text = GOOD.replace('*   **Upper bound.** Text.\n', '', 1)
        self.assertEqual(frontier.problems(text),
                         ['the question "The gap" lacks: Upper bound'])

    def test_ids(self):
        self.assertEqual(frontier.ids(GOOD), [('The gap', 'the_gap'),
                                              ('Another gap', 'another_gap')])

    def test_question_part(self):
        text = GOOD.replace(
            '*   **Question.** Text.\n*   **Lower bound.** Text.\n'
            '*   **Upper bound.** Text.\n*   **Our claims.** Text.\n'
            '*   **Beyond the Setup.** Text.\n\n## Proposals',
            '*   **Question.** How large is it?\n    Exactly.\n'
            '*   **Lower bound.** 3/2.\n*   **Upper bound.** 2.\n'
            '*   **Our claims.** None.\n*   **Beyond the Setup.** No.\n\n'
            '## Proposals')
        self.assertEqual(
            frontier.question_part(text, 'another_gap', frontier.QUESTION_PART),
            'How large is it?\nExactly.')
        self.assertEqual(
            frontier.question_part(text, 'another_gap', 'Lower bound'), '3/2.')
        self.assertEqual(
            frontier.question_part(text, 'the_gap', frontier.QUESTION_PART),
            'Text.')
        self.assertIsNone(
            frontier.question_part(text, 'no_gap', frontier.QUESTION_PART))
        self.assertIsNone(frontier.question_part(text, 'the_gap', 'Nothing'))

    def test_every_question_has_an_id_of_its_own(self):
        for text, expected in (
            (GOOD.replace('*   **Id.** `the_gap`\n',
                          ''), 'the question "The gap" lacks: Id'),
            (GOOD.replace('`the_gap`', '`The-Gap`'),
             'the question "The gap" has the id `The-Gap`, which is not one'),
            (GOOD.replace('`the_gap`', 'the_gap'),
             'the question "The gap" has the id the_gap, which is not one'),
            (GOOD.replace('`the_gap`',
                          f'`{"a" * 41}`'), 'which is not one in backticks'),
            (GOOD.replace('`another_gap`', '`the_gap`'),
             'the questions "The gap" and "Another gap" have the same id'),
        ):
            with self.subTest(expected=expected):
                found = frontier.problems(text)
                self.assertEqual(len(found), 1, found)
                self.assertIn(expected, found[0])

    def test_path(self):
        self.assertEqual(frontier.path('toy'), 'domains/toy/frontier.md')
        self.assertTrue(frontier.is_frontier('domains/toy/frontier.md'))
        for name in ('domains/frontier.md', 'domains/toy/x/frontier.md',
                     'results/toy/frontier.md', 'domains/toy/findings.md'):
            self.assertFalse(frontier.is_frontier(name), name)
        self.assertEqual(frontier.review_path('toy'),
                         'domains/toy/frontier_review_agent.md')
        self.assertTrue(frontier.is_review(frontier.review_path('toy')))
        self.assertFalse(frontier.is_review('domains/toy/frontier.md'))

    def test_a_question_with_no_statement_yet(self):
        self.assertEqual(frontier.unstated(GOOD), [])
        question = '*   **Question.** Text.\n'
        self.assertEqual(GOOD.count(question), 2)
        # The words are read where the survey is asked to put them, and also
        # in another case, in emphasis, without the full stop, over two
        # lines and after other words.
        for said in (f'{frontier.NO_STATEMENT} Which instances attain it?',
                     '**No statement yet.** Which games?',
                     'no statement yet: which games?',
                     'Which instances attain the bound? No statement\n'
                     '    yet.'):
            with self.subTest(said=said):
                first, second = GOOD.split(question)[:2]
                text = (first + question + second +
                        f'*   **Question.** {said}\n' + GOOD.split(question)[2])
                self.assertEqual(frontier.problems(text), [])
                self.assertEqual(frontier.unstated(text), ['another_gap'])
        # In another part they say nothing about the question.
        other = GOOD.replace('*   **Upper bound.** Text.',
                             '*   **Upper bound.** No statement yet.')
        self.assertEqual(frontier.unstated(other), [])

    def test_the_prompts_name_the_words_that_are_read(self):
        for name in ('survey.md', 'survey_review.md'):
            prompt = (_REPO_ROOT / 'agents' / 'prompts' /
                      name).read_text(encoding='utf-8')
            self.assertIn(f'`{frontier.NO_STATEMENT}`', prompt, name)

    def test_survey_prompt_shows_the_form_that_is_checked(self):
        prompt = (_REPO_ROOT / 'agents' / 'prompts' /
                  'survey.md').read_text(encoding='utf-8')
        example = prompt.split('```markdown\n')[1].split('```')[0]
        self.assertIn("`<the question's id>`", example)
        example = example.replace("<the question's id>", 'an_id')
        self.assertEqual(frontier.problems(example), [])


class WithQuestionTest(unittest.TestCase):
    """Adding a question to a file of open questions."""

    _PARTS = {
        'Id': '`new_one`',
        'Question': 'Does it hold?',
        'Lower bound': 'None.',
        'Upper bound': 'None.',
        'Our claims': 'None.',
        'Beyond the Setup': 'Nothing.',
    }

    def test_it_comes_last_before_the_proposals(self):
        text = frontier.with_question(GOOD, 'A new one', self._PARTS)
        self.assertEqual(frontier.problems(text), [])
        self.assertEqual(frontier.ids(text)[-1], ('A new one', 'new_one'))
        self.assertLess(text.index('## A new one'),
                        text.index(f'## {frontier.PROPOSALS}'))
        self.assertTrue(text.startswith(GOOD[:GOOD.index('## The gap')]))

    def test_a_question_added_to_a_reviewed_file_was_not_reviewed(self):
        reviewed = GOOD.replace(frontier.FIRST_LINE, frontier.REVIEWED_LINE)
        text = frontier.with_question(reviewed, 'A new one', self._PARTS)
        self.assertTrue(text.startswith(f'{frontier.FIRST_LINE}\n'))

    def test_a_new_file_has_its_heading_and_proposals(self):
        text = frontier.with_question('', 'A new one', self._PARTS,
                                      'Open questions on `toy`')
        self.assertEqual(frontier.problems(text), [])
        self.assertTrue(text.startswith(f'{frontier.FIRST_LINE}\n\n# Open '))
        self.assertEqual(frontier.ids(text), [('A new one', 'new_one')])

    def test_a_part_of_several_lines_is_indented(self):
        text = frontier.with_question('', 'A new one', {
            **self._PARTS, 'Question': 'First.\nSecond.'
        }, 'Open questions')
        self.assertIn('*   **Question.** First.\n    Second.\n', text)


if __name__ == '__main__':
    unittest.main()
