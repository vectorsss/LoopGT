"""Tests for ci.gate.statement_rules, through the gate.

A statement that a domain keeps enters with its question and stays as it
was, under the strict rules.
"""

import json

from loopgt.records import frontier
from loopgt.records import questions
from ci.gate import review_gate
from tests import git_fixture
from tests.records import frontier_test

_FRONTIER = 'domains/toy/frontier.md'
_REGISTER = 'domains/toy/questions.json'
_STATEMENT = 'domains/toy/statements/the_gap_statement.md'
_TEXT = ('# The gap\n\n## Question\n\nHow large is the gap?\n\n'
         '## Definitions\n\nThe gap is a difference.\n\n'
         '## Answered when\n\nA value in either direction.\n')
# A change of the open questions that lists the questions of
# frontier_test.GOOD, ``the_gap`` and ``another_gap``.
_LISTED = {
    _FRONTIER:
        frontier_test.GOOD,
    _REGISTER:
        questions.dump({
            question_id: {
                'number': number,
                'title': title,
                'listed': '2026-11-24',
                'status': 'open'
            } for number, (
                title,
                question_id) in enumerate(frontier.ids(frontier_test.GOOD), 1)
        }),
}


class KeptStatementTest(git_fixture.GitTestCase):
    """A pull request on top of a base with one domain."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'domains/toy/domain.json':
                json.dumps({
                    'name': 'toy',
                    'title': 'Toy',
                    'lean_module': 'LoopGT.Domains.Toy',
                    'result_classes': ['bound'],
                    'targets': [],
                }),
            'results/.gitkeep':
                '',
        })

    def _problems(self, strict: bool = True) -> list[str]:
        return review_gate.check(self.root, self.base, 'HEAD', strict).problems

    def _assert_problem(self, text: str) -> None:
        problems = self._problems()
        self.assertTrue(any(text in problem for problem in problems), problems)

    def test_a_statement_enters_with_its_question(self):
        self.commit({**_LISTED, _STATEMENT: _TEXT})
        for strict in (False, True):
            self.assertEqual(self._problems(strict), [])

    def test_a_statement_without_its_question_fails(self):
        self.base = self.commit(_LISTED)
        self.commit({_STATEMENT: _TEXT})
        self.assertEqual(self._problems(strict=False), [])
        self.assertEqual(len(self._problems()), 1, self._problems())
        self._assert_problem(
            f'{_STATEMENT}: a statement enters with its question, and this '
            f'pull request does not add the_gap to {_REGISTER}')

    def test_the_statement_of_no_question_fails(self):
        other = 'domains/toy/statements/no_such_gap_statement.md'
        self.commit({**_LISTED, other: _TEXT})
        self._assert_problem('does not add no_such_gap to')

    def test_a_kept_statement_stays_as_it_was(self):
        self.base = self.commit({**_LISTED, _STATEMENT: _TEXT})
        for changed in (_TEXT + '\nMore.\n', None):
            with self.subTest(changed=changed):
                self.commit({_STATEMENT: changed})
                self.assertEqual(self._problems(strict=False), [])
                self.assertEqual(len(self._problems()), 1, self._problems())
                self._assert_problem(
                    f'{_STATEMENT}: the statement of the_gap stays as it was')

    def test_a_kept_statement_has_no_hints(self):
        hints = _TEXT + '\n## Hints\n\nTry induction.\n'
        self.commit({**_LISTED, _STATEMENT: hints})
        self._assert_problem(
            f'{_STATEMENT}: a kept statement has no section "Hints"')

    def test_a_text_that_is_no_statement_fails(self):
        self.commit({**_LISTED, _STATEMENT: 'How large is the gap?\n'})
        self._assert_problem(f'{_STATEMENT}: not a statement:')

    def test_nothing_else_enters_the_folder(self):
        for other in ('domains/toy/statements/notes.md',
                      'domains/toy/statements/the_gap.md',
                      'domains/toy/statements/more/the_gap_statement.md'):
            with self.subTest(other=other):
                self.commit({**_LISTED, other: _TEXT})
                self._assert_problem(
                    f'{other}: the folder holds the statements of the '
                    'questions of toy')
                self.commit({other: None})

    def test_a_statement_of_another_domain_does_not_come_along(self):
        other = 'domains/other/statements/the_gap_statement.md'
        self.commit({**_LISTED, other: _TEXT})
        self._assert_problem(
            f'{other}: a pull request that changes the open questions of '
            'toy changes nothing but')
        self._assert_problem(
            'does not add the_gap to domains/other/questions.json')
