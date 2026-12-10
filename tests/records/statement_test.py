"""Tests for loopgt.records.statement.

A question as its owner states it, and its place in the list of open
questions.
"""

import datetime
import json
import pathlib
import tempfile
import unittest
from unittest import mock

from loopgt.records import frontier
from loopgt.records import questions
from loopgt.records import statement
from tests.records import frontier_test

_DAY = datetime.date(2026, 12, 9)
_TEXT = '''# The share of three agents

## Question

What is the largest $r$ such that every instance with three agents has an
$r$-MMS allocation?

## Definitions

An allocation is $r$-MMS if every agent gets at least $r$ times her share.

*   The share of an agent is the best worst bundle.

## References

A. Author, *A paper*, arXiv:2205.05363.

## Answered when

A lower bound above $11/12$, or an upper bound below $39/40$.

## Hints

Try nine items.
'''
_LOWER = '$11/12$: A. Author, *A paper*, arXiv:2205.05363, Theorem 1.'
_UPPER = '$39/40$: B. Author, *Another*, arXiv:2104.04977, Section 3.'


def _parsed(text: str = _TEXT, name: str = 'notes/three_agents.md'):
    return statement.parse(name, text)


def _without(section: str) -> str:
    """The statement without one of its sections."""
    start = _TEXT.index(f'## {section}')
    end = _TEXT.find('\n## ', start)
    return _TEXT[:start] + (_TEXT[end + 1:] if end >= 0 else '')


class ParseTest(unittest.TestCase):
    """What a statement file holds."""

    def test_the_name_gives_the_id_and_the_first_line_the_title(self):
        found = _parsed()
        self.assertEqual(found.question_id, 'three_agents')
        self.assertEqual(found.title, 'The share of three agents')
        self.assertTrue(found.question.startswith('What is the largest'))
        self.assertTrue(found.question.endswith('allocation?'))
        self.assertIn('*   The share of an agent', found.definitions)
        self.assertEqual(found.references,
                         'A. Author, *A paper*, arXiv:2205.05363.')
        self.assertTrue(found.answered_when.startswith('A lower bound above'))
        self.assertEqual(found.hints, 'Try nine items.')

    def test_the_sections_come_in_any_order(self):
        text = ('# A title\n\n## Answered when\n\nA proof.\n\n## Definitions\n'
                '\nAs usual.\n\n## Question\n\nDoes it hold?\n')
        found = _parsed(text)
        self.assertEqual(
            (found.question, found.definitions, found.answered_when),
            ('Does it hold?', 'As usual.', 'A proof.'))
        self.assertEqual((found.references, found.hints), ('', ''))

    def test_the_name_must_be_an_id(self):
        for name in ('Three-Agents.md', 'notes/3agents.md', 'three_agents.txt',
                     'three_agents', 'a' * 41 + '.md'):
            with self.assertRaisesRegex(statement.StatementError,
                                        'named <id>.md',
                                        msg=name):
                _parsed(name=name)

    def test_a_file_without_a_title_is_refused(self):
        for text in (_TEXT.split('\n', 1)[1], 'A line.\n' + _TEXT, ''):
            with self.assertRaisesRegex(statement.StatementError,
                                        'does not start with its title'):
                _parsed(text)

    def test_text_outside_the_sections_is_refused(self):
        text = _TEXT.replace('\n## Question', '\nSome words.\n\n## Question')
        with self.assertRaisesRegex(statement.StatementError,
                                    'between its title and its first section'):
            _parsed(text)

    def test_a_section_must_be_one_of_the_five(self):
        with self.assertRaisesRegex(statement.StatementError,
                                    'has the section "Answer when"'):
            _parsed(_TEXT.replace('## Answered when', '## Answer when'))

    def test_a_section_comes_once(self):
        with self.assertRaisesRegex(statement.StatementError,
                                    'the section "Hints" twice'):
            _parsed(_TEXT + '\n## Hints\n\nMore.\n')

    def test_the_required_sections_must_say_something(self):
        for section in statement.REQUIRED:
            with self.assertRaisesRegex(statement.StatementError,
                                        f'lacks the section.s. {section}'):
                _parsed(_without(section))
        empty = _TEXT.replace(
            'A lower bound above $11/12$, or an upper bound '
            'below $39/40$.\n', '')
        with self.assertRaisesRegex(statement.StatementError,
                                    'lacks the section.s. Answered when'):
            _parsed(empty)

    def test_references_and_hints_may_be_left_out(self):
        found = _parsed(_without('Hints'))
        self.assertEqual(found.hints, '')
        self.assertEqual(_parsed(_without('References')).references, '')

    def test_a_long_file_is_refused(self):
        with self.assertRaisesRegex(statement.StatementError,
                                    'more than the 20000'):
            _parsed(_TEXT + 'x' * statement.MAX_CHARACTERS)

    def test_a_formula_that_the_site_cannot_show_is_refused(self):
        text = _TEXT.replace('$11/12$', r'$\undefinedmacro{1}$')
        self.assertTrue(frontier.problems(text))
        with self.assertRaises(statement.StatementError):
            _parsed(text)


class PublicTest(unittest.TestCase):
    """What the agents before the Solvers read."""

    def test_the_public_text_has_no_hints(self):
        public = _parsed().public()
        self.assertNotIn('Hints', public)
        self.assertNotIn('nine items', public)
        for section in ('Question', 'Definitions', 'References',
                        'Answered when'):
            self.assertIn(f'## {section}\n', public)

    def test_the_public_text_is_a_statement_again(self):
        found = _parsed()
        again = statement.parse('three_agents.md', found.public())
        self.assertEqual(again,
                         statement.Statement(**{
                             **vars(found), 'hints': ''
                         }))

    def test_the_part_of_the_list_has_no_hints(self):
        part = statement.question_part(_parsed())
        self.assertNotIn('nine items', part)
        self.assertTrue(part.startswith('What is the largest'))
        self.assertIn('\n\nAnswered when:\n\nA lower bound above', part)
        self.assertIn('\n\nDefinitions, as the owner gives them:\n\nAn ', part)
        # A list of the statement stays a list, under its line.
        self.assertIn('\n\n*   The share of an agent', part)
        self.assertIn('\n\nReferences, as the owner gives them:\n\nA. ', part)
        self.assertTrue(part.endswith(statement.OWNER_LINE))
        self.assertNotIn(
            'References',
            statement.question_part(_parsed(_without('References'))))


class KeptTest(unittest.TestCase):
    """Where a domain keeps the statement of a question."""

    def test_a_kept_statement_is_the_public_text_in_the_domains_folder(self):
        found = _parsed()
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            kept = statement.keep(root, 'toy', found)
            self.assertEqual(
                kept, 'domains/toy/statements/three_agents_statement.md')
            self.assertEqual(kept, statement.path('toy', 'three_agents'))
            self.assertEqual((root / kept).read_text(encoding='utf-8'),
                             found.public())

    def test_a_path_says_whose_statement_it_is(self):
        kept = statement.path('toy', 'three_agents')
        self.assertEqual(statement.kept(kept), ('toy', 'three_agents'))
        self.assertEqual(statement.folder_of(kept), 'toy')
        for other in ('domains/toy/statements/three_agents.md',
                      'domains/toy/statements/Three_statement.md',
                      'domains/toy/statements/more/three_agents_statement.md'):
            with self.subTest(other=other):
                self.assertIsNone(statement.kept(other))
                self.assertEqual(statement.folder_of(other), 'toy')
        for outside in ('domains/toy/frontier.md',
                        'notes/sources/toy/three_agents_statement.md',
                        'results/statements/three_agents_statement.md'):
            with self.subTest(outside=outside):
                self.assertIsNone(statement.kept(outside))
                self.assertIsNone(statement.folder_of(outside))


class RegisterTest(unittest.TestCase):
    """A statement's question in the list and in the register."""

    def setUp(self):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'domains' / 'toy').mkdir(parents=True)

    def _write(self, domain: str, text: str, register: dict) -> None:
        pack = self.root / 'domains' / domain
        pack.mkdir(parents=True, exist_ok=True)
        (pack / frontier.NAME).write_text(text, encoding='utf-8')
        (pack / questions.NAME).write_text(json.dumps(register),
                                           encoding='utf-8')

    def _register(self, domain: str = 'toy', **arguments) -> None:
        statement.register(self.root, domain, _parsed(),
                           arguments.pop('lower', _LOWER),
                           arguments.pop('upper', _UPPER), _DAY, **arguments)

    def _list(self, domain: str = 'toy') -> str:
        return (self.root / frontier.path(domain)).read_text(encoding='utf-8')

    def test_a_domain_without_a_list_gets_one(self):
        self._register()
        text = self._list()
        self.assertEqual(frontier.problems(text), [])
        self.assertTrue(
            text.startswith(f'{frontier.FIRST_LINE}\n\n# Open '
                            'questions on `toy`\n'))
        self.assertEqual(frontier.ids(text),
                         [('The share of three agents', 'three_agents')])
        register = questions.load(self.root, 'toy')
        self.assertEqual(
            register, {
                'three_agents': {
                    'number': 1,
                    'title': 'The share of three agents',
                    'listed': '2026-12-09',
                    'status': questions.OPEN,
                }
            })
        self.assertEqual(questions.problems(register), [])
        self.assertEqual(questions.mismatches(text, register, complete=True),
                         [])

    def test_the_section_holds_the_statement_and_the_bounds(self):
        self._register()
        text = self._list()
        self.assertEqual(
            frontier.question_part(text, 'three_agents',
                                   frontier.QUESTION_PART),
            statement.question_part(_parsed()))
        self.assertEqual(
            frontier.question_part(text, 'three_agents', 'Lower bound'), _LOWER)
        self.assertEqual(
            frontier.question_part(text, 'three_agents', 'Upper bound'), _UPPER)
        self.assertEqual(frontier.unstated(text), [])
        self.assertNotIn('nine items', text)

    def test_a_side_without_a_bound_says_so(self):
        self._register(lower='', upper='  \n')
        text = self._list()
        for side in ('Lower bound', 'Upper bound'):
            self.assertEqual(frontier.question_part(text, 'three_agents', side),
                             statement.NO_BOUND)

    def test_it_comes_after_the_questions_of_a_list(self):
        register = {
            'the_gap': {
                'number': 4,
                'title': 'The gap',
                'listed': '2026-11-24',
                'status': questions.OPEN,
            },
            'another_gap': {
                'number': 5,
                'title': 'Another gap',
                'listed': '2026-11-24',
                'status': questions.OPEN,
            },
        }
        reviewed = frontier_test.GOOD.replace(frontier.FIRST_LINE,
                                              frontier.REVIEWED_LINE)
        self._write('toy', reviewed, register)
        self._write(
            'other',
            frontier_test.GOOD.replace('the_gap',
                                       'far').replace('another_gap', 'further'),
            {
                'far': {
                    **register['the_gap'], 'number': 8
                },
                'further': {
                    **register['another_gap'], 'number': 6
                },
            })
        self._register()
        text = self._list()
        self.assertTrue(text.startswith(f'{frontier.FIRST_LINE}\n'))
        self.assertEqual([found for _, found in frontier.ids(text)],
                         ['the_gap', 'another_gap', 'three_agents'])
        after = questions.load(self.root, 'toy')
        self.assertEqual(after['three_agents']['number'], 9)
        self.assertEqual(questions.changes(register, after), [])
        self.assertEqual(questions.mismatches(text, after, complete=True), [])
        self.assertEqual(
            questions.collisions(questions.all_registers(self.root)), [])

    def test_a_register_that_fails_leaves_no_new_list(self):
        with mock.patch.object(questions,
                               'update',
                               side_effect=questions.QuestionsError('full')):
            with self.assertRaisesRegex(questions.QuestionsError, 'full'):
                self._register()
        self.assertFalse((self.root / frontier.path('toy')).exists())

    def test_a_register_that_fails_leaves_a_list_as_it_was(self):
        register = {
            name: {
                'number': number,
                'title': title,
                'listed': '2026-11-24',
                'status': questions.OPEN,
            } for name, number, title in (('the_gap', 4, 'The gap'),
                                         ('another_gap', 5, 'Another gap'))
        }
        self._write('toy', frontier_test.GOOD, register)
        with mock.patch.object(questions,
                               'update',
                               side_effect=questions.QuestionsError('full')):
            with self.assertRaisesRegex(questions.QuestionsError, 'full'):
                self._register()
        self.assertEqual(self._list(), frontier_test.GOOD)
        self.assertEqual(questions.load(self.root, 'toy'), register)

    def test_an_id_is_checked_before_anything_is_written(self):
        statement.require_new(self.root, 'toy', 'three_agents')
        self._register()
        for domain in ('toy', 'other'):
            with self.assertRaisesRegex(statement.StatementError,
                                        'domains/toy/questions.json already'):
                statement.require_new(self.root, domain, 'three_agents')

    def test_a_number_taken_elsewhere_is_not_given_twice(self):
        self._register(taken=30)
        self.assertEqual(
            questions.load(self.root, 'toy')['three_agents']['number'], 31)

    def test_an_id_that_a_register_has_is_refused(self):
        self._write(
            'other', frontier_test.GOOD.replace('the_gap', 'three_agents'), {
                'three_agents': {
                    'number': 1,
                    'title': 'The gap',
                    'listed': '2026-11-24',
                    'status': questions.WITHDRAWN,
                    'reason': 'No longer asked.',
                },
            })
        with self.assertRaisesRegex(statement.StatementError,
                                    'domains/other/questions.json already'):
            self._register()
        self.assertFalse((self.root / frontier.path('toy')).exists())

    def test_an_id_that_the_list_has_is_refused(self):
        listed = frontier_test.GOOD.replace('the_gap', 'three_agents')
        self._write('toy', listed, {})
        with self.assertRaisesRegex(statement.StatementError,
                                    'lists a question with the id'):
            self._register()
        self.assertEqual(self._list(), listed)

    def test_a_bound_that_breaks_the_list_is_refused(self):
        with self.assertRaisesRegex(statement.StatementError,
                                    'does not fit domains/toy/frontier.md'):
            self._register(lower=r'$\undefinedmacro{1}$: a source.')
        self.assertFalse((self.root / frontier.path('toy')).exists())

    def test_the_problems_that_a_list_had_do_not_count(self):
        broken = frontier_test.GOOD.replace('*   **Upper bound.** Text.\n', '',
                                            1)
        self.assertTrue(frontier.problems(broken))
        self._write('toy', broken, {})
        self._register()
        self.assertIn('three_agents',
                      [found for _, found in frontier.ids(self._list())])


if __name__ == '__main__':
    unittest.main()
