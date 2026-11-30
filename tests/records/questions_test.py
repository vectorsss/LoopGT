"""Tests for loopgt.records.questions.

The register of the open questions: ids and numbers for good.
"""

import datetime
import json
import pathlib
import tempfile
import unittest

from loopgt.records import frontier
from loopgt.records import questions
from tests.records import frontier_test


def _record(number, status=questions.OPEN, **fields):
    return {
        'number': number,
        'title': f'Question {number}',
        'listed': '2026-11-24',
        'status': status,
        **fields
    }


_REGISTER = {'the_gap': _record(1), 'another_gap': _record(2)}


class FormTest(unittest.TestCase):
    """What a register holds."""

    def test_a_known_question_names_where_to_read_the_source(self):
        for source in ('B. Hao, A title, https://example.org/paper.pdf',
                       'A title, doi:10.1287/moor.1080.0340',
                       'A title, arXiv:2301.01234v2', 'A title, 2301.01234'):
            register = {'a': _record(1, questions.KNOWN, source=source)}
            self.assertEqual(questions.problems(register), [], source)
        for source in ('A title, Theorem 1.2', 'A title (2023), 10.5',
                       'A title, section 2023.12'):
            register = {'a': _record(1, questions.KNOWN, source=source)}
            self.assertEqual(len(questions.problems(register)), 1, source)

    def test_good_register(self):
        retired = {
            'old':
                _record(3, questions.ANSWERED, answered_by='a_result'),
            'older':
                _record(4,
                        questions.KNOWN,
                        source='A paper, Theorem 1, doi:10.1000/xyz.1'),
            'oldest':
                _record(5, questions.SUPERSEDED, superseded_by=['the_gap']),
            'gone':
                _record(6, questions.WITHDRAWN, reason='Misread.'),
        }
        self.assertEqual(questions.problems({**_REGISTER, **retired}), [])

    def test_bad_records(self):
        for register, expected in (
            ({
                'Bad-Id': _record(1)
            }, 'the id is not lowercase'),
            ({
                'a': {
                    'number': 1
                }
            }, 'lacks title, listed, status'),
            ({
                'a': _record(0)
            }, 'the number is not a positive integer'),
            ({
                'a': _record(True)
            }, 'the number is not a positive integer'),
            ({
                'a': _record(1),
                'b': _record(1)
            }, 'has the number of "a"'),
            ({
                'a': _record(1, title=' ')
            }, 'has no title'),
            ({
                'a': _record(1, listed='24 Nov')
            }, '"listed" is not a day'),
            ({
                'a': _record(1, 'closed')
            }, 'the status "closed" is none of'),
            ({
                'a': _record(1, questions.ANSWERED)
            }, 'needs "answered_by"'),
            ({
                'a': _record(1, questions.KNOWN, source='A paper, Theorem 1')
            }, 'needs a "source" with a link'),
            ({
                'a': _record(1, questions.SUPERSEDED, superseded_by=['x'])
            }, 'a list of ids in the register'),
        ):
            with self.subTest(expected=expected):
                found = questions.problems(register)
                self.assertEqual(len(found), 1, found)
                self.assertIn(expected, found[0])

    def test_a_superseded_question_may_name_a_pending_id(self):
        register = {'a': _record(1, questions.SUPERSEDED, superseded_by=['b'])}
        self.assertEqual(questions.problems(register, pending=['b']), [])

    def test_parse_and_dump(self):
        self.assertEqual(questions.parse(''), {})
        self.assertEqual(questions.parse(None), {})
        for text in ('[1]', '{"a": 1}', '{'):
            with self.subTest(text=text):
                with self.assertRaises(questions.QuestionsError):
                    questions.parse(text)
        shuffled = {'another_gap': _record(2), 'the_gap': _record(1)}
        dumped = questions.dump(shuffled)
        self.assertEqual(list(json.loads(dumped)), ['the_gap', 'another_gap'])
        self.assertTrue(dumped.endswith('}\n'))

    def test_path_and_label(self):
        self.assertEqual(questions.path('toy'), 'domains/toy/questions.json')
        self.assertTrue(questions.is_register('domains/toy/questions.json'))
        self.assertFalse(questions.is_register('domains/questions.json'))
        self.assertEqual(questions.label(13), 'Q13')


class ChangesTest(unittest.TestCase):
    """What a change of a register may do."""

    def test_allowed(self):
        after = {
            'the_gap': {
                **_record(1, questions.WITHDRAWN, reason='Misread.'), 'title':
                    'Renamed'
            },
            'another_gap': _record(2),
            'new_gap': _record(3),
        }
        self.assertEqual(questions.changes(_REGISTER, after), [])

    def test_refused(self):
        withdrawn = {'the_gap': _record(1, questions.WITHDRAWN, reason='x')}
        for before, after, expected in (
            (_REGISTER, {
                'the_gap': _record(1)
            }, '"another_gap" was removed'),
            (_REGISTER, {
                **_REGISTER, 'the_gap': _record(5)
            }, 'its number changed'),
            (_REGISTER, {
                **_REGISTER, 'the_gap': _record(1, listed='2027-01-01')
            }, 'its listed changed'),
            (withdrawn, {
                'the_gap': _record(1)
            }, 'was opened again'),
            (_REGISTER, {
                **_REGISTER, 'new_gap': _record(2)
            }, 'its number is not above 2'),
        ):
            with self.subTest(expected=expected):
                found = questions.changes(before, after)
                self.assertTrue(any(expected in f for f in found), found)

    def test_collisions(self):
        found = questions.collisions({
            'one': {
                'a': _record(1)
            },
            'two': {
                'a': _record(2),
                'b': _record(1)
            },
        })
        self.assertEqual(found, [
            'question "a" is in the registers of one and two',
            'Q1 is in the registers of one and two'
        ])


class MismatchesTest(unittest.TestCase):
    """Whether the list and the register agree."""

    def test_agree(self):
        self.assertEqual(
            questions.mismatches(frontier_test.GOOD, _REGISTER, complete=True),
            [])

    def test_a_new_question_waits_for_its_number(self):
        register = {'the_gap': _record(1)}
        self.assertEqual(questions.mismatches(frontier_test.GOOD, register), [])
        self.assertEqual(
            questions.mismatches(frontier_test.GOOD, register, complete=True),
            ['question "another_gap" is not in the register'])

    def test_disagree(self):
        register = {
            **_REGISTER, 'the_gap': _record(1, questions.WITHDRAWN, reason='x'),
            'dropped': _record(3)
        }
        found = questions.mismatches(frontier_test.GOOD, register)
        self.assertEqual(len(found), 2, found)
        self.assertIn('question "the_gap" is withdrawn in the register',
                      found[0])
        self.assertIn('question "dropped" left the list but is open', found[1])


class UpdateTest(unittest.TestCase):
    """The pipeline numbers the new questions."""

    def setUp(self):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        for domain in ('toy', 'other'):
            (self.root / 'domains' / domain).mkdir(parents=True)
        (self.root / frontier.path('toy')).write_text(frontier_test.GOOD)
        (self.root / questions.path('other')).write_text(
            questions.dump({'elsewhere': _record(7)}))

    def test_new_questions_get_the_next_numbers_of_all_domains(self):
        day = datetime.date(2026, 12, 1)
        self.assertTrue(questions.update(self.root, 'toy', day))
        found = questions.load(self.root, 'toy')
        self.assertEqual(
            found, {
                'the_gap': {
                    'number': 8,
                    'title': 'The gap',
                    'listed': '2026-12-01',
                    'status': 'open'
                },
                'another_gap': {
                    'number': 9,
                    'title': 'Another gap',
                    'listed': '2026-12-01',
                    'status': 'open'
                },
            })
        self.assertFalse(questions.update(self.root, 'toy', day))

    def test_titles_follow_the_list(self):
        (self.root / questions.path('toy')).write_text(
            questions.dump({
                'the_gap': _record(1),
                'another_gap': _record(2)
            }))
        self.assertTrue(
            questions.update(self.root, 'toy', datetime.date(2026, 12, 1)))
        found = questions.load(self.root, 'toy')
        self.assertEqual(found['the_gap']['title'], 'The gap')
        self.assertEqual(found['the_gap']['number'], 1)
        self.assertEqual(found['the_gap']['listed'], '2026-11-24')


if __name__ == '__main__':
    unittest.main()
