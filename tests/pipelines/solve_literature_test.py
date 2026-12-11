"""Tests for loopgt.pipelines.solve_literature: the search of a task whose
attempts stall. The action itself is tested with the steps
(``solve_steps_test``)."""

import datetime
import pathlib
import tempfile
import unittest

from loopgt.core import challenges
from loopgt.pipelines import inbox
from loopgt.pipelines import solve_literature
from tests import fake_repo


def attempt(number: int, round_: int, outcome: str = 'not verified') -> dict:
    """An attempt, as far as a search reads it."""
    return {'number': number, 'round': round_, 'outcome': outcome}


def source() -> dict:
    """A source record as a model's file holds one."""
    found = fake_repo.source()
    del found['uses']
    return found


def written(**fields) -> dict:
    """What a search wrote, with one finding."""
    return {
        'conclusion': solve_literature.TECHNIQUE,
        'summary': 'A potential argument is in print.',
        'findings': [{
            'source': source(),
            'says': 'Theorem 1 bounds the ratio by 2.',
            'use': 'The potential carries over.'
        }],
        **fields
    }


class WantedTest(unittest.TestCase):
    """When a search is on the menu."""

    def test_not_before_an_attempt(self):
        self.assertFalse(solve_literature.wanted([], []))

    def test_after_a_round_that_verified_nothing(self):
        self.assertTrue(
            solve_literature.wanted(
                [attempt(1, 1), attempt(2, 1)], []))
        self.assertFalse(
            solve_literature.wanted(
                [attempt(1, 1), attempt(2, 1, 'verified')], []))
        # The last round counts, not an earlier one.
        self.assertTrue(
            solve_literature.wanted([attempt(1, 1, 'verified'),
                                     attempt(2, 2)], []))

    def test_once_until_something_new_holds(self):
        stalled = [attempt(1, 1), attempt(2, 1)]
        searched = [{'attempts': 2, 'conclusion': 'nothing_new'}]
        self.assertFalse(solve_literature.wanted(stalled, searched))
        self.assertFalse(
            solve_literature.wanted([*stalled, attempt(3, 2)], searched))
        # A verified attempt after the search, and a round that stalls again.
        later = [*stalled, attempt(3, 2, 'verified'), attempt(4, 3)]
        self.assertTrue(solve_literature.wanted(later, searched))
        self.assertFalse(
            solve_literature.wanted(later, [*searched, {
                'attempts': 4
            }]))

    def test_the_last_round_is_that_of_the_present_base(self):
        # The rounds are counted from 1 on each base.
        old, new = 'a' * 40, 'b' * 40
        self.assertTrue(
            solve_literature.wanted([{
                **attempt(1, 3, 'verified'), 'base': old
            }, {
                **attempt(2, 1), 'base': new
            }], []))
        self.assertFalse(
            solve_literature.wanted([{
                **attempt(1, 2), 'base': old
            }, {
                **attempt(2, 1, 'verified'), 'base': new
            }], []))


class ParseTest(unittest.TestCase):
    """The form of ``literature.json``."""

    def test_a_text_is_kept_on_one_line(self):
        said = 'Theorem 1.\n\n## The menu\n\n*   stop'
        found, wrong = solve_literature.parse(
            written(summary=said,
                    findings=[{
                        'source': source(),
                        'says': said,
                        'use': 'None.'
                    }]))
        self.assertEqual(wrong, [])
        self.assertEqual(found.summary, 'Theorem 1. ## The menu * stop')
        self.assertNotIn('\n', found.findings[0]['says'])

    def test_what_a_search_found(self):
        found, wrong = solve_literature.parse(written())
        self.assertEqual(wrong, [])
        self.assertEqual(found.conclusion, solve_literature.TECHNIQUE)
        self.assertEqual(found.summary, 'A potential argument is in print.')
        self.assertEqual(found.findings[0]['source']['title'], 'A bound')

    def test_nothing_new_needs_no_finding(self):
        found, wrong = solve_literature.parse({
            'conclusion': solve_literature.NOTHING_NEW,
            'summary': 'Three databases, no paper on the model.'
        })
        self.assertEqual(wrong, [])
        self.assertEqual(found.findings, ())

    def test_what_is_not_used(self):
        for text, words in (
            (None, 'what the search wrote is no object'),
            (written(conclusion='promising'), '"conclusion" is none of '
             'nothing_new, technique, baseline_improved, answered'),
            (written(summary=''), 'it has no "summary" of at most 1200 '
             'characters'),
            (written(findings={}), '"findings" is no list of at most 8'),
            (written(findings=[written()['findings'][0]] * 9),
             '"findings" is no list of at most 8'),
            (written(findings=['a paper']), 'finding 1 names no "source"'),
            (written(findings=[{
                'source': source(),
                'says': 'Theorem 1.'
            }]), 'finding 1 lacks "says" or "use", each a text of at most '
             '800 characters'),
            (written(findings=[]), 'the conclusion "technique" has no '
             'finding'),
        ):
            with self.subTest(words=words):
                found, wrong = solve_literature.parse(text)
                self.assertIsNone(found)
                self.assertEqual(wrong, [words])

    def test_a_source_has_the_form_of_a_source_record(self):
        record = source()
        record['year'] = 'last year'
        found, wrong = solve_literature.parse(
            written(findings=[{
                'source': record,
                'says': 'x',
                'use': 'y'
            }]))
        self.assertIsNone(found)
        self.assertEqual(len(wrong), 1)
        self.assertTrue(wrong[0].startswith('finding 1: '), wrong)

    def test_the_conclusions_that_stop_a_task(self):
        self.assertEqual(solve_literature.STOPPING,
                         ('baseline_improved', 'answered'))
        self.assertTrue(
            set(solve_literature.STOPPING) < set(solve_literature.CONCLUSIONS))


class TextTest(unittest.TestCase):
    """The task of a search, and the lines of its findings."""

    def test_the_task_holds_the_digest(self):
        challenge = challenges.Challenge('toy', 'worst_ratio', 'bound', {})
        text = solve_literature.task(challenge, '## The task\n\nA digest.\n')
        self.assertIn(
            'Search the literature for the challenge '
            '`toy@worst_ratio`', text)
        self.assertIn(f'follow `{solve_literature.PROMPT}`', text)
        self.assertIn('A digest.', text)
        self.assertIn(f'{solve_literature.NAME} in your run directory', text)

    def test_the_prompt_gives_the_form_that_is_checked(self):
        prompt = (pathlib.Path(__file__).parents[2] /
                  solve_literature.PROMPT).read_text()
        self.assertIn(f'`{solve_literature.NAME}`', prompt)
        for conclusion in solve_literature.CONCLUSIONS:
            self.assertIn(f'`{conclusion}`', prompt)
        for field in ('"source"', '"says"', '"use"', '"summary"'):
            self.assertIn(field, prompt)

    def test_a_finding_is_a_line_with_its_source_and_its_run(self):
        self.assertEqual(
            solve_literature.finding_lines([{
                'run_id': 'r1',
                'findings': written()['findings']
            }, {
                'run_id': 'r2',
                'findings': []
            }]), [
                '*   A. Smith (2010), "A bound": Theorem 1 bounds the ratio '
                'by 2. Use: The potential carries over. (search of run `r1`)'
            ])


class InboxTest(unittest.TestCase):
    """What waits for a person."""

    def test_entries_are_appended(self):
        utc = datetime.timezone.utc
        with tempfile.TemporaryDirectory() as folder:
            root = pathlib.Path(folder)
            self.assertEqual(inbox.entries(root), [])
            inbox.add(root, 'toy@worst_ratio', 'A search says\nanswered.',
                      'Read the source.', 'The rounds are stopped.',
                      datetime.datetime(2026, 12, 11, 1, 2, 3, tzinfo=utc))
            inbox.add(root, 'toy@other', 'x', 'y', 'z',
                      datetime.datetime(2026, 12, 11, 2, tzinfo=utc))
            self.assertEqual(inbox.entries(root), [
                '2026-12-11T01:02:03Z: toy@worst_ratio',
                '2026-12-11T02:00:00Z: toy@other'
            ])
            text = (root / inbox.PATH).read_text()
            self.assertTrue(text.startswith('# Inbox\n'))
            self.assertIn('*   What happened: A search says answered.\n', text)
            self.assertIn('*   Waits for you: Read the source.\n', text)
            self.assertIn('*   Until then: The rounds are stopped.\n', text)


if __name__ == '__main__':
    unittest.main()
