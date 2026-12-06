"""Tests for loopgt.records.searched."""

import pathlib
import tempfile
import unittest

from loopgt.records import searched

_RUN = '20261205T100000Z-solver-claude-code-1a2b'


class EntriesTest(unittest.TestCase):
    """What an attempt says it searched, as an entry."""

    def test_from_attempts_keeps_what_was_searched(self):
        attempts = [
            {
                'side': 'upper',
                'run_id': _RUN,
                'searched': 'n <= 6;\n exhaustive; none below 2'
            },
            {
                'side': 'lower',
                'run_id': _RUN,
                'searched': 'None.'
            },
            {
                'side': 'lower',
                'run_id': None,
                'searched': 'x'
            },
            {
                'side': 'lower',
                'run_id': _RUN
            },
        ]
        self.assertEqual(searched.from_attempts('toy@q', attempts), [{
            'challenge': 'toy@q',
            'side': 'upper',
            'run_id': _RUN,
            'text': 'n <= 6; exhaustive; none below 2'
        }])
        long = searched.entry('toy@q', 'upper', _RUN, 'x' * 1000)
        self.assertEqual(len(long['text']), searched.MAX_TEXT)

    def test_the_form_of_an_entry(self):
        good = searched.entry('toy@q', 'proof', _RUN, 'trees; by hand; none')
        self.assertEqual(searched.problems([good]), [])
        cases = (
            ({
                **good, 'extra': 1
            }, 'its keys must be exactly'),
            ({
                **good, 'challenge': 'toy:q'
            }, '"challenge" is not a challenge'),
            ({
                **good, 'side': 'left'
            }, '"side" must be one of'),
            ({
                **good, 'run_id': 'run'
            }, '"run_id" is not the id of a run'),
            ({
                **good, 'text': 'none'
            }, '"text" is one line'),
            ({
                **good, 'text': 'a\nb'
            }, '"text" is one line'),
            ({
                **good, 'text': 'sk-ant-' + 'c' * 40
            }, 'looks like a credential'),
        )
        for entry, words in cases:
            with self.subTest(words=words):
                found = searched.problems([entry])
                self.assertTrue(any(words in problem for problem in found),
                                found)
        self.assertIn('appears twice', searched.problems([good, good])[0])

    def test_a_record_and_its_path(self):
        self.assertEqual(searched.path('x'), 'results/x/searched.json')
        self.assertTrue(searched.is_record('results/x/searched.json'))
        self.assertFalse(searched.is_record('results/x/runs/searched.json'))
        entries = [searched.entry('toy@q', 'upper', _RUN, 'n <= 3; none')]
        self.assertEqual(searched.parse(searched.dump(entries)), entries)
        for text in ('[]', '{"searched": [1]}', '{', '{"x": []}'):
            with self.subTest(text=text):
                with self.assertRaises(searched.SearchedError):
                    searched.parse(text)
        with tempfile.TemporaryDirectory() as name:
            file = pathlib.Path(name) / 'searched.json'
            self.assertEqual(searched.load(file), ())
            file.write_text(searched.dump(entries))
            self.assertEqual(searched.load(file), tuple(entries))
            file.write_text(searched.dump([{**entries[0], 'side': 'left'}]))
            self.assertEqual(searched.load(file), ())


if __name__ == '__main__':
    unittest.main()
