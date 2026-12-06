"""Tests for loopgt.pipelines.budget."""

import json
import unittest

from loopgt.pipelines import budget
from tests import fake_repo


class ParseTest(unittest.TestCase):
    """Reading --budget."""

    def test_sizes(self):
        for text, tokens in (('900', 900), ('500k', 500_000), ('10M', 10**7),
                             ('1.5m', 1_500_000), (' 2K ', 2_000)):
            with self.subTest(text=text):
                self.assertEqual(budget.parse(text), tokens)

    def test_what_is_no_budget(self):
        for text in ('', 'ten', '10G', '-5', '0', '1e6'):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    budget.parse(text)


class WeightedTest(unittest.TestCase):
    """The weights of the counters."""

    def test_claude_code(self):
        self.assertEqual(
            budget.weighted({
                'input_tokens': 100,
                'cache_creation_input_tokens': 40,
                'cache_read_input_tokens': 1000,
                'output_tokens': 10
            }), 100 + 50 + 100 + 50)

    def test_codex_counts_its_cached_input_once(self):
        self.assertEqual(
            budget.weighted({
                'input_tokens': 1100,
                'cached_input_tokens': 1000,
                'output_tokens': 10,
                'reasoning_output_tokens': 4
            }), 100 + 100 + 50)

    def test_other_counters_and_values_count_nothing(self):
        self.assertEqual(
            budget.weighted({
                'tokens': 10**6,
                'input_tokens': -5,
                'output_tokens': '7'
            }), 0)


class SpentTest(fake_repo.TestCase):
    """The tokens of runs of this machine."""

    def _run(self, run_id, record):
        folder = self.root / 'runs' / run_id
        folder.mkdir(parents=True)
        (folder / 'run.json').write_text(json.dumps(record))

    def test_runs_with_and_without_counters(self):
        self._run('a', {'token_usage': {'input_tokens': 10}})
        self._run('b', {'token_usage': {'output_tokens': 2}})
        self._run('c', {'token_usage': None})
        (self.root / 'runs' / 'd').mkdir()
        self.assertEqual(budget.spent(self.root, ['a', 'b', 'c', 'd', 'e']), 20)

    def test_show(self):
        self.assertEqual([budget.show(n) for n in (900, 450_000, 12_345_678)],
                         ['900', '450k', '12.3M'])


if __name__ == '__main__':
    unittest.main()
