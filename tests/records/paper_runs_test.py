"""Tests for loopgt.records.paper_runs."""

import copy
import json
import pathlib
import tempfile
import unittest

from loopgt.records import paper_runs
from tests.records import unit_runs_test

_BRANCH = 'paper/toy-1202-1000'
_PATH = 'domains/toy/paper_runs/toy-1202-1000.json'


def record() -> dict:
    """A record of a paper that has its form."""
    return {
        'schema': 1,
        'domain': 'toy',
        'branch': _BRANCH,
        'source': {
            'name': 'toy.pdf',
            'sha256': 'a' * 64,
            'description': None
        },
        'options': {
            key: None for key in paper_runs.OPTION_KEYS
        },
        'recorded': '2026-12-02T10:00:00+00:00',
        'stages': [{
            'line': 'setup toy',
            'merged': True,
            'runs': [unit_runs_test.RESEARCH]
        }],
        'runs': [{
            'stage': 'setup toy',
            'entry': unit_runs_test.entry(unit_runs_test.RESEARCH)
        }],
        'calibration': {
            'proved': ['LoopGT.Toy.nonempty']
        },
        'candidates': [{
            'run_id':
                unit_runs_test.RESEARCH,
            'branch':
                'agent/toy-research-1202-1100',
            'merged':
                False,
            'no_claim':
                None,
            'why':
                'better_bound is approved and graded KNOWN',
            'claims': [{
                'claim': 'better_bound',
                'verdict': 'APPROVE',
                'grade': 'KNOWN',
                'status': 'candidate',
                'claim_text': 'A better bound.\n',
                'review': 'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n',
                'negative_example': None,
            }],
        }],
        'aside': [{
            'branch': 'seal/worst-ratio-1202-1030',
            'unit': 'toy@worst_ratio',
            'why': 'not sealed',
            'review': 'VERDICT: REVISE\n'
        }],
        'questions_not_sealed': ['worst_ratio'],
    }


class ProblemsTest(unittest.TestCase):
    """The form of a record."""

    def test_a_record_with_its_form(self):
        self.assertEqual(paper_runs.problems(record(), _PATH), [])
        self.assertEqual(paper_runs.path('toy', _BRANCH), _PATH)
        self.assertTrue(paper_runs.is_record(_PATH))
        self.assertFalse(paper_runs.is_record('domains/toy/runs.json'))

    def test_a_record_from_before_later_options(self):
        # Before the attest stage, before --survey, and before --auto-solve.
        for gone in (('attest',), ('survey', 'attest'),
                     ('auto_solve', 'solvers', 'solve_rounds', 'survey',
                      'attest')):
            with self.subTest(gone=gone):
                found = record()
                for key in gone:
                    del found['options'][key]
                self.assertEqual(paper_runs.problems(found, _PATH), [])
        # A later option without the earlier ones is no record's.
        for gone in (('auto_solve',), ('survey',)):
            with self.subTest(gone=gone):
                found = record()
                for key in gone:
                    del found['options'][key]
                self.assertTrue(paper_runs.problems(found, _PATH))

    def test_the_record_keeps_whether_the_paper_attests(self):
        self.assertIn('attest', paper_runs.OPTION_KEYS)
        for attest in (True, False):
            with self.subTest(attest=attest):
                found = record()
                found['options']['attest'] = attest
                self.assertEqual(paper_runs.problems(found, _PATH), [])

    def test_records_out_of_form(self):
        cases = (
            (lambda r: r.pop('aside'), 'exactly the keys'),
            (lambda r: r.update(schema=2), 'this version reads 1'),
            (lambda r: r.update(branch='agent/x'), 'paper/<name>'),
            (lambda r: r['source'].update(name='notes/sources/toy.pdf'),
             'a file name, not a path'),
            (lambda r: r['source'].update(sha256='x'), '64 hexadecimal'),
            (lambda r: r['stages'][0].update(merged='yes'), 'merged a boolean'),
            (lambda r: r['runs'][0]['entry'].pop('model'), 'runs[0].entry'),
            (lambda r: r['candidates'][0]['claims'][0].update(review='x' * (
                paper_runs.MAX_TEXT + 1)), 'at most'),
            (lambda r: r['aside'][0].update(why='see /Users/someone/x'),
             'names a home directory'),
            (lambda r: r.update(recorded='today'), 'ISO 8601'),
        )
        for change, words in cases:
            with self.subTest(words=words):
                found = record()
                change(found)
                problems = paper_runs.problems(found, _PATH)
                self.assertTrue(any(words in problem for problem in problems),
                                problems)

    def test_the_path_fits_the_branch(self):
        self.assertIn(
            f'a record of {_BRANCH} is {_PATH}',
            paper_runs.problems(record(),
                                'domains/toy/paper_runs/other.json')[0])

    def test_the_same_record_whenever_it_was_recorded(self):
        later = copy.deepcopy(record())
        later['recorded'] = '2026-12-03T10:00:00+00:00'
        self.assertTrue(paper_runs.same(record(), later))
        later['questions_not_sealed'] = []
        self.assertFalse(paper_runs.same(record(), later))


class TreeTest(unittest.TestCase):
    """The records of the tree, as ``status`` checks them."""

    def test_every_record_and_nothing_else(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            folder = root / 'domains' / 'toy' / 'paper_runs'
            folder.mkdir(parents=True)
            (root / _PATH).write_text(paper_runs.dump(record()))
            self.assertEqual(paper_runs.tree_problems(root), [])
            (folder / 'notes.md').write_text('x')
            (folder / 'broken.json').write_text('{')
            problems = paper_runs.tree_problems(root)
            self.assertTrue(any('not JSON' in p for p in problems), problems)
            self.assertTrue(
                any('holds only records of papers' in p for p in problems),
                problems)
            self.assertEqual(
                json.loads((root / _PATH).read_text())['domain'], 'toy')


if __name__ == '__main__':
    unittest.main()
