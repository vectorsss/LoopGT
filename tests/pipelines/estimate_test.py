"""Tests for loopgt.pipelines.estimate."""

import json
import unittest
from unittest import mock

from loopgt.core import seal
from loopgt.pipelines import estimate
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from tests import fake_repo


def _run(stage, tokens, minutes):
    return {
        'stage': stage,
        'entry': {
            'tokens': {
                'output_tokens': tokens // 5
            },
            'started': '2026-12-01T10:00:00+00:00',
            'finished': f'2026-12-01T10:{minutes:02d}:00+00:00'
        }
    }


def _record(recorded, runs, **options):
    return {
        'domain': 'toy',
        'recorded': recorded,
        'options': options,
        'runs': runs
    }


class EstimateTest(fake_repo.TestCase):
    """Prices from records, and the plan of a paper."""

    def setUp(self):
        super().setUp()
        folder = self.root / 'domains' / 'toy' / 'paper_runs'
        folder.mkdir(parents=True)
        older = _record('2026-12-01T00:00:00+00:00', [
            _run('setup toy', 1000, 10),
            _run('challenge toy@a', 100, 2),
            _run('challenge toy@b', 300, 4),
        ])
        newer = _record('2026-12-02T00:00:00+00:00', [
            _run('challenge toy@c', 2000, 20),
            _run('challenge toy@c', 1000, 10),
            _run('solve toy@c', 800, 8),
            _run('research toy:x', 500, 30),
        ],
                        solvers=2,
                        solve_rounds=2)
        (folder / 'toy-1201-0000.json').write_text(json.dumps(older))
        (folder / 'toy-1202-0000.json').write_text(json.dumps(newer))

    def test_the_latest_record_of_a_kind_prices_it(self):
        found = estimate.averages(self.root)
        # The newer record has the challenges: one stage of two runs.
        self.assertEqual(found['challenge'],
                         estimate.Average(stages=1, tokens=3000, minutes=30))
        # The older one alone has the Setup.
        self.assertEqual(found['setup'].tokens, 1000)
        # The Solvers of a challenge count per Solver and round: 2 times 2.
        self.assertEqual(found['solve'],
                         estimate.Average(stages=4, tokens=200, minutes=2))
        self.assertNotIn('survey', found)

    def test_a_new_domain_runs_every_stage(self):
        options = paper.PaperOptions(source='x.pdf',
                                     challenges=1,
                                     auto_solve=True,
                                     solvers=2,
                                     solve_rounds=1,
                                     candidates=0)
        rows = {
            row.kind: row for row in estimate.plan(self.root, 'new', options)
        }
        self.assertEqual([rows[kind].count for kind in estimate.KINDS],
                         [1, 1, 1, 1, 2, 0])
        self.assertEqual(rows['challenge'].tokens, 3000)
        # Two Solvers at once: the time of one.
        self.assertEqual(rows['solve'].minutes, 2)
        self.assertIsNone(rows['survey'].tokens)
        self.assertIn('the survey is still to come: 2', rows['challenge'].note)
        text = estimate.render(list(rows.values()), 'new')
        self.assertIn('| survey | 1 | no record | no record |', text)
        self.assertIn('Total: about', text)

    def test_a_listed_domain_counts_its_open_questions(self):
        (self.root / 'domains' / 'toy' / 'frontier.md').write_text('listed\n')
        sealed = {'toy@a'}

        def level(root, unit):
            del root  # Unused.
            return seal.AGENT if unit in sealed or unit == 'toy' else seal.DRAFT

        with mock.patch.object(paper_record,
                               'open_questions',
                               return_value=['a', 'b', 'c', 'd']), \
                mock.patch.object(seal, 'level', side_effect=level), \
                mock.patch.object(estimate.domains, 'list_names',
                                  return_value=['toy']):
            rows = estimate.plan(
                self.root, 'toy',
                paper.PaperOptions(challenges=3, until=paper.CHALLENGES))
        self.assertEqual([(row.kind, row.count) for row in rows],
                         [('setup', 0), ('calibrate', 0), ('survey', 0),
                          ('challenge', 2)])
        self.assertIn('3 open questions without', rows[-1].note)

    def test_a_question_with_no_statement_yet_is_not_counted(self):
        (self.root / 'domains' / 'toy' / 'frontier.md').write_text('listed\n')

        def level(root, unit):
            del root  # Unused.
            return seal.AGENT if unit == 'toy' else seal.DRAFT

        with mock.patch.object(paper_record,
                               'open_questions',
                               return_value=['a', 'b', 'c']), \
                mock.patch.object(paper_record, 'unstated_questions',
                                  return_value=frozenset({'b'})), \
                mock.patch.object(seal, 'level', side_effect=level), \
                mock.patch.object(estimate.domains, 'list_names',
                                  return_value=['toy']):
            rows = estimate.plan(self.root, 'toy',
                                 paper.PaperOptions(until=paper.CHALLENGES))
        self.assertEqual((rows[-1].kind, rows[-1].count), ('challenge', 2))
        self.assertIn('2 open questions without', rows[-1].note)


if __name__ == '__main__':
    unittest.main()
