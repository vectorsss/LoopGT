"""Tests for ci.gate.results_index."""

import contextlib
import io
import json
import pathlib
import tempfile
from unittest import mock

from loopgt.records import ledger
from ci.gate import maintainers
from ci.gate import results_index
from tests import fake_repo
from tests import git_fixture

_INDEX = 'results/README.md'


def _record(status: str = 'candidate') -> str:
    return json.dumps({
        'id': 'r',
        'domain': 'toy',
        'result_class': 'bound',
        'claim': 'A claim.',
        'trust_level': 'L1',
        'status': status,
    })


class ResultsIndexTest(git_fixture.GitTestCase):
    """Only maintainers change the index, and it must match the ledger."""

    def setUp(self):
        super().setUp()
        self.write({'results/r/result.json': _record()})
        ledger.update_index(self.root)
        self.base = self.commit({}, 'Add a result and its index.')

    def _check(self, strict: bool) -> results_index.Report:
        head = self.git('rev-parse', 'HEAD')
        return results_index.check(self.root, self.base, head, strict)

    def test_unchanged_index_that_matches_passes(self):
        self.commit({'docs/x.md': 'Text.\n'})
        for strict in (False, True):
            report = self._check(strict)
            self.assertEqual(report.problems, [])
            self.assertEqual(report.diff, [])
            self.assertEqual(report.notes, [f'{_INDEX} matches the ledger.'])

    def test_stale_index_fails_a_maintainer_and_is_else_reported(self):
        self.commit({'results/r/result.json': _record('rejected')})
        owner = self._check(strict=False)
        self.assertEqual(len(owner.problems), 1)
        self.assertIn('status --write', owner.problems[0])
        self.assertIn(
            '+| [r](r/) | toy | bound | rejected | - | draft | L1 '
            '| A claim. |', owner.diff)
        strict = self._check(strict=True)
        self.assertEqual(strict.problems, [])
        self.assertIn('Only reported', strict.notes[0])
        self.assertEqual(strict.diff, owner.diff)

    def test_stale_base_is_only_reported_for_an_unrelated_pull_request(self):
        self.base = self.commit({'results/r/result.json': _record('rejected')},
                                'Merge a claim that awaits its seal.')
        self.commit({'docs/x.md': 'Text.\n'})
        report = self._check(strict=False)
        self.assertEqual(report.problems, [])
        expected = ('Only reported: this pull request changes nothing under '
                    'results/ and not sealed.lock. The difference comes from '
                    'its base, probably a claim waiting for seal-claim.')
        self.assertTrue(report.notes[0].endswith(expected), report.notes[0])
        self.assertNotEqual(report.diff, [])

    def test_seal_makes_a_stale_base_fail_a_maintainer(self):
        self.base = self.commit({'results/r/result.json': _record('rejected')},
                                'Merge a claim that awaits its seal.')
        self.commit(
            {'sealed.lock': '{"attestations": {}, "schema": 2, "units": {}}\n'})
        report = self._check(strict=False)
        self.assertEqual(len(report.problems), 1)
        self.assertIn('status --write', report.problems[0])

    def test_inputs_of_the_index(self):
        self.assertTrue(
            results_index.changes_inputs(['docs/x.md', 'results/r/claim.md']))
        self.assertTrue(results_index.changes_inputs(['sealed.lock']))
        self.assertTrue(results_index.changes_inputs([_INDEX]))
        self.assertFalse(
            results_index.changes_inputs([
                'docs/x.md', 'sealed.lock.bak', 'results.md',
                'domains/toy/results/x.json'
            ]))

    def test_maintainer_may_regenerate_the_index(self):
        self.write({'results/r/result.json': _record('rejected')})
        ledger.update_index(self.root)
        self.commit({})
        self.assertEqual(self._check(strict=False).problems, [])

    def test_strict_rules_keep_the_index_from_changing(self):
        self.write({'results/r/result.json': _record('rejected')})
        ledger.update_index(self.root)
        self.commit({})
        report = self._check(strict=True)
        self.assertEqual(len(report.problems), 1)
        self.assertIn('a pull request may not change', report.problems[0])
        self.assertEqual(report.diff, [])

    def test_strict_rules_keep_the_index_from_deletion(self):
        self.commit({_INDEX: None, 'results/r/result.json': None})
        report = self._check(strict=True)
        self.assertEqual(len(report.problems), 1)
        self.assertEqual(self._check(strict=False).problems, [])

    def _origin(self):
        """Returns what is said about a difference that is only reported."""
        report = self._check(strict=False)
        self.assertEqual(report.problems, [])
        _, _, text = report.notes[0].partition('not sealed.lock. ')
        self.assertNotEqual(text, '', report.notes)
        return text

    def _add_packs(self):
        """Adds two domain packs and their rows to the base."""
        for name in ('toy', 'other'):
            fake_repo.write_domain(self.root, name=name)
        ledger.update_index(self.root)
        self.base = self.commit({}, 'Add domain packs.')

    def test_models_row_that_the_pull_request_changes_is_its_own(self):
        self._add_packs()
        self.commit({'domains/toy/findings.md': 'Found.\n'})
        self.assertEqual(
            self._origin(),
            'It changes domains/toy/, which decides the row of toy among the '
            'models, so that row can be its own: regenerate the index with '
            '`python -m loopgt status --write`, here or after the '
            'merge.')

    def test_models_row_of_the_base(self):
        self._add_packs()
        self.base = self.commit({'domains/toy/findings.md': 'Found.\n'})
        # Another pack's file does not decide the row of toy.
        self.commit({'domains/other/notes.md': 'x\n'})
        self.assertEqual(
            self._origin(),
            'The difference comes from its base, where a row of the models '
            'changed.')

    def test_models_rows_of_both(self):
        self._add_packs()
        self.base = self.commit({'domains/toy/findings.md': 'Found.\n'})
        self.commit({'domains/other/findings.md': 'Found.\n'})
        text = self._origin()
        self.assertTrue(text.startswith('It changes domains/other/, which'))
        self.assertTrue(
            text.endswith('after the merge. The other rows come from its base, '
                          'where a row of the models changed.'), text)

    def test_models_row_of_its_own_and_a_claim_of_the_base(self):
        self._add_packs()
        self.base = self.commit({'results/r/result.json': _record('rejected')})
        self.commit({'domains/toy/findings.md': 'Found.\n'})
        text = self._origin()
        self.assertTrue(text.startswith('It changes domains/toy/, which'))
        self.assertTrue(
            text.endswith('The other rows come from its base, probably a '
                          'claim waiting for seal-claim.'), text)

    def test_locks_can_decide_any_row(self):
        self._add_packs()
        self.base = self.commit({'results/r/result.json': _record('rejected')})
        for name, content in (('FROZEN', '# None.\n'), ('frozen.lock', '{}\n')):
            self.commit({name: content})
            self.assertEqual(
                self._origin(),
                f'It changes {name}, which decides the review levels, so the '
                'difference can be its own: regenerate the index with `python '
                '-m loopgt status --write`, here or after the merge. '
                'What it does not cause comes from its base.')
            self.base = self.git('rev-parse', 'HEAD')

    def test_difference_outside_the_rows_comes_from_the_base(self):
        self.assertEqual(results_index.origin(['docs/x.md'], ['+Generated.']),
                         'The difference comes from its base.')

    def test_main_reports_and_sets_the_exit_code(self):
        self.commit({'results/r/result.json': _record('rejected')})
        head = self.git('rev-parse', 'HEAD')
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        summary = pathlib.Path(temp_dir.name) / 'summary.md'
        for branch, author, code in (('fix', 'owner', 1), ('agent/x', 'owner',
                                                           0), ('fix',
                                                                'outsider', 0)):
            output = io.StringIO()
            with contextlib.redirect_stdout(output), mock.patch.object(
                    maintainers, 'load', return_value=frozenset({'owner'})):
                exit_code = results_index.main([
                    '--root',
                    str(self.root), '--base', self.base, '--head', head,
                    '--branch', branch, '--author', author, '--summary',
                    str(summary)
                ])
            self.assertEqual(exit_code, code, branch)
            self.assertIn('Diff from results/README.md', output.getvalue())
        text = summary.read_text()
        self.assertEqual(text.count('## Results index'), 3)
        self.assertIn('FAIL:', text)
        self.assertIn('results index OK', text)
