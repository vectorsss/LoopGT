"""Tests for loopgt.records.ledger."""

import json
import pathlib
import tempfile
import unittest
from unittest import mock

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import scaffold
from tests import fake_repo

_RESEARCH_RUN = '20261121T152409Z-researcher-claude-code-5636'
_REVIEW_RUN = '20261121T154648Z-reviewer-claude-code-9ff9'
_APPROVED = {'review_verdict': 'APPROVE', 'review_significance': 'SUBSTANTIVE'}


class _LedgerTestCase(unittest.TestCase):
    """Records of the toy domain, at a review level that a test sets."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        pack = self.root / 'domains' / 'toy'
        pack.mkdir(parents=True)
        (pack / 'domain.json').write_text('{}')
        (self.root / 'results').mkdir()
        self._set_review_level(seal.HUMAN)

    def _set_review_level(self, level: str, claim: str | None = None) -> None:
        """Pretends every specification is at the given review level.

        Args:
            level: The level of every result's specification.
            claim: The level of every claim unit; defaults to ``level``.
        """
        for name, value in (('result_level', level), ('level', claim or level)):
            patcher = mock.patch.object(seal, name, return_value=value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def _result(self, **overrides) -> ledger.Result:
        fields = {
            'result_id': 'r1',
            'domain': 'toy',
            'result_class': 'bound',
            'claim': 'A claim.',
            'trust_level': 'L1',
            'status': 'candidate',
            'research_run': _RESEARCH_RUN,
            'review_run': _REVIEW_RUN,
        }
        fields.update(overrides)
        return ledger.Result(**fields)


class LedgerTest(_LedgerTestCase):
    """Trust-policy rules of the result ledger."""

    def test_validate_candidate_is_clean(self):
        self.assertEqual(ledger.validate(self.root, self._result()), [])

    def test_validate_wants_the_domain_of_its_claim(self):
        claims = self.root / 'domains' / 'other' / 'claims'
        claims.mkdir(parents=True)
        (claims.parent / 'domain.json').write_text('{}')
        (claims / 'r2.json').write_text('{}')
        self.assertEqual(ledger.validate(self.root, self._result()), [])
        (claims / 'r1.json').write_text('{}')
        self.assertEqual(
            ledger.validate(self.root, self._result()),
            ['r1: the domain is "toy", and "other" has the claim of that name'])

    def test_validate_rejects_verified_floating_point(self):
        problems = ledger.validate(
            self.root,
            self._result(trust_level='L5', status='verified', **_APPROVED))
        self.assertEqual(len(problems), 1)
        self.assertIn('L5', problems[0])

    def test_validate_allows_floating_point_evidence(self):
        result = self._result(trust_level='L5', status='evidence')
        self.assertEqual(ledger.validate(self.root, result), [])

    def test_validate_requires_lean_theorem_for_l1(self):
        problems = ledger.validate(self.root,
                                   self._result(status='verified', **_APPROVED))
        self.assertEqual(problems, ['r1: L1 needs a lean_theorem'])

    def test_validate_requires_existing_certificate_for_l4(self):
        result = self._result(trust_level='L4', status='verified', **_APPROVED)
        self.assertEqual(ledger.validate(self.root, result),
                         ['r1: L4 needs at least one certificate'])
        result = self._result(trust_level='L4',
                              status='verified',
                              certificates=('results/r1/cert.json',),
                              **_APPROVED)
        self.assertEqual(ledger.validate(self.root, result),
                         ['r1: certificate not found: results/r1/cert.json'])

    def test_validate_accepted_needs_review_and_signoff(self):
        result = self._result(status='accepted', lean_theorem='T.main')
        problems = ledger.validate(self.root, result)
        self.assertEqual(len(problems), 3)
        result = self._result(status='accepted',
                              lean_theorem='T.main',
                              human_signoff='A. Human, 2026-11-19',
                              **_APPROVED)
        self.assertEqual(ledger.validate(self.root, result), [])

    def test_validate_verified_takes_any_grade(self):
        for grade in ledger.GRADES:
            with self.subTest(grade=grade):
                result = self._result(status='verified',
                                      lean_theorem='T.main',
                                      review_verdict='APPROVE',
                                      review_significance=grade)
                self.assertEqual(ledger.validate(self.root, result), [])

    def test_validate_verified_needs_an_approval(self):
        result = self._result(status='verified',
                              lean_theorem='T.main',
                              review_verdict='REVISE',
                              review_significance='SUBSTANTIVE')
        self.assertEqual(ledger.validate(self.root, result),
                         ['r1: status "verified" needs review_verdict APPROVE'])

    def test_validate_approved_needs_a_substantive_grade(self):
        for status in ('approved', 'accepted'):
            for grade in ('INCREMENTAL', 'KNOWN'):
                with self.subTest(status=status, grade=grade):
                    result = self._result(status=status,
                                          lean_theorem='T.main',
                                          review_verdict='APPROVE',
                                          review_significance=grade,
                                          human_signoff='A. Human, 2026-11-22')
                    problems = ledger.validate(self.root, result)
                    self.assertEqual(len(problems), 1)
                    self.assertIn('needs review_significance SUBSTANTIVE',
                                  problems[0])
                    self.assertIn(f'graded {grade} stops at "verified"',
                                  problems[0])

    def test_validate_verdict_and_grade_come_together(self):
        for overrides, expected in (
            ({
                'review_verdict': 'APPROVE'
            }, 'earlier rubric'),
            ({
                'review_significance': 'KNOWN'
            }, 'without a review_verdict'),
            ({
                'review_verdict': 'REJECT',
                'review_significance': 'GREAT'
            }, 'unknown review_significance "GREAT"'),
        ):
            with self.subTest(overrides=overrides):
                problems = ledger.validate(self.root, self._result(**overrides))
                self.assertEqual(len(problems), 1, problems)
                self.assertIn(expected, problems[0])

    def test_validate_refuses_checked_status_on_draft_specification(self):
        self._set_review_level(seal.DRAFT)
        for status in ('verified', 'approved'):
            with self.subTest(status=status):
                result = self._result(status=status,
                                      lean_theorem='T.main',
                                      **_APPROVED)
                problems = ledger.validate(self.root, result)
                self.assertEqual(len(problems), 1)
                self.assertIn('still a draft', problems[0])
        candidate = self._result(status='candidate')
        self.assertEqual(ledger.validate(self.root, candidate), [])

    def test_validate_checked_status_needs_a_protected_claim(self):
        self._set_review_level(seal.HUMAN, claim=seal.DRAFT)
        result = self._result(status='verified',
                              lean_theorem='T.main',
                              **_APPROVED)
        problems = ledger.validate(self.root, result)
        self.assertEqual(len(problems), 1)
        self.assertIn('needs a sealed or frozen claim toy:r1', problems[0])

    def test_validate_agent_reviewed_specification_stops_before_accepted(self):
        self._set_review_level(seal.AGENT)
        approved = self._result(status='approved',
                                lean_theorem='T.main',
                                **_APPROVED)
        self.assertEqual(ledger.validate(self.root, approved), [])
        accepted = self._result(status='accepted',
                                lean_theorem='T.main',
                                human_signoff='A. Human, 2026-11-19',
                                **_APPROVED)
        problems = ledger.validate(self.root, accepted)
        self.assertEqual(len(problems), 1)
        self.assertIn('review level is "agent"', problems[0])

    def test_validate_rejects_unknown_values(self):
        result = self._result(domain='nope',
                              result_class='vibes',
                              trust_level='L9',
                              status='done')
        self.assertEqual(len(ledger.validate(self.root, result)), 4)

    def test_validate_review_needs_both_runs(self):
        problems = ledger.validate(
            self.root,
            self._result(review_verdict='REVISE',
                         review_significance='KNOWN',
                         research_run=None,
                         review_run=None))
        self.assertEqual(len(problems), 2)
        self.assertIn('research_run must name a run', problems[0])

    def test_validate_runs_must_be_a_research_and_then_a_review(self):
        for overrides, expected in (
            ({
                'review_run': 'not a run'
            }, 'is not a run id'),
            ({
                'research_run': _REVIEW_RUN
            }, 'a reviewing role'),
            ({
                'review_run': '20261121T154648Z-explorer-codex-9ff9'
            }, 'not "reviewer"'),
            ({
                'review_run': '20261121T150000Z-reviewer-codex-9ff9'
            }, 'started before research_run'),
        ):
            with self.subTest(overrides=overrides):
                problems = ledger.validate(
                    self.root,
                    self._result(review_verdict='REVISE',
                                 review_significance='INCREMENTAL',
                                 **overrides))
                self.assertTrue(any(expected in p for p in problems), problems)

    def test_validate_sealed_claim_names_the_sealed_review(self):
        (self.root / 'sealed.lock').write_text(
            json.dumps({
                'attestations': {},
                'schema': 2,
                'units': {
                    'toy:r1': {
                        'files': {
                            'domains/toy/claims/r1.json': '0' * 64
                        },
                        'imports': {},
                        'review': {
                            'run_id': '20261121T160000Z-reviewer-x-0000'
                        }
                    }
                }
            }))
        problems = ledger.validate(self.root, self._result(**_APPROVED))
        self.assertEqual(len(problems), 1)
        self.assertIn('sealed on review run', problems[0])

    def test_validate_unverified_sources_block_accepted_only(self):
        sources = ('Parilina, Sedakov and Zaccour (2017)',)
        theorem = {'lean_theorem': 'LoopGT.Toy.r1'}
        approved = self._result(status='approved',
                                unverified_sources=sources,
                                **_APPROVED,
                                **theorem)
        self.assertEqual(ledger.validate(self.root, approved), [])
        accepted = self._result(status='accepted',
                                human_signoff='A. Human, 2026-11-21',
                                unverified_sources=sources,
                                **_APPROVED,
                                **theorem)
        problems = ledger.validate(self.root, accepted)
        self.assertEqual(len(problems), 1)
        self.assertIn('unverified_sources', problems[0])

    def test_load_all_reads_records_and_reports_bad_ones(self):
        good = self.root / 'results' / 'r1'
        good.mkdir()
        (good / 'result.json').write_text(
            json.dumps({
                'id': 'r1',
                'domain': 'toy',
                'result_class': 'bound',
                'claim': 'A | B',
                'trust_level': 'L1',
                'status': 'candidate',
            }))
        bad = self.root / 'results' / 'r2'
        bad.mkdir()
        (bad / 'result.json').write_text('{"id": "r2"}')
        renamed = self.root / 'results' / 'r3'
        renamed.mkdir()
        (renamed / 'result.json').write_text((good / 'result.json').read_text())
        sources = self.root / 'results' / 'r4'
        sources.mkdir()
        record = json.loads((good / 'result.json').read_text())
        (sources / 'result.json').write_text(
            json.dumps({
                **record, 'id': 'r4',
                'unverified_sources': 'one paper'
            }))
        graded = self.root / 'results' / 'r5'
        graded.mkdir()
        (graded / 'result.json').write_text(
            json.dumps({
                **record, 'id': 'r5',
                'review_verdict': 'APPROVE',
                'review_significance': 'KNOWN'
            }))
        results, problems = ledger.load_all(self.root)
        self.assertEqual([r.result_id for r in results], ['r1', 'r1', 'r5'])
        self.assertEqual(results[2].review_significance, 'KNOWN')
        self.assertEqual(len(problems), 3)
        self.assertIn('list of strings', problems[2])
        index = ledger.render_index(self.root, results)
        self.assertIn(
            '| [r1](r1/) | toy | bound | candidate | - | human | L1 '
            '| A \\| B |', index)
        self.assertIn(
            '| [r5](r5/) | toy | bound | candidate | KNOWN | human | L1 '
            '| A \\| B |', index)
        self.assertEqual(ledger.write_index(self.root, results),
                         self.root / 'results' / 'README.md')
        self.assertEqual((self.root / 'results' / 'README.md').read_text(),
                         index)


class StaleStatusTest(_LedgerTestCase):
    """A checked status on a stale specification."""

    def test_validate_refuses_checked_status_on_a_stale_specification(self):
        reasons = [
            'toy:r1: lean/X.lean, which it imports, changed after its seal',
            'toy:r1: toy@q, which it imports, is not sealed or frozen'
        ]
        with mock.patch.object(seal, 'result_stale',
                               return_value=reasons) as stale:
            for status in ('verified', 'approved', 'accepted'):
                with self.subTest(status=status):
                    result = self._result(status=status,
                                          lean_theorem='T.main',
                                          human_signoff='A. Human, 2026-12-05',
                                          **_APPROVED)
                    problems = ledger.validate(self.root, result)
                    self.assertEqual(problems, [
                        f'r1: status "{status}" rests on a specification '
                        f'that is stale: {"; ".join(reasons)}. Set the status '
                        'to "candidate", or review and seal again what '
                        'changed (docs/review_modes.md)'
                    ])
            stale.reset_mock()
            self.assertEqual(ledger.validate(self.root, self._result()), [])
            stale.assert_not_called()

    def test_each_reason_is_given_once(self):
        # The core gives a reason per file that a seal imports, so a unit
        # with two files gives the same reason twice.
        same = 'toy:r1: toy@q, which it imports, is not sealed or frozen'
        with mock.patch.object(seal,
                               'result_stale',
                               return_value=[same, 'toy:r1: other', same]):
            self.assertEqual(ledger.result_stale(self.root, 'toy', 'r1'),
                             [same, 'toy:r1: other'])
            [problem] = ledger.validate(
                self.root,
                self._result(status='verified',
                             lean_theorem='T.main',
                             **_APPROVED))
            self.assertEqual(problem.count(same), 1)
        with mock.patch.object(seal, 'stale', return_value=['x', 'x', 'y']):
            self.assertEqual(ledger.stale(self.root, 'toy'), ['x', 'y'])


class TitleTest(unittest.TestCase):
    """The heading of a result."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'domains' / 'toy').mkdir(parents=True)
        (self.root / 'domains' / 'toy' / 'domain.json').write_text('{}')
        self.record = self.root / 'results' / 'r1' / 'result.json'
        self.record.parent.mkdir(parents=True)

    def _load(self, **fields) -> ledger.Result:
        self.record.write_text(
            json.dumps({
                'id': 'r1',
                'domain': 'toy',
                'result_class': 'bound',
                'claim': 'A claim.',
                'trust_level': 'L1',
                'status': 'candidate',
                **fields
            }))
        results, problems = ledger.load_all(self.root)
        self.assertEqual(problems, [])
        return results[0]

    def test_the_id_stands_in_for_it(self):
        for fields in ({}, {'title': None}):
            result = self._load(**fields)
            self.assertIsNone(result.title)
            self.assertEqual(result.heading, 'r1')
            self.assertEqual(ledger.validate(self.root, result), [])

    def test_good_titles(self):
        for title in ('A title', 'x' * 90, 'A bound, 5/(2+3s)', 'Why?'):
            result = self._load(title=title)
            self.assertEqual(result.heading, title)
            self.assertEqual(ledger.validate(self.root, result), [])

    def test_malformed_titles(self):
        for title, words in (('', 'one line of text'), (' A', 'one line'),
                             ('A\nB', 'one line'), (3, 'one line'),
                             (['A'], 'one line'), ('x' * 91, '91 characters'),
                             ('A title.', 'a period')):
            with self.subTest(title=title):
                found = ledger.validate(self.root, self._load(title=title))
                self.assertEqual(len(found), 1, found)
                self.assertIn(words, found[0])


class IndexTest(unittest.TestCase):
    """The index of the results, results/README.md."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'results').mkdir()
        self.level = seal.AGENT
        patcher = mock.patch.object(seal,
                                    'result_level',
                                    side_effect=lambda *_: self.level)
        patcher.start()
        self.addCleanup(patcher.stop)

    def _record(self,
                result_id: str,
                grade: str | None = None,
                **fields) -> None:
        """Writes results/<id>/result.json."""
        record = {
            'id': result_id,
            'domain': 'toy',
            'result_class': 'bound',
            'claim': f'Claim {result_id}.',
            'trust_level': 'L1',
            'status': 'candidate',
            'review_verdict': 'APPROVE' if grade else None,
            'review_significance': grade,
            **fields
        }
        folder = self.root / 'results' / result_id
        folder.mkdir(exist_ok=True)
        (folder / 'result.json').write_text(json.dumps(record))

    def _rows(self) -> list[str]:
        """Returns the table rows of the generated index, without header."""
        results, _ = ledger.load_all(self.root)
        text = ledger.render_index(self.root, results)
        return [line for line in text.splitlines() if line.startswith('| [')]

    def test_rows_go_by_grade_then_by_id(self):
        for result_id, grade in (('z', 'SUBSTANTIVE'), ('none', None),
                                 ('known', 'KNOWN'), ('a', 'SUBSTANTIVE'),
                                 ('inc', 'INCREMENTAL'), ('b', None)):
            self._record(result_id, grade)
        self.assertEqual([row.split(']')[0][3:] for row in self._rows()],
                         ['a', 'z', 'inc', 'known', 'b', 'none'])

    def test_row_has_every_column_and_links_the_summary(self):
        self._record('with_summary',
                     'INCREMENTAL',
                     status='verified',
                     domain='other',
                     result_class='construction',
                     trust_level='L4')
        (self.root / 'results' / 'with_summary' / 'summary.md').write_text('S')
        self._record('bare')
        self.assertEqual(self._rows(), [
            '| [with_summary](with_summary/summary.md) | other | construction '
            '| verified | INCREMENTAL | agent | L4 | Claim with\\_summary. |',
            '| [bare](bare/) | toy | bound | candidate | - | agent | L1 '
            '| Claim bare. |',
        ])

    def test_claim_shows_as_written(self):
        self._record('r', claim='n*pi/(g*h) at a_i < b, [x] `y` |z|\n  more')
        self.assertTrue(self._rows()[0].endswith(
            '| n\\*pi/(g\\*h) at a\\_i \\< b, \\[x\\] \\`y\\` \\|z\\| more |'))

    def test_header_says_generated_and_links_review_modes(self):
        text = ledger.render_index(self.root, [])
        self.assertTrue(text.startswith('# Models and results\n'))
        self.assertLess(text.index('\n## Models\n'),
                        text.index('\n## Results\n'))
        self.assertIn('status --write', text)
        self.assertIn('(../docs/review_modes.md)', text)
        self.assertTrue(text.endswith('|---|---|---|---|---|---|---|---|\n'))

    def test_update_index_writes_only_a_change(self):
        index = self.root / 'results' / 'README.md'
        row = '| [r](r/) | toy | bound | candidate | - | {} | L1 | Claim r. |'
        self._record('r')
        self.assertIn('+' + row.format('agent'), ledger.index_diff(self.root))
        self.assertTrue(ledger.update_index(self.root))
        self.assertEqual(ledger.index_diff(self.root), [])
        self.assertFalse(ledger.update_index(self.root))
        self.level = seal.HUMAN
        self.assertEqual(
            ledger.index_diff(self.root)[-2:],
            ['-' + row.format('agent'), '+' + row.format('human')])
        self.assertTrue(ledger.update_index(self.root))
        self.assertIn('| human |', index.read_text())

    def test_a_stale_result_shows_why(self):
        self._record('r', 'KNOWN', status='candidate')
        with mock.patch.object(
                seal,
                'result_stale',
                return_value=[
                    'toy:r: lean/X_y.lean, which it imports, changed',
                    'toy:r: more'
                ]):
            self.assertEqual(self._rows(), [
                '| [r](r/) | toy | bound | candidate | KNOWN | stale: toy:r: '
                'lean/X\\_y.lean, which it imports, changed (and 1 more) '
                '| L1 | Claim r. |'
            ])

    def test_a_reason_given_twice_counts_once(self):
        self._record('r', 'KNOWN', status='candidate')
        with mock.patch.object(seal,
                               'result_stale',
                               return_value=['toy:r: a', 'toy:r: a']):
            self.assertEqual(self._rows(), [
                '| [r](r/) | toy | bound | candidate | KNOWN | stale: toy:r: a '
                '| L1 | Claim r. |'
            ])

    def test_no_result_needs_no_index(self):
        index = self.root / 'results' / 'README.md'
        self.assertEqual(ledger.index_diff(self.root), [])
        self.assertFalse(ledger.update_index(self.root))
        self.assertFalse(index.exists())
        index.write_text('Edited by hand.\n')
        self.assertIn('-Edited by hand.', ledger.index_diff(self.root))
        self.assertTrue(ledger.update_index(self.root))
        self.assertEqual(index.read_text(), ledger.render_index(self.root, []))


class ModelsTest(unittest.TestCase):
    """The Models table of the index: one row per domain pack."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'results').mkdir()

    def _pack(self, name: str, files: dict[str, str] | None = None) -> None:
        """Writes a pack with one nonempty and two calibration targets."""
        pack = self.root / 'domains' / name
        pack.mkdir(parents=True)
        targets = [{
            'theorem': f'LoopGT.Toy.{theorem}',
            'statement': f'LoopGT.Toy.Stmt_{theorem}',
            'kind': kind
        } for theorem, kind in (('some', 'nonempty'), ('first', 'calibration'),
                                ('second', 'calibration'))]
        manifest = {
            'name': name,
            'title': 'A toy.',
            'lean_module': 'LoopGT.Domains.Toy',
            'result_classes': ['bound'],
            'targets': targets
        }
        for file, text in {
                'domain.json': json.dumps(manifest),
                **(files or {})
        }.items():
            (pack / file).parent.mkdir(exist_ok=True)
            (pack / file).write_text(text, encoding='utf-8')

    def _rows(self) -> list[str]:
        return ledger.render_models(self.root).splitlines()[2:]

    def test_row_has_every_column_and_links_the_files(self):
        self._pack(
            'toy', {
                'setup_review.md':
                    '# Setup review: toy\n\nText.\n\n'
                    'Source: A. Author, "On *toys*", J. Toys 1 (2001)\n1-2, '
                    'doi:10.1/x-7. Equation numbers below refer to this '
                    'paper.\n\nSource of nothing else.\n',
                'calibration.md':
                    '## `some` (nonempty)\n\n## `first` (calibration)\n\n'
                    '## `gone` (calibration)\n',
                'findings.md': 'Written by agents, not reviewed by a human.\n',
            })
        with mock.patch.object(seal, 'level', return_value=seal.AGENT):
            self.assertEqual(self._rows(), [
                '| toy | A. Author, "On \\*toys\\*", J. Toys 1 (2001) 1-2, '
                'doi:10.1/x-7 | agent | [1 / 2](../domains/toy/calibration.md) '
                '| [findings.md](../domains/toy/findings.md) |'
            ])

    def test_source_without_a_numbering_sentence(self):
        for text, expected in (
            ('Source: textbook definitions (no paper).\n\nMore.\n',
             'textbook definitions (no paper)'),
            ('Source: J. Doe (2001).', 'J. Doe (2001)'),
            ('Source: J. Doe. Section numbers refer to that paper.\n',
             'J. Doe'),
            ('The source: none.\n', '-'),
        ):
            with self.subTest(text=text):
                pack = self.root / 'pack'
                pack.mkdir(exist_ok=True)
                (pack / 'setup_review.md').write_text(text, encoding='utf-8')
                # pylint: disable-next=protected-access
                self.assertEqual(ledger._source(pack), expected)

    def test_bare_packs_have_a_row_each_by_name(self):
        self._pack('zoo')
        self._pack('ant')
        broken = self.root / 'domains' / 'broken'
        broken.mkdir()
        (broken / 'domain.json').write_text('{}')
        self.assertEqual(self._rows(), [
            '| ant | - | draft | 0 / 2 | - |',
            '| broken | - | draft | - | - |',
            '| zoo | - | draft | 0 / 2 | - |',
        ])

    def test_only_targets_of_the_manifest_count(self):
        self._pack(
            'toy', {
                'calibration.md':
                    '## `first` (calibration)\n## `second` (calibration)\n'
                    '## `extra` (calibration)\n',
                'claims/extra.json':
                    json.dumps({
                        'theorem': 'LoopGT.Toy.Extra.extra',
                        'statement': 'LoopGT.Toy.Extra.Stmt_extra',
                        'kind': 'calibration'
                    }),
            })
        self.assertIn('[2 / 2]', self._rows()[0])

    def test_a_stale_setup_shows_why(self):
        self._pack('toy')
        with mock.patch.object(
                seal,
                'stale',
                return_value=['lean/A.lean, which it imports, '
                              'is gone']):
            self.assertEqual(self._rows(), [
                '| toy | - | stale: lean/A.lean, which it imports, is gone '
                '| 0 / 2 | - |'
            ])

    def test_models_are_part_of_the_index(self):
        self._pack('toy')
        index = ledger.write_index(self.root, [])
        row = '| toy | - | draft | 0 / 2 | - |'
        self.assertIn(row, index.read_text().splitlines())
        findings = self.root / 'domains' / 'toy' / 'findings.md'
        findings.write_text('Written by agents, not reviewed by a human.\n')
        self.assertEqual(
            ledger.index_diff(self.root)[-2:], [
                f'-{row}', '+| toy | - | draft | 0 / 2 '
                '| [findings.md](../domains/toy/findings.md) |'
            ])
        self.assertTrue(ledger.update_index(self.root))
        self.assertEqual(ledger.index_diff(self.root), [])


class SignificanceTest(unittest.TestCase):
    """Reading the grade of a review."""

    def test_significance_is_the_line_before_the_verdict(self):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        review = pathlib.Path(temp_dir.name) / 'review.md'
        self.assertIsNone(ledger.significance(review))
        for text, expected in (
            ('Fine.\n\nSIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n', 'KNOWN'),
            ('Fine.\nSIGNIFICANCE: INCREMENTAL\n\n\nVERDICT: REJECT\n\n',
             'INCREMENTAL'),
            ('Fine.\n\nVERDICT: APPROVE\n', None),
            ('SIGNIFICANCE: KNOWN\nMore.\nVERDICT: APPROVE\n', None),
            ('SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\nAfterthought.\n', None),
        ):
            with self.subTest(text=text):
                review.write_text(text)
                self.assertEqual(ledger.significance(review), expected)


class DerivedSealTest(fake_repo.TestCase):
    """A solution sealed without a review is verified at L1."""

    _ID = 'worst_ratio_lower_17_over_12'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.WorstRatioLower17Over12.solution\n')

    def _problems(self, **fields) -> list[str]:
        path = self.root / 'results' / self._ID / 'result.json'
        record = json.loads(path.read_text())
        record.update(fields)
        path.write_text(json.dumps(record))
        found, unreadable = ledger.load_all(self.root)
        self.assertEqual(unreadable, [])
        return [
            problem for result in found
            for problem in ledger.validate(self.root, result)
        ]

    def test_a_candidate_solution_is_valid(self):
        self.assertEqual(self._problems(), [])

    def test_verified_needs_the_derived_seal(self):
        self.assertTrue(
            any('needs review_verdict APPROVE' in problem
                for problem in self._problems(status='verified')))
        seal.seal_derived(self.root,
                          f'toy:{self._ID}',
                          runner=fake_repo.lean_from_proved_file)
        self.assertEqual(self._problems(status='verified'), [])

    def test_a_derived_seal_stops_at_verified_and_its_level(self):
        seal.seal_derived(self.root,
                          f'toy:{self._ID}',
                          runner=fake_repo.lean_from_proved_file)
        self.assertIn(
            f'{self._ID}: a solution sealed without a review is "verified" '
            'at trust level L1 or L4 only',
            self._problems(status='verified', trust_level='L3'))
        self.assertIn(
            f'{self._ID}: status "approved" needs review_verdict '
            'APPROVE', self._problems(status='approved', trust_level='L1'))

    def test_a_calibration_whose_run_is_only_on_this_machine_counts_not(self):
        entry = seal.seal_derived(self.root,
                                  f'toy:{self._ID}',
                                  runner=fake_repo.lean_from_proved_file)
        [key] = entry['relies_on']
        run_id = freeze.read_lock(
            self.root).attestations[key]['review']['run_id']
        self.assertEqual(self._problems(status='verified'), [])
        # The record of its review run is in runs/ alone, as on the machine
        # that made it before the run was published: the ledger and the
        # index read published runs only.
        for file in (self.root / 'domains/toy/runs' / run_id).iterdir():
            file.unlink()
        self.assertTrue((self.root / 'runs' / run_id / 'run.json').is_file())
        stale = (f'toy:{self._ID}: {key}, which it relies on, is no longer '
                 'effective')
        self.assertIn(stale, seal.result_stale(self.root, 'toy', self._ID))
        self.assertTrue(
            any(stale in problem
                for problem in self._problems(status='verified')))
        results, _ = ledger.load_all(self.root)
        self.assertIn(f'stale: {stale}'.replace('_', '\\_'),
                      ledger.render_index(self.root, results))
        # Published, it counts again.
        run_files.publish(self.root, 'domains/toy', run_id, environ={})
        self.assertEqual(self._problems(status='verified'), [])
        self.assertNotIn('stale:', ledger.render_index(self.root, results))


class CertifiedSolutionTest(fake_repo.TestCase):
    """A solution sealed on its certificate is verified at L4."""

    _ID = 'worst_ratio_lower_17_over_12'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, certified=True)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)
        (self.root / 'results' / self._ID / 'certificate.json').write_text(
            json.dumps(fake_repo.certificate('17/12', '2')))

    def _problems(self, **fields) -> list[str]:
        path = self.root / 'results' / self._ID / 'result.json'
        record = json.loads(path.read_text())
        record.update(fields)
        path.write_text(json.dumps(record))
        found, _ = ledger.load_all(self.root)
        return [
            problem for result in found
            for problem in ledger.validate(self.root, result)
        ]

    def test_verified_at_l4_after_the_derived_seal(self):
        self.assertEqual(self._problems(), [])
        seal.seal_derived(self.root,
                          f'toy:{self._ID}',
                          runner=fake_repo.lean_from_proved_file)
        self.assertEqual(self._problems(status='verified'), [])

    def test_a_fixture_cannot_pass_for_a_certificate(self):
        fixture = 'domains/toy/fixtures/valid/one.json'
        self.assertIn(
            f'{self._ID}: certificate {fixture} is not in results/{self._ID}/, '
            'where a result keeps its certificates',
            self._problems(certificates=[fixture]))


class StaleTest(fake_repo.TestCase):
    """A result whose specification changed after its seal is stale."""

    _CHALLENGE_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'

    def _seal(self, unit: str) -> str:
        run_id = fake_repo.review(self.root, unit).run_id
        seal.seal(self.root,
                  unit,
                  run_id,
                  runner=fake_repo.lean_from_proved_file)
        return run_id

    def setUp(self):
        super().setUp()
        # A verified claim that imports a sealed challenge.
        fake_repo.write_domain(self.root)
        self._seal('toy')
        fake_repo.write_question(self.root)
        fake_repo.write_challenge(self.root)
        self._seal('toy@worst_ratio')
        fake_repo.write_claim(self.root)
        (self.root /
         'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean').write_text(
             'module\n\npublic import '
             'LoopGT.Domains.Toy.Challenges.WorstRatio\n\n'
             'def Stmt_claim : Prop := True\n')
        review_run = self._seal('toy:better_bound')
        result = self.root / 'results' / 'better_bound' / 'result.json'
        result.write_text(
            fake_repo.result_record('APPROVE',
                                    '20261101T000000Z-researcher-fake-0001',
                                    review_run,
                                    grade='KNOWN',
                                    status='verified'))

    def _problems(self) -> list[str]:
        found, unreadable = ledger.load_all(self.root)
        self.assertEqual(unreadable, [])
        return [
            problem for result in found
            for problem in ledger.validate(self.root, result)
        ]

    def test_a_changed_challenge_makes_the_claim_stale(self):
        self.assertEqual(self._problems(), [])
        # The owner corrects the challenge and seals it again.
        seal.unseal(self.root, 'toy@worst_ratio')
        lean = self.root / self._CHALLENGE_LEAN
        lean.write_text(lean.read_text().replace('True', 'False'))
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            self._seal('toy@worst_ratio')
        problems = self._problems()
        self.assertEqual(len(problems), 1, problems)
        self.assertTrue(
            problems[0].startswith(
                'better_bound: status "verified" rests on a specification '
                'that is stale: toy:better_bound: '
                f'{self._CHALLENGE_LEAN}, which it imports, changed after its '
                'seal'), problems)
        results, _ = ledger.load_all(self.root)
        row = ledger.render_table(self.root, results).splitlines()[2]
        self.assertIn('| stale: toy:better\\_bound: ', row)


class TheoremTest(fake_repo.TestCase):
    """A record names the theorem that its claim names."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        fake_repo.write_claim(self.root)
        self.theorem = fake_repo.claim_names()[0]

    def _problems(self, theorem, result_id='better_bound') -> list[str]:
        result = ledger.Result(result_id=result_id,
                               domain='toy',
                               result_class='bound',
                               claim='A claim.',
                               trust_level='L1',
                               status='candidate',
                               lean_theorem=theorem)
        return [
            problem for problem in ledger.validate(self.root, result)
            if 'lean_theorem' in problem
        ]

    def test_the_theorem_of_the_claim_or_none(self):
        self.assertEqual(self._problems(self.theorem), [])
        self.assertEqual(self._problems(None), [])

    def test_another_name_is_refused(self):
        # The end of the name, which seal-claim would take, and a target of
        # the Setup, which is proved where the claim's theorem may not be.
        for name in ('better_bound', 'LoopGT.Toy.calibration'):
            with self.subTest(name=name):
                self.assertEqual(self._problems(name), [
                    f'better_bound: lean_theorem "{name}" is not the theorem '
                    f'that the claim names, {self.theorem}'
                ])

    def test_a_result_without_a_claim_names_what_it_likes(self):
        self.assertEqual(self._problems('LoopGT.Toy.calibration', 'other'), [])


if __name__ == '__main__':
    unittest.main()
