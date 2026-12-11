"""Tests for ci.gate.source_records.

And for the records in ci.gate.review_gate.
"""

import contextlib
import hashlib
import io
import json
import unittest
from unittest import mock

from loopgt.records import sources
from ci.gate import maintainers
from ci.gate import review_gate
from ci.gate import source_records
from tests import fake_repo
from tests import git_fixture
from tests.ci import lock_fixture

_CLAIM = 'better_bound'
_RESULT = f'results/{_CLAIM}'
_RECORDS = f'{_RESULT}/sources.json'
_RECORD = f'{_RESULT}/result.json'
_CLAIM_JSON = f'domains/toy/claims/{_CLAIM}.json'
_CLAIM_LEAN = 'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean'
_MODEL_RECORDS = 'domains/toy/sources.json'
_MANIFEST = json.dumps({
    'name': 'toy',
    'title': 'Toy',
    'lean_module': 'LoopGT.Domains.Toy',
    'result_classes': ['bound'],
    'targets': [],
})
_REVIEW = 'Checked.\n\nSIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n'


def _records(*records):
    return sources.render(records or (fake_repo.source(),))


def _model_records(**fields):
    record = fake_repo.source(**fields)
    del record['uses']
    return sources.render([record])


def _source(*uses):
    return fake_repo.source(uses=list(uses))


def _titled(*title):
    """The result's record, with a title if one is given."""
    record = json.loads(fake_repo.result_record(None))
    return json.dumps(record | ({'title': title[0]} if title else {}))


def _result(**files):
    """A result's files, without its review."""
    return {
        _CLAIM_JSON: '{}',
        _CLAIM_LEAN: 'def Stmt : Prop := True\n',
        f'{_RESULT}/claim.md': 'The claim.\n',
        f'{_RESULT}/result.json': fake_repo.result_record(None),
        **files
    }


def _seal(*names):
    """A sealed.lock with the toy Setup or the claim."""
    units = {
        'toy': {
            'kind': 'setup',
            'files': {
                'domains/toy/domain.json': lock_fixture.digest(_MANIFEST)
            },
            'imports': {}
        },
        f'toy:{_CLAIM}': {
            'kind': 'claim',
            'files': {
                _CLAIM_JSON: lock_fixture.digest('{}'),
                _CLAIM_LEAN: lock_fixture.digest('def Stmt : Prop := True\n')
            },
            'imports': {},
            'review': {
                'file': f'{_RESULT}/review.md',
                'sha256': hashlib.sha256(_REVIEW.encode()).hexdigest(),
                'run_id': '20261119T000000Z-reviewer-fake-ab12',
            }
        },
    }
    return json.dumps({
        'attestations': {},
        'schema': 2,
        'units': {
            name: units[name] for name in names
        }
    })


class _TestCase(git_fixture.GitTestCase):
    """A pull request on a base with one model that has no records."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'domains/toy/domain.json': _MANIFEST,
            'results/README.md': 'The index.\n',
            'docs/x.md': 'Text.\n',
        })

    def _check(self, strict=False):
        return source_records.check(self.root, self.base, 'HEAD', strict)

    def _assert_problem(self, report, text):
        self.assertTrue(any(text in problem for problem in report.problems),
                        report.problems)


class NewUnitTest(_TestCase):
    """What a new result or model needs, from every author."""

    def test_a_pull_request_without_records_passes(self):
        self.commit({'docs/x.md': 'More.\n', 'results/README.md': 'Index.\n'})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertEqual(report.notes,
                         ['This pull request changes no source record.'])

    def test_a_new_result_needs_records(self):
        self.commit(_result())
        for strict in (False, True):
            report = self._check(strict)
            self.assertEqual(len(report.problems), 1, report.problems)
            self._assert_problem(report, f'{_RECORDS} is missing')
        self.commit({_RECORDS: _records()})
        for strict in (False, True):
            report = self._check(strict)
            self.assertEqual(report.problems, [])
            self.assertEqual(report.notes,
                             ['Every changed source record is complete.'])

    def test_a_new_model_needs_records(self):
        self.commit({'domains/other/domain.json': '{}'})
        self._assert_problem(self._check(),
                             'domains/other/sources.json is missing')
        self.commit({'domains/other/sources.json': _model_records()})
        self.assertEqual(self._check(True).problems, [])

    def test_an_old_unit_needs_none(self):
        self.base = self.commit(_result())
        self.commit({
            f'{_RESULT}/claim.md': 'Changed.\n',
            'domains/toy/setup_review.md': 'Changed.\n'
        })
        self.assertEqual(self._check().problems, [])

    def test_new_records_are_complete_and_well_formed(self):
        self.commit(
            _result(
                **{_RECORDS: _records(fake_repo.source(links=[], doi='x'))}))
        self._assert_problem(self._check(), '"doi" must be a DOI')
        self.commit({_RECORDS: _records(fake_repo.source(links=[]))})
        self._assert_problem(self._check(), '"links" is empty')
        self.commit({_RECORDS: '{"sources": []}'})
        self._assert_problem(self._check(), 'lists no source')
        self.commit({_RECORDS: 'x'})
        self._assert_problem(self._check(), 'not JSON')

    def test_a_result_and_its_seal_in_one_pull_request_are_new(self):
        self.commit(
            _result(
                **{
                    _RECORDS: _records(fake_repo.source(venue=None)),
                    'sealed.lock': _seal(f'toy:{_CLAIM}')
                }))
        self._assert_problem(self._check(), '"venue" is empty')

    def test_a_draft_may_change_its_records(self):
        self.base = self.commit(_result(**{_RECORDS: _records()}))
        self.commit({_RECORDS: _records(fake_repo.source(title='Another'))})
        self.assertEqual(self._check(True).problems, [])

    def test_records_stay_as_long_as_their_unit(self):
        self.base = self.commit(
            _result(**{
                _RECORDS: _records(),
                _MODEL_RECORDS: _model_records()
            }))
        self.commit({_RECORDS: None, _MODEL_RECORDS: None})
        report = self._check()
        self.assertEqual(len(report.problems), 2, report.problems)
        self._assert_problem(report, f'{_RECORDS} is removed, but the result')
        self._assert_problem(report, f'{_MODEL_RECORDS} is removed, but the')

    def test_a_unit_may_go_with_its_records(self):
        files = _result(**{_RECORDS: _records()})
        self.base = self.commit(files)
        self.commit({path: None for path in files})
        self.assertEqual(self._check().problems, [])

    def test_records_alone_make_no_result(self):
        self.base = self.commit(_result())
        self.commit({'results/x/sources.json': _records()})
        self.assertEqual(self._check().problems, [])


class PdfTest(_TestCase):
    """No PDF enters the repository."""

    def test_by_name_and_by_content(self):
        for path, text in (('docs/paper.pdf', 'x'), ('docs/PAPER.PDF', 'x'),
                           ('results/r/paper', '%PDF-1.7 x'),
                           ('docs/paper.txt', '\n\n%PDF-1.4 x')):
            for strict in (False, True):
                with self.subTest(path=path, strict=strict):
                    self.commit({path: text})
                    self._assert_problem(self._check(strict),
                                         f'{path}: no PDF enters')
                    self.git('reset', '-q', '--hard', self.base)

    def test_the_pdf_of_a_paper_enters_under_the_owners_rules(self):
        path = 'loopgt_research_papers/two_bounds/paper.pdf'
        self.commit({path: '%PDF-1.5 x'})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertTrue(any(path in note for note in report.notes))
        self._assert_problem(self._check(True),
                             f'{path}: an agent commits no PDF')

    def test_no_other_pdf_of_the_papers_folder(self):
        for path in ('loopgt_research_papers/two_bounds/draft.pdf',
                     'loopgt_research_papers/two_bounds/latex/paper.pdf',
                     'loopgt_research_papers/paper.pdf',
                     'loopgt_research_papers/Two-Bounds/paper.pdf',
                     'loopgt_research_papers/two_bounds/latex/figure'):
            with self.subTest(path=path):
                self.commit({path: '%PDF-1.5 x'})
                self._assert_problem(self._check(), f'{path}: no PDF enters')
                self.git('reset', '-q', '--hard', self.base)

    def test_a_text_about_pdfs_is_none(self):
        self.commit({'docs/y.md': 'x' * 2000 + '%PDF-1.7'})
        self.assertEqual(self._check().problems, [])

    def test_an_old_pdf_may_stay_and_go(self):
        self.base = self.commit({'docs/paper.pdf': '%PDF-1.7'})
        self.commit({'docs/x.md': 'More.\n'})
        self.assertEqual(self._check().problems, [])
        self.commit({'docs/paper.pdf': None})
        self.assertEqual(self._check().problems, [])


class _ProtectedTestCase(_TestCase):
    """A model and a result that were sealed before."""

    def setUp(self):
        super().setUp()
        self.base = self.commit(
            _result(
                **{
                    f'{_RESULT}/review.md': _REVIEW,
                    f'{_RESULT}/summary.md': 'Summary.\n',
                    'sealed.lock': _seal('toy', f'toy:{_CLAIM}')
                }))

    def _gate(self, strict=False):
        return review_gate.check(self.root, self.base, 'HEAD', strict).problems


class ProtectedUnitTest(_ProtectedTestCase):
    """Records of units that were sealed or frozen before."""

    def test_a_maintainer_may_add_them_without_a_new_review(self):
        self.commit({_RECORDS: _records(), _MODEL_RECORDS: _model_records()})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertEqual(len(report.notes), 2, report.notes)
        self.assertIn('without a new review', report.notes[0])
        self.assertEqual(self._gate(), [])

    def test_nobody_else_may(self):
        self.commit({_RECORDS: _records(), _MODEL_RECORDS: _model_records()})
        report = self._check(strict=True)
        self.assertEqual(len(report.problems), 2, report.problems)
        self._assert_problem(report, f'{_RECORDS}: the result')
        self._assert_problem(report, f'{_MODEL_RECORDS}: the model')
        self._assert_problem(report, 'only a maintainer')
        self.assertEqual(report.notes, [])

    def test_a_field_may_be_empty_and_is_listed(self):
        self.commit({
            _RECORDS: _records(fake_repo.source(venue=None, links=[])),
            _MODEL_RECORDS: _model_records(year=None)
        })
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertIn(f'{_RECORDS}: "A bound" leaves empty: venue, links',
                      report.notes)
        self.assertIn(f'{_MODEL_RECORDS}: "A bound" leaves empty: year',
                      report.notes)

    def test_they_are_well_formed_all_the_same(self):
        self.commit({_RECORDS: _records(fake_repo.source(doi='x'))})
        self._assert_problem(self._check(), '"doi" must be a DOI')

    def test_nothing_else_about_the_result_may_change(self):
        for path, text in ((f'{_RESULT}/claim.md', 'Changed.\n'),
                           (f'{_RESULT}/summary.md', 'Changed.\n'),
                           (f'{_RESULT}/result.json',
                            fake_repo.result_record(None, status='evidence')),
                           (f'{_RESULT}/review_literature.md', 'New.\n'),
                           (_CLAIM_LEAN.replace('.lean', '/Proof.lean'), 'x\n'),
                           (_CLAIM_LEAN, 'def Stmt : Prop := False\n')):
            with self.subTest(path=path):
                self.commit({_RECORDS: _records(), path: text})
                found = [
                    problem for problem in self._gate()
                    if 'may change nothing else' in problem
                ]
                self.assertEqual(len(found), 1, self._gate())
                self.assertIn(path, found[0])
                self.git('reset', '-q', '--hard', self.base)

    def test_not_even_in_another_commit(self):
        self.commit({f'{_RESULT}/claim.md': 'Changed.\n'})
        self.commit({_RECORDS: _records()})
        self.assertTrue(
            any('may change nothing else' in problem
                for problem in self._gate()))

    def test_other_files_of_the_pull_request_may_change(self):
        self.commit({_RECORDS: _records(), 'docs/x.md': 'More.\n'})
        self.assertEqual(self._gate(), [])

    def test_the_seal_still_has_to_hold(self):
        self.commit({_RECORDS: _records(), f'{_RESULT}/review.md': 'x\n'})
        self.assertTrue(
            any('differs from the review' in problem
                for problem in self._gate()))

    def test_records_may_only_grow(self):
        self.base = self.commit({
            _RECORDS: _records(fake_repo.source(venue=None)),
            _MODEL_RECORDS: _model_records(venue=None)
        })
        self.commit({
            _RECORDS:
                _records(fake_repo.source(),
                         fake_repo.source(title='New', year=None)),
            _MODEL_RECORDS:
                _model_records()
        })
        self.assertEqual(self._check().problems, [])
        self.assertEqual(self._gate(), [])
        self.commit({
            _RECORDS: _records(fake_repo.source(title='Renamed')),
            _MODEL_RECORDS: _model_records(title='Renamed')
        })
        report = self._check()
        self.assertEqual(len(report.problems), 2, report.problems)
        self._assert_problem(report, 'may only grow')

    def test_full_names_may_be_filled_in_by_a_maintainer(self):
        authors = ['A. Smith', 'B. Jones']
        self.base = self.commit(
            {_RECORDS: _records(fake_repo.source(authors=authors))})
        self.commit({
            _RECORDS:
                _records(
                    fake_repo.source(authors=authors,
                                     full_names=['Adam Smith', None]))
        })
        self.assertEqual(self._check().problems, [])
        self.assertEqual(self._gate(), [])
        self._assert_problem(self._check(strict=True), 'only a maintainer')
        # Once filled in, a name is fixed.
        self.base = self.git('rev-parse', 'HEAD')
        self.commit({
            _RECORDS:
                _records(
                    fake_repo.source(authors=authors,
                                     full_names=['Adam Smith', 'Bob Jones']))
        })
        self.assertEqual(self._check().problems, [])
        self.commit({
            _RECORDS:
                _records(
                    fake_repo.source(authors=authors,
                                     full_names=['Alan Smith', 'Bob Jones']))
        })
        self._assert_problem(self._check(), 'may only grow')

    def test_a_filled_outcome_is_fixed(self):
        use = {'role': 'poses_question', 'place': 'p', 'value': None}
        self.base = self.commit(
            {_RECORDS: _records(_source({
                **use, 'answered': 'part'
            }))})
        for changed in ({**use, 'answered': 'full'}, use):
            self.commit({_RECORDS: _records(_source(changed))})
            self._assert_problem(self._check(), 'may only grow')

    def test_a_frozen_unit_is_protected_too(self):
        self.base = self.commit({
            'sealed.lock': _seal(),
            'FROZEN': f'{_CLAIM_JSON}\ndomains/*/domain.json\n'
        })
        self.commit({
            _RECORDS: _records(fake_repo.source(venue=None)),
            _MODEL_RECORDS: _model_records(venue=None)
        })
        self.assertEqual(self._check().problems, [])
        self.assertEqual(self._gate(), [])
        self.assertEqual(len(self._check(strict=True).problems), 2)

    def test_a_draft_result_needs_its_review(self):
        self.base = self.commit({'sealed.lock': _seal('toy')})
        self.commit({_RECORDS: _records()})
        self.assertEqual(self._check(strict=True).problems, [])
        self.assertTrue(
            any('must be changed in a later commit' in problem
                for problem in self._gate()))


class ProtectedTitleTest(_ProtectedTestCase):
    """Titles of results that were sealed or frozen before."""

    def test_outcomes_and_a_title_may_be_filled_in_together(self):
        use = {'role': 'lower_bound', 'place': 'p', 'value': '1'}
        self.base = self.commit({_RECORDS: _records(_source(use))})
        self.commit({
            _RECORDS: _records(_source({
                **use, 'improved_to': '> 2'
            })),
            _RECORD: _titled('A title')
        })
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertEqual(len(report.notes), 2, report.notes)
        self.assertEqual(self._gate(), [])
        self.assertEqual(len(self._check(strict=True).problems), 2)

    def test_a_title_alone_may_be_filled_in(self):
        for before in ((), (None,)):
            with self.subTest(before=before):
                self.base = self.commit({_RECORD: _titled(*before)})
                self.commit({_RECORD: _titled('A title')})
                report = self._check()
                self.assertEqual(report.problems, [])
                self.assertIn('its title is added', report.notes[0])
                self.assertEqual(self._gate(), [])

    def test_only_a_maintainer_may_fill_in_a_title(self):
        self.commit({_RECORD: _titled('A title')})
        report = self._check(strict=True)
        self.assertEqual(len(report.problems), 1, report.problems)
        self._assert_problem(report, 'only a maintainer')

    def test_a_filled_title_is_fixed(self):
        self.base = self.commit({_RECORD: _titled('A title')})
        for text in (_titled('Another'), _titled(), _titled(None)):
            self.commit({_RECORD: text})
            report = self._check()
            self.assertEqual(len(report.problems), 1, report.problems)
            self._assert_problem(report, 'not changed or removed')
            self.assertTrue(
                any('must be changed in a later commit' in problem
                    for problem in self._gate()))

    def test_a_title_excuses_no_other_change(self):
        for status, files in (('evidence', {}), ('candidate', {
                f'{_RESULT}/claim.md': 'Changed.\n'
        })):
            record = json.loads(fake_repo.result_record(None, status=status))
            with self.subTest(status=status):
                self.commit({
                    _RECORD: json.dumps({
                        **record, 'title': 'A title'
                    }),
                    **files
                })
                self.assertTrue(
                    any('must be changed in a later commit' in problem
                        for problem in self._gate()))
                self.git('reset', '-q', '--hard', self.base)

    def test_a_title_may_come_with_other_changes_and_their_review(self):
        self.base = self.commit({
            'sealed.lock': _seal(),
            'FROZEN': f'{_CLAIM_JSON}\n'
        })
        self.commit({
            _RECORD: _titled('A title'),
            f'{_RESULT}/claim.md': 'Changed.\n'
        })
        self.commit({f'{_RESULT}/review.md': f'Again.\n{_REVIEW}'})
        self.assertEqual(self._gate(), [])

    def test_a_title_beside_records_excuses_no_other_field(self):
        record = json.loads(fake_repo.result_record(None, status='evidence'))
        self.commit({
            _RECORDS: _records(),
            _RECORD: json.dumps({
                **record, 'title': 'A title'
            })
        })
        self.assertTrue(
            any('may change nothing else' in problem and _RECORD in problem
                for problem in self._gate()))

    def test_the_title_of_a_draft_is_reviewed(self):
        self.base = self.commit({'sealed.lock': _seal('toy')})
        self.commit({_RECORD: _titled('A title')})
        self.assertEqual(self._check(strict=True).problems, [])
        self.assertTrue(
            any('must be changed in a later commit' in problem
                for problem in self._gate()))


class ReviewCommitTest(_TestCase):
    """The review commit of a round may append unread sources."""

    def setUp(self):
        super().setUp()
        self.commit(_result(**{_RECORDS: _records()}))

    def _review(self, *records):
        self.commit({
            f'{_RESULT}/review.md':
                _REVIEW,
            f'{_RESULT}/result.json':
                fake_repo.result_record('APPROVE',
                                        review_run='x',
                                        grade='KNOWN'),
            _RECORDS:
                _records(*records)
        })
        return [
            problem for problem in review_gate.check(self.root, self.base,
                                                     'HEAD', True).problems
            if 'namespace' not in problem and 'not a JSON' not in problem
        ]

    def test_appending_unread_sources_passes(self):
        self.assertEqual(
            self._review(fake_repo.source(),
                         fake_repo.source(title='New', read='none')), [])

    def test_other_changes_fail(self):
        for records in ((fake_repo.source(), fake_repo.source(title='New')),
                        (fake_repo.source(read='none'),),
                        (fake_repo.source(title='New',
                                          read='none'), fake_repo.source())):
            with self.subTest(records=records):
                found = self._review(*records)
                self.assertTrue(
                    any('may change only' in problem and _RECORDS in problem
                        for problem in found), found)
                self.git('reset', '-q', '--hard', 'HEAD^')


class MainTest(_TestCase):
    """The command line."""

    def _main(self, branch, author, *extra):
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=frozenset({'owner'})):
            code = source_records.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', branch, '--author', author, *extra
            ])
        return code, output.getvalue()

    def test_reports_and_exit_codes(self):
        self.base = self.commit(_result(**{'sealed.lock': _seal('toy')}))
        self.commit({_MODEL_RECORDS: _model_records()})
        summary = self.root / 'summary.md'
        for branch, author, code in (('fix', 'owner', 0), ('agent/x', 'owner',
                                                           1), ('fix',
                                                                'outsider', 1)):
            found, text = self._main(branch, author, '--summary', str(summary))
            self.assertEqual(found, code, text)
            self.assertIn(f'author "{author}"', text)
            self.assertEqual('FAIL' in text, bool(code))
        self.assertEqual(summary.read_text().count('## Source records'), 3)

    def test_unknown_revision_is_an_error(self):
        self.base = 'nowhere'
        self.assertEqual(self._main('fix', 'owner')[0], 2)


if __name__ == '__main__':
    unittest.main()
