"""Tests for ci.gate.run_records."""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.records import run_files
from loopgt.records import unit_runs
from ci.gate import maintainers
from ci.gate import run_records
from tests import fake_repo
from tests import git_fixture
from tests.ci import lock_fixture
from tests.records import unit_runs_test

_CLAIM = 'better_bound'
_RESULT = f'results/{_CLAIM}'
_RUNS = f'{_RESULT}/runs.json'
_MODEL_RUNS = 'domains/toy/runs.json'
_CLAIM_JSON = f'domains/toy/claims/{_CLAIM}.json'
_MANIFEST = json.dumps({
    'name': 'toy',
    'title': 'Toy',
    'lean_module': 'LoopGT.Domains.Toy',
    'result_classes': ['bound'],
    'targets': [],
})
_RESEARCH = unit_runs_test.RESEARCH
_REVIEW = unit_runs_test.REVIEW
_SEALED = json.dumps({
    'attestations': {},
    'schema': 2,
    'units': {
        f'toy:{_CLAIM}': {
            'kind': 'claim',
            'files': {
                _CLAIM_JSON: lock_fixture.digest('{}')
            },
            'imports': {},
        }
    }
})


def _entry(run_id=_RESEARCH, **fields):
    return unit_runs_test.entry(run_id, **fields)


def _runs(*entries):
    return unit_runs.dump(list(entries))


def _published(unit_dir, *run_ids):
    """The published run.json of each run, as a pipeline writes it."""
    return {
        run_files.path(unit_dir, run_id, run_files.RECORD_NAME):
            json.dumps({
                **{
                    key: None for key in run_files.PUBLISHED_KEYS
                }, 'run_id': run_id
            }) for run_id in run_ids
    }


def _record(research=_RESEARCH, review=_REVIEW):
    record = json.loads(fake_repo.result_record('APPROVE', research, review))
    return json.dumps(record)


class _TestCase(git_fixture.GitTestCase):
    """A pull request on a base with one model and one result."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({
            'domains/toy/domain.json': _MANIFEST,
            _CLAIM_JSON: '{}',
            f'{_RESULT}/result.json': _record(),
            f'{_RESULT}/review.md': 'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n',
            'docs/x.md': 'Text.\n',
        })

    def _check(self, strict=False):
        return run_records.check(self.root, self.base, 'HEAD', strict)

    def _assert_problem(self, report, text):
        self.assertTrue(any(text in problem for problem in report.problems),
                        report.problems)


class EveryAuthorTest(_TestCase):
    """Rules 1 to 5, for every author."""

    def test_a_pull_request_without_records_passes(self):
        self.commit({'docs/x.md': 'More.\n'})
        report = self._check()
        self.assertEqual(report.problems, [])
        self.assertEqual(report.notes,
                         ['This pull request changes no record of runs.'])

    def test_complete_entries_for_the_named_runs_pass(self):
        self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            **_published(_RESULT, _RESEARCH, _REVIEW)
        })
        self.assertEqual(self._check(strict=False).problems, [])

    def test_runs_named_in_result_json_need_entries(self):
        self.commit({_RUNS: _runs(_entry())})
        self._assert_problem(self._check(), f'has no entry for {_REVIEW}')
        self.git('reset', '-q', '--hard', self.base)
        self.commit({f'{_RESULT}/claim.md': 'The claim.\n'})
        self._assert_problem(self._check(), f'{_RUNS} is missing')

    def test_new_entry_needs_backend_version_model_and_effort(self):
        self.commit({
            _RUNS:
                _runs(_entry(backend_version=None),
                      _entry(_REVIEW, model=None, model_source=None))
        })
        report = self._check()
        self._assert_problem(report, f'{_RESEARCH} has no backend_version')
        self._assert_problem(report, f'{_REVIEW} has no model')

    def test_entries_are_only_added(self):
        self.base = self.commit({_RUNS: _runs(_entry(), _entry(_REVIEW))})
        self.commit({_RUNS: _runs(_entry(effort='low'), _entry(_REVIEW))})
        self._assert_problem(self._check(), f'the entry of {_RESEARCH} changed')
        self.commit({_RUNS: _runs(_entry(_REVIEW))})
        self._assert_problem(self._check(), 'an entry was removed')
        self.commit({_RUNS: None})
        self._assert_problem(self._check(),
                             f'{_RUNS} is removed, but the result')

    def test_malformed_record(self):
        self.commit({_MODEL_RUNS: '{"runs": [{"run_id": "x"}]}'})
        self._assert_problem(self._check(), f'{_MODEL_RUNS}: x: its keys')
        self.commit({_MODEL_RUNS: 'not json'})
        self._assert_problem(self._check(), f'{_MODEL_RUNS}: not JSON')


class SealedUnitTest(_TestCase):
    """A maintainer may add what was never recorded to a sealed unit."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({'sealed.lock': _SEALED})
        self.old = _entry(backend_version=None,
                          effort=None,
                          user_config_not_kept_out=None,
                          tokens=None,
                          model=None,
                          model_source=None)

    def test_maintainer_backfill_may_leave_out_what_was_not_recorded(self):
        stated = _entry(_REVIEW,
                        backend_version=None,
                        effort=None,
                        model_source='stated')
        self.commit({_RUNS: _runs(self.old, stated)})
        report = self._check(strict=False)
        self.assertEqual(report.problems, [])
        self.assertIn(
            f'{_RUNS}: {_RESEARCH} was not recorded with: backend_version, '
            'model, effort', report.notes)

    def test_strict_rules_need_complete_recorded_entries(self):
        self.commit(
            {_RUNS: _runs(self.old, _entry(_REVIEW, model_source='stated'))})
        report = self._check(strict=True)
        self._assert_problem(report, f'{_RESEARCH} has no backend_version')
        self._assert_problem(report, f'{_REVIEW}: only a maintainer states')

    def test_only_a_maintainer_fills_in_a_missing_model(self):
        self.base = self.commit({_RUNS: _runs(self.old, _entry(_REVIEW))})
        filled = dict(self.old, model='claude-fable-5-2', model_source='stated')
        self.commit({_RUNS: _runs(filled, _entry(_REVIEW))})
        self.assertEqual(self._check(strict=False).problems, [])
        self._assert_problem(self._check(strict=True),
                             f'the entry of {_RESEARCH} changed')
        recorded = dict(filled, model_source='recorded')
        self.commit({_RUNS: _runs(recorded, _entry(_REVIEW))})
        self._assert_problem(self._check(strict=False),
                             f'the entry of {_RESEARCH} changed')


class StrictTest(_TestCase):
    """Rule 6: under the strict rules only the pipeline writes a record."""

    def test_pipelines_record_or_request_a_model_but_never_state_one(self):
        self.commit({f'{_RESULT}/claim.md': 'The claim.\n'})
        self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW, model_source='requested')),
            f'{_RESULT}/review.md': 'Again.\nVERDICT: APPROVE\n',
            **_published(_RESULT, _RESEARCH, _REVIEW)
        })
        self.assertEqual(self._check(strict=True).problems, [])

    def test_result_record_belongs_in_the_review_commit(self):
        self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            f'{_RESULT}/claim.md': 'The claim.\n'
        })
        self.commit({f'{_RESULT}/review.md': 'Again.\nVERDICT: APPROVE\n'})
        self._assert_problem(self._check(strict=True), 'which is no review '
                             'commit')
        self.git('reset', '-q', '--hard', self.base)
        self.commit({f'{_RESULT}/claim.md': 'The claim.\n'})
        self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            f'{_RESULT}/review.md': 'Again.\nVERDICT: APPROVE\n',
            **_published(_RESULT, _RESEARCH, _REVIEW)
        })
        self.assertEqual(self._check(strict=True).problems, [])

    def test_model_record_belongs_in_the_last_commit_alone(self):
        self.commit({'domains/toy/frontier.md': 'Questions.\n'})
        self.commit({
            _MODEL_RUNS: _runs(_entry()),
            **_published('domains/toy', _RESEARCH)
        })
        self.assertEqual(self._check(strict=True).problems, [])
        self.commit({'domains/toy/frontier.md': 'More questions.\n'})
        self._assert_problem(self._check(strict=True),
                             'in the last commit of the pull request')
        self.git('reset', '-q', '--hard', self.base)
        self.commit({
            'domains/toy/frontier.md': 'Questions.\n',
            _MODEL_RUNS: _runs(_entry()),
            **_published('domains/toy', _RESEARCH)
        })
        self._assert_problem(self._check(strict=True), 'changes nothing else')
        self.assertEqual(self._check(strict=False).problems, [])

    def test_published_files_belong_with_their_record(self):
        # In the research commit, the Researcher's, they are refused.
        self.commit({
            f'{_RESULT}/claim.md': 'The claim.\n',
            **_published(_RESULT, _RESEARCH)
        })
        self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            f'{_RESULT}/review.md': 'Again.\nVERDICT: APPROVE\n',
            **_published(_RESULT, _REVIEW)
        })
        self._assert_problem(self._check(strict=True), 'which is no review '
                             'commit')

    def test_no_agent_writes_the_record_of_a_paper(self):
        self.commit({'domains/toy/paper_runs/toy-1202-1000.json': '{}'})
        self._assert_problem(self._check(strict=True),
                             'only auto-paper writes the record of a paper')


class PublishedTest(_TestCase):
    """Rules 6 to 8: the published files of runs and the records of
    papers."""

    def test_an_entry_needs_its_published_record(self):
        self.commit({_RUNS: _runs(_entry(), _entry(_REVIEW))})
        report = self._check()
        self._assert_problem(report,
                             f'{_RESULT}/runs/{_RESEARCH}/run.json is missing')
        self._assert_problem(report,
                             f'{_RESULT}/runs/{_REVIEW}/run.json is missing')

    def test_published_files_have_their_form(self):
        run = f'{_RESULT}/runs/{_RESEARCH}'
        base = {
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            **_published(_RESULT, _RESEARCH, _REVIEW)
        }
        for files, words in (
            ({
                f'{run}/notes.md': 'x'
            }, 'a run publishes only run.json, prompt.md, output.txt'),
            ({
                f'{_RESULT}/runs/scratch.txt': 'x'
            }, 'holds a directory per run'),
            ({
                f'{run}/prompt.md': 'See /Users/someone/x.\n'
            }, 'names a home directory'),
            ({
                f'{run}/output.txt': 'token ghs_' + 'a' * 36 + '\n'
            }, 'looks like a credential'),
            ({
                f'{run}/prompt.md': 'x' * (run_files.MAX_BYTES + 1)
            }, 'bytes; at most'),
            ({
                f'{run}/run.json':
                    json.dumps({
                        'run_id': _RESEARCH,
                        'endpoint': 'h'
                    })
            }, 'keys that a run does not publish: endpoint'),
            ({
                f'{_RESULT}/runs/20261127T100000Z-prover-fake-0001/'
                'prompt.md':
                    'x'
            }, 'has no entry for 20261127T100000Z-prover-fake-0001'),
        ):
            with self.subTest(words=words):
                self.git('reset', '-q', '--hard', self.base)
                self.commit({**base, **files})
                self._assert_problem(self._check(), words)

    def test_what_a_review_run_saw_has_its_form(self):
        run = f'{_RESULT}/runs/{_REVIEW}/run.json'
        digest = lock_fixture.digest('x')
        seen = {
            'reviewed_unit': f'toy:{_CLAIM}',
            'review_kind': 'content',
            'reviewed_files': {
                _CLAIM_JSON: digest,
                'gone.lean': None
            },
            'reviewed_imports': {
                'lean/Setup.lean': digest
            },
            'review_sha256': digest,
        }

        def published(**fields) -> dict[str, str]:
            return {
                run:
                    json.dumps({
                        **{
                            key: None for key in run_files.PUBLISHED_KEYS
                        }, 'run_id': _REVIEW,
                        **seen,
                        **fields
                    })
            }

        base = {
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            **_published(_RESULT, _RESEARCH)
        }
        for fields, words in (
            ({}, ''),
                # A run made before the launcher recorded them.
            ({
                'review_kind': None,
                'reviewed_imports': None,
                'review_sha256': None
            }, ''),
            ({
                'review_kind': 'everything'
            }, 'its review_kind is \'everything\', not one of content, '
             'calibration'),
            ({
                'reviewed_unit': None
            }, 'it has a review_kind and names no unit that it reviewed'),
            ({
                'reviewed_files': {
                    _CLAIM_JSON: 'aa'
                }
            }, 'its reviewed_files are not an object of path -> sha256 or '
             'null'),
            ({
                'reviewed_imports': {
                    'lean/Setup.lean': None
                }
            }, 'its reviewed_imports are not an object of path -> sha256'),
            ({
                'review_sha256': 'aa'
            }, 'its review_sha256 is not a sha256 digest'),
        ):
            with self.subTest(fields=fields):
                self.git('reset', '-q', '--hard', self.base)
                self.commit({**base, **published(**fields)})
                problems = self._check().problems
                if words:
                    self.assertEqual(problems, [f'{run}: {words}'])
                else:
                    self.assertEqual(problems, [])

    def test_published_files_only_grow(self):
        prompt = f'{_RESULT}/runs/{_RESEARCH}/prompt.md'
        self.base = self.commit({
            _RUNS: _runs(_entry(), _entry(_REVIEW)),
            **_published(_RESULT, _RESEARCH, _REVIEW), prompt: 'Asked.\n'
        })
        self.commit({f'{_RESULT}/runs/{_RESEARCH}/prompt.md': 'Changed.\n'})
        self._assert_problem(self._check(), 'never changes')
        self.git('reset', '-q', '--hard', self.base)
        self.git('rm', '-q', f'{_RESULT}/runs/{_RESEARCH}/prompt.md')
        self.git('commit', '-q', '-m', 'Remove.')
        self._assert_problem(self._check(), 'is removed')

    def test_the_record_of_a_paper_has_its_form(self):
        self.commit({'domains/toy/paper_runs/toy-1202-1000.json': '{}'})
        self._assert_problem(self._check(), 'must be an object with exactly')


class MainTest(_TestCase):
    """The command line."""

    def test_report_and_exit_code(self):
        self.commit({_RUNS: _runs(_entry())})
        printed = io.StringIO()
        with mock.patch.object(maintainers,
                               'load',
                               return_value=frozenset({'owner'})):
            with contextlib.redirect_stdout(printed):
                code = run_records.main([
                    '--root',
                    str(self.root), '--base', self.base, '--head', 'HEAD',
                    '--author', 'owner'
                ])
        self.assertEqual(code, 1)
        self.assertIn('under the owner\'s rules', printed.getvalue())
        self.assertIn(f'FAIL: {_RUNS} has no entry for {_REVIEW}',
                      printed.getvalue())


if __name__ == '__main__':
    unittest.main()
