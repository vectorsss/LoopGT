"""Tests for loopgt.records.unit_runs."""

import contextlib
import copy
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from loopgt import cli
from loopgt.pipelines import interruption
from loopgt.records import unit_runs

RESEARCH = '20261127T100000Z-researcher-claude-code-1a2b'
EXPLORER = '20261127T101000Z-explorer-claude-code-3c4d'
PROVER = '20261127T102000Z-prover-codex-5e6f'
REVIEW = '20261127T110000Z-reviewer-codex-7a8b'
INTERRUPTED = '20261127T090000Z-researcher-claude-code-9c0d'
COMMIT = 'a' * 40


def run_record(run_id: str, **fields) -> dict:
    """A run's record as runner writes it, with what its agent reported."""
    _, role, rest = run_id.split('-', 2)
    record = {
        'run_id': run_id,
        'status': 'completed',
        'role': role,
        'backend': rest.rsplit('-', 1)[0],
        'model': None,
        'protocol': None,
        'endpoint': 'api.example.com',
        'headless': True,
        'permission': 'auto',
        'base_commit': COMMIT,
        'started': '2026-11-27T10:00:00+00:00',
        'finished': '2026-11-27T10:30:00+00:00',
        'exit_code': 0,
        'identity': 'example-bot[bot]',
        'parent_run': None,
        'effort': 'high',
        'user_config_loaded': ['environment'],
        'reported_model': 'claude-fable-5-2',
        'backend_version': '2.1.332',
        'token_usage': {
            'input_tokens': 5,
            'output_tokens': 6
        },
    }
    record.update(fields)
    return record


def entry(run_id: str = RESEARCH, **fields) -> dict:
    """A well-formed entry."""
    found = unit_runs.entry(run_record(run_id), 1)
    found.update(fields)
    return found


class _TestCase(unittest.TestCase):

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'results' / 'claim').mkdir(parents=True)

    def save(self, record: dict) -> None:
        """Keeps a run's record in runs/, as the runner does."""
        directory = self.root / 'runs' / record['run_id']
        directory.mkdir(parents=True)
        (directory / 'run.json').write_text(json.dumps(record))


class EntryTest(_TestCase):
    """An entry is built from a run's record, and holds nothing else."""

    def test_entry_takes_what_the_agent_reported(self):
        found = unit_runs.entry(run_record(RESEARCH), 2)
        self.assertEqual(list(found), list(unit_runs.KEYS))
        self.assertEqual(found['round'], 2)
        self.assertEqual((found['model'], found['model_source'],
                          found['backend_version'], found['effort']),
                         ('claude-fable-5-2', 'recorded', '2.1.332', 'high'))
        self.assertEqual(found['user_config_not_kept_out'], ['environment'])
        self.assertEqual(found['tokens'], {
            'input_tokens': 5,
            'output_tokens': 6
        })
        self.assertEqual(found['outcome'], 'completed')
        # No endpoint, identity or permission level.
        self.assertNotIn('api.example.com', json.dumps(found))
        self.assertNotIn('example-bot', json.dumps(found))
        self.assertEqual(unit_runs.problems([found]), [])

    def test_requested_model_stands_in_and_nothing_is_guessed(self):
        requested = unit_runs.entry(
            run_record(RESEARCH, reported_model=None, model='m1'), None)
        self.assertEqual((requested['model'], requested['model_source']),
                         ('m1', 'requested'))
        self.assertEqual(unit_runs.problems([requested]), [])
        # What the agent reported wins over what the run asked for.
        reported = unit_runs.entry(run_record(RESEARCH, model='m1'), None)
        self.assertEqual((reported['model'], reported['model_source']),
                         ('claude-fable-5-2', 'recorded'))
        old = unit_runs.entry(
            run_record(RESEARCH,
                       reported_model=None,
                       backend_version=None,
                       effort=None,
                       user_config_loaded=None,
                       token_usage=None), None)
        self.assertEqual([key for key in unit_runs.KEYS if old[key] is None], [
            'round', 'backend_version', 'model', 'model_source', 'effort',
            'user_config_not_kept_out', 'tokens'
        ])
        self.assertEqual(unit_runs.missing(old),
                         ['backend_version', 'model', 'effort'])
        self.assertEqual(unit_runs.problems([old]), [])
        nothing = unit_runs.entry(run_record(RESEARCH, user_config_loaded=[]),
                                  1)
        self.assertEqual(nothing['user_config_not_kept_out'], [])
        self.assertEqual(unit_runs.problems([nothing]), [])


class FormTest(unittest.TestCase):
    """Only the keys and shapes of the module docstring pass."""

    def _assert_problem(self, found, text):
        problems = unit_runs.problems([found])
        self.assertTrue(any(text in problem for problem in problems), problems)

    def test_no_other_key(self):
        self._assert_problem(entry(endpoint='api.example.com'),
                             'not allowed: [\'endpoint\']')
        partial = entry()
        del partial['tokens']
        self._assert_problem(partial, 'missing: [\'tokens\']')

    def test_no_path_prompt_or_output_fits_a_field(self):
        for key, value in (('model', '/Users/someone/model'),
                           ('model', 'a/b/c'), ('backend_version', 'v1 beta'),
                           ('effort', 'Read the prompt'), ('base_commit',
                                                           'HEAD'),
                           ('started', 'yesterday'), ('outcome', 'running'),
                           ('round', 0), ('round', True), ('tokens', {
                               'Input Tokens': 1
                           }), ('tokens', {
                               'input_tokens': -1
                           }), ('user_config_not_kept_out',
                                ['dreams']), ('model_source', 'guessed')):
            with self.subTest(key=key, value=value):
                self._assert_problem(entry(**{key: value}), key)

    def test_role_and_backend_match_the_run_id(self):
        self._assert_problem(entry(role='reviewer'), '"run_id"')
        found = entry()
        found['run_id'] = 'run-1'
        self._assert_problem(found, 'not the id of a run')

    def test_model_source_agrees_with_the_model(self):
        self._assert_problem(entry(model_source=None), 'model_source')
        self._assert_problem(entry(model=None), 'model_source')
        for source in unit_runs.MODEL_SOURCES:
            self.assertEqual(unit_runs.problems([entry(model_source=source)]),
                             [])
        self._assert_problem(entry(user_config_kept_out=False),
                             'not allowed: [\'user_config_kept_out\']')

    def test_a_run_appears_once(self):
        self.assertIn(f'{RESEARCH}: appears more than once',
                      unit_runs.problems([entry(), entry()]))

    def test_parse_wants_an_object_with_a_list(self):
        for text in ('[]', '{"runs": {}}', '{"runs": [], "x": 1}', 'nope',
                     '{"runs": [1]}'):
            with self.subTest(text=text):
                with self.assertRaises(unit_runs.RunsError):
                    unit_runs.parse(text)
        self.assertEqual(unit_runs.parse(unit_runs.dump([entry()])), [entry()])


class RecordRunsTest(_TestCase):
    """The pipelines add the runs of a unit to its record."""

    def test_records_each_run_once_and_skips_unknown_ones(self):
        self.save(run_record(RESEARCH))
        self.save(run_record(REVIEW, reported_model='gpt-6.2-sol'))
        self.assertEqual(
            unit_runs.record_runs(self.root, 'results/claim',
                                  [(RESEARCH, 1), ('missing-run', 1)]),
            [RESEARCH])
        self.assertEqual(
            unit_runs.record_runs(self.root, 'results/claim', [(RESEARCH, 2),
                                                               (REVIEW, 2)]),
            [REVIEW])
        entries = unit_runs.load(self.root / 'results/claim/runs.json')
        self.assertEqual([(item['run_id'], item['round']) for item in entries],
                         [(RESEARCH, 1), (REVIEW, 2)])
        # Each added run has its published record (run_files).
        self.assertEqual(
            sorted(
                p.name for p in (self.root / 'results/claim/runs').iterdir()),
            [RESEARCH, REVIEW])
        self.assertEqual(unit_runs.committed_paths('results/claim'),
                         ['results/claim/runs.json', 'results/claim/runs'])
        self.assertEqual(unit_runs.record_problems(self.root), [])
        self.assertEqual(unit_runs.record_runs(self.root, 'results/claim', []),
                         [])

    def test_research_runs_hold_resumed_and_nested_runs(self):
        self.save(run_record(INTERRUPTED))
        self.save(run_record(RESEARCH))
        self.save(run_record(EXPLORER, parent_run=RESEARCH))
        self.save(run_record(PROVER, parent_run=EXPLORER))
        # A child whose agent never started contributed nothing.
        self.save(
            run_record('20261127T103000Z-prover-codex-0000',
                       parent_run=RESEARCH,
                       reported_model=None,
                       backend_version=None))
        self.save(run_record(REVIEW))
        interruption.save_resumption(
            self.root, RESEARCH,
            interruption.Interruption(runs=(INTERRUPTED,),
                                      status='failed',
                                      exit_code=1,
                                      branch='agent/x',
                                      head=COMMIT,
                                      changes=(),
                                      checkpoints=(),
                                      task='t'))
        self.assertEqual(unit_runs.research_runs(self.root, RESEARCH),
                         [INTERRUPTED, RESEARCH, EXPLORER, PROVER])
        self.assertEqual(unit_runs.with_descendants(self.root, [REVIEW]),
                         [REVIEW])


class RecordProblemsTest(_TestCase):
    """status checks every record in the tree."""

    def test_named_runs_need_an_entry_and_the_form_is_checked(self):
        directory = self.root / 'results' / 'claim'
        (directory / 'result.json').write_text(
            json.dumps({
                'research_run': RESEARCH,
                'review_run': REVIEW
            }))
        (directory / 'runs.json').write_text(unit_runs.dump([entry()]))
        self.assertEqual(unit_runs.record_problems(self.root), [
            f'results/claim/runs.json: no entry for {REVIEW}, which '
            'result.json names'
        ])
        broken = copy.deepcopy(entry(REVIEW, role='reviewer', backend='codex'))
        broken['outcome'] = 'maybe'
        (directory / 'runs.json').write_text(unit_runs.dump([entry(), broken]))
        found = unit_runs.record_problems(self.root)
        self.assertEqual(len(found), 1)
        self.assertIn('"outcome"', found[0])
        (self.root / 'domains' / 'toy').mkdir(parents=True)
        (self.root / 'domains' / 'toy' / 'runs.json').write_text('[]')
        self.assertIn('domains/toy/runs.json: must be an object',
                      unit_runs.record_problems(self.root)[0])


class RecordByHandTest(_TestCase):
    """record-runs: the operator records runs that no pipeline recorded."""

    def setUp(self):
        super().setUp()
        (self.root / 'results' / 'claim' / 'result.json').write_text(
            json.dumps({
                'domain': 'toy',
                'research_run': RESEARCH,
                'review_run': REVIEW
            }))
        (self.root / 'domains' / 'toy').mkdir(parents=True)
        self.save(run_record(RESEARCH))
        self.save(run_record(EXPLORER, parent_run=RESEARCH))
        self.save(
            run_record(REVIEW,
                       reported_model=None,
                       backend_version=None,
                       model=None))

    def _record(self, unit, *runs, round_number=None, environ=None):
        return unit_runs.record_by_hand(self.root, unit, runs, round_number,
                                        environ or {})

    def test_runs_and_the_runs_they_started_get_their_round(self):
        written = self._record('toy:claim', RESEARCH, round_number=2)
        self.assertEqual(written.file, 'results/claim/runs.json')
        self.assertEqual(written.added, (RESEARCH, EXPLORER))
        self.assertEqual(written.incomplete, {})
        self.assertEqual(written.unnamed, (REVIEW,))
        entries = unit_runs.load(self.root / written.file)
        self.assertEqual([(item['run_id'], item['round']) for item in entries],
                         [(RESEARCH, 2), (EXPLORER, 2)])
        # An interactive run with the agent's default model has none on
        # record, and the command says so.
        written = self._record('toy:claim', REVIEW, RESEARCH, round_number=2)
        self.assertEqual(written.added, (REVIEW,))
        self.assertEqual(written.incomplete,
                         {REVIEW: ('backend_version', 'model')})
        self.assertEqual(written.unnamed, ())
        model = self._record('toy', RESEARCH)
        self.assertEqual(model.file, 'domains/toy/runs.json')

    def test_what_it_refuses(self):
        self.save(run_record(PROVER, status='voided'))
        self.save(run_record(INTERRUPTED, status='running'))
        for unit, runs, options, message in (
            ('toy:claim', [RESEARCH], {
                'environ': {
                    'LOOPGT_RUN_DIR': 'runs/x'
                }
            }, 'only the operator'),
            ('toy:claim', [PROVER], {}, 'was voided'),
            ('toy:claim', [INTERRUPTED], {}, 'once it has ended'),
            ('toy:claim', ['20261127T000000Z-prover-codex-ffff'], {},
             'no record'),
            ('toy:other', [RESEARCH], {}, 'results/other does not exist'),
            ('other:claim', [RESEARCH], {}, 'does not name the domain other'),
            ('nope', [RESEARCH], {}, 'domains/nope does not exist'),
            ('Toy', [RESEARCH], {}, 'not a unit name'),
            ('toy:claim', [], {}, 'at least one run'),
            ('toy:claim', [RESEARCH], {
                'round_number': 0
            }, 'from 1 to'),
        ):
            with self.subTest(unit=unit, runs=runs, message=message):
                with self.assertRaisesRegex(unit_runs.RunsError, message):
                    self._record(unit, *runs, **options)
        self.assertFalse((self.root / 'results/claim/runs.json').exists())

    def test_command_line(self):
        printed = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(self.root)}):
            # The suite may itself run inside an agent's run.
            os.environ.pop('LOOPGT_RUN_DIR', None)
            with contextlib.redirect_stdout(printed):
                code = cli.main([
                    'record-runs', 'toy:claim', RESEARCH, REVIEW, '--round', '1'
                ])
        self.assertEqual(code, 0)
        shown = printed.getvalue()
        self.assertIn(
            f'added 3 run(s) to results/claim/runs.json: {RESEARCH}, '
            f'{EXPLORER}, {REVIEW}', shown)
        self.assertIn(
            f'note: {REVIEW} was not recorded with backend_version, '
            'model', shown)
        self.assertIn('git commit --amend --no-edit', shown)


if __name__ == '__main__':
    unittest.main()
