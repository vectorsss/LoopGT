"""Tests for ci.lean.audit_gate."""

import contextlib
import io
import json
import pathlib
import tempfile
import unittest

from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import ledger
from ci.lean import audit_gate
from tests import fake_repo
from tests import git_fixture
from tests.ci import lock_fixture


def _report(**statuses: str) -> str:
    return json.dumps({
        'domain':
            'toy',
        'review_levels': {},
        'targets': [{
            'theorem': f'LoopGT.Toy.{name}',
            'status': status
        } for name, status in statuses.items()],
    })


class AuditGateTest(unittest.TestCase):
    """Comparing audit reports of a revision and its base."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.head = pathlib.Path(temp_dir.name) / 'head'
        self.base = pathlib.Path(temp_dir.name) / 'base'
        self.head.mkdir()
        self.base.mkdir()
        self.output = ''

    def _run(self, head: str, base: str | None = None) -> int:
        (self.head / 'toy.json').write_text(head)
        argv = ['--head-dir', str(self.head)]
        if base is not None:
            (self.base / 'toy.json').write_text(base)
            argv += ['--base-dir', str(self.base)]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = audit_gate.main(argv)
        self.output = output.getvalue()
        return code

    def test_sorry_and_proved_pass(self):
        self.assertEqual(self._run(_report(a='proved', b='sorry')), 0)

    def test_failing_statuses_fail(self):
        for status in sorted(audit_gate.FAILING):
            self.assertEqual(self._run(_report(a=status)), 1, status)

    def test_unknown_status_fails(self):
        self.assertEqual(self._run(_report(a='maybe')), 1)

    def test_aborted_audit_fails(self):
        self.assertEqual(self._run('frozen files changed\nABORT\n'), 1)

    def test_no_output_fails(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(audit_gate.main(['--head-dir', str(self.head)]), 1)

    def test_regression_from_proved_fails(self):
        self.assertEqual(
            self._run(_report(a='sorry'), base=_report(a='proved')), 1)

    def test_removed_proved_target_fails(self):
        self.assertEqual(
            self._run(_report(b='sorry'), base=_report(a='proved', b='sorry')),
            1)

    def test_progress_passes(self):
        self.assertEqual(
            self._run(_report(a='proved', b='proved'),
                      base=_report(a='proved', b='sorry')), 0)

    def test_unreadable_base_only_warns(self):
        self.assertEqual(self._run(_report(a='sorry'), base='garbage'), 0)
        self.assertIn(
            'warning: base revision: toy: the audit produced no report '
            '(JSONDecodeError); see its log; regressions in that domain are '
            'not checked\n', self.output)

    def test_a_theorem_that_two_targets_name_fails(self):
        # A second claim that names the theorem of a sealed one: the status
        # of its own target would stand for the sealed claim's.
        def report(*statuses: str) -> str:
            return json.dumps({
                'targets': [{
                    'theorem': 'LoopGT.Toy.a',
                    'status': status
                } for status in statuses]
            })

        for statuses in (('statement_mismatch', 'proved'), ('proved', 'proved'),
                         ('sorry', 'sorry', 'sorry')):
            with self.subTest(statuses=statuses):
                (self.head / 'toy.json').write_text(report(*statuses))
                found, problems = audit_gate.load(self.head)
                self.assertEqual(found, {'toy': {'LoopGT.Toy.a': statuses[-1]}})
                self.assertEqual(problems, [
                    f'toy: LoopGT.Toy.a: {len(statuses)} targets name this '
                    'theorem, and the status of one would stand for all'
                ])
                self.assertEqual(self._run(report(*statuses)), 1)
        # On the base it is a warning, and the statuses are still compared.
        self.assertEqual(
            self._run(_report(a='proved'), base=report('proved', 'proved')), 0)
        self.assertIn(
            'warning: base revision: toy: LoopGT.Toy.a: 2 targets name this '
            'theorem, and the status of one would stand for all\n', self.output)
        self.assertEqual(
            self._run(_report(a='sorry'), base=report('proved', 'proved')), 1)
        self.assertIn('proved on the base, now sorry', self.output)

    def test_a_checked_name_stands_for_the_theorems_that_end_with_it(self):
        words = 'the result x is verified'
        full = 'LoopGT.Toy.X.better_bound'
        for name in (full, 'better_bound', 'X.better_bound'):
            with self.subTest(name=name):
                checked = {'toy': {name: words}}
                self.assertEqual(
                    audit_gate.compare({'toy': {
                        full: 'proved'
                    }}, {}, {}, checked), [])
                self.assertEqual(
                    audit_gate.compare({'toy': {
                        full: 'sorry'
                    }}, {}, {}, checked),
                    [f'toy: {full}: {words}, but its theorem is sorry'])
        # Every theorem of that name, and only at a dot.
        both = {'toy': {full: 'proved', 'LoopGT.Toy.Y.better_bound': 'sorry'}}
        self.assertEqual(
            audit_gate.compare(both, {}, {}, {'toy': {
                'better_bound': words
            }}), [
                'toy: LoopGT.Toy.Y.better_bound: '
                f'{words}, but its theorem is sorry'
            ])
        self.assertEqual(
            audit_gate.compare(both, {}, {}, {'toy': {
                'ter_bound': words
            }}), [f'toy: ter_bound: {words}, but its theorem is not audited'])

    def test_compare_names_the_target(self):
        problems = audit_gate.compare({'toy': {
            'T.a': 'sorry'
        }}, {'toy': {
            'T.a': 'proved'
        }})
        self.assertEqual(problems, ['toy: T.a: proved on the base, now sorry'])


class FilesTest(git_fixture.GitTestCase):
    """What the gate says of the record and the claim of a touched result."""

    _RECORD = 'results/better/result.json'
    _CLAIM = 'domains/toy/claims/better.json'

    def _checked(self, files: dict[str, str]):
        base = self.commit({'a.txt': 'a\n'}, 'Start.')
        self.commit(files, 'A result.')
        return audit_gate.results_checked(self.root, base, 'HEAD')

    def _record(self, status: str) -> str:
        return json.dumps({
            'domain': 'toy',
            'status': status,
            'lean_theorem': 'LoopGT.Toy.t'
        })

    def test_a_result_without_a_claim_file_is_read(self):
        self.assertEqual(
            self._checked({self._RECORD: self._record('verified')}), ({
                'toy': {
                    'LoopGT.Toy.t': 'the result better is verified'
                }
            }, []))

    def test_every_checked_status_counts(self):
        for status in sorted(ledger.CHECKED_STATUSES):
            with self.subTest(status=status):
                self.assertEqual(
                    self._checked({
                        self._RECORD: self._record(status),
                        self._CLAIM: '{}\n'
                    }), ({
                        'toy': {
                            'LoopGT.Toy.t': f'the result better is {status}'
                        }
                    }, []))
        self.assertEqual(sorted(ledger.CHECKED_STATUSES),
                         ['accepted', 'approved', 'verified'])
        self.assertEqual(
            self._checked({self._RECORD: self._record('rejected')}), ({}, []))

    def test_a_file_that_holds_no_object_is_a_problem(self):
        for text, words in (('not JSON\n',
                             'is not JSON'), ('null\n', 'is not a JSON object'),
                            ('[]\n', 'is not a JSON object')):
            with self.subTest(text=text):
                self.assertEqual(
                    self._checked({
                        self._RECORD: text,
                        self._CLAIM: '{}\n'
                    }), ({}, [f'{self._RECORD} {words}']))
                found, problems = self._checked({
                    self._RECORD: self._record('verified'),
                    self._CLAIM: text
                })
                self.assertEqual(problems, [f'{self._CLAIM} {words}'])
                self.assertEqual(list(found['toy']), ['LoopGT.Toy.t'])

    def test_the_claim_of_a_candidate_is_a_regular_file_too(self):
        base = self.commit({'a.txt': 'a\n'}, 'Start.')
        self.write({
            self._RECORD: self._record('candidate'),
            'domains/toy/notes.json': '{}\n'
        })
        (self.root / self._CLAIM).parent.mkdir(parents=True)
        (self.root / self._CLAIM).symlink_to('../notes.json')
        self.commit({}, 'A claim that is a link.')
        self.assertEqual(
            audit_gate.results_checked(self.root, base, 'HEAD'),
            ({}, [f'{self._CLAIM} is not a regular file (git mode 120000)']))


class RecordTest(lock_fixture.AttestCase):
    """What the records of sealed.lock ask of the audit."""

    def _proved(self, record: dict) -> list[str]:
        return sorted(record['audit']['proved'])

    def _main(self, head: dict[str, str], base: dict[str, str]) -> int:
        """Runs the gate on audit reports of the toy domain."""
        directory = self.root / 'audits'
        for name, statuses in (('head', head), ('base', base)):
            (directory / name).mkdir(parents=True, exist_ok=True)
            (directory / name / 'toy.json').write_text(
                json.dumps({
                    'targets': [{
                        'theorem': theorem,
                        'status': status
                    } for theorem, status in statuses.items()]
                }))
        with contextlib.redirect_stdout(io.StringIO()):
            return audit_gate.main([
                '--head-dir',
                str(directory / 'head'), '--base-dir',
                str(directory / 'base'), '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD'
            ])

    def test_what_an_appended_record_says_is_proved(self):
        key, record = self._attest()
        head = self._commit('Attest')
        theorems = self._proved(record)
        words = f'the record {key} says the audit proved it'
        self.assertEqual(
            audit_gate.records_appended(self.root, self.base, head),
            {'toy': dict.fromkeys(theorems, words)})
        self.assertEqual(self._main(dict.fromkeys(theorems, 'proved'), {}), 0)
        self.assertEqual(
            self._main(
                {
                    **dict.fromkeys(theorems, 'proved'), theorems[0]: 'sorry'
                }, {}), 1)
        self.assertEqual(self._main({theorems[1]: 'proved'}, {}), 1)
        # A record of the base asks nothing more of a later pull request.
        self.base = head
        self.assertEqual(audit_gate.records_appended(self.root, head, head), {})

    def test_a_withdrawn_calibration_may_drop_its_targets(self):
        key, record = self._attest()
        theorems = self._proved(record)
        proved = dict.fromkeys(theorems, 'proved')
        self.base = self._commit('Attest')
        self.assertEqual(audit_gate.retired(self.root, 'HEAD'), {})
        # A target dropped while its record is in force fails.
        self.assertEqual(self._main({theorems[1]: 'proved'}, proved), 1)
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.revoke(self.root, key, 'A target tests the wrong side.')
        listed = self.root / challenges.calibration_json('toy', 'worst_ratio')
        found = json.loads(listed.read_text())
        found['targets'] = [
            target for target in found['targets']
            if target['theorem'] != theorems[0]
        ]
        listed.write_text(json.dumps(found))
        self._commit('Revoke and drop a target')
        self.assertEqual(audit_gate.retired(self.root, 'HEAD'),
                         {'toy': set(theorems)})
        self.assertEqual(self._main({theorems[1]: 'proved'}, proved), 0)
        # Still audited and no longer proved is a failure all the same.
        self.assertEqual(
            self._main({
                theorems[0]: 'sorry',
                theorems[1]: 'proved'
            }, proved), 1)

    def test_a_record_out_of_force_retires_its_theorems(self):
        _, record = self._attest()
        self.base = self._commit('Attest')
        # The owner changes the challenge: the record is about other
        # content now.
        lean = self.root / f'{lock_fixture.LEAN}/Challenges/WorstRatio.lean'
        lean.write_text(lean.read_text() + '-- changed\n')
        found = freeze.read_lock(self.root)
        freeze.write_lock(
            self.root,
            freeze.Lock(
                found.schema, {
                    name: entry
                    for name, entry in found.units.items()
                    if name != lock_fixture.UNIT
                }, found.attestations))
        self._commit('Unseal and change the challenge')
        self.assertEqual(audit_gate.retired(self.root, 'HEAD'),
                         {'toy': set(self._proved(record))})

    def test_a_lock_that_does_not_read_fails(self):
        (self.root / freeze.SEAL_NAME).write_text('{"units": []}\n')
        self._commit('Break the lock')
        self.assertEqual(self._main({}, {}), 1)


if __name__ == '__main__':
    unittest.main()
