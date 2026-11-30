"""Tests for ci.lean.audit_gate."""

import contextlib
import io
import json
import pathlib
import tempfile
import unittest

from ci.lean import audit_gate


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

    def _run(self, head: str, base: str | None = None) -> int:
        (self.head / 'toy.json').write_text(head)
        argv = ['--head-dir', str(self.head)]
        if base is not None:
            (self.base / 'toy.json').write_text(base)
            argv += ['--base-dir', str(self.base)]
        with contextlib.redirect_stdout(io.StringIO()):
            return audit_gate.main(argv)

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

    def test_compare_names_the_target(self):
        problems = audit_gate.compare({'toy': {
            'T.a': 'sorry'
        }}, {'toy': {
            'T.a': 'proved'
        }})
        self.assertEqual(problems, ['toy: T.a: proved on the base, now sorry'])


if __name__ == '__main__':
    unittest.main()
