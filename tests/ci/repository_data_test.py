"""The repository's own data, read by the code as it is.

The one migration of the seals to schema 2 moved every seal of ``main`` to
its current form, and the core, the gate and the hook read no other: no
schema 1, no seal without its imports, no calibration in a challenge's JSON
file. This test reads the repository itself, its ``sealed.lock`` at ``HEAD``,
its challenges and its results, so that data that this code no longer reads
fails here, not in a pipeline: ``status`` and ``levels`` pass, the gate's
checks of the lock find nothing, the hook reads the lock, and every record
of origin ``migrate`` still counts while the seal that it rests on stands.
"""

import contextlib
import importlib.util
import io
import os
import pathlib
import shutil
import subprocess
import unittest
from unittest import mock

from loopgt import cli
from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from ci.gate import lock_rules
from ci.gate import protected
from ci.gate import seal_checks

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_HOOK = _ROOT / 'agents' / 'claude-code' / 'hooks' / 'guard_frozen.py'


def _has_lock_at_head() -> bool:
    """Whether the repository is a git work tree with ``sealed.lock`` at
    ``HEAD``, as a clone is."""
    if shutil.which('git') is None:
        return False
    completed = subprocess.run(
        ['git', 'rev-parse', '--verify', '-q', f'HEAD:{freeze.SEAL_NAME}'],
        cwd=_ROOT,
        capture_output=True,
        check=False)
    return completed.returncode == 0


@unittest.skipUnless(_has_lock_at_head(), 'no sealed.lock at HEAD')
class RepositoryDataTest(unittest.TestCase):
    """The seals, records, challenges and results of this repository."""

    def setUp(self):
        super().setUp()
        self.lock = lock_rules.lock_at(_ROOT, 'HEAD')

    def _run(self, *argv: str) -> tuple[int, str]:
        """Runs a command on the repository; returns its code and output."""
        printed = io.StringIO()
        with mock.patch.dict(os.environ, {'LOOPGT_ROOT': str(_ROOT)}):
            with contextlib.redirect_stdout(printed):
                code = cli.main(list(argv))
        return code, printed.getvalue()

    def test_status_and_levels_pass(self):
        for command in ('status', 'levels'):
            with self.subTest(command=command):
                code, output = self._run(command)
                self.assertEqual(code, 0, output)

    def test_the_gate_reads_the_lock_and_its_seals_hold(self):
        self.assertEqual(self.lock.schema, freeze.SCHEMA)
        self.assertEqual(protected.lock_problems(_ROOT, 'HEAD'), [])
        # Every seal of a result, as a pull request that touches every
        # result would have the gate check it.
        touched = {
            path.parent.name
            for path in (_ROOT / paths.RESULTS_DIR).glob('*/result.json')
        }
        report = seal_checks.check(_ROOT, 'HEAD', touched)
        self.assertEqual(report.problems, [])

    def test_the_hook_reads_the_lock(self):
        spec = importlib.util.spec_from_file_location('guard_frozen', _HOOK)
        hook = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(hook)
        text = (_ROOT / freeze.SEAL_NAME).read_bytes()
        self.assertIsNotNone(hook.sealed_protection(_ROOT, text))

    def test_no_challenge_lists_its_calibration_in_its_json_file(self):
        for name in domains.list_names(_ROOT):
            pack = _ROOT / paths.DOMAINS_DIR / name
            for question in challenges.ids(pack):
                with self.subTest(challenge=f'{name}@{question}'):
                    challenges.load(_ROOT, name, question)

    def test_the_records_of_the_migration_still_count(self):
        # A record of origin migrate rests on the review that its unit's seal
        # names: it counts while that seal stands, and never comes again.
        for key, record in sorted(self.lock.attestations.items()):
            if record.get('origin') != attestations.MIGRATE:
                continue
            entry = self.lock.units.get(record['unit']) or {}
            sealed_on = (entry.get('review') or {}).get('run_id')
            if sealed_on != record['review']['run_id']:
                continue
            with self.subTest(record=key):
                self.assertEqual(
                    attestations.problems(
                        _ROOT, self.lock, key, record,
                        attestations.published_reader(_ROOT, record['unit'])),
                    [])


if __name__ == '__main__':
    unittest.main()
