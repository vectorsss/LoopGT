"""Tests for the review runs that a seal or a record rests on.

A review that a seal or a record rests on is a run of its own: one that an
agent's run started inside it, for example a Modeler that starts a reviewer
of what it wrote, backs nothing (``seal``, ``attestations``).
"""

import unittest

from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from tests import fake_repo


class NestedRunTest(fake_repo.TestCase):
    """A review run started inside another run."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)

    def _approving(self, unit: str):
        """A stand-in reviewer that approves a unit."""
        name = seal.review_file(seal.parse_unit(unit))

        def executor(argv, cwd, env, stdin):
            del argv, env, stdin  # Unused.
            (cwd / name).write_text('Fine.\n\nVERDICT: APPROVE\n')
            return 0

        return executor

    def test_seal_refuses_it(self):
        # The agent's run starts a reviewer of its own: that run records
        # its parent.
        nested = None

        def modeler(argv, cwd, env, stdin):
            del argv, cwd, stdin  # Unused.
            nonlocal nested
            nested = runner.run(
                self.root,
                'setup_reviewer',
                fake_repo.BACKEND,
                backends.Settings(),
                run_record.RunOptions(review_unit='toy'),
                executor=self._approving('toy'),
                environ={run_record.RUN_DIR_ENV: env[run_record.RUN_DIR_ENV]})
            return 0

        parent = runner.run(self.root,
                            'modeler',
                            fake_repo.BACKEND,
                            backends.Settings(),
                            executor=modeler,
                            environ={})
        self.assertEqual(nested.parent_run, parent.run_id)
        with self.assertRaisesRegex(
                seal.SealError,
                f'was started inside the run {parent.run_id}: a review that a '
                'seal or a record rests on is a run of its own'):
            seal.seal(self.root,
                      'toy',
                      nested.run_id,
                      runner=fake_repo.lean_from_proved_file)
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        # A review of its own seals it.
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_from_proved_file)
        self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)


if __name__ == '__main__':
    unittest.main()
