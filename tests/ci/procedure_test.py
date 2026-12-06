"""The gate on the procedure for a content change or a revoke.

A challenge on which results rest is changed, or its calibration revoked,
in the order that ``docs/review_modes.md`` ("Stale seals") gives: first a
stage that lowers the solutions that rest on it to ``candidate``, then one
that lowers the other results, then the one that unseals and seals it again
on its new content, or revokes the record. Every check of gate.yml passes,
and so does the ledger in the tree of every stage.
"""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.records import ledger
from loopgt.records import scaffold
from loopgt.records import unit_runs
from ci.gate import commit_messages
from ci.gate import lean_lint
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import source_records
from ci.gate import stages
from tests import fake_repo
from tests.ci import lock_fixture

_BRANCH = 'paper/toy-1201-0000'
_UNIT = lock_fixture.UNIT
_SOLUTION = 'worst_ratio_lower_17_over_12'
_CLAIM = 'better_bound'
_CHALLENGE_LEAN = f'{lock_fixture.LEAN}/Challenges/WorstRatio.lean'
# The checks of gate.yml, in its order.
_MODULES = (protected, commit_messages, lean_lint, review_gate, source_records,
            run_records, results_index)
_LATER = '2027-01-01T00:00:00+00:00'


class ProcedureTest(fake_repo.TestCase):
    """A sealed, calibrated challenge, with a verified solution of it and a
    verified claim that imports it, on main."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        # A claim that imports the challenge, with its research and its
        # review in its record of runs.
        fake_repo.write_claim(self.root)
        (self.root / lock_fixture.CLAIM_LEAN).write_text(lock_fixture.IMPORT)
        research = runner.run(self.root,
                              'researcher',
                              fake_repo.BACKEND,
                              backends.Settings(),
                              run_record.RunOptions(task='Find a bound.'),
                              executor=lambda argv, cwd, env, stdin: 0,
                              environ={})
        review = fake_repo.review(self.root, lock_fixture.CLAIM)
        unit_runs.record_runs(self.root, f'results/{_CLAIM}',
                              [(research.run_id, 1), (review.run_id, 1)])
        seal.seal(self.root,
                  lock_fixture.CLAIM,
                  review.run_id,
                  runner=fake_repo.lean_from_proved_file)
        (self.root / 'results' / _CLAIM / 'result.json').write_text(
            fake_repo.result_record('APPROVE',
                                    research.run_id,
                                    review.run_id,
                                    grade='SUBSTANTIVE',
                                    status='verified'))
        # A solution of the challenge, sealed as seal-solutions seals it.
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / fake_repo.PROVED_FILE
        ).write_text('LoopGT.Toy.WorstRatioLower17Over12.solution\n')
        seal.seal_derived(self.root,
                          f'toy:{_SOLUTION}',
                          runner=fake_repo.lean_from_proved_file)
        self._status(_SOLUTION, 'verified')
        lock_fixture.publish_runs(self.root)
        ledger.update_index(self.root)
        fake_repo.init_git(self.root)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.assertEqual(self._ledger(), [])
        fake_repo.git(self.root, 'switch', '-q', '-c', _BRANCH)

    def _status(self, result: str, status: str) -> None:
        """Sets the status of a result."""
        path = self.root / 'results' / result / 'result.json'
        record = json.loads(path.read_text())
        record['status'] = status
        path.write_text(json.dumps(record, indent=2) + '\n')

    def _ledger(self) -> list[str]:
        results, problems = ledger.load_all(self.root)
        return problems + [
            problem for result in results
            for problem in ledger.validate(self.root, result)
        ]

    def _stage(self, build) -> None:
        """Merges, as the owner's own stage, a branch that ``build`` makes;
        the index follows the ledger."""
        fake_repo.git(self.root, 'switch', '-q', '-c', 'side')
        build()
        lock_fixture.publish_runs(self.root)
        ledger.update_index(self.root)
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Do one step')
        fake_repo.git(self.root, 'switch', '-q', _BRANCH)
        fake_repo.git(self.root, 'merge', '-q', '--no-ff', 'side', '-m',
                      f'Merge a step\n\n{stages.TRAILER}: {stages.MANUAL}')
        fake_repo.git(self.root, 'branch', '-q', '-D', 'side')
        self.assertEqual(self._ledger(), [])

    def _assert_gate_passes(self) -> None:
        for module in _MODULES:
            arguments = ['--root', str(self.root)]
            if module is protected:
                arguments.append('changed')
            arguments += [
                '--base', self.base, '--head', 'HEAD', '--branch', _BRANCH,
                '--author', 'owner'
            ]
            output = io.StringIO()
            with self.subTest(module=module.__name__):
                with contextlib.redirect_stdout(output), mock.patch.object(
                        maintainers, 'load', return_value=frozenset({'owner'})):
                    code = module.main(arguments)
                self.assertEqual(code, 0, output.getvalue())
                self.assertNotIn('FAIL', output.getvalue())

    def _key(self) -> str:
        [(key, _)] = attestations.records(freeze.read_lock(self.root), _UNIT,
                                          attestations.CALIBRATION)
        return key

    def _revoke(self) -> None:
        with fake_repo.at(_LATER):
            seal.revoke(self.root, self._key(), 'A target is too weak.')

    def test_a_revoke_after_the_solutions_are_lowered(self):
        self._stage(lambda: self._status(_SOLUTION, 'candidate'))
        self._stage(self._revoke)
        self.assertIn('no longer effective',
                      ' '.join(seal.stale(self.root, f'toy:{_SOLUTION}')))
        self._assert_gate_passes()

    def test_a_revoke_that_lowers_the_solutions_in_the_same_stage(self):

        def revoke_and_lower() -> None:
            self._revoke()
            self._status(_SOLUTION, 'candidate')

        self._stage(revoke_and_lower)
        self._assert_gate_passes()

    def test_a_content_change_after_the_results_are_lowered(self):

        def change() -> None:
            seal.unseal(self.root, _UNIT)
            lean = self.root / _CHALLENGE_LEAN
            lean.write_text(lean.read_text() + '-- Reworded.\n')
            run = fake_repo.review(self.root, _UNIT)
            with fake_repo.at(_LATER):
                seal.seal(self.root,
                          _UNIT,
                          run.run_id,
                          runner=fake_repo.lean_from_proved_file)

        self._stage(lambda: self._status(_SOLUTION, 'candidate'))
        self._stage(lambda: self._status(_CLAIM, 'candidate'))
        self._stage(change)
        for unit in (f'toy:{_SOLUTION}', lock_fixture.CLAIM):
            self.assertIn(f'{_CHALLENGE_LEAN}, which it imports, changed',
                          ' '.join(seal.stale(self.root, unit)))
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        self._assert_gate_passes()


if __name__ == '__main__':
    unittest.main()
