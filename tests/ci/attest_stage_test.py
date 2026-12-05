"""The gate on the stage of a paper that attests a calibration.

As in the incident of 2026-12-05: a challenge sealed without its calibration,
which a verified claim imports, gets its calibration after its seal. The
stage merges like any other (``ci.gate.stages``), every check of gate.yml
reads it, and the claim stays verified in the tree of every stage.
"""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.records import ledger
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
_LISTED = challenges.calibration_json('toy', 'worst_ratio')
_MATERIAL = (_LISTED, f'{lock_fixture.LEAN}/Challenges/WorstRatio/'
             'Calibration.lean',
             f'{lock_fixture.LEAN}/Challenges/WorstRatio/Calibration')
# The checks of gate.yml, in its order.
_MODULES = (protected, commit_messages, lean_lint, review_gate, source_records,
            run_records, results_index)
_LATER = '2027-01-01T00:00:00+00:00'


class AttestStageTest(lock_fixture.AttestCase):
    """A paper whose one stage attests the calibration of its challenge."""

    def setUp(self):
        super().setUp()
        # The claim that imports the challenge is verified on main.
        review_run = freeze.read_seals(
            self.root)[lock_fixture.CLAIM]['review']['run_id']
        result = self.root / 'results/better_bound/result.json'
        result.write_text(
            fake_repo.result_record('APPROVE',
                                    '20261101T000000Z-researcher-fake-0001',
                                    review_run,
                                    grade='SUBSTANTIVE',
                                    status='verified'))
        ledger.update_index(self.root)
        self.base = self._commit('A verified claim')
        self.assertEqual(self._ledger(), [])
        fake_repo.git(self.root, 'switch', '-q', '-c', _BRANCH)

    def _ledger(self) -> list[str]:
        results, problems = ledger.load_all(self.root)
        return problems + [
            problem for result in results
            for problem in ledger.validate(self.root, result)
        ]

    def _stage(self, line: str, build) -> str:
        """Merges a branch that ``build`` commits as a stage."""
        fake_repo.git(self.root, 'switch', '-q', '-c', 'side')
        build()
        fake_repo.git(self.root, 'switch', '-q', _BRANCH)
        fake_repo.git(self.root, 'merge', '-q', '--no-ff', 'side', '-m',
                      f'Merge a stage\n\n{stages.TRAILER}: {line}')
        fake_repo.git(self.root, 'branch', '-q', '-D', 'side')
        return self._head()

    def _deliver(self, then=None) -> None:
        """Attests the calibration and commits it as auto-challenge does:
        the material, the proofs and the records of runs, then the review,
        the lock and the index."""
        key, record = self._attest()
        unit_runs.record_runs(self.root, 'domains/toy',
                              [(record['review']['run_id'], None)])
        fake_repo.git(self.root, 'add', *_MATERIAL, 'domains/toy/runs.json',
                      'domains/toy/runs')
        fake_repo.git(self.root, 'commit', '-q', '-m',
                      f'Calibrate {_UNIT} after its seal')
        if then is not None:
            then(key)
        ledger.update_index(self.root)
        self._commit(f'Attest the calibration of {_UNIT}')

    def _gate(self, module) -> tuple[int, str]:
        arguments = ['--root', str(self.root)]
        if module is protected:
            arguments.append('changed')
        arguments += [
            '--base', self.base, '--head', 'HEAD', '--branch', _BRANCH,
            '--author', 'owner'
        ]
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=frozenset({'owner'})):
            code = module.main(arguments)
        return code, output.getvalue()

    def test_the_stage_passes_every_check(self):
        levels = seal.statement_levels(self.root, 'toy', 'better_bound')
        self._stage(f'attest {_UNIT}', self._deliver)
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        for module in _MODULES:
            with self.subTest(module=module.__name__):
                code, output = self._gate(module)
                self.assertEqual(code, 0, output)
                self.assertNotIn('FAIL', output)
        # The claim kept its level and its status in the stage's tree.
        self.assertEqual(
            seal.statement_levels(self.root, 'toy', 'better_bound'), levels)
        self.assertEqual(self._ledger(), [])

    def test_a_revoke_in_the_stage_fails(self):

        def revoke(key: str) -> None:
            with fake_repo.at(_LATER):
                seal.revoke(self.root, key, 'Its distinguish is weak.')

        self._stage(f'attest {_UNIT}', lambda: self._deliver(revoke))
        code, output = self._gate(protected)
        self.assertEqual(code, 1, output)
        self.assertIn(
            f'FAIL: the stage "attest {_UNIT}" appends the revoke record '
            f'{_UNIT}/revoke/20270101T000000Z: only the owner withdraws a '
            'record', output)

    def test_weakening_the_calibration_in_a_later_stage_fails(self):
        self._stage(f'attest {_UNIT}', self._deliver)
        (key,) = freeze.read_lock(self.root).attestations

        def weaken() -> None:
            listed = json.loads((self.root / _LISTED).read_text())
            listed['targets'] = listed['targets'][1:]
            (self.root / _LISTED).write_text(json.dumps(listed))
            self._commit('Drop a target')

        self._stage(stages.MANUAL, weaken)
        code, output = self._gate(review_gate)
        self.assertEqual(code, 1, output)
        manual = output.split('Stage "manual"')[1]
        self.assertIn(
            f'FAIL: freeze check: {_LISTED}: MODIFIED (attested by {key})',
            manual)
        self.assertNotIn('FAIL', output.split('Stage "manual"')[0])


if __name__ == '__main__':
    unittest.main()
