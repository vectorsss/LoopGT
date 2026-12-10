"""Tests of what a solution's pull request reports of how it was made.

Its record of runs and what its Solvers searched without success
(``ci.gate.solution_rules``, rule 1), and their commits under the strict
rules (``ci.gate.run_records``, rule 9), through the gate.
"""

import json
import unittest

from loopgt.records import scaffold
from loopgt.records import searched
from loopgt.records import unit_runs
from ci.gate import review_gate
from ci.gate import run_records
from tests import fake_repo
from tests.ci import lock_fixture
from tests.records import unit_runs_test

_CLAIM = 'worst_ratio_lower_17_over_12'
_RESULT = f'results/{_CLAIM}'
_UNIT = 'toy@worst_ratio'
_SOLVER = '20261205T100000Z-solver-claude-code-1a2b'
_OTHER = '20261205T110000Z-solver-claude-code-3c4d'


class _TestCase(fake_repo.TestCase):
    """A sealed, calibrated challenge on main."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _commit_all(self, message: str) -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', message)
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _runs(self,
              unit_dir: str = _RESULT,
              run_ids: tuple[str, ...] = (_SOLVER,),
              **fields) -> None:
        """Records runs in a unit, as auto-solve does, from their records
        in runs/."""
        for run_id in run_ids:
            folder = self.root / 'runs' / run_id
            folder.mkdir(parents=True, exist_ok=True)
            (folder / 'run.json').write_text(
                json.dumps(unit_runs_test.run_record(run_id, **fields)))
            (folder / 'prompt.md').write_text('Solve the challenge.\n')
            (folder / 'output.txt').write_text('Done.\nSEARCHED: none\n')
        (self.root / unit_dir).mkdir(parents=True, exist_ok=True)
        unit_runs.record_runs(self.root, unit_dir,
                              [(run_id, None) for run_id in run_ids])

    def _searched(self, *entries: dict, claim: str = _CLAIM) -> None:
        entries = entries or (searched.entry(_UNIT, 'upper', _SOLVER,
                                             'n <= 6; exhaustive; none'),)
        (self.root / searched.path(claim)).write_text(searched.dump(entries))

    def _problems(self, strict: bool = True) -> list[str]:
        """What the result review and the check of records of runs find,
        once what the work tree changes is committed."""
        if fake_repo.git(self.root, 'status', '--porcelain'):
            self._commit_all('More')
        head = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        return (review_gate.check(self.root, self.base, head, strict).problems +
                run_records.check(self.root, self.base, head, strict).problems)

    def _assert_problem(self, problems: list[str], text: str) -> None:
        self.assertTrue(any(text in problem for problem in problems), problems)


class ReportedTest(_TestCase):
    """A solution with what its contributor reports."""

    def test_its_records_pass_in_any_commit(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12',
                              'agent', 'model')
        self._commit_all('Solve worst_ratio: lower 17/12')
        self._runs()
        self._searched()
        self.assertEqual(self._problems(), [])
        # With the solution, then a proof, in commits of any number.
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12',
                              'agent', 'model')
        self._runs()
        self._commit_all('Solve worst_ratio: lower 17/12')
        proof = (self.root / 'lean/LoopGT/Domains/Toy/Claims/'
                 'WorstRatioLower17Over12/Proof.lean')
        proof.write_text(proof.read_text().replace('sorry', 'trivial'))
        self.assertEqual(self._problems(), [])
        self.assertEqual(self._problems(strict=False), [])

    def test_nothing_else_of_the_result_or_the_domain(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._runs()
        for extra in (f'{_RESULT}/notes.md', 'domains/toy/notes.md',
                      f'{_RESULT}/runs/{_SOLVER}/extra.txt'):
            (self.root / extra).write_text('x\n')
        problems = self._problems()
        self._assert_problem(
            problems, f'{_RESULT}/notes.md: a pull request that adds the '
            'solution')
        self._assert_problem(
            problems, 'domains/toy/notes.md: a pull request that adds the '
            'solution')
        self._assert_problem(problems, 'a run publishes only')

    def test_a_record_of_runs_of_the_model_fails(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._runs('domains/toy')
        problems = self._problems()
        self._assert_problem(
            problems, 'domains/toy/runs.json: a pull request that adds the '
            'solution')

    def test_an_entry_still_names_its_model(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._runs(reported_model=None)
        self._assert_problem(self._problems(), f'{_SOLVER} has no model')

    def test_what_was_searched_has_its_form(self):
        cases = (
            ('another challenge', 'is about toy@other_one',
             searched.entry('toy@other_one', 'upper', _SOLVER, 'x')),
            ('another run', f'the run {_OTHER} has no entry',
             searched.entry(_UNIT, 'upper', _OTHER, 'x')),
            ('a direction it lacks', 'has no direction "proof"',
             searched.entry(_UNIT, 'proof', _SOLVER, 'x')),
            ('nothing', '"text" is one line',
             searched.entry(_UNIT, 'upper', _SOLVER, 'none')),
            ('a home directory', 'names a home directory',
             searched.entry(_UNIT, 'upper', _SOLVER, 'in /home/someone/x')),
        )
        for name, text, entry in cases:
            with self.subTest(name):
                scaffold.new_solution(self.root, 'worst_ratio', 'lower',
                                      '17/12')
                self._runs()
                self._searched(entry)
                self._assert_problem(self._problems(), text)
                fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        (self.root / searched.path(_CLAIM)).write_text('[]')
        self._assert_problem(self._problems(), 'only key "searched"')

    def test_failed_attempts_alone_are_not_accepted(self):
        attempts = 'worst_ratio_attempts'
        self._runs(f'results/{attempts}')
        self._searched(claim=attempts)
        problems = self._problems()
        self._assert_problem(
            problems, f'results/{attempts}/searched.json: what was searched '
            'without success comes only with the solution')
        self._assert_problem(problems, 'which is no review commit')
        # Under the owner's rules too.
        self._assert_problem(self._problems(strict=False),
                             'comes only with the solution')

    def test_a_result_on_the_base_is_not_new(self):
        self._runs()
        self.base = self._commit_all('Records without a solution')
        fake_repo.git(self.root, 'rm', '-q', '-r', _RESULT)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        fake_repo.git(self.root, 'checkout', 'HEAD', '--', _RESULT)
        self._assert_problem(
            self._problems(), f'{_RESULT}/runs.json: the solution '
            f'toy:{_CLAIM} exists at the base')

    def test_a_merged_solution_keeps_its_records(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._runs()
        self._searched()
        self.base = self._commit_all('Merge the solution')
        self._searched(
            searched.entry(_UNIT, 'upper', _SOLVER, 'n <= 7; exhaustive; none'))
        problems = self._problems(strict=False)
        self._assert_problem(problems, 'comes only with the solution')
        self._assert_problem(problems, 'may change only the status')


class RecordedLaterTest(_TestCase):
    """The record of runs of a solution that the base has: the owner's to
    add to, with ``record-runs``."""

    def test_the_owner_records_the_runs_of_a_merged_solution(self):
        # As a pipeline that wrote no record with it delivered it.
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self.base = self._commit_all('Merge the solution')
        self._runs()
        self.assertEqual(self._problems(strict=False), [])
        # No agent adds to it, and no contributor.
        self._assert_problem(self._problems(),
                             'does not change a solution that the base has')

    def test_its_record_only_grows(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self._runs()
        self.base = self._commit_all('Merge the solution')
        self._runs(run_ids=(_OTHER,))
        self.assertEqual(self._problems(strict=False), [])
        output = self.root / _RESULT / 'runs' / _SOLVER / 'output.txt'
        output.write_text('Something else.\n')
        self._assert_problem(self._problems(strict=False),
                             'a published file of a run never changes')

    def test_nothing_else_of_the_solution_comes_with_it(self):
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '17/12')
        self.base = self._commit_all('Merge the solution')
        self._runs()
        self._searched()
        (self.root / _RESULT / 'notes.md').write_text('x\n')
        problems = self._problems(strict=False)
        self._assert_problem(
            problems, f'{_RESULT}/notes.md: a pull request may change only '
            'the status')
        self._assert_problem(
            problems, f'{_RESULT}/searched.json: a pull request may change '
            'only the status')
        self._assert_problem(problems, 'comes only with the solution')
        self.assertFalse(
            [problem for problem in problems if '/runs' in problem], problems)


if __name__ == '__main__':
    unittest.main()
