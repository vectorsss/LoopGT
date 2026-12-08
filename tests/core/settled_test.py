"""Tests for loopgt.core.settled."""

import fractions
import unittest
from unittest import mock

from loopgt.core import seal
from loopgt.core import settled
from loopgt.records import scaffold
from tests import fake_repo

_LOWER = 'worst_ratio_lower_17_over_12'
_UPPER = 'worst_ratio_upper_17_over_12'
_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'


def _theorem(claim: str) -> str:
    camel = ''.join(part.capitalize() for part in claim.split('_'))
    return f'LoopGT.Toy.{camel}.solution'


class BaselinesTest(unittest.TestCase):
    """The baselines that a challenge's Lean file defines as numbers."""

    def test_only_rational_baselines_are_read(self):
        text = ('def lowerBaseline : ℝ := 27 / 19\n'
                'def upperBaseline : ℝ := 2\n')
        self.assertEqual(settled.baselines(text), {
            'lower': fractions.Fraction(27, 19),
            'upper': fractions.Fraction(2)
        })
        for text in ('def upperBaseline : ℝ := Real.sqrt (5 / 2)\n',
                     'def lowerBaseline : ℝ :=\n  27 / 19\n',
                     'def lowerBaseline : ℝ := 1 / 0\n',
                     '-- def lowerBaseline : ℝ := 1\n'):
            with self.subTest(text=text):
                self.assertEqual(settled.baselines(text), {})


class SettledTest(fake_repo.TestCase):
    """A question is settled when the sealed solutions close its gap."""

    def _solve(self,
               lower: str,
               *solved: tuple[str, str, str],
               baseline: str = '') -> None:
        """Writes a sealed challenge and seals solutions of it.

        Args:
            lower: The predicate of the challenge's lower side.
            *solved: The side, the value and the claim of each solution.
            baseline: A line of the challenge's Lean file, written before
                its seal.
        """
        write = fake_repo.write_challenge

        def with_baseline(root, **kwargs):
            files = write(root, **kwargs)
            lean = root / files[1]
            lean.write_text(lean.read_text() + baseline)
            return files

        with mock.patch.object(fake_repo, 'write_challenge', with_baseline):
            fake_repo.write_solvable(self.root, lower=lower)
        for side, value, _ in solved:
            scaffold.new_solution(self.root, 'worst_ratio', side, value)
        (self.root / fake_repo.PROVED_FILE).write_text(''.join(
            f'{_theorem(claim)}\n' for _, _, claim in solved))
        for _, _, claim in solved:
            seal.seal_derived(self.root,
                              f'toy:{claim}',
                              runner=fake_repo.lean_from_proved_file)

    def test_bounds_that_meet_settle_the_question(self):
        self._solve('RaisesLowerBoundInLimit', ('lower', '17/12', _LOWER),
                    ('upper', '17/12', _UPPER))
        # Of the solutions that close the gap, the one sealed last.
        self.assertEqual(
            settled.settled(self.root, 'toy'),
            [settled.Settled('toy', 'worst_ratio', _UPPER, (_LOWER, _UPPER))])
        self.assertEqual(settled.settled(self.root, 'toy', ['other']), [])

    def test_bounds_that_do_not_meet_settle_nothing(self):
        self._solve('RaisesLowerBoundInLimit', ('lower', '17/12', _LOWER),
                    ('upper', '3/2', 'worst_ratio_upper_3_over_2'))
        self.assertEqual(settled.settled(self.root, 'toy'), [])

    def test_a_strict_lower_bound_never_meets_the_upper_one(self):
        self._solve('RaisesLowerBound', ('lower', '17/12', _LOWER),
                    ('upper', '17/12', _UPPER))
        self.assertEqual(settled.settled(self.root, 'toy'), [])

    def test_a_draft_solution_counts_for_nothing(self):
        self._solve('RaisesLowerBoundInLimit', ('lower', '17/12', _LOWER))
        scaffold.new_solution(self.root, 'worst_ratio', 'upper', '17/12')
        self.assertEqual(seal.level(self.root, f'toy:{_UPPER}'), seal.DRAFT)
        self.assertEqual(settled.settled(self.root, 'toy'), [])

    def test_a_rational_baseline_meets_a_solution(self):
        self._solve('RaisesLowerBoundInLimit', ('upper', '17/12', _UPPER),
                    baseline='def lowerBaseline : ℝ := 17 / 12\n')
        self.assertEqual(
            settled.settled(self.root, 'toy'),
            [settled.Settled('toy', 'worst_ratio', _UPPER, (_UPPER,))])

    def test_a_proved_conjecture_is_settled(self):
        fake_repo.write_solvable(self.root, kind='conjecture')
        scaffold.new_solution(self.root, 'worst_ratio', 'proof')
        (self.root /
         fake_repo.PROVED_FILE).write_text(f'{_theorem("worst_ratio_proof")}\n')
        self.assertEqual(settled.settled(self.root, 'toy'), [])
        seal.seal_derived(self.root,
                          'toy:worst_ratio_proof',
                          runner=fake_repo.lean_from_proved_file)
        self.assertEqual(settled.settled(self.root, 'toy'), [
            settled.Settled('toy', 'worst_ratio', 'worst_ratio_proof',
                            ('worst_ratio_proof',))
        ])

    def test_a_challenge_that_is_a_draft_is_not_settled(self):
        self._solve('RaisesLowerBoundInLimit', ('upper', '17/12', _UPPER),
                    baseline='def lowerBaseline : ℝ := 17 / 12\n')
        lean = self.root / _LEAN
        lean.write_text(lean.read_text() + '\n')
        self.assertEqual(settled.settled(self.root, 'toy'), [])


if __name__ == '__main__':
    unittest.main()
