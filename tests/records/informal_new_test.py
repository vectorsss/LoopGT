"""Tests for loopgt.records.informal_new, and for the scaffold of an
informal result."""

import unittest
from unittest import mock

from loopgt.core import domains
from loopgt.core import seal
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import ledger
from loopgt.records import scaffold
from tests.records import informal_test

QUESTION = informal_test.QUESTION
UNIT = informal_test.UNIT


class ClaimTest(informal_test.InformalTestCase):
    """What a new informal result may claim, and what it starts from."""

    def cannot(self, side: str, number: str | None) -> list[str]:
        """Why a new result of a side and value is refused."""
        return informal_new.cannot_claim(self.root,
                                         ledger.load_all(self.root)[0], 'toy',
                                         QUESTION, side,
                                         informal_test.value(number))

    def test_an_open_side_takes_a_value(self):
        self.assertEqual(self.cannot('upper', '3/2'), [])
        self.assertEqual(self.cannot('lower', '5/4'), [])
        self.assertEqual(
            self.cannot('proof', None),
            [f'the challenge {UNIT} has no side "proof"; it has lower, upper'])
        self.assertEqual(self.cannot('upper', None),
                         ['a bound of the side upper takes a value'])

    def test_lean_has_the_last_word(self):
        lower = self.write_solution('lower', '5/4')
        upper = self.write_solution('upper', '2')
        # Between the two verified bounds, both sides are open.
        self.assertEqual(self.cannot('upper', '3/2'), [])
        self.assertEqual(self.cannot('lower', '3/2'), [])
        self.assertEqual(self.cannot('upper', '2'), [
            f'the verified solution {upper} already proves it in Lean, or '
            'more'
        ])
        self.assertEqual(self.cannot('upper', '5/2'), [
            f'the verified solution {upper} already proves it in Lean, or '
            'more'
        ])
        # The lower side asks for an instance above its value, so an upper
        # bound at that value crosses it.
        for number in ('5/4', '1'):
            self.assertEqual(self.cannot('upper', number), [
                f'the verified solution {lower} cannot hold together with '
                'it: Lean has checked that solution'
            ])
        self.assertEqual(len(self.cannot('lower', '2')), 1)
        self.assertEqual(len(self.cannot('lower', '1')), 1)
        # A solution that no machine has checked yet refuses nothing.
        self.write_solution('upper', '7/4', status='candidate')
        self.assertEqual(self.cannot('upper', '15/8'), [])

    def test_the_informal_result_that_stands_is_to_beat(self):
        stands = self.write_informal('upper', '3/2', **informal_test.APPROVED)
        self.write_informal('upper', '5/4')
        self.assertEqual(self.cannot('upper', '3/2'), [
            f'the informal result {stands} already stands at that value, or '
            'at a better one'
        ])
        self.assertEqual(len(self.cannot('upper', '7/4')), 1)
        # A result that no review has approved is nothing to beat.
        self.assertEqual(self.cannot('upper', '4/3'), [])
        # Crossing the other side's is no reason to refuse: it is said.
        self.assertEqual(self.cannot('lower', '2'), [])
        results = ledger.load_all(self.root)[0]
        self.assertEqual(
            informal_new.conflict(self.root, results, 'toy', QUESTION, 'lower',
                                  informal_test.value('2')), stands)
        self.assertIsNone(
            informal_new.conflict(self.root, results, 'toy', QUESTION, 'lower',
                                  informal_test.value('5/4')))
        # One that may not be claimed is in conflict with nothing.
        self.assertIsNone(
            informal_new.conflict(self.root, results, 'toy', QUESTION, 'proof',
                                  None))

    def test_a_challenge_that_is_not_sealed_and_calibrated_takes_none(self):
        with mock.patch.object(seal, 'uncalibrated', return_value='no record'):
            self.assertEqual(
                self.cannot('upper', '3/2'),
                [f'the challenge {UNIT} is not calibrated: no record'])
        with mock.patch.object(seal, 'level', return_value=seal.DRAFT):
            self.assertIn('is a draft', self.cannot('upper', '3/2')[0])
        self.assertIn(
            'domains/toy/challenges/none.json',
            informal_new.cannot_claim(self.root, [], 'toy', 'none', 'upper',
                                      informal_test.value('3/2'))[0])

    def test_a_new_result_is_scaffolded(self):
        written = scaffold.new_informal(self.root, QUESTION, 'upper', '3/2')
        name = 'worst_ratio_upper_3_over_2_informal'
        self.assertEqual(
            [str(path.relative_to(self.root)) for path in written], [
                f'results/{name}/result.json', f'results/{name}/claim.md',
                f'results/{name}/proof.md'
            ])
        # Everything is as the ledger wants it but the proof, to write.
        self.assertEqual(self.problems(name), [
            'proof.md: it still holds a comment, as the file that a new '
            'result starts from does: write what the comment asks for, and '
            'remove it'
        ])
        proof = written[-1]
        self.assertIn('`LoopGT.Toy.Challenges.WorstRatio.upper (3 / 2)`',
                      proof.read_text())
        proof.write_text(
            informal_test.blueprint(
                informal.expression('toy', QUESTION, 'upper',
                                    informal_test.value('3/2'))))
        self.assertEqual(self.problems(name), [])
        with self.assertRaisesRegex(domains.DomainError, 'already exists'):
            scaffold.new_informal(self.root, QUESTION, 'upper', '3/2')

    def test_the_scaffold_refuses_what_may_not_be_claimed(self):
        solved = self.write_solution('upper', '3/2')
        for arguments, expected in (
            (('no_such', 'upper', '3/2'), 'no register has the question'),
            ((QUESTION, 'upper', '1.5'), 'is not a value'),
            ((QUESTION, 'proof', None), 'has no side "proof"'),
            ((QUESTION, 'proof', '2'), 'a proof takes no value'),
            ((QUESTION, 'upper', '2'), f'the verified solution {solved}'),
        ):
            with self.subTest(arguments=arguments):
                with self.assertRaisesRegex(domains.DomainError, expected):
                    scaffold.new_informal(self.root, *arguments)
        self.assertEqual(
            sorted(path.name for path in (self.root / 'results').iterdir()),
            [solved])


class CapTest(informal_test.InformalTestCase):
    """How many informal results of a domain may wait for a reader."""

    def test_the_results_that_only_agents_vouch_for_are_counted(self):
        stands = self.write_informal('upper', '3/2', **informal_test.APPROVED)
        self.write_informal('upper', '7/4', **informal_test.APPROVED)
        self.write_informal('upper', '5/4')
        self.write_informal('upper',
                            '2',
                            status='rejected',
                            **informal_test.APPROVED)
        crossing = self.write_informal('lower', '2', **informal_test.APPROVED)
        results = ledger.load_all(self.root)[0]
        # Standing or in conflict: not the superseded one, the one without
        # a review or the rejected one.
        self.assertEqual(informal_new.unsigned(self.root, results, 'toy'),
                         sorted([crossing, stands]))
        self.assertEqual(informal_new.unsigned(self.root, results, 'other'), [])
        for cap, reached in ((None, False), (3, False), (2, True), (1, True),
                             (0, True)):
            with self.subTest(cap=cap):
                said = informal_new.cap_reached(self.root, results, 'toy', cap)
                self.assertEqual(said is not None, reached)
        self.assertEqual(
            informal_new.cap_reached(self.root, results, 'toy', 2),
            f'2 informal result(s) of toy wait for a person to read them, '
            f'and the cap is 2: {crossing}, {stands}. Sign one off in its '
            'record ("human_signoff"), or raise the cap')
        self.assertIsNone(informal_new.cap_reached(self.root, results, 'toy'))
        self.assertEqual(informal_new.DEFAULT_CAP, 5)

    def test_a_sign_off_or_a_proof_in_lean_takes_one_off_the_count(self):
        signed = self.write_informal('upper',
                                     '3/2',
                                     human_signoff='A. Person, 2026-12-09',
                                     **informal_test.APPROVED)
        results = ledger.load_all(self.root)[0]
        self.assertEqual(informal_new.unsigned(self.root, results, 'toy'), [])
        proved = self.write_informal('lower', '5/4', **informal_test.APPROVED)
        results = ledger.load_all(self.root)[0]
        self.assertEqual(informal_new.unsigned(self.root, results, 'toy'),
                         [proved])
        self.write_solution('lower', '5/4')
        results = ledger.load_all(self.root)[0]
        self.assertEqual(informal_new.unsigned(self.root, results, 'toy'), [])
        self.assertEqual(self.states()[signed][0], informal.STANDING)


class StandingTest(informal_test.InformalTestCase):
    """The informal result that stands in each direction of a challenge:
    what is left to prove in Lean."""

    def standing(self) -> dict:
        """The result that stands in each direction of the toy challenge."""
        return informal_new.standing(self.root,
                                     ledger.load_all(self.root)[0], 'toy',
                                     QUESTION)

    def test_the_best_approved_result_of_a_direction_stands(self):
        self.assertEqual(self.standing(), {})
        stands = self.write_informal('upper', '3/2', **informal_test.APPROVED)
        self.write_informal('upper', '7/4', **informal_test.APPROVED)
        self.write_informal('lower', '5/4')
        self.assertEqual(self.standing(),
                         {'upper': {
                             'result': stands,
                             'value': '3/2'
                         }})
        self.assertEqual(
            informal_new.standing(self.root,
                                  ledger.load_all(self.root)[0], 'toy',
                                  'another'), {})

    def test_a_proof_in_lean_or_a_conflict_leaves_none(self):
        self.write_informal('upper', '3/2', **informal_test.APPROVED)
        lower = self.write_informal('lower', '5/4', **informal_test.APPROVED)
        self.assertEqual(sorted(self.standing()), ['lower', 'upper'])
        self.write_solution('upper', '3/2')
        self.assertEqual(self.standing(),
                         {'lower': {
                             'result': lower,
                             'value': '5/4'
                         }})
        # Two results that cannot both hold: neither stands.
        self.write_informal('upper', '6/5', **informal_test.APPROVED)
        self.assertEqual(self.standing(), {})


class ConjectureClaimTest(informal_test.InformalTestCase):
    """What a new informal result of a conjecture may claim."""
    kind = 'conjecture'

    def test_a_settled_conjecture_takes_none(self):
        results = ledger.load_all(self.root)[0]
        for side in ('proof', 'refutation'):
            self.assertEqual(
                informal_new.cannot_claim(self.root, results, 'toy', QUESTION,
                                          side, None), [])
        self.assertEqual(
            informal_new.cannot_claim(self.root, results, 'toy', QUESTION,
                                      'proof', informal_test.value('2')),
            ['a proof takes no value'])
        stands = self.write_informal('proof', None, **informal_test.APPROVED)
        solved = self.write_solution('proof', None)
        results = ledger.load_all(self.root)[0]
        self.assertEqual(
            informal_new.cannot_claim(self.root, results, 'toy', QUESTION,
                                      'proof', None), [
                                          f'the verified solution {solved} '
                                          'already proves it in Lean, or more'
                                      ])
        self.assertEqual(
            informal_new.cannot_claim(self.root, results, 'toy', QUESTION,
                                      'refutation', None),
            [
                f'the verified solution {solved} cannot '
                'hold together with it: Lean has '
                'checked that solution'
            ])
        # The informal proof is proved in Lean now, so it is none to beat.
        self.assertEqual(self.states()[stands][0], informal.PROVED)

    def test_one_informal_result_stands_on_a_side(self):
        stands = self.write_informal('proof', None, **informal_test.APPROVED)
        results = ledger.load_all(self.root)[0]
        self.assertEqual(
            informal_new.cannot_claim(self.root, results, 'toy', QUESTION,
                                      'proof', None),
            [
                f'the informal result {stands} already '
                'stands at that value, or at a better '
                'one'
            ])
        self.assertEqual(
            informal_new.conflict(self.root, results, 'toy', QUESTION,
                                  'refutation', None), stands)


if __name__ == '__main__':
    unittest.main()
