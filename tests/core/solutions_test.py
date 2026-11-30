"""Tests for loopgt.core.solutions."""

import fractions
import json
import unittest

from loopgt.core import domains
from loopgt.core import solutions
from loopgt.records import scaffold
from tests import fake_repo

_CLAIM = 'worst_ratio_lower_17_over_12'
_JSON = f'domains/toy/claims/{_CLAIM}.json'
_LEAN = 'lean/LoopGT/Domains/Toy/Claims/WorstRatioLower17Over12.lean'


class ValueTest(unittest.TestCase):
    """The one written form of a value, and its Lean argument."""

    def test_values_in_their_written_form(self):
        for text, lean, name in (
            ('17/12', '(17 / 12)', 'q_lower_17_over_12'),
            ('-3/2', '(-3 / 2)', 'q_lower_minus_3_over_2'),
            ('5', '5', 'q_lower_5'),
            ('-5', '(-5)', 'q_lower_minus_5'),
            ('0', '0', 'q_lower_0'),
        ):
            with self.subTest(text=text):
                value = solutions.parse_value(text)
                self.assertEqual(str(value), text)
                self.assertEqual(solutions.lean_value(value), lean)
                self.assertEqual(solutions.claim_name('q', 'lower', value),
                                 name)

    def test_other_forms_are_refused(self):
        for text in ('4/2', '3/1', '-0', '+1', '1/0', '01', '1.5', '1/-2', '',
                     7, None):
            with self.subTest(text=text):
                with self.assertRaises(solutions.SolutionError):
                    solutions.parse_value(text)

    def test_two_values_never_share_a_module(self):
        names = {
            solutions.camel_case(
                solutions.claim_name('q', 'lower', fractions.Fraction(text)))
            for text in ('1/7', '17', '-1/7', '-17', '11/7', '1/17')
        }
        self.assertEqual(len(names), 6)

    def test_types(self):
        half = fractions.Fraction(1, 2)
        self.assertIsNone(solutions.type_problem(half, 'Rat'))
        self.assertIn('not an integer', solutions.type_problem(half, 'Int'))
        self.assertIsNone(solutions.type_problem(fractions.Fraction(-2), 'Int'))
        self.assertIn('negative',
                      solutions.type_problem(fractions.Fraction(-2), 'Nat'))


class ParseClaimTest(unittest.TestCase):
    """A claim's JSON as a solution."""

    def test_an_ordinary_claim_is_no_solution(self):
        self.assertIsNone(
            solutions.parse_claim({
                'theorem': 'a',
                'statement': 'b'
            }, 'toy', 'c'))

    def test_malformed_solutions_are_refused(self):
        good = {
            'theorem': 't',
            'statement': 's',
            'challenge': 'worst_ratio',
            'side': 'lower',
            'value': '17/12'
        }
        for raw in ({
                **good, 'side': 'middle'
        }, {
                **good, 'value': '4/2'
        }, {
                **good, 'value': None
        }, {
                **good, 'side': 'proof'
        }, {
                **good, 'challenge': 'Bad'
        }, {
                **good, 'note': 'x'
        }):
            with self.subTest(raw=raw):
                with self.assertRaises(solutions.SolutionError):
                    solutions.parse_claim(raw, 'toy', 'c')


class CheckTest(fake_repo.TestCase):
    """A solution against its challenge and its template."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)

    def _new(self, side='lower', value='17/12'):
        scaffold.new_solution(self.root, 'worst_ratio', side, value)

    def test_a_solution_as_written_passes(self):
        self._new()
        self.assertEqual(solutions.check(self.root, 'toy', _CLAIM), [])
        found = solutions.find(self.root, _CLAIM)
        self.assertEqual((found.challenge, found.side, found.value, found.unit),
                         ('toy@worst_ratio', 'lower', fractions.Fraction(
                             17, 12), f'toy:{_CLAIM}'))
        text = (self.root / _LEAN).read_text()
        self.assertIn('public import LoopGT.Domains.Toy.Challenges.WorstRatio',
                      text)
        self.assertIn('  LoopGT.Toy.Challenges.WorstRatio.lower (17 / 12)\n',
                      text)
        record = json.loads((self.root / _JSON).read_text())
        self.assertEqual(record['theorem'],
                         'LoopGT.Toy.WorstRatioLower17Over12.solution')
        domain = domains.load(self.root, 'toy')
        self.assertIn(f'toy:{_CLAIM}', {t.unit for t in domain.targets})

    def test_a_changed_file_fails(self):
        self._new()
        for path, change in ((
                _LEAN, lambda text: text.replace('(17 / 12)', '(17 / 13)')),
                             (_JSON, lambda text: text + ' ')):
            with self.subTest(path=path):
                original = (self.root / path).read_text()
                (self.root / path).write_text(change(original))
                self.assertEqual(solutions.check(self.root, 'toy', _CLAIM), [
                    f'{path} is not what `new-solution` writes for '
                    f'toy:{_CLAIM}'
                ])
                (self.root / path).write_text(original)

    def test_a_name_that_is_not_the_values_fails(self):
        self._new()
        found = solutions.find(self.root, _CLAIM)
        domain = domains.load(self.root, 'toy')
        other = 'worst_ratio_lower_3'
        moved = solutions.Solution('toy', other, 'worst_ratio', 'lower',
                                   found.value)
        for path, text in solutions.files(domain, moved).items():
            (self.root / path).write_text(text)
        self.assertIn('is named worst_ratio_lower_17_over_12',
                      solutions.check(self.root, 'toy', other)[0])

    def test_a_side_the_challenge_has_not_fails(self):
        fake_repo.write_challenge(self.root,
                                  record=fake_repo.challenge_record())
        domain = domains.load(self.root, 'toy')
        solution = solutions.Solution('toy', 'worst_ratio_upper_2',
                                      'worst_ratio', 'upper',
                                      fractions.Fraction(2))
        for path, text in solutions.files(domain, solution).items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.assertIn(
            'has no side "upper"',
            solutions.check(self.root, 'toy', 'worst_ratio_upper_2')[0])

    def test_an_ordinary_claim_is_not_checked_as_one(self):
        fake_repo.write_claim(self.root)
        self.assertEqual(
            solutions.check(self.root, 'toy', 'better_bound'),
            ['domains/toy/claims/better_bound.json names no '
             'challenge'])
        self.assertIsNone(solutions.find(self.root, 'better_bound'))


class CertificateTest(fake_repo.TestCase):
    """A solution that gives a certificate instead of a proof."""

    _CLAIM = 'worst_ratio_lower_17_over_12'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, certified=True)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              certificate=True)
        self.solution = solutions.find(self.root, self._CLAIM)
        self.path = self.root / self.solution.certificate

    def test_it_names_its_certificate_and_no_theorem(self):
        self.assertEqual(self.solution.certificate,
                         f'results/{self._CLAIM}/certificate.json')
        record = json.loads((self.root / f'domains/toy/claims/'
                             f'{self._CLAIM}.json').read_text())
        self.assertNotIn('theorem', record)
        self.assertEqual(solutions.check(self.root, 'toy', self._CLAIM), [])
        self.assertEqual(
            solutions.certificate_problems(self.root, self.solution), [])
        targets = domains.load(self.root, 'toy').targets
        self.assertNotIn(f'toy:{self._CLAIM}', {t.unit for t in targets})

    def test_the_certificate_says_the_type_and_the_value(self):
        for change, message in (
            (lambda c: c.__setitem__('type', 'other'), 'its type'),
            (lambda c: c.__setitem__('domain', 'other'), 'its domain'),
            (lambda c: c['data'].__setitem__('value', '2'), 'data.value'),
            (lambda c: c.pop('data'), 'with "data"'),
        ):
            with self.subTest(message=message):
                certificate = json.loads(self.path.read_text())
                change(certificate)
                self.path.write_text(json.dumps(certificate))
                self.assertIn(
                    message, ' '.join(
                        solutions.certificate_problems(self.root,
                                                       self.solution)))
        self.path.write_text('{"data": {"value": 1.5}}')
        self.assertIn(
            'floating-point',
            solutions.certificate_problems(self.root, self.solution)[0])

    def test_a_value_at_the_threshold_is_refused(self):
        domain = domains.load(self.root, 'toy')
        claim = 'worst_ratio_lower_1'
        low = solutions.Solution('toy', claim, 'worst_ratio', 'lower',
                                 fractions.Fraction(1),
                                 solutions.certificate_path(claim))
        for path, text in solutions.files(domain, low).items():
            (self.root / path).write_text(text)
        self.assertIn('above the threshold 1',
                      solutions.check(self.root, 'toy', claim)[0])

    def test_a_theorem_and_a_certificate_are_refused(self):
        raw = json.loads(
            solutions.claim_text(self.solution).replace(
                '"statement"', '"theorem": "x", "statement"'))
        with self.assertRaisesRegex(solutions.SolutionError,
                                    'names no theorem'):
            solutions.parse_claim(raw, 'toy', self._CLAIM)


class ReductionTest(fake_repo.TestCase):
    """A solution under the hypothesis of another conjecture."""

    _CLAIM = 'worst_ratio_lower_17_over_12_assuming_big_conjecture'

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        self.solution = solutions.find(self.root, self._CLAIM)

    def test_it_states_the_implication_and_imports_both(self):
        self.assertEqual((self.solution.assuming, self.solution.assumed),
                         ('big_conjecture', 'toy@big_conjecture'))
        self.assertEqual(solutions.check(self.root, 'toy', self._CLAIM), [])
        text = (
            self.root / 'lean/LoopGT/Domains/Toy/Claims/'
            'WorstRatioLower17Over12AssumingBigConjecture.lean').read_text()
        self.assertIn(
            'public import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
            'public import LoopGT.Domains.Toy.Challenges.BigConjecture\n', text)
        self.assertIn(
            '/-- The challenge `worst_ratio`, side `lower`, at the value '
            '`17/12`, if the conjecture of the\nchallenge `big_conjecture` '
            'holds. -/\n'
            'def Stmt_solution : Prop :=\n'
            '  LoopGT.Toy.Challenges.BigConjecture.stmt →\n'
            '    LoopGT.Toy.Challenges.WorstRatio.lower (17 / 12)\n', text)
        self.assertLessEqual(max(map(len, text.splitlines())), 100)

    def test_the_hypothesis_is_a_conjecture(self):
        fake_repo.write_challenge(
            self.root,
            question='big_conjecture',
            record=fake_repo.challenge_record('big_conjecture'))
        self.assertIn('assumes a conjecture',
                      solutions.check(self.root, 'toy', self._CLAIM)[0])
        (self.root / 'domains/toy/challenges/big_conjecture.json').unlink()
        self.assertIn('cannot be read',
                      solutions.check(self.root, 'toy', self._CLAIM)[0])

    def test_malformed_hypotheses_are_refused(self):
        raw = json.loads(solutions.claim_text(self.solution))
        for change in ({
                'assuming': 'worst_ratio'
        }, {
                'assuming': 'Bad'
        }, {
                'certificate': solutions.certificate_path(self._CLAIM)
        }):
            with self.subTest(change=change):
                with self.assertRaises(solutions.SolutionError):
                    solutions.parse_claim({**raw, **change}, 'toy', self._CLAIM)


if __name__ == '__main__':
    unittest.main()
