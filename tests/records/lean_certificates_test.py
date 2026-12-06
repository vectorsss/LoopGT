"""Tests for loopgt.records.lean_certificates, and its scaffolds."""

import contextlib
import io
import json
import pathlib
import unittest
from unittest import mock

from loopgt import cli
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import lean_certificates
from loopgt.records import scaffold
from loopgt.records import solution_records
from ci.gate import lean_lint
from tests import fake_repo

_DECLARATION = lean_certificates.Declaration('lower', (('xs', 'size', 'ok'),
                                                       ('row', 'column')))
_CLAIM = 'worst_ratio_lower_17_over_12'
_DATA = f'results/{_CLAIM}/lean_certificate.json'
_PROOF = 'lean/LoopGT/Domains/Toy/Claims/WorstRatioLower17Over12/Proof.lean'


class LiteralTest(unittest.TestCase):
    """Certificate data as a Lean term: data and nothing else."""

    def test_each_kind_of_data(self):
        for value, term in (
            (0, '0'),
            (-4, '(-4)'),
            (12345678901234567890, '12345678901234567890'),
            ('17/12', '(17/12 : Rat)'),
            ('-3/2', '(-3/2 : Rat)'),
            ('5', '(5 : Rat)'),
            (True, 'true'),
            (False, 'false'),
            ([], '[]'),
            ([1, [2, 3]], '[1, [2, 3]]'),
            ({
                'column': 2,
                'row': '1/2'
            }, '⟨(1/2 : Rat), 2⟩'),
            ({
                'ok': True,
                'size': 2,
                'xs': [{
                    'row': 1,
                    'column': 0
                }]
            }, '⟨[⟨1, 0⟩], 2, true⟩'),
        ):
            with self.subTest(value=value):
                self.assertEqual(lean_certificates.literal(value, _DECLARATION),
                                 term)

    def test_anything_but_data_is_refused(self):
        for value, message in (
            (None, 'is not data'),
            (1.5, 'is not data'),
            ('x', 'is not a rational'),
            ('1/0', 'is not a rational'),
            ('01/2', 'is not a rational'),
            ('1/2 : Rat) (by exact foo', 'is not a rational'),
            ('1/2\n', 'is not a rational'),
            ({
                'row': 1
            }, 'no entry of "objects" lists the keys row'),
            ({
                'row': 1,
                'column': 2,
                'extra': 3
            }, 'lists the keys column, extra, row'),
            ({}, 'of an empty object'),
            ([[1, None]], r'data\[0\]\[1\]: null'),
        ):
            with self.subTest(value=value):
                with self.assertRaisesRegex(lean_certificates.CertificateError,
                                            message):
                    lean_certificates.literal(value, _DECLARATION)

    def test_nesting_is_bounded(self):
        value: object = 1
        for _ in range(lean_certificates.MAX_DEPTH):
            value = [value]
        lean_certificates.literal(value, _DECLARATION)
        with self.assertRaisesRegex(lean_certificates.CertificateError,
                                    'nested deeper'):
            lean_certificates.literal([value], _DECLARATION)


def _declaration(side: str = 'lower', **changes) -> dict:
    return {
        'challenge': 'toy@worst_ratio',
        'side': side,
        'objects': [['xs', 'size']],
        **changes
    }


class DeclarationTest(unittest.TestCase):
    """The declaration of a challenge's certificate module."""

    bound = challenges.Challenge('toy', 'worst_ratio', challenges.BOUND, {
        'lower': challenges.Side('RaisesLowerBound', 'Rat', 'x'),
    })
    conjecture = challenges.Challenge('toy', 'worst_ratio',
                                      challenges.CONJECTURE, {})

    def test_a_declaration_names_a_direction_of_its_challenge(self):
        self.assertEqual(
            lean_certificates.parse_declaration(_declaration(), 'x',
                                                self.bound),
            lean_certificates.Declaration('lower', (('xs', 'size'),)))
        self.assertEqual(
            lean_certificates.parse_declaration(_declaration('refutation'), 'x',
                                                self.conjecture).side,
            'refutation')

    def test_malformed_declarations(self):
        for raw, message in (
            ([], 'an object with the keys'),
            ({
                **_declaration(), 'type': 'x'
            }, 'an object with the keys'),
            (_declaration(challenge='toy@other'), 'is toy@worst_ratio'),
            (_declaration('upper'), 'one of lower'),
            (_declaration('refutation'), 'one of lower'),
            (_declaration(objects=[['a', 'a']]), 'distinct field names'),
            (_declaration(objects=[[]]), 'distinct field names'),
            (_declaration(objects=[['a b']]), 'distinct field names'),
            (_declaration(objects=[['a', 'b'], ['b', 'a']]), 'the same keys'),
        ):
            with self.subTest(raw=raw):
                with self.assertRaisesRegex(lean_certificates.CertificateError,
                                            message):
                    lean_certificates.parse_declaration(raw, 'x', self.bound)


def _fill(root: pathlib.Path, data: object, claim: str = _CLAIM) -> None:
    """Gives the data of a solution's certificate."""
    path = root / lean_certificates.data_file(claim)
    path.write_text(json.dumps({**json.loads(path.read_text()), 'data': data}))


class SolutionTest(fake_repo.TestCase):
    """A solution that gives the data of a certificate checked in Lean."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)
        fake_repo.write_certificate_module(self.root)

    def _new(self, side: str = 'lower', value: str | None = '17/12'):
        return scaffold.new_solution(self.root, 'worst_ratio', side, value,
                                     'agent', 'model', True)

    def test_new_solution_writes_a_proof_with_its_records(self):
        written = self._new()
        self.assertEqual([
            path.relative_to(self.root).as_posix() for path in written
        ][-2:], [_DATA, _PROOF])
        solution = solutions.find(self.root, _CLAIM)
        # A proof, like any other: no certificate for a checker, L1.
        self.assertIsNone(solution.certificate)
        self.assertEqual(solutions.check(self.root, 'toy', _CLAIM), [])
        record = json.loads(
            (self.root / f'results/{_CLAIM}/result.json').read_text())
        self.assertEqual((record['trust_level'], record['certificates']),
                         ('L1', []))
        self.assertEqual(
            solution_records.texts(self.root, solution, record['declared']), {
                path.relative_to(self.root).as_posix(): path.read_text()
                for path in written[:-2]
            })
        self.assertEqual(
            json.loads((self.root / _DATA).read_text()), {
                'challenge': 'toy@worst_ratio',
                'side': 'lower',
                'value': '17/12',
                'data': None
            })
        placeholder = (self.root / _PROOF).read_text()
        self.assertIn('certificate-proof worst_ratio_lower_17_over_12',
                      placeholder)
        self.assertEqual(lean_lint.findings(placeholder), [])

    def test_the_proof_is_written_from_the_data(self):
        self._new()
        with self.assertRaisesRegex(lean_certificates.CertificateError,
                                    'empty'):
            lean_certificates.write_proof(self.root, _CLAIM)
        self.assertEqual(
            lean_certificates.problems(self.root,
                                       solutions.find(self.root, _CLAIM)),
            [f'{_DATA}: "data" is empty: give the data of the instance'])
        _fill(self.root, {'size': 3, 'xs': ['1/2'] * 50})
        lean_certificates.write_proof(self.root, _CLAIM)
        proof = (self.root / _PROOF).read_text()
        self.assertIn(
            'public import LoopGT.Domains.Toy.Claims.WorstRatioLower17Over12\n'
            'public import LoopGT.Domains.Toy.Challenges.WorstRatio.'
            'Certificate\n', proof)
        self.assertIn(
            'set_option maxRecDepth 816 in\n'
            'set_option maxHeartbeats 200000 in\n'
            'theorem solution : Stmt_solution :=\n'
            '  LoopGT.Toy.Challenges.WorstRatio.Certificate.check_sound '
            '(17 / 12)\n'
            '    ⟨[(1/2 : Rat), (1/2 : Rat),', proof)
        self.assertIn('(1/2 : Rat)], 3⟩\n    (by decide +kernel)\n', proof)
        self.assertTrue(all(len(line) <= 100 for line in proof.splitlines()))
        self.assertEqual(lean_lint.findings(proof), [])
        self.assertEqual(
            lean_certificates.problems(self.root,
                                       solutions.find(self.root, _CLAIM)), [])

    def test_the_limits_grow_with_the_data(self):
        self._new()
        _fill(self.root, {'size': 3, 'xs': ['1/2'] * 5000})
        lean_certificates.write_proof(self.root, _CLAIM)
        proof = (self.root / _PROOF).read_text()
        # 5000 items, and 65005 characters.
        self.assertIn('set_option maxRecDepth 80016 in\n', proof)
        self.assertIn('set_option maxHeartbeats 650050 in\n', proof)

    def test_a_proof_that_is_not_what_the_data_gives_is_a_problem(self):
        self._new()
        _fill(self.root, {'size': 3, 'xs': ['1/2']})
        lean_certificates.write_proof(self.root, _CLAIM)
        solution = solutions.find(self.root, _CLAIM)
        _fill(self.root, {'size': 3, 'xs': ['2/3']})
        self.assertEqual(lean_certificates.problems(self.root, solution), [
            f'{_PROOF} is not what `python -m loopgt certificate-proof '
            f'{_CLAIM}` writes from {_DATA}'
        ])

    def test_the_data_names_its_solution(self):
        self._new()
        solution = solutions.find(self.root, _CLAIM)
        for key, value, message in (
            ('value', '17/13', 'the solution\'s'),
            ('side', 'upper', 'the solution\'s'),
            ('extra', 1, 'an object with the keys'),
        ):
            with self.subTest(key=key):
                _fill(self.root, {'size': 3, 'xs': []})
                path = self.root / _DATA
                path.write_text(
                    json.dumps({
                        **json.loads(path.read_text()), key: value
                    }))
                with self.assertRaisesRegex(lean_certificates.CertificateError,
                                            message):
                    lean_certificates.proof(self.root, solution)
        (self.root / _DATA).write_text('{"data": 1.5}')
        with self.assertRaisesRegex(lean_certificates.CertificateError,
                                    'floating-point'):
            lean_certificates.proof(self.root, solution)

    def test_another_direction_takes_the_checker_s_certificate(self):
        # The module serves `lower`; `upper` has no certificate at all.
        with self.assertRaisesRegex(domains.DomainError,
                                    'takes no certificate on the side'):
            self._new('upper', '1')
        fake_repo.write_certificate_module(self.root, 'upper')
        self.assertEqual(
            self._new('upper', '1')[-2].name, lean_certificates.DATA_FILE)

    def test_a_reduction_gives_no_certificate(self):
        with self.assertRaisesRegex(domains.DomainError, 'a reduction'):
            scaffold.new_solution(self.root,
                                  'worst_ratio',
                                  'lower',
                                  '17/12',
                                  certificate=True,
                                  assuming='other')

    def test_the_command(self):
        self._new()
        _fill(self.root, {'size': 3, 'xs': ['1/2']})
        output = io.StringIO()
        with contextlib.redirect_stdout(output), \
                mock.patch('loopgt.core.paths.find_root',
                                    return_value=self.root):
            code = cli.main(['certificate-proof', _CLAIM])
        self.assertEqual(code, 0, output.getvalue())
        self.assertIn(f'wrote {_PROOF}', output.getvalue())
        with contextlib.redirect_stdout(output), \
                mock.patch('loopgt.core.paths.find_root',
                                    return_value=self.root):
            code = cli.main(['certificate-proof', 'nothing'])
        self.assertEqual(code, 2)
        self.assertIn('"nothing" is not the claim of a solution',
                      output.getvalue())


class RefutationTest(fake_repo.TestCase):
    """A counterexample to a conjecture, as the data of a certificate."""

    def test_a_refutation_has_no_value(self):
        fake_repo.write_solvable(self.root, kind='conjecture')
        fake_repo.write_certificate_module(self.root, 'refutation')
        written = scaffold.new_solution(self.root,
                                        'worst_ratio',
                                        'refutation',
                                        certificate=True)
        claim = 'worst_ratio_refutation'
        _fill(self.root, {'size': 1, 'xs': ['-1']}, claim)
        lean_certificates.write_proof(self.root, claim)
        proof = written[-1].read_text()
        self.assertIn(
            'theorem solution : Stmt_solution :=\n'
            '  LoopGT.Toy.Challenges.WorstRatio.Certificate.check_sound\n'
            '    ⟨[(-1 : Rat)], 1⟩\n    (by decide +kernel)\n', proof)
        self.assertEqual(
            lean_certificates.problems(self.root,
                                       solutions.find(self.root, claim)), [])


class ChallengeScaffoldTest(fake_repo.TestCase):
    """``new-challenge --certificate`` writes a module to fill in."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)

    def test_a_bound_and_a_conjecture(self):
        for kind, side, statement in (
            ('bound', 'lower', 'theorem check_sound (c : Int) (d : Data) '
             '(h : check c d = true) :\n    lower c := by'),
            ('conjecture', 'refutation', 'theorem check_sound (d : Data) '
             '(h : check d = true) :\n    ¬ stmt := by'),
        ):
            with self.subTest(kind=kind):
                written = scaffold.new_challenge(self.root, 'toy',
                                                 'worst_ratio', kind, 'Int',
                                                 side)
                self.assertEqual([
                    path.relative_to(self.root).as_posix() for path in written
                ][-2:], [
                    fake_repo.CERTIFICATE_DECLARATION,
                    fake_repo.CERTIFICATE_MODULE
                ])
                lean = written[-1].read_text()
                self.assertIn(statement, lean)
                self.assertIn(
                    'namespace LoopGT.Toy.Challenges.WorstRatio.Certificate\n',
                    lean)
                self.assertNotIn('__', lean)
                self.assertEqual(lean_lint.findings(lean), [])
                # Its baselines are still empty, so it does not load.
                found = challenges.Challenge(
                    'toy', 'worst_ratio', kind,
                    {'lower': challenges.Side('RaisesLowerBound', 'Int', '')}
                    if kind == 'bound' else {})
                self.assertEqual(
                    lean_certificates.load_declaration(self.root, found),
                    lean_certificates.Declaration(side, (('entries',),)))
                for path in written:
                    path.unlink()

    def test_a_direction_of_another_kind_is_refused(self):
        with self.assertRaisesRegex(domains.DomainError, 'not on refutation'):
            scaffold.new_challenge(self.root,
                                   'toy',
                                   'worst_ratio',
                                   certificate='refutation')


if __name__ == '__main__':
    unittest.main()
