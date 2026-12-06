"""Tests for loopgt.records.scaffold.

And for loopgt.core.domains.
"""

import json
import pathlib
import tempfile
import unittest

from loopgt.core import certificates
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import ledger
from loopgt.records import scaffold
from loopgt.records import solution_records
from loopgt.records import sources
from ci.gate import lean_lint
from tests import fake_repo

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]


class ScaffoldTest(unittest.TestCase):
    """Creating a domain pack from the templates."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'lean').mkdir()
        (self.root / 'lean' /
         'LoopGT.lean').write_text('module\n\npublic import LoopGT.Core\n')

    def test_camel_case(self):
        self.assertEqual(scaffold.camel_case('opinion_poa'), 'OpinionPoa')
        self.assertEqual(scaffold.camel_case('hk'), 'Hk')

    def test_new_domain_creates_loadable_pack(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        domain = domains.load(self.root, 'opinion_poa')
        self.assertEqual(domain.lean_module, 'LoopGT.Domains.OpinionPoa')
        self.assertEqual(
            [(target.kind, target.theorem) for target in domain.targets],
            [('nonempty', 'LoopGT.OpinionPoa.familyNonempty'),
             ('calibration', 'LoopGT.OpinionPoa.calibrationExample')])
        self.assertEqual(domains.list_names(self.root), ['opinion_poa'])
        self.assertEqual(certificates.load_checkers(domain), {})
        self.assertEqual(certificates.selftest(self.root, domain), [])

    def test_new_domain_has_a_list_of_sources_to_fill_in(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        self.assertEqual(sources.model_problems(self.root, ['opinion_poa']),
                         ['domains/opinion_poa/sources.json: lists no source'])

    def test_new_domain_has_no_checkers_unless_asked(self):
        written = scaffold.new_domain(self.root, 'opinion_poa')
        pack = self.root / 'domains' / 'opinion_poa'
        self.assertFalse((pack / 'checkers.py').exists())
        self.assertFalse((pack / 'fixtures').exists())
        self.assertFalse(any('checkers' in path.name for path in written))

    def test_new_domain_with_checkers(self):
        scaffold.new_domain(self.root, 'opinion_poa', checkers=True)
        pack = self.root / 'domains' / 'opinion_poa'
        checkers = (pack / 'checkers.py').read_text()
        self.assertIn('``opinion_poa``', checkers)
        self.assertNotIn('__NAME__', checkers)
        self.assertTrue((pack / 'fixtures' / 'valid').is_dir())
        self.assertTrue((pack / 'fixtures' / 'forged').is_dir())
        domain = domains.load(self.root, 'opinion_poa')
        self.assertEqual(certificates.load_checkers(domain), {})
        self.assertEqual(certificates.selftest(self.root, domain), [])

    def test_new_domain_writes_lean_files_and_root_import(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        lean = self.root / 'lean'
        domain = lean / 'LoopGT' / 'Domains' / 'OpinionPoa'
        setup = domain / 'Setup.lean'
        self.assertIn('namespace LoopGT.OpinionPoa', setup.read_text())
        self.assertNotIn('__', setup.read_text())
        self.assertTrue(
            (lean / 'LoopGT' / 'Domains' / 'OpinionPoa.lean').is_file())
        self.assertEqual((lean / 'LoopGT.lean').read_text(), 'module\n\n'
                         'public import LoopGT.Core\n'
                         'public import LoopGT.Domains.OpinionPoa\n')

    def test_new_domain_refuses_existing_and_invalid_names(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        with self.assertRaises(domains.DomainError):
            scaffold.new_domain(self.root, 'opinion_poa')
        for name in ('Opinion', '1abc', 'a-b', '../x', ''):
            with self.subTest(name=name):
                with self.assertRaises(domains.DomainError):
                    scaffold.new_domain(self.root, name)

    def test_claim_namespace(self):
        self.assertEqual(
            scaffold.claim_namespace('opinion_poa', 'better_bound'),
            'LoopGT.OpinionPoa.BetterBound')

    def test_new_claim_writes_its_own_files_in_its_namespace(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        written = scaffold.new_claim(self.root, 'opinion_poa', 'better_bound')
        claims = self.root.joinpath('lean', 'LoopGT', 'Domains', 'OpinionPoa',
                                    'Claims')
        self.assertEqual(written, [
            self.root / 'domains' / 'opinion_poa' / 'claims' /
            'better_bound.json', claims / 'BetterBound.lean',
            claims / 'BetterBound' / 'Proof.lean'
        ])
        namespace = 'LoopGT.OpinionPoa.BetterBound'
        target = domains.load(self.root, 'opinion_poa').targets[-1]
        self.assertEqual(
            (target.theorem, target.statement, target.unit),
            (f'{namespace}.betterBound', f'{namespace}.Stmt_betterBound',
             'opinion_poa:better_bound'))
        statement = (claims / 'BetterBound.lean').read_text()
        proof = (claims / 'BetterBound' / 'Proof.lean').read_text()
        for text in (statement, proof):
            self.assertNotIn('__', text)
            self.assertIn(f'\nnamespace {namespace}\n', text)
        self.assertIn('public import LoopGT.Domains.OpinionPoa.Setup\n',
                      statement)
        self.assertIn('def Stmt_betterBound : Prop :=', statement)
        self.assertIn(
            'public import LoopGT.Domains.OpinionPoa.Claims.'
            'BetterBound\n', proof)
        self.assertIn('theorem betterBound : Stmt_betterBound := by', proof)

    def test_new_claim_refuses_existing_and_invalid_names(self):
        scaffold.new_domain(self.root, 'opinion_poa')
        scaffold.new_claim(self.root, 'opinion_poa', 'better_bound')
        with self.assertRaises(domains.DomainError):
            scaffold.new_claim(self.root, 'opinion_poa', 'better_bound')
        for name in ('BetterBound', '1abc', '../x', ''):
            with self.subTest(name=name):
                with self.assertRaises(domains.DomainError):
                    scaffold.new_claim(self.root, 'opinion_poa', name)
        with self.assertRaises(domains.DomainError):
            scaffold.new_claim(self.root, 'no_such_domain', 'other')


class ChallengeScaffoldTest(unittest.TestCase):
    """Scaffolding the challenge of an open question."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'lean').mkdir()
        (self.root / 'lean' /
         'LoopGT.lean').write_text('module\n\npublic import LoopGT.Core\n')
        scaffold.new_domain(self.root, 'opinion_poa')
        fake_repo.write_question(self.root, 'opinion_poa', 'worst_ratio')

    def test_a_bound_has_both_sides_and_empty_baselines(self):
        written = scaffold.new_challenge(self.root, 'opinion_poa',
                                         'worst_ratio')
        self.assertEqual(
            [path.relative_to(self.root).as_posix() for path in written], [
                'domains/opinion_poa/challenges/worst_ratio.json',
                'lean/LoopGT/Domains/OpinionPoa/Challenges/WorstRatio.lean',
                'domains/opinion_poa/challenges/worst_ratio/calibration.json',
                'lean/LoopGT/Domains/OpinionPoa/Challenges/WorstRatio/'
                'Calibration.lean'
            ])
        with self.assertRaisesRegex(challenges.ChallengeError, 'baseline'):
            challenges.load(self.root, 'opinion_poa', 'worst_ratio')
        # The JSON file states the challenge alone; the calibration lists
        # its targets beside it, none yet.
        self.assertNotIn('calibration', json.loads(written[0].read_text()))
        self.assertFalse(
            challenges.legacy_calibration(self.root, 'opinion_poa',
                                          'worst_ratio'))
        self.assertEqual(json.loads(written[2].read_text()), {
            'challenge': 'opinion_poa@worst_ratio',
            'targets': []
        })
        self.assertEqual(challenges.ids(self.root / 'domains/opinion_poa'),
                         ['worst_ratio'])
        calibration = written[3].read_text()
        self.assertIn(
            'public import LoopGT.Domains.OpinionPoa.Challenges.WorstRatio\n',
            calibration)
        self.assertIn(
            'namespace LoopGT.OpinionPoa.Challenges.WorstRatio.Calibration\n',
            calibration)
        self.assertNotIn('__', calibration)
        self.assertEqual(lean_lint.findings(calibration), [])
        lean = written[1].read_text()
        self.assertIn('public import LoopGT.Domains.OpinionPoa.Setup', lean)
        self.assertIn('namespace LoopGT.OpinionPoa.Challenges.WorstRatio', lean)
        self.assertIn('def lower (c : Rat) : Prop', lean)
        self.assertIn('def upper (c : Rat) : Prop', lean)
        self.assertNotIn('__', lean)
        self.assertEqual(lean_lint.findings(lean), [])

    def test_a_conjecture_defines_its_statement(self):
        written = scaffold.new_challenge(self.root,
                                         'opinion_poa',
                                         'worst_ratio',
                                         kind=challenges.CONJECTURE)
        found = challenges.load(self.root, 'opinion_poa', 'worst_ratio')
        self.assertEqual(found.kind, challenges.CONJECTURE)
        # The calibration is empty, so it lacks every kind it needs.
        self.assertEqual(found.calibration, ())
        self.assertEqual(len(challenges.calibration_problems(found)), 2)
        lean = written[1].read_text()
        self.assertIn('def stmt : Prop', lean)
        self.assertNotIn('__', lean)
        self.assertEqual(lean_lint.findings(lean), [])

    def test_the_value_type_is_chosen(self):
        written = scaffold.new_challenge(self.root,
                                         'opinion_poa',
                                         'worst_ratio',
                                         value_type='Nat')
        self.assertIn('def lower (c : Nat) : Prop', written[1].read_text())

    def test_only_an_open_question_gets_a_challenge(self):
        fake_repo.write_question(self.root,
                                 'opinion_poa',
                                 'settled',
                                 status='known',
                                 number=2)
        for question in ('settled', 'unknown'):
            with self.subTest(question=question):
                with self.assertRaisesRegex(domains.DomainError, 'not an open'):
                    scaffold.new_challenge(self.root, 'opinion_poa', question)

    def test_refuses_an_existing_challenge_and_bad_choices(self):
        scaffold.new_challenge(self.root, 'opinion_poa', 'worst_ratio')
        with self.assertRaisesRegex(domains.DomainError, 'already exists'):
            scaffold.new_challenge(self.root, 'opinion_poa', 'worst_ratio')
        with self.assertRaisesRegex(domains.DomainError, 'not a kind'):
            scaffold.new_challenge(self.root, 'opinion_poa', 'worst_ratio',
                                   'theorem')
        with self.assertRaisesRegex(domains.DomainError, 'not a type'):
            scaffold.new_challenge(self.root,
                                   'opinion_poa',
                                   'worst_ratio',
                                   value_type='Real')


class SolutionScaffoldTest(fake_repo.TestCase):
    """Scaffolding a solution of a sealed challenge."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)

    def test_a_bound_writes_its_claim_records_and_proof(self):
        written = scaffold.new_solution(self.root, 'worst_ratio', 'upper',
                                        '-3/2', 'agent 1', 'model-x')
        claim = 'worst_ratio_upper_minus_3_over_2'
        self.assertEqual([
            path.relative_to(self.root).as_posix() for path in written
        ], [
            f'domains/toy/claims/{claim}.json',
            'lean/LoopGT/Domains/Toy/Claims/WorstRatioUpperMinus3Over2.lean',
            f'results/{claim}/result.json',
            f'results/{claim}/claim.md',
            f'results/{claim}/summary.md',
            'lean/LoopGT/Domains/Toy/Claims/WorstRatioUpperMinus3Over2/'
            'Proof.lean',
        ])
        self.assertEqual(solutions.check(self.root, 'toy', claim), [])
        proof = written[-1].read_text()
        module = 'LoopGT.Domains.Toy.Claims.WorstRatioUpperMinus3Over2'
        self.assertIn(f'public import {module}', proof)
        self.assertIn('theorem solution : Stmt_solution := by\n  sorry', proof)
        for path in written[1], written[-1]:
            self.assertEqual(lean_lint.findings(path.read_text()), [])
        record = json.loads(written[2].read_text())
        self.assertEqual((record['status'], record['trust_level'],
                          record['solves'], record['declared']),
                         ('candidate', 'L1', {
                             'challenge': 'toy@worst_ratio',
                             'side': 'upper',
                             'value': '-3/2'
                         }, {
                             'agent': 'agent 1',
                             'model': 'model-x'
                         }))
        self.assertEqual(
            solution_records.texts(self.root, solutions.find(self.root, claim),
                                   record['declared']),
            {
                path.relative_to(self.root).as_posix(): path.read_text()
                for path in written[:-1]
            })

    def test_a_conjecture_is_proved_or_refuted(self):
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(kind='conjecture'))
        seal.unseal(self.root, 'toy@worst_ratio')
        seal.seal(self.root,
                  'toy@worst_ratio',
                  fake_repo.review(self.root, 'toy@worst_ratio').run_id,
                  runner=fake_repo.lean_from_proved_file)
        written = scaffold.new_solution(self.root, 'worst_ratio', 'refutation')
        self.assertIn('¬ LoopGT.Toy.Challenges.WorstRatio.stmt',
                      written[1].read_text())
        with self.assertRaisesRegex(domains.DomainError, 'not by lower'):
            scaffold.new_solution(self.root, 'worst_ratio', 'lower', '1')

    def test_refusals(self):
        for args, message in (
            (('nowhere', 'lower', '1'), 'no register'),
            (('worst_ratio', 'proof', None), 'not by proof'),
            (('worst_ratio', 'lower', '2/4'), 'lowest terms'),
            (('worst_ratio', 'lower', None), 'not a value'),
        ):
            with self.subTest(args=args):
                with self.assertRaisesRegex(domains.DomainError, message):
                    scaffold.new_solution(self.root, *args)
        scaffold.new_solution(self.root, 'worst_ratio', 'lower', '2')
        with self.assertRaisesRegex(domains.DomainError, 'already exists'):
            scaffold.new_solution(self.root, 'worst_ratio', 'lower', '2')
        seal.unseal(self.root, 'toy@worst_ratio')
        with self.assertRaisesRegex(domains.DomainError, 'is a draft'):
            scaffold.new_solution(self.root, 'worst_ratio', 'lower', '3')

    def test_the_type_of_a_side(self):
        fake_repo.write_challenge(
            self.root,
            record={
                'question': 'worst_ratio',
                'kind': 'bound',
                'lower': {
                    'predicate': 'RaisesLowerBound',
                    'type': 'Nat',
                    'baseline': fake_repo.BASELINE
                },
                'calibration': fake_repo.calibration_record()
            })
        seal.unseal(self.root, 'toy@worst_ratio')
        seal.seal(self.root,
                  'toy@worst_ratio',
                  fake_repo.review(self.root, 'toy@worst_ratio').run_id,
                  runner=fake_repo.lean_from_proved_file)
        for value in ('1/2', '-1'):
            with self.subTest(value=value):
                with self.assertRaisesRegex(domains.DomainError, 'Nat'):
                    scaffold.new_solution(self.root, 'worst_ratio', 'lower',
                                          value)

    def test_declared(self):
        self.assertEqual(
            solution_records.declared_problems({
                'agent': 'a',
                'model': 'm'
            }), [])
        for value in (None, {
                'agent': 'a'
        }, {
                'agent': 'a\nb',
                'model': 'm'
        }, {
                'agent': 'a' * 101,
                'model': 'm'
        }):
            with self.subTest(value=value):
                self.assertTrue(solution_records.declared_problems(value))


class DomainsTest(unittest.TestCase):
    """Loading domain manifests."""

    def test_load_demo_domain(self):
        domain = domains.load(_REPO_ROOT, 'demo_nfg')
        self.assertEqual(domain.lean_module, 'LoopGT.Domains.DemoNfg')
        self.assertEqual([target.kind for target in domain.targets],
                         ['nonempty', 'calibration', 'calibration'])
        self.assertEqual({target.unit for target in domain.targets},
                         {'demo_nfg'})
        self.assertIn('demo_nfg', domains.list_names(_REPO_ROOT))

    def test_load_missing_domain_raises(self):
        with self.assertRaises(domains.DomainError):
            domains.load(_REPO_ROOT, 'does_not_exist')


class CertificateScaffoldTest(fake_repo.TestCase):
    """Scaffolding a solution that gives a certificate."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root, certified=True)

    def test_it_writes_a_certificate_in_place_of_a_proof(self):
        written = scaffold.new_solution(self.root,
                                        'worst_ratio',
                                        'lower',
                                        '17/12',
                                        certificate=True)
        claim = 'worst_ratio_lower_17_over_12'
        self.assertEqual(written[-1].relative_to(self.root).as_posix(),
                         f'results/{claim}/certificate.json')
        self.assertFalse(any('Proof.lean' in str(path) for path in written))
        certificate = json.loads(written[-1].read_text())
        self.assertEqual(
            (certificate['domain'], certificate['type'], certificate['data']),
            ('toy', 'big_instance', {
                'value': '17/12'
            }))
        record = json.loads(
            (self.root / f'results/{claim}/result.json').read_text())
        self.assertEqual((record['trust_level'], record['lean_theorem'],
                          record['certificates']),
                         ('L4', None, [f'results/{claim}/certificate.json']))
        self.assertIn('trust level L4',
                      (self.root / f'results/{claim}/summary.md').read_text())

    def test_refusals(self):
        with self.assertRaisesRegex(domains.DomainError, 'above the threshold'):
            scaffold.new_solution(self.root,
                                  'worst_ratio',
                                  'lower',
                                  '1',
                                  certificate=True)
        with self.assertRaisesRegex(domains.DomainError,
                                    'takes no certificate'):
            scaffold.new_solution(self.root,
                                  'worst_ratio',
                                  'upper',
                                  '5',
                                  certificate=True)


class ReductionScaffoldTest(fake_repo.TestCase):
    """Scaffolding a reduction, and its hypothesis if it has no challenge."""

    def setUp(self):
        super().setUp()
        fake_repo.write_solvable(self.root)

    def test_it_drafts_a_new_hypothesis_first(self):
        written = scaffold.new_solution(self.root,
                                        'worst_ratio',
                                        'upper',
                                        '2',
                                        assuming='big_conjecture')
        paths = [path.relative_to(self.root).as_posix() for path in written]
        self.assertEqual(paths[:2], [
            'domains/toy/challenges/big_conjecture.json',
            'lean/LoopGT/Domains/Toy/Challenges/BigConjecture.lean'
        ])
        hypothesis = challenges.load(self.root, 'toy', 'big_conjecture')
        self.assertEqual(hypothesis.kind, challenges.CONJECTURE)
        self.assertIn('def stmt : Prop', written[1].read_text())
        record = json.loads(
            (self.root / 'results/worst_ratio_upper_2_assuming_big_conjecture/'
             'result.json').read_text())
        self.assertEqual(record['title'],
                         'Q1: upper bound 2, assuming big_conjecture')
        self.assertEqual(record['solves']['assuming'], 'toy@big_conjecture')
        for path in written:
            if path.suffix == '.lean':
                self.assertEqual(lean_lint.findings(path.read_text()), [], path)
                self.assertLessEqual(
                    max(map(len,
                            path.read_text().splitlines())), 100, path)

    def test_a_long_title_leaves_the_value_out(self):
        hypothesis = 'a_conjecture_whose_id_is_forty_long_xyzw'
        value = '1234567890123456789013/3'
        self.assertEqual((len(hypothesis), len(value)), (40, 24))
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              value,
                              assuming=hypothesis)
        claim = solutions.claim_name('worst_ratio', 'lower',
                                     solutions.parse_value(value), hypothesis)
        record = json.loads(
            (self.root / 'results' / claim / 'result.json').read_text())
        self.assertEqual(record['title'], f'Q1: lower, assuming {hypothesis}')
        self.assertIn(value, record['claim'])
        self.assertIsNone(ledger.title_problem(record['title']))

    def test_an_existing_hypothesis_is_used_as_it_is(self):
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'upper',
                              '2',
                              assuming='big_conjecture')
        written = scaffold.new_solution(self.root,
                                        'worst_ratio',
                                        'upper',
                                        '3/2',
                                        assuming='big_conjecture')
        self.assertFalse(any('Challenges' in str(path) for path in written[:2]))

    def test_refusals(self):
        fake_repo.write_question(self.root, question='registered', number=2)
        for kwargs, message in (
            ({
                'assuming': 'registered'
            }, 'without a challenge'),
            ({
                'assuming': 'worst_ratio'
            }, 'another question'),
        ):
            with self.subTest(kwargs=kwargs):
                with self.assertRaisesRegex(domains.DomainError, message):
                    scaffold.new_solution(self.root, 'worst_ratio', 'lower',
                                          '2', **kwargs)
        fake_repo.write_challenge(self.root,
                                  question='bounded',
                                  record=fake_repo.challenge_record('bounded'))
        with self.assertRaisesRegex(domains.DomainError,
                                    'assumes a conjecture'):
            scaffold.new_solution(self.root,
                                  'worst_ratio',
                                  'lower',
                                  '2',
                                  assuming='bounded')


if __name__ == '__main__':
    unittest.main()
