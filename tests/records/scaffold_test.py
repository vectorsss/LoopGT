"""Tests for loopgt.records.scaffold.

And for loopgt.core.domains.
"""

import pathlib
import tempfile
import unittest

from loopgt.core import certificates
from loopgt.core import domains
from loopgt.records import scaffold
from loopgt.records import sources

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


if __name__ == '__main__':
    unittest.main()
