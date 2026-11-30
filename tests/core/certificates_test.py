"""Tests for loopgt.core.certificates.

And for the demo domain's checkers.
"""

import json
import pathlib
import shutil
import tempfile
import unittest

from loopgt.core import certificates
from loopgt.core import domains

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]

_MATCHING_PENNIES = {
    'row_payoff': [[1, -1], [-1, 1]],
    'col_payoff': [[-1, 1], [1, -1]],
}


class CertificatesTest(unittest.TestCase):
    """Certificate verification against a copy of the demo domain."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        shutil.copytree(_REPO_ROOT / 'domains' / 'demo_nfg',
                        self.root / 'domains' / 'demo_nfg')

    def _write(self, certificate) -> pathlib.Path:
        path = self.root / 'certificate.json'
        text = (certificate
                if isinstance(certificate, str) else json.dumps(certificate))
        path.write_text(text, encoding='utf-8')
        return path

    def _mixed(self, row_strategy, col_strategy, **overrides):
        data = dict(_MATCHING_PENNIES,
                    row_strategy=row_strategy,
                    col_strategy=col_strategy)
        data.update(overrides)
        return {'domain': 'demo_nfg', 'type': 'mixed_nash', 'data': data}

    def test_selftest_demo_domain_passes(self):
        domain = domains.load(self.root, 'demo_nfg')
        self.assertEqual(certificates.selftest(self.root, domain), [])

    def test_selftest_reports_accepted_forgery(self):
        fixtures = self.root / 'domains' / 'demo_nfg' / 'fixtures'
        shutil.copy(fixtures / 'valid' / 'matching_pennies_mixed.json',
                    fixtures / 'forged' / 'actually_valid.json')
        domain = domains.load(self.root, 'demo_nfg')
        problems = certificates.selftest(self.root, domain)
        self.assertEqual(len(problems), 1)
        self.assertIn('should be rejected', problems[0])

    def test_selftest_requires_fixtures_of_both_kinds(self):
        fixtures = self.root / 'domains' / 'demo_nfg' / 'fixtures'
        (fixtures / 'forged' / 'prisoners_dilemma_cooperate.json').unlink()
        domain = domains.load(self.root, 'demo_nfg')
        self.assertEqual(certificates.selftest(self.root, domain),
                         ['type "pure_nash": no forged fixture'])

    def test_verify_file_accepts_exact_equilibrium(self):
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed(['1/2', '1/2'], ['1/2', '1/2'])))
        self.assertTrue(verdict.valid, verdict.reason)
        self.assertEqual(verdict.certificate_type, 'mixed_nash')

    def test_verify_file_rejects_profitable_deviation(self):
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed([1, 0], ['1/2', '1/2'])))
        self.assertFalse(verdict.valid)
        self.assertIn('column player gains', verdict.reason)

    def test_verify_file_rejects_floats(self):
        text = json.dumps(self._mixed(['1/2', '1/2'], ['1/2', '1/2']))
        text = text.replace('"1/2"', '0.5')
        verdict = certificates.verify_file(self.root, self._write(text))
        self.assertFalse(verdict.valid)
        self.assertIn('floating-point', verdict.reason)

    def test_verify_file_rejects_nan(self):
        text = json.dumps(self._mixed(['1/2', '1/2'], ['1/2', '1/2']))
        text = text.replace('"1/2"', 'NaN', 1)
        verdict = certificates.verify_file(self.root, self._write(text))
        self.assertFalse(verdict.valid)

    def test_verify_file_rejects_negative_probability(self):
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed(['3/2', '-1/2'],
                                               ['1/2', '1/2'])))
        self.assertFalse(verdict.valid)
        self.assertIn('negative probability', verdict.reason)

    def test_verify_file_rejects_shape_mismatch(self):
        certificate = self._mixed(['1/2', '1/2'], ['1/2', '1/2'],
                                  col_payoff=[[-1, 1]])
        verdict = certificates.verify_file(self.root, self._write(certificate))
        self.assertFalse(verdict.valid)
        self.assertIn('differ in shape', verdict.reason)

    def test_verify_file_rejects_boolean_numbers(self):
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed([True, False], ['1/2', '1/2'])))
        self.assertFalse(verdict.valid)

    def test_verify_file_rejects_unknown_type_and_domain(self):
        certificate = {'domain': 'demo_nfg', 'type': 'nope', 'data': {}}
        verdict = certificates.verify_file(self.root, self._write(certificate))
        self.assertFalse(verdict.valid)
        self.assertIn('no checker', verdict.reason)
        certificate['domain'] = 'missing_domain'
        verdict = certificates.verify_file(self.root, self._write(certificate))
        self.assertFalse(verdict.valid)

    def test_verify_file_rejects_malformed_files(self):
        for text in ('not json', '[]', '{"domain": "demo_nfg"}'):
            with self.subTest(text=text):
                verdict = certificates.verify_file(self.root, self._write(text))
                self.assertFalse(verdict.valid)

    def test_verify_file_treats_crashing_checker_as_rejection(self):
        checkers = self.root / 'domains' / 'demo_nfg' / 'checkers.py'
        checkers.write_text(
            'def _crash(data):\n'
            '    raise RuntimeError("boom")\n'
            '\n'
            'CHECKERS = {"mixed_nash": _crash}\n',
            encoding='utf-8')
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed(['1/2', '1/2'], ['1/2', '1/2'])))
        self.assertFalse(verdict.valid)
        self.assertIn('checker raised RuntimeError', verdict.reason)

    def test_verify_file_requires_literal_true_from_checker(self):
        checkers = self.root / 'domains' / 'demo_nfg' / 'checkers.py'
        checkers.write_text(
            'CHECKERS = {"mixed_nash": lambda data: ("yes", "truthy")}\n',
            encoding='utf-8')
        verdict = certificates.verify_file(
            self.root, self._write(self._mixed(['1/2', '1/2'], ['1/2', '1/2'])))
        self.assertFalse(verdict.valid)


if __name__ == '__main__':
    unittest.main()
