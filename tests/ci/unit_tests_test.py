"""Tests for ci.unit_tests, on small test folders that it really runs."""

import io
import pathlib
import tempfile
import unittest

from ci import unit_tests

_PASSES = '''import unittest


class PassesTest(unittest.TestCase):

    def test_one(self):
        self.assertTrue(True)

    def test_two(self):
        self.assertTrue(True)
'''

_FAILS = '''import unittest


class FailsTest(unittest.TestCase):

    def test_one(self):
        self.fail('the reason it fails')
'''

_SKIPPED = '''import unittest


class SkippedTest(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        raise unittest.SkipTest('nothing to run it with')

    def test_one(self):
        self.fail('never run')
'''


class UnitTestsTest(unittest.TestCase):
    """The test modules of a folder, run several at the same time."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)

    def _write(self, **files: str) -> None:
        """Writes test modules, named ``<package>__<module>``."""
        for name, text in files.items():
            path = self.root.joinpath('tests', *name.split('__'))
            path = path.with_suffix('.py')
            path.parent.mkdir(parents=True, exist_ok=True)
            for folder in (path.parent, self.root / 'tests'):
                (folder / '__init__.py').write_text('', encoding='utf-8')
            path.write_text(text, encoding='utf-8')

    def _run(self, jobs: int = 2) -> tuple[int, str]:
        out = io.StringIO()
        code = unit_tests.run(self.root, jobs, out)
        return code, out.getvalue()

    def test_the_modules_are_the_test_files_below_tests(self):
        self._write(b__second_test=_PASSES,
                    a__first_test=_PASSES,
                    a__helper=_PASSES,
                    a__deep__third_test=_PASSES)
        (self.root / 'other_test.py').write_text(_PASSES, encoding='utf-8')
        self.assertEqual(unit_tests.modules(self.root), [
            'tests.a.deep.third_test', 'tests.a.first_test',
            'tests.b.second_test'
        ])

    def test_the_slowest_modules_start_first(self):
        self._write(a__first_test=_PASSES,
                    pipelines__paper_solve_test=_PASSES,
                    pipelines__paper_test=_PASSES,
                    z__last_test=_PASSES)
        self.assertEqual(unit_tests.modules(self.root), [
            'tests.pipelines.paper_test', 'tests.pipelines.paper_solve_test',
            'tests.a.first_test', 'tests.z.last_test'
        ])

    def test_modules_that_pass_pass(self):
        self._write(a__first_test=_PASSES, b__second_test=_PASSES)
        code, output = self._run()
        self.assertEqual(code, 0)
        self.assertIn('ok   tests.a.first_test: 2 tests', output)
        self.assertIn('Ran 4 tests of 2 modules', output)
        self.assertEqual(output.splitlines()[-1], 'OK')

    def test_a_module_that_fails_fails_the_run_and_shows_its_output(self):
        self._write(a__first_test=_PASSES, a__second_test=_FAILS)
        code, output = self._run()
        self.assertEqual(code, 1)
        self.assertIn('FAIL tests.a.second_test: exit code 1', output)
        self.assertIn('the reason it fails', output)
        self.assertIn('ok   tests.a.first_test', output)
        self.assertEqual(output.splitlines()[-1],
                         'FAILED: 1 modules: tests.a.second_test')

    def test_a_module_that_does_not_load_fails(self):
        self._write(a__first_test='import no_such_module\n')
        code, output = self._run()
        self.assertEqual(code, 1)
        self.assertIn('no_such_module', output)

    def test_a_module_whose_tests_are_skipped_passes(self):
        self._write(a__first_test=_SKIPPED)
        code, output = self._run()
        self.assertEqual(code, 0, output)

    def test_no_module_fails(self):
        (self.root / 'tests').mkdir()
        code, output = self._run()
        self.assertEqual(code, 1)
        self.assertIn('no test module found', output)

    def test_one_job_runs_the_same_modules(self):
        self._write(a__first_test=_PASSES, a__second_test=_FAILS)
        code, output = self._run(jobs=1)
        self.assertEqual(code, 1)
        self.assertIn('Ran 3 tests of 2 modules', output)


if __name__ == '__main__':
    unittest.main()
