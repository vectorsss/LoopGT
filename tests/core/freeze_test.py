"""Tests for loopgt.core.freeze."""

import pathlib
import tempfile
import unittest

from loopgt.core import freeze


class FreezeTest(unittest.TestCase):
    """Locking and checking a small frozen tree."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'spec').mkdir()
        (self.root / 'spec' / 'a.lean').write_text('def a := 1\n')
        (self.root / 'spec' / 'b.lean').write_text('def b := 2\n')
        (self.root / 'tool.py').write_text('X = 1\n')
        (self.root / 'FROZEN').write_text('# comment\n'
                                          'tool.py  # trailing comment\n'
                                          '\n'
                                          'spec/\n')

    def test_read_entries_strips_comments_and_blanks(self):
        self.assertEqual(freeze.read_entries(self.root), ['tool.py', 'spec/'])

    def test_expand_entries_handles_files_directories_and_globs(self):
        self.assertEqual(freeze.expand_entries(self.root, ['tool.py', 'spec/']),
                         ['spec/a.lean', 'spec/b.lean', 'tool.py'])
        self.assertEqual(freeze.expand_entries(self.root, ['spec/a*.lean']),
                         ['spec/a.lean'])

    def test_expand_entries_ignores_bytecode_caches(self):
        cache = self.root / 'spec' / '__pycache__'
        cache.mkdir()
        (cache / 'a.cpython-311.pyc').write_bytes(b'\x00')
        self.assertEqual(freeze.expand_entries(self.root, ['spec/']),
                         ['spec/a.lean', 'spec/b.lean'])

    def test_check_without_lock_reports_missing_lock(self):
        problems = freeze.check(self.root)
        self.assertEqual(len(problems), 1)
        self.assertIn('frozen.lock is missing', problems[0])

    def test_check_after_lock_is_clean(self):
        self.assertEqual(freeze.lock(self.root), 3)
        self.assertEqual(freeze.check(self.root), [])

    def test_check_detects_modified_file(self):
        freeze.lock(self.root)
        (self.root / 'tool.py').write_text('X = 2\n')
        self.assertEqual(freeze.check(self.root), ['tool.py: MODIFIED'])

    def test_check_detects_deleted_file(self):
        freeze.lock(self.root)
        (self.root / 'tool.py').unlink()
        self.assertEqual(freeze.check(self.root), ['tool.py: missing'])

    def test_check_detects_new_file_in_frozen_directory(self):
        freeze.lock(self.root)
        (self.root / 'spec' / 'c.lean').write_text('def c := 3\n')
        self.assertEqual(freeze.check(self.root),
                         ['spec/c.lean: frozen but not locked'])

    def test_check_detects_removed_file_in_frozen_directory(self):
        freeze.lock(self.root)
        (self.root / 'spec' / 'b.lean').unlink()
        self.assertEqual(freeze.check(self.root),
                         ['spec/b.lean: locked but no longer frozen'])

    def test_lock_refuses_missing_listed_file(self):
        (self.root / 'tool.py').unlink()
        with self.assertRaises(FileNotFoundError):
            freeze.lock(self.root)


if __name__ == '__main__':
    unittest.main()
