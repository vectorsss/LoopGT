"""Tests for loopgt.core.freeze."""

import json
import pathlib
import shutil
import subprocess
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


class _LockTestCase(unittest.TestCase):
    """A tree with a sealed unit, its review and a record about it."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name)
        (self.root / 'FROZEN').write_text('tool.py\n')
        (self.root / 'tool.py').write_text('X = 1\n')
        freeze.lock(self.root)
        for name, text in (('a.lean', 'def a := 1\n'), ('review.md',
                                                        'VERDICT: APPROVE\n'),
                           ('m.json', '{}\n'), ('dep.lean', 'def d := 1\n')):
            (self.root / name).write_text(text)
        self.lock = freeze.Lock(
            2, {
                'u': {
                    'files': self._digests('a.lean'),
                    'review': {
                        'file': 'review.md',
                        'sha256': self._sha('review.md')
                    }
                }
            }, {'u/calibration/20270101T000000Z': self._record()})

    def _sha(self, name: str) -> str:
        return freeze.digest(self.root / name)

    def _digests(self, *names: str) -> dict[str, str]:
        return {name: self._sha(name) for name in names}

    def _record(self, **fields) -> dict:
        return {
            'kind': 'calibration',
            'unit': 'u',
            'content': self._digests('a.lean'),
            'imports': self._digests('dep.lean'),
            'files': self._digests('m.json'),
            **fields
        }

    def _write(self, raw: object) -> None:
        (self.root / 'sealed.lock').write_text(json.dumps(raw))


class LockTest(_LockTestCase):
    """Reading, writing and checking ``sealed.lock``."""

    def test_a_missing_or_legacy_lock(self):
        self.assertEqual(freeze.read_lock(self.root), freeze.Lock(1, {}, {}))
        self._write({'units': {'u': {'files': self._digests('a.lean')}}})
        self.assertEqual(
            freeze.read_lock(self.root),
            freeze.Lock(1, {'u': {
                'files': self._digests('a.lean')
            }}, {}))

    def test_write_lock_round_trip(self):
        freeze.write_lock(self.root, self.lock)
        text = (self.root / 'sealed.lock').read_text()
        self.assertEqual(
            text,
            json.dumps(
                {
                    'attestations': self.lock.attestations,
                    'schema': 2,
                    'units': self.lock.units
                },
                indent=2,
                sort_keys=True) + '\n')
        self.assertEqual(freeze.read_lock(self.root), self.lock)
        freeze.write_lock(self.root, freeze.Lock(1, {}, {}))
        self.assertEqual(freeze.read_lock(self.root), freeze.Lock(2, {}, {}))

    def test_the_parse_is_strict(self):
        sha = self._sha('a.lean')
        cases = {
            'not JSON': '{',
            'not an object': [],
            'an unknown section': {
                'units': {},
                'extra': {}
            },
            'no units': {
                'schema': 2,
                'attestations': {}
            },
            'attestations in schema 1': {
                'units': {},
                'attestations': {}
            },
            'schema 2 without attestations': {
                'schema': 2,
                'units': {}
            },
            'schema 3': {
                'schema': 3,
                'units': {},
                'attestations': {}
            },
            'a schema that is text': {
                'schema': '2',
                'units': {},
                'attestations': {}
            },
            'a schema that is a boolean': {
                'schema': True,
                'units': {}
            },
            'a schema that is a float': {
                'schema': 2.0,
                'units': {},
                'attestations': {}
            },
            'units that are not objects': {
                'units': {
                    'u': []
                }
            },
            'attestations that are not objects': {
                'schema': 2,
                'units': {},
                'attestations': {
                    'k': 'x'
                }
            },
            'an entry without files': {
                'units': {
                    'u': {}
                }
            },
            'a digest that is not one': {
                'units': {
                    'u': {
                        'files': {
                            'a.lean': 'aa'
                        }
                    }
                }
            },
            'an upper-case digest': {
                'units': {
                    'u': {
                        'files': {
                            'a.lean': sha.upper()
                        }
                    }
                }
            },
        }
        for name, raw in cases.items():
            with self.subTest(name=name):
                if isinstance(raw, str):
                    (self.root / 'sealed.lock').write_text(raw)
                else:
                    self._write(raw)
                with self.assertRaisesRegex(ValueError, 'unreadable'):
                    freeze.read_lock(self.root)
                self.assertIn('unreadable', ' '.join(freeze.check(self.root)))
        (self.root / 'sealed.lock').write_text('NaN')
        with self.assertRaises(ValueError):
            freeze.read_lock(self.root)

    def test_review_and_attested_files_are_protected(self):
        freeze.write_lock(self.root, self.lock)
        self.assertEqual(freeze.review_files(self.root),
                         self._digests('review.md'))
        self.assertEqual(freeze.attested_files(self.root),
                         self._digests('m.json'))
        self.assertEqual(freeze.protected_files(self.root), [
            'FROZEN', 'a.lean', 'frozen.lock', 'm.json', 'review.md',
            'sealed.lock', 'tool.py'
        ])
        self.assertEqual(freeze.check(self.root), [])
        (self.root / 'review.md').write_text('VERDICT: REVISE\n')
        (self.root / 'm.json').unlink()
        self.assertEqual(
            freeze.check(self.root),
            ['review.md: MODIFIED (review)', 'm.json: missing (attested)'])

    def test_a_record_is_in_force_by_recorded_hashes_alone(self):
        key = 'u/calibration/20270101T000000Z'
        record = self.lock.attestations[key]
        self.assertTrue(
            freeze.record_in_force(self.root, self.lock, key, record))
        # Its unit sealed with other content: out of force, whatever the
        # files.
        other = freeze.Lock(2, {'u': {
            'files': self._digests('dep.lean')
        }}, self.lock.attestations)
        self.assertFalse(freeze.record_in_force(self.root, other, key, record))
        # Frozen with that content instead: in force.
        (self.root / 'FROZEN').write_text('tool.py\na.lean\n')
        freeze.lock(self.root)
        self.assertTrue(freeze.record_in_force(self.root, other, key, record))
        # An import that changed puts it out of force.
        (self.root / 'dep.lean').write_text('def d := 2\n')
        self.assertFalse(
            freeze.record_in_force(self.root, self.lock, key, record))
        self.assertEqual(freeze.attested_files(self.root, self.lock), {})

    def test_a_revoked_or_malformed_record_is_not_in_force(self):
        key = 'u/calibration/20270101T000000Z'
        revoked = freeze.Lock(
            2, self.lock.units, {
                **self.lock.attestations, 'u/revoke/20270102T000000Z': {
                    'kind': 'revoke',
                    'unit': 'u',
                    'revokes': key,
                    'reason': 'Wrong.',
                    'recorded_at': '2027-01-02T00:00:00+00:00'
                }
            })
        self.assertEqual(freeze.revoked(revoked), {key})
        self.assertFalse(
            freeze.record_in_force(self.root, revoked, key,
                                   revoked.attestations[key]))
        for change in ({
                'content': {}
        }, {
                'imports': ['dep.lean']
        }, {
                'content': {
                    'a.lean': 'x'
                }
        }):
            with self.subTest(change=change):
                self.assertFalse(
                    freeze.record_in_force(self.root, self.lock, key,
                                           self._record(**change)))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class LockAgainstRefTest(_LockTestCase):
    """Records are append-only with respect to a trusted revision."""

    def setUp(self):
        super().setUp()
        freeze.write_lock(self.root, self.lock)
        for args in (('init', '-q'), ('add', '-A'),
                     ('-c', 'user.name=t', '-c', 'user.email=t@example.com',
                      'commit', '-q', '-m', 'base')):
            subprocess.run(['git', *args],
                           cwd=self.root,
                           check=True,
                           capture_output=True)

    def test_a_new_record_is_accepted(self):
        record = self._record(kind='review')
        freeze.write_lock(
            self.root,
            freeze.Lock(2, self.lock.units, {
                **self.lock.attestations, 'u/review/20270103T000000Z': record
            }))
        self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'), [])

    def test_a_changed_or_removed_record_is_reported(self):
        key = 'u/calibration/20270101T000000Z'
        for attestations in ({}, {key: self._record(origin='seal')}):
            with self.subTest(attestations=attestations):
                freeze.write_lock(self.root,
                                  freeze.Lock(2, self.lock.units, attestations))
                self.assertEqual(freeze.check_against_ref(self.root, 'HEAD'), [
                    f'sealed.lock: attestation "{key}" differs from revision '
                    'HEAD'
                ])

    def test_a_lower_schema_is_reported(self):
        self._write({'units': self.lock.units})
        self.assertIn('sealed.lock: schema 1 is lower than 2 at revision HEAD',
                      freeze.check_against_ref(self.root, 'HEAD'))


if __name__ == '__main__':
    unittest.main()
