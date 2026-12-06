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
                           ('m.json', '{}\n'), ('dep.lean', 'def d := 1\n'),
                           ('m_review.md', 'Fine.\n\nVERDICT: APPROVE\n')):
            (self.root / name).write_text(text)
        self.lock = freeze.Lock(
            2, {
                'u': {
                    'files': self._digests('a.lean'),
                    'imports': {},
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
        """A record about ``u``: its material ``m.json`` imports
        ``dep.lean``, and ``m_review.md`` is its review."""
        return {
            'kind': 'calibration',
            'unit': 'u',
            'origin': 'attest',
            'recorded_at': '2027-01-01T00:00:00+00:00',
            'content': self._digests('a.lean'),
            'imports': self._digests('dep.lean'),
            'files': self._digests('m.json'),
            'review': {
                'run_id': '20270101T000000Z-setup_reviewer-fake-0',
                'backend': 'fake',
                'model': None,
                'endpoint': None,
                'file': 'm_review.md',
                'sha256': self._sha('m_review.md')
            },
            'audit': {
                'proofs': self._digests('dep.lean'),
                'proved': {
                    'u.t': ['propext']
                }
            },
            **fields
        }

    def _write(self, raw: object) -> None:
        (self.root / 'sealed.lock').write_text(json.dumps(raw))


class LockTest(_LockTestCase):
    """Reading, writing and checking ``sealed.lock``."""

    def test_a_missing_lock_is_empty_and_one_of_schema_1_unreadable(self):
        self.assertEqual(freeze.read_lock(self.root), freeze.Lock(2, {}, {}))
        entry = {'files': self._digests('a.lean'), 'imports': {}}
        # Schema 1, which the one migration of the seals replaced: no
        # schema and no records, seals without imports, and the audit of a
        # calibration inside a seal.
        for raw in ({
                'units': {
                    'u': entry
                }
        }, {
                'schema': 1,
                'units': {
                    'u': entry
                }
        }, {
                'schema': 2,
                'units': {
                    'u': {
                        'files': entry['files']
                    }
                },
                'attestations': {}
        }, {
                'schema': 2,
                'units': {
                    'u': dict(entry, calibration={'u.t': []})
                },
                'attestations': {}
        }):
            with self.subTest(raw=raw):
                self._unreadable(raw)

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
                'schema': 2,
                'units': {},
                'attestations': {},
                'extra': {}
            },
            'no units': {
                'schema': 2,
                'attestations': {}
            },
            'no schema': {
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
                'units': {},
                'attestations': {}
            },
            'a schema that is a float': {
                'schema': 2.0,
                'units': {},
                'attestations': {}
            },
            'units that are not objects': {
                'schema': 2,
                'units': {
                    'u': []
                },
                'attestations': {}
            },
            'attestations that are not objects': {
                'schema': 2,
                'units': {},
                'attestations': {
                    'k': 'x'
                }
            },
            'an entry without files': {
                'schema': 2,
                'units': {
                    'u': {
                        'imports': {}
                    }
                },
                'attestations': {}
            },
            'a digest that is not one': {
                'schema': 2,
                'units': {
                    'u': {
                        'files': {
                            'a.lean': 'aa'
                        },
                        'imports': {}
                    }
                },
                'attestations': {}
            },
            'an upper-case digest': {
                'schema': 2,
                'units': {
                    'u': {
                        'files': {
                            'a.lean': sha.upper()
                        },
                        'imports': {}
                    }
                },
                'attestations': {}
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

    def _unreadable(self, raw: object) -> None:
        """Checks that a lock does not read, and that no reader crashes on
        it: each reports it, or treats it as no lock."""
        if isinstance(raw, str):
            (self.root / 'sealed.lock').write_text(raw)
        else:
            self._write(raw)
        with self.assertRaisesRegex(ValueError, 'unreadable'):
            freeze.read_lock(self.root)
        self.assertIn('unreadable', ' '.join(freeze.check(self.root)))
        self.assertEqual(freeze.protected_files(self.root),
                         ['FROZEN', 'frozen.lock', 'sealed.lock', 'tool.py'])
        self.assertIn('sealed.lock', freeze.snapshot(self.root))
        with self.assertRaisesRegex(ValueError, 'unreadable'):
            freeze.attested_files(self.root)

    def test_the_parse_of_records_is_strict(self):
        record = self._record()
        revoke = {
            'kind': 'revoke',
            'unit': 'u',
            'revokes': 'u/calibration/20270101T000000Z',
            'reason': 'Wrong.',
            'recorded_at': '2027-01-02T00:00:00+00:00'
        }
        cases = {
            'a unit that is a list':
                dict(record, unit=['u']),
            'a kind that is a list':
                dict(record, kind=['calibration']),
            'no origin': {
                name: value
                for name, value in record.items()
                if name != 'origin'
            },
            'a time that is a number':
                dict(record, recorded_at=1),
            'content that is not digests':
                dict(record, content={'a': 'b'}),
            'imports that are a list':
                dict(record, imports=['dep.lean']),
            'files outside the root':
                dict(record, files={'../m.json': self._sha('m.json')}),
            'an absolute path':
                dict(record, content={'/a.lean': self._sha('a.lean')}),
            'a review without a digest':
                dict(record, review={
                    'run_id': 'r',
                    'file': 'm_review.md'
                }),
            'a review that is text':
                dict(record, review='m_review.md'),
            'an audit without proofs':
                dict(record, audit={'proved': {
                    'u.t': []
                }}),
            'an audit whose axioms are not text':
                dict(record, audit={
                    'proofs': {},
                    'proved': {
                        'u.t': [1]
                    }
                }),
            'migrated_from that is a list':
                dict(record, migrated_from=[]),
            'a revoke without a reason': {
                name: value
                for name, value in revoke.items()
                if name != 'reason'
            },
            'a revoke of a list':
                dict(revoke, revokes=['x']),
        }
        for name, bad in cases.items():
            with self.subTest(name=name):
                self._unreadable({
                    'schema': 2,
                    'units': self.lock.units,
                    'attestations': {
                        'x': bad
                    }
                })
        # A revoke with its own fields reads.
        self._write({
            'schema': 2,
            'units': self.lock.units,
            'attestations': {
                'r': revoke,
                **self.lock.attestations
            }
        })
        self.assertEqual(freeze.read_lock(self.root).attestations['r'], revoke)

    def test_the_parse_of_unit_entries_is_strict(self):
        entry = self.lock.units['u']
        cases = {
            'imports that are not digests':
                dict(entry, imports={'x': 'y'}),
            'no imports': {
                name: value
                for name, value in entry.items()
                if name != 'imports'
            },
            'a review that is a list':
                dict(entry, review=[]),
            'a time that is a number':
                dict(entry, sealed_at=0),
            'relies_on that is text':
                dict(entry, relies_on='key'),
            'derived that is a list':
                dict(entry, derived=[]),
            'files outside the root':
                dict(entry, files={'a/../../a.lean': self._sha('a.lean')}),
        }
        for name, bad in cases.items():
            with self.subTest(name=name):
                self._unreadable({
                    'schema': 2,
                    'units': {
                        'u': bad
                    },
                    'attestations': {}
                })

    def test_json_that_nests_too_deep_is_unreadable(self):
        # Deeper than json reads: json raises RecursionError.
        start = ('{"schema": 2, "attestations": {}, "units": {"u": '
                 '{"files": {}, "imports": {}, "x": ')
        self._unreadable(start + '[' * 100000 + ']' * 100000 + '}}}')
        # Deeper than any lock, which json reads.
        self._unreadable(start + '[' * 40 + ']' * 40 + '}}}')

    def test_review_and_attested_files_are_protected(self):
        freeze.write_lock(self.root, self.lock)
        self.assertEqual(freeze.review_files(self.root),
                         self._digests('review.md'))
        # The material of a record in force, and its review file.
        self.assertEqual(freeze.attested_files(self.root),
                         self._digests('m.json', 'm_review.md'))
        self.assertEqual(freeze.protected_files(self.root), [
            'FROZEN', 'a.lean', 'frozen.lock', 'm.json', 'm_review.md',
            'review.md', 'sealed.lock', 'tool.py'
        ])
        self.assertEqual(freeze.check(self.root), [])
        before = freeze.snapshot(self.root)
        (self.root / 'review.md').write_text('VERDICT: REVISE\n')
        (self.root / 'm.json').unlink()
        # The record no longer attests what is there: it is out of force.
        # It was made under the seal of its unit, so check compares what it
        # attests, and a run that did this is voided.
        self.assertEqual(freeze.check(self.root), [
            'review.md: MODIFIED (review)',
            'm.json: missing (attested by u/calibration/20270101T000000Z)'
        ])
        self.assertEqual(freeze.attested_files(self.root), {})
        self.assertEqual(freeze.changed_since(self.root, before), [
            'm.json: no longer protected', 'm_review.md: no longer protected',
            'review.md: MODIFIED'
        ])

    def test_check_compares_the_records_made_under_the_current_seal(self):
        key = 'u/calibration/20270101T000000Z'
        sealed = dict(self.lock.units['u'],
                      sealed_at='2026-12-01T00:00:00+00:00')
        freeze.write_lock(self.root,
                          freeze.Lock(2, {'u': sealed}, self.lock.attestations))
        self.assertEqual(freeze.current_records(freeze.read_lock(self.root)),
                         [(key, self.lock.attestations[key])])
        (self.root / 'm.json').write_text('{"targets": []}\n')
        (self.root / 'm_review.md').write_text('VERDICT: APPROVE\n')
        self.assertEqual(freeze.check(self.root), [
            f'm.json: MODIFIED (attested by {key})',
            f'm_review.md: MODIFIED (attested by {key})'
        ])
        (self.root / 'm_review.md').unlink()
        self.assertEqual(freeze.check(self.root), [
            f'm.json: MODIFIED (attested by {key})',
            f'm_review.md: missing (attested by {key})'
        ])

    def test_a_record_at_the_time_of_its_seal_is_current(self):
        # As a record of origin seal or migrate: the seal's own time, in
        # another notation of the same second.
        key = 'u/calibration/20270101T000000Z'
        sealed = dict(self.lock.units['u'],
                      sealed_at='2027-01-01T00:00:00.500000+00:00')
        freeze.write_lock(self.root,
                          freeze.Lock(2, {'u': sealed}, self.lock.attestations))
        (self.root / 'm.json').write_text('{"targets": []}\n')
        self.assertEqual(freeze.check(self.root),
                         [f'm.json: MODIFIED (attested by {key})'])

    def test_a_reseal_on_the_same_bytes_keeps_the_record_it_adopted(self):
        # Attested, then unsealed and sealed again on the same content: the
        # seal wrote no second record, and rests on this one.
        key = 'u/calibration/20270101T000000Z'
        resealed = dict(self.lock.units['u'],
                        sealed_at='2027-02-01T00:00:00+00:00')
        found = freeze.Lock(2, {'u': resealed}, self.lock.attestations)
        freeze.write_lock(self.root, found)
        self.assertEqual(freeze.current_records(found),
                         [(key, self.lock.attestations[key])])
        (self.root / 'm_review.md').write_text('VERDICT: REJECT\n')
        self.assertEqual(freeze.check(self.root),
                         [f'm_review.md: MODIFIED (attested by {key})'])
        # Of two such records, the later one replaced the earlier.
        later = self._record(recorded_at='2027-01-15T00:00:00+00:00')
        later_key = 'u/calibration/20270115T000000Z'
        found = freeze.Lock(2, {'u': resealed}, {
            **self.lock.attestations, later_key: later
        })
        self.assertEqual(freeze.current_records(found), [(later_key, later)])
        # A record that no parse let in, whose review names no run, is read
        # without a crash.
        odd = dict(later,
                   review={
                       'file': 'review.md',
                       'sha256': self._sha('review.md')
                   })
        found = freeze.Lock(2, {'u': resealed}, {later_key: odd})
        self.assertEqual(freeze.current_records(found), [(later_key, odd)])

    def test_check_leaves_the_history_of_records_alone(self):
        key = 'u/calibration/20270101T000000Z'
        revoke_key = 'u/revoke/20270102T000000Z'
        withdrawal = {
            'kind': 'revoke',
            'unit': 'u',
            'revokes': key,
            'reason': 'A test.',
            'recorded_at': '2027-01-02T00:00:00+00:00'
        }
        other = dict(self.lock.units['u'],
                     files=self._digests('dep.lean'),
                     sealed_at='2026-12-01T00:00:00+00:00')
        resealed = dict(self.lock.units['u'],
                        sealed_at='2027-02-01T00:00:00+00:00')
        # A record of origin seal rests on the review that its seal names.
        founding = self._record(origin='seal',
                                review=dict(self.lock.units['u']['review'],
                                            run_id='20270101T000000Z-'
                                            'setup_reviewer-fake-0',
                                            backend='fake',
                                            model=None,
                                            endpoint=None))
        reviewed = dict(resealed,
                        review=dict(resealed['review'],
                                    run_id='20270201T000000Z-'
                                    'setup_reviewer-fake-1'))
        for name, found in (
            ('a record that rests on the review of an earlier seal',
             freeze.Lock(2, {'u': reviewed}, {key: founding})),
            ('a revoked record',
             freeze.Lock(2, self.lock.units, {
                 **self.lock.attestations, revoke_key: withdrawal
             })),
            ('a record about other content',
             freeze.Lock(2, {'u': other}, self.lock.attestations)),
            ('a record of a unit that is not sealed',
             freeze.Lock(2, {}, self.lock.attestations)),
        ):
            with self.subTest(name=name):
                freeze.write_lock(self.root, found)
                (self.root / 'm.json').write_text('{"targets": []}\n')
                self.assertEqual(freeze.current_records(found), [])
                self.assertEqual(freeze.check(self.root), [])

    def test_a_malformed_review_keeps_what_it_can_protected(self):
        freeze.write_lock(self.root, self.lock)
        entry = dict(self.lock.units['u'], review={'file': 'review.md'})
        self._write({
            'attestations': self.lock.attestations,
            'schema': 2,
            'units': {
                'u': entry
            }
        })
        # Check refuses the lock, so that no run starts on it, and what can
        # be read of it stays protected.
        self.assertEqual(freeze.check(self.root), [
            'sealed.lock is unreadable: the review of u names no file and '
            'digest'
        ])
        self.assertEqual(freeze.protected_files(self.root), [
            'FROZEN', 'a.lean', 'frozen.lock', 'm.json', 'm_review.md',
            'review.md', 'sealed.lock', 'tool.py'
        ])
        self._write({
            'attestations': self.lock.attestations,
            'schema': 2,
            'units': {
                'u': dict(entry, review={'sha256': self._sha('review.md')})
            }
        })
        self.assertEqual(freeze.protected_files(self.root), [
            'FROZEN', 'a.lean', 'frozen.lock', 'm.json', 'm_review.md',
            'sealed.lock', 'tool.py'
        ])

    def test_a_record_is_in_force_by_recorded_hashes_alone(self):
        key = 'u/calibration/20270101T000000Z'
        record = self.lock.attestations[key]
        self.assertTrue(
            freeze.record_in_force(self.root, self.lock, key, record))
        # Its unit sealed with other content: out of force, whatever the
        # files.
        other = freeze.Lock(
            2, {'u': {
                'files': self._digests('dep.lean'),
                'imports': {}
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

    def test_a_record_is_in_force_only_on_the_bytes_it_attests(self):
        key = 'u/calibration/20270101T000000Z'
        record = self.lock.attestations[key]
        for name in ('m.json', 'm_review.md'):
            with self.subTest(name=name):
                original = (self.root / name).read_bytes()
                (self.root / name).write_text('changed\n')
                self.assertFalse(
                    freeze.record_in_force(self.root, self.lock, key, record))
                # The same bytes again: in force again.
                (self.root / name).write_bytes(original)
                self.assertTrue(
                    freeze.record_in_force(self.root, self.lock, key, record))
        for review in ({}, {
                'file': 'm_review.md'
        }, {
                'file': '../m_review.md',
                'sha256': self._sha('m_review.md')
        }):
            with self.subTest(review=review):
                self.assertFalse(
                    freeze.record_in_force(self.root, self.lock, key,
                                           self._record(review=review)))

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
        }, {
                'files': None
        }, {
                'unit': ['u']
        }):
            with self.subTest(change=change):
                self.assertFalse(
                    freeze.record_in_force(self.root, self.lock, key,
                                           self._record(**change)))
        # Given directly, as no parse lets it in: no reader of records
        # crashes on a unit that is not text.
        odd = freeze.Lock(2, self.lock.units, {key: self._record(unit=['u'])})
        self.assertEqual(freeze.in_force(self.root, odd), {})
        self.assertEqual(freeze.attested_files(self.root, odd), {})
        self.assertEqual(freeze.current_records(odd), [])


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

    def test_a_lock_of_schema_1_is_reported(self):
        # As a tool that does not know the records would write it.
        self._write({'units': self.lock.units})
        self.assertIn('sealed.lock: unreadable',
                      ' '.join(freeze.check_against_ref(self.root, 'HEAD')))


if __name__ == '__main__':
    unittest.main()
