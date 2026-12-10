"""Tests for the Claude Code hook agents/claude-code/hooks/guard_frozen.py."""

import hashlib
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import seal
from tests import fake_repo
from tests import git_fixture

_HOOK = (pathlib.Path(__file__).resolve().parents[2] / 'agents' /
         'claude-code' / 'hooks' / 'guard_frozen.py')
_SPEC = importlib.util.spec_from_file_location('guard_frozen', _HOOK)
guard_frozen = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(guard_frozen)

# Variables that change what the hook allows; the tests set them themselves.
_SESSION = ('LOOPGT_MAINTAINER', 'LOOPGT_ROLE', 'LOOPGT_RUN_DIR')
_DIGEST = hashlib.sha256(b'{}').hexdigest()
_COMMANDS = ('seal toy --review-run r', 'unseal toy', 'attest toy@q --review r',
             'revoke toy@q/calibration/20261201T000000Z --reason why')


def _environ(root: pathlib.Path) -> dict[str, str]:
    """This process's environment without the session's variables, for a
    hook that guards ``root``."""
    found = {
        name: value
        for name, value in os.environ.items()
        if name not in _SESSION
    }
    found['CLAUDE_PROJECT_DIR'] = str(root)
    return found


def _run(environ: dict[str, str], root: pathlib.Path, tool_name: str,
         tool_input: dict) -> int:
    """Runs the hook on a tool call, as Claude Code does."""
    event = {'tool_name': tool_name, 'tool_input': tool_input, 'cwd': str(root)}
    completed = subprocess.run([sys.executable, str(_HOOK)],
                               input=json.dumps(event),
                               env=environ,
                               capture_output=True,
                               text=True,
                               check=False)
    return completed.returncode


class GuardFrozenTest(unittest.TestCase):
    """Which tool calls the hook blocks."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        base = pathlib.Path(temp_dir.name).resolve()
        self.root = base / 'project'
        self.elsewhere = base / 'elsewhere'
        for directory in (self.root / 'loopgt' / 'core',
                          self.root / 'domains' / 'demo' / 'fixtures',
                          self.root / 'notes', self.elsewhere):
            directory.mkdir(parents=True)
        (self.root / 'FROZEN').write_text('loopgt/core/freeze.py\n'
                                          'domains/demo/fixtures/\n'
                                          'lean/LoopGT/Domains/*/Setup.lean\n')
        (self.root / 'sealed.lock').write_text(
            json.dumps({
                'units': {
                    'toy': {
                        'files': {
                            'domains/toy/domain.json': _DIGEST
                        }
                    }
                }
            }))
        self.environ = _environ(self.root)

    def _run(self, tool_name: str, tool_input: dict) -> int:
        return _run(self.environ, self.root, tool_name, tool_input)

    def _edit(self, relative_path: str) -> int:
        return self._run('Edit', {'file_path': str(self.root / relative_path)})

    def _bash(self, command: str) -> int:
        return self._run('Bash', {'command': command})

    def _assert_bash(self, expected: int, *commands: str) -> None:
        for command in commands:
            with self.subTest(command=command):
                self.assertEqual(self._bash(command), expected)

    def test_edit_of_protected_paths_is_blocked(self):
        for path in ('loopgt/core/freeze.py',
                     'domains/demo/fixtures/valid/a.json',
                     'lean/LoopGT/Domains/Demo/Setup.lean', 'FROZEN',
                     'frozen.lock', 'sealed.lock', 'domains/toy/domain.json',
                     '.claude/hooks/guard_frozen.py', '.claude/settings.json'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 2)

    def test_edit_of_other_paths_is_allowed(self):
        for path in ('loopgt/cli.py', 'lean/LoopGT/Domains/Demo/Proofs.lean',
                     'notes/x.md', 'domains/toy/notes.md'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 0)

    def test_edit_outside_the_project_is_allowed(self):
        self.assertEqual(
            self._run('Edit', {'file_path': str(self.elsewhere / 'FROZEN')}), 0)

    def test_lock_and_unseal_are_blocked(self):
        self._assert_bash(2, 'python -m loopgt freeze lock',
                          'python3 -m loopgt freeze lock', 'loopgt freeze lock',
                          'python tools/freeze.py  lock',
                          'python -m loopgt.core.freeze lock',
                          "bash -c 'python -m loopgt freeze lock'",
                          'cd notes && python -m loopgt freeze lock',
                          'python -m loopgt unseal toy')

    def test_the_owner_commands_on_seals_are_blocked(self):
        for command in _COMMANDS:
            forms = (f'python -m loopgt {command}',
                     f'python3 -m loopgt --x {command}', f'loopgt {command}',
                     f'env A=1 loopgt {command}',
                     f"bash -c 'cd notes && loopgt {command}'",
                     f'echo "unbalanced && loopgt {command}',
                     f'echo "x && python3 -mloopgt {command}')
            self.environ['LOOPGT_MAINTAINER'] = ''
            self._assert_bash(2, *forms)
            # A maintainer session runs them, at the owner's word
            # (AGENTS.md, rule 1).
            self.environ['LOOPGT_MAINTAINER'] = '1'
            self._assert_bash(0, *forms)

    def test_the_commands_are_blocked_in_every_form_that_runs_them(self):
        # Reserved words of the shell, prefixes whose options take values,
        # and the ways Python runs the package.
        forms = ('for u in a b; do loopgt {}; done',
                 'if true; then loopgt {}; fi', '{{ loopgt {}; }}',
                 '! loopgt {}', 'f() {{ loopgt {}; }}',
                 'function f {{ loopgt {}; }}', 'timeout 600 loopgt {}',
                 'timeout -s KILL 10m python3 -m loopgt {}',
                 'nice -n 5 python -m loopgt {}', 'caffeinate -i loopgt {}',
                 'stdbuf -oL loopgt {}', 'uv run python -m loopgt {}',
                 'poetry run loopgt {}', 'env -u FOO loopgt {}',
                 'echo x | xargs -n 1 loopgt {}',
                 'sudo -u root nice -n 1 loopgt {}', 'python3 -Im loopgt {}',
                 'python3 -mloopgt {}', 'python3 -W ignore -m loopgt {}',
                 'python3 -Wignore -X dev -m loopgt {}', 'python3 loopgt {}',
                 'python3 ./loopgt/ {}', 'python3 loopgt/__main__.py {}')
        for command in _COMMANDS:
            self._assert_bash(2, *(form.format(command) for form in forms))
        self._assert_bash(2, 'timeout 5 rm -f domains/toy/domain.json',
                          'nice -n 5 python -m loopgt freeze lock')

    def test_the_commands_are_blocked_where_other_commands_run_them(self):
        # Read in the process, as the hook reads them: command
        # substitutions, here-documents and here-strings that a shell or
        # Python runs, Python's other ways to run the package, commands that
        # run a command, and option values that look like a command.
        forms = (
            'echo `python3 -m loopgt {}`',
            'x=`loopgt {}`',
            'echo "$(python3 -m loopgt {})"',
            'echo "`loopgt {}`"',
            "bash <<'EOF'\npython3 -m loopgt {}\nEOF",
            "sh -s <<'EOF'\nloopgt {}\nEOF",
            'bash -x <<< "loopgt {}"',
            'cat <<EOF > notes/x.md\n$(loopgt {})\nEOF',
            'python3 -m runpy loopgt {}',
            'find . -maxdepth 0 -exec python3 -m loopgt {} \\;',
            "find . -execdir sh -c 'loopgt {}' \\;",
            "watch -n 5 'python3 -m loopgt {}'",
            'uv run --python python3.12 python -m loopgt {}',
            'conda run -n python311 python -m loopgt {}',
            'sudo -u git python3 -m loopgt {}',
            'flock /tmp/python.lock python3 -m loopgt {}',
        )
        for command in _COMMANDS:
            for form in forms:
                text = form.format(command)
                with self.subTest(command=text):
                    self.assertIsNotNone(
                        guard_frozen.judge_bash(text, self.root, self.root,
                                                False))
                    # A maintainer session runs every command.
                    self.assertIsNone(
                        guard_frozen.judge_bash(text, self.root, self.root,
                                                True))
        # Python code that names the package and a command runs it.
        for code in ("import runpy, sys; sys.argv[1:] = ['unseal', 'toy']; "
                     "runpy.run_module('loopgt', run_name='__main__')",
                     "from loopgt import cli; cli.main(['freeze', 'lock'])",
                     "import os; os.system('python3 -m loopgt seal toy')"):
            for text in (f'python3 -c "{code}"',
                         f"python3 - <<'EOF'\n{code}\nEOF",
                         f"python3 <<'EOF'\n{code}\nEOF"):
                with self.subTest(command=text):
                    self.assertIsNotNone(
                        guard_frozen.judge_bash(text, self.root, self.root,
                                                False))
        # And the hook itself, as Claude Code starts it, reads its sibling.
        self._assert_bash(2, 'echo `python3 -m loopgt unseal toy`')

    def test_what_runs_no_command_of_the_list_passes(self):
        self._assert_bash(0, "cat <<'EOF' > notes/x.md\nloopgt unseal toy\nEOF")
        for text in ("bash <<'EOF'\npython -m loopgt levels\nEOF",
                     'echo "$(python -m loopgt levels)"',
                     "python3 - <<'EOF'\nprint('unseal')\nEOF",
                     "python3 -c \"from loopgt.core import freeze; "
                     "print(freeze.read_lock('.').attestations['k']['origin'] "
                     "== 'seal')\"",
                     "python3 -c \"from loopgt.core import seal; "
                     "print(seal.level('.', 'toy'))\"",
                     'git commit -m "Run \\`loopgt unseal\\` with care"',
                     "git commit -m 'Run `loopgt unseal` with care'",
                     "find . -name '*.lean' -exec grep -l unseal {} +",
                     "watch -n 5 'python -m loopgt levels'",
                     'sudo -u git git status', 'bash script.sh <<< "unseal"',
                     "bash -c 'cat' <<'EOF'\nloopgt unseal toy\nEOF"):
            with self.subTest(command=text):
                self.assertIsNone(
                    guard_frozen.judge_bash(text, self.root, self.root, False))

    def test_commands_that_only_look_like_them_pass(self):
        self._assert_bash(0, 'python -m loopgt seal-claim better_bound',
                          'python -m loopgt seal-solutions --deliver pr',
                          'python -m loopgt levels', 'python -m loopgt status',
                          'git commit -m "Seal, attest and revoke less often"',
                          'grep -n "migrate-seals" docs/ci.md',
                          'echo "unbalanced loopgt seal-claim x',
                          'nice -n 5 python -m loopgt status',
                          'echo python -m loopgt unseal toy',
                          'python3 -c "print(1)" unseal toy',
                          'python3 -m pytest -k unseal', 'uv pip install -e .',
                          'grep -rn unseal loopgt/')

    def test_writes_to_protected_paths_are_blocked(self):
        self._assert_bash(
            2, 'echo x > loopgt/core/freeze.py',
            'rm domains/demo/fixtures/valid/a.json',
            'sed -i s/a/b/ lean/LoopGT/Domains/Demo/Setup.lean',
            'perl -pi -e s/a/b/ FROZEN', 'echo x | tee -a FROZEN',
            'true && echo x >> frozen.lock', 'cp notes/x.md FROZEN',
            'cp notes/freeze.py loopgt/core/',
            'mv loopgt/core/freeze.py notes/', 'rm -rf loopgt',
            'rm -r domains/demo', 'rm *', 'rm loopgt/core/*.py',
            'chmod +w sealed.lock', 'truncate -s 0 domains/toy/domain.json',
            'git checkout -- loopgt/core/freeze.py',
            'git -C loopgt restore core/freeze.py',
            'cd loopgt/core && rm freeze.py', "bash -c 'rm FROZEN'",
            'echo $(rm FROZEN)', 'rm \\\n  FROZEN', 'rm $HOME_DIR/FROZEN',
            'echo "unbalanced > FROZEN', 'cat <<EOF > FROZEN\nx\nEOF')

    def test_reads_and_mentions_are_allowed(self):
        self._assert_bash(
            0, 'cat loopgt/core/freeze.py', 'python -m loopgt freeze check',
            'echo hi > notes/x.md', 'sed -n 1,5p FROZEN 2>/dev/null',
            f'cat FROZEN > {self.elsewhere}/copy',
            "grep -n 'freeze lock' docs/x.md",
            'git commit -m "Run freeze lock and unseal less often"',
            "python - <<'EOF'\nprint(open('sealed.lock').read())\n"
            "open('FROZEN.bak', 'w')\nEOF", 'cp FROZEN notes/',
            'cp notes/x.md loopgt/', 'python -m loopgt levels',
            'git checkout main', '# rm FROZEN would be wrong\necho ok')

    def test_writes_outside_the_project_are_allowed(self):
        self._assert_bash(0, f'rm {self.elsewhere}/FROZEN',
                          f'cd {self.elsewhere} && rm -rf loopgt FROZEN',
                          f'echo x > {self.elsewhere}/frozen.lock')

    def test_maintainer_session_may_change_every_file_of_the_project(self):
        self.environ['LOOPGT_MAINTAINER'] = '1'
        # Frozen files and their list, the locks, and a sealed file.
        for path in ('loopgt/core/freeze.py', 'FROZEN', 'frozen.lock',
                     'sealed.lock', 'domains/toy/domain.json'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 0)
        self._assert_bash(0, 'python -m loopgt freeze lock',
                          'sed -i s/a/b/ loopgt/core/freeze.py',
                          'python -m loopgt unseal toy',
                          'rm domains/toy/domain.json', 'echo x > frozen.lock')

    def test_maintainer_session_keeps_the_hook_s_configuration(self):
        self.environ['LOOPGT_MAINTAINER'] = '1'
        for path in ('.claude/settings.json', '.claude/hooks/guard_frozen.py'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 2)
        self._assert_bash(2, 'echo x > .claude/settings.json',
                          'rm -rf .claude/hooks', 'rm -rf .claude')

    def test_agent_run_is_never_a_maintainer_session(self):
        for variable in ('LOOPGT_ROLE', 'LOOPGT_RUN_DIR'):
            with self.subTest(variable=variable):
                self.environ.update({'LOOPGT_MAINTAINER': '1', variable: 'x'})
                self.assertEqual(self._edit('loopgt/core/freeze.py'), 2)
                self.assertEqual(self._bash('python -m loopgt freeze lock'), 2)
                del self.environ[variable]

    def test_only_the_value_one_makes_a_maintainer_session(self):
        self.environ['LOOPGT_MAINTAINER'] = 'yes'
        self.assertEqual(self._edit('loopgt/core/freeze.py'), 2)

    def test_unreadable_seal_file_blocks_only_itself(self):
        (self.root / 'sealed.lock').write_text('not json')
        self.assertEqual(self._edit('notes/x.md'), 0)
        self.assertEqual(self._edit('sealed.lock'), 2)
        # Neither a git repository nor a lock that parses: nothing else.
        self.assertEqual(self._edit('domains/toy/domain.json'), 0)

    def test_malformed_event_is_allowed(self):
        completed = subprocess.run([sys.executable, str(_HOOK)],
                                   input='not json',
                                   env=self.environ,
                                   capture_output=True,
                                   text=True,
                                   check=False)
        self.assertEqual(completed.returncode, 0)


class SealedFilesTest(fake_repo.TestCase):
    """What sealed.lock protects: units, their reviews and the files of the
    records in force, as the core says."""

    def setUp(self):
        super().setUp()
        self.root = self.root.resolve()
        fake_repo.write_solvable(self.root)
        domain = domains.load(self.root, 'toy')
        self.review = seal.review_file(seal.parse_unit('toy@worst_ratio'))
        self.materials = [
            challenges.calibration_json('toy', 'worst_ratio'),
            challenges.calibration_file(domain, 'worst_ratio')
        ]
        self.proof = challenges.calibration_proof_dir(
            domain, 'worst_ratio') + 'Proof.lean'

    def _blocked(self, name: str, maintainer: bool = False) -> bool:
        return guard_frozen.judge_file(str(self.root / name), self.root,
                                       self.root, maintainer) is not None

    def _key(self) -> str:
        found = attestations.records(freeze.read_lock(self.root),
                                     'toy@worst_ratio', 'calibration')
        self.assertEqual(len(found), 1)
        return found[0][0]

    def _core(self) -> set[str] | None:
        """What the core protects (``freeze.protected_files``); None if it
        does not read the lock."""
        try:
            freeze.read_lock(self.root)
        except ValueError:
            return None
        return set(freeze.protected_files(self.root))

    def _assert_parity(self) -> None:
        """The hook protects exactly what the core protects: with the files
        that FROZEN lists and the locks, what the hook finds in the lock is
        all of it; and the hook blocks every file of it. Or neither reads
        the lock."""
        text = (self.root / freeze.SEAL_NAME).read_bytes()
        core = self._core()
        found = guard_frozen.sealed_protection(self.root, text)
        if core is None:
            self.assertIsNone(found)
            return
        frozen = set(
            freeze.expand_entries(self.root, freeze.read_entries(self.root)))
        names = {freeze.LIST_NAME, freeze.LOCK_NAME, freeze.SEAL_NAME}
        self.assertEqual(found | frozen | names, core)
        self.assertEqual(set(guard_frozen.sealed_files(self.root)), found)
        for name in core:
            with self.subTest(name=name):
                self.assertTrue(self._blocked(name), name)

    def _write_lock(self, found: freeze.Lock) -> None:
        freeze.write_lock(self.root, found)

    def _attest(self) -> str:
        """Withdraws the calibration that the seal recorded and attests a new
        one, from a review of the calibration alone; returns its key.

        Its statements change by a comment: a revoke lasts, so the bytes that
        it withdrew are recorded again only on the owner's explicit request.
        """
        seal.revoke(self.root, self._key(), 'Attested again.')
        statements = self.root / self.materials[1]
        statements.write_text(statements.read_text() + '-- Attested again.\n')
        run = fake_repo.review(self.root,
                               'toy@worst_ratio',
                               review_kind='calibration')
        key, _ = seal.attest(self.root,
                             'toy@worst_ratio',
                             run.run_id,
                             runner=fake_repo.lean_from_proved_file)
        return key

    def test_review_and_attested_files_are_protected(self):
        for name in (self.review, *self.materials):
            with self.subTest(name=name):
                self.assertTrue(self._blocked(name))
                # Not from a maintainer session (AGENTS.md, rule 1).
                self.assertFalse(self._blocked(name, True))
        # The proofs of a calibration are audited, never protected.
        self.assertFalse(self._blocked(self.proof))
        self._assert_parity()

    def test_the_review_of_an_attested_record_is_protected(self):
        self._attest()
        review = challenges.calibration_review_file('toy', 'worst_ratio')
        for name in (review, *self.materials):
            with self.subTest(name=name):
                self.assertTrue(self._blocked(name))
                self.assertFalse(self._blocked(name, True))
        self._assert_parity()

    def test_a_revoked_record_protects_nothing(self):
        seal.revoke(self.root, self._key(), 'a target misreads the question')
        for name in self.materials:
            self.assertFalse(self._blocked(name))
        self.assertTrue(self._blocked(self.review))
        self._assert_parity()

    def test_a_record_about_other_content_protects_nothing(self):
        seal.unseal(self.root, 'toy@worst_ratio')
        for name in self.materials:
            self.assertFalse(self._blocked(name))
        self._assert_parity()

    def test_a_record_whose_material_was_edited_protects_nothing(self):
        (self.root / self.materials[0]).write_text('{"edited": true}\n')
        for name in self.materials:
            self.assertFalse(self._blocked(name))
        self._assert_parity()

    def test_a_record_whose_review_was_edited_protects_nothing(self):
        self._attest()
        review = challenges.calibration_review_file('toy', 'worst_ratio')
        (self.root / review).write_text('Edited.\n\nVERDICT: APPROVE\n')
        for name in (review, *self.materials):
            self.assertFalse(self._blocked(name))
        self._assert_parity()

    def test_parity_with_the_core_on_records_that_read(self):
        found = freeze.read_lock(self.root)
        key = self._key()
        record = found.attestations[key]
        frozen_file = 'verifier.py'
        others = {
            # Out of force: a file it imports changed.
            'a': {
                **record, 'imports': {
                    'domains/toy/domain.json': '0' * 64
                },
                'files': {
                    'imported.txt': _DIGEST
                }
            },
            # In force through a frozen file, without a seal: its files and
            # its review are as it records them.
            'b': {
                **record, 'unit': 'toy@other',
                'content': {
                    frozen_file: freeze.digest(self.root / frozen_file)
                },
                'files': {
                    'frozen.txt': _DIGEST
                },
                'review': {
                    **record['review'], 'file': 'frozen_review.md',
                    'sha256': _DIGEST
                }
            },
            # Out of force: a file of its material is not as it records it.
            'c': {
                **record, 'files': {
                    'edited.txt': '1' * 64
                }
            },
            # A revoke protects nothing, and withdraws what it names.
            'f': {
                'kind': 'revoke',
                'unit': 'toy@worst_ratio',
                'revokes': 'g',
                'reason': 'A test.',
                'recorded_at': record['recorded_at']
            },
            'g': {
                **record, 'files': {
                    'revoked.txt': _DIGEST
                }
            },
        }
        for name in ('frozen.txt', 'frozen_review.md', 'imported.txt',
                     'edited.txt', 'revoked.txt'):
            (self.root / name).write_text('{}')
        self._write_lock(
            freeze.Lock(2, found.units, {
                **found.attestations,
                **others
            }))
        self._assert_parity()
        protected = set(guard_frozen.sealed_files(self.root))
        self.assertLessEqual({'frozen.txt', 'frozen_review.md'}, protected)
        self.assertTrue(
            protected.isdisjoint({'imported.txt', 'edited.txt', 'revoked.txt'}))

    def test_parity_with_the_core_on_records_that_do_not_read(self):
        found = freeze.read_lock(self.root)
        record = found.attestations[self._key()]
        entry = found.units['toy@worst_ratio']
        deep: object = {}
        for _ in range(40):
            deep = {'x': deep}
        for name, units, records in (
            ('content not of digests', found.units, {
                'x': {
                    **record, 'content': {
                        'x': 'y'
                    }
                }
            }),
            ('files as a list', found.units, {
                'x': {
                    **record, 'files': ['listed.txt']
                }
            }),
            ('a unit that is not text', found.units, {
                'x': {
                    **record, 'unit': ['not', 'a', 'name']
                }
            }),
            ('a review without a digest', found.units, {
                'x': {
                    **record, 'review': {
                        **record['review'], 'sha256': None
                    }
                }
            }),
            ('a path that climbs', found.units, {
                'x': {
                    **record, 'files': {
                        '../outside.txt': _DIGEST
                    }
                }
            }),
            ('an audit of another form', found.units, {
                'x': {
                    **record, 'audit': {
                        'proofs': {},
                        'proved': {
                            'x': 'propext'
                        }
                    }
                }
            }),
            ('a revoke without a reason', found.units, {
                'x': {
                    'kind': 'revoke',
                    'unit': 'toy@worst_ratio',
                    'revokes': 'y',
                    'recorded_at': record['recorded_at']
                }
            }),
            ('relies_on that is no list', {
                **found.units, 'toy@worst_ratio': {
                    **entry, 'relies_on': 'x'
                }
            }, found.attestations),
            ('a seal whose imports climb', {
                **found.units, 'toy@worst_ratio': {
                    **entry, 'imports': {
                        'lean/../x.lean': _DIGEST
                    }
                }
            }, found.attestations),
            ('nesting deeper than any lock', found.units, {
                'x': {
                    **record, 'deep': deep
                }
            }),
        ):
            with self.subTest(name=name):
                text = json.dumps({
                    'attestations': records,
                    'schema': 2,
                    'units': units
                }).encode()
                (self.root / freeze.SEAL_NAME).write_bytes(text)
                self.assertIsNone(self._core())
                self.assertIsNone(
                    guard_frozen.sealed_protection(self.root, text))

    def test_parity_with_the_core_on_a_seal_whose_review_names_no_digest(self):
        found = freeze.read_lock(self.root)
        entry = found.units['toy@worst_ratio']
        for review in ({
                'file': 'other_review.md'
        }, {
                'sha256': _DIGEST
        }, {
                'file': '../outside.md',
                'sha256': _DIGEST
        }, {}):
            with self.subTest(review=review):
                self._write_lock(
                    freeze.Lock(
                        2, {
                            **found.units, 'toy@worst_ratio': {
                                **entry, 'review': review
                            }
                        }, found.attestations))
                self._assert_parity()
                # Its files stay protected, and the review file it names.
                self.assertTrue(self._blocked(next(iter(entry['files']))))
                self.assertEqual(self._blocked('other_review.md'),
                                 'file' in review and 'sha256' not in review)

    def test_a_unit_that_is_not_text_is_in_force_nowhere(self):
        found = freeze.read_lock(self.root)
        key = self._key()
        odd = {**found.attestations[key], 'unit': ['not', 'a', 'name']}
        lock = freeze.Lock(2, found.units, {'odd': odd})
        # The core's readers of records, given one that no parse let in.
        self.assertFalse(freeze.record_in_force(self.root, lock, 'odd', odd))
        self.assertEqual(freeze.in_force(self.root, lock), {})
        self.assertEqual(freeze.attested_files(self.root, lock), {})
        self.assertEqual(freeze.current_records(lock), [])

    def test_parity_with_the_core_on_a_lock_of_schema_1(self):
        # As seals were before the records of evidence: neither reads it.
        found = freeze.read_lock(self.root)
        entry = found.units['toy@worst_ratio']
        bare = {key: value for key, value in entry.items() if key != 'imports'}
        for raw in ({
                'units': {
                    'toy@worst_ratio': bare
                }
        }, {
                'attestations': {},
                'schema': 2,
                'units': {
                    'toy@worst_ratio': bare
                }
        }, {
                'attestations': {},
                'schema': 2,
                'units': {
                    'toy@worst_ratio': dict(entry, calibration={})
                }
        }):
            with self.subTest(raw=raw):
                (self.root / freeze.SEAL_NAME).write_text(json.dumps(raw))
                self.assertIsNone(self._core())
                self._assert_parity()


class CommittedLockTest(git_fixture.GitTestCase):
    """A lock that does not parse: the hook takes the committed one."""

    def setUp(self):
        super().setUp()
        self.root = self.root.resolve()
        self.lock = json.dumps({
            'attestations': {},
            'schema': 2,
            'units': {
                'toy': {
                    'files': {
                        'domains/toy/domain.json': _DIGEST
                    },
                    'imports': {},
                    'review': {
                        'file': 'domains/toy/setup_review_agent.md',
                        'sha256': _DIGEST
                    }
                }
            }
        })
        self.commit({'sealed.lock': self.lock, 'notes/x.md': 'x\n'})
        self.environ = _environ(self.root)

    def _edit(self, name: str) -> int:
        return _run(self.environ, self.root, 'Edit',
                    {'file_path': str(self.root / name)})

    def test_a_conflict_keeps_the_committed_protection(self):
        self.write({
            'sealed.lock': f'<<<<<<< HEAD\n{self.lock}\n=======\n{{}}\n'
                           '>>>>>>> other\n'
        })
        for name in ('sealed.lock', 'domains/toy/domain.json',
                     'domains/toy/setup_review_agent.md'):
            with self.subTest(name=name):
                self.assertEqual(self._edit(name), 2)
        self.assertEqual(self._edit('notes/x.md'), 0)
        self.assertEqual(
            _run(self.environ, self.root, 'Bash',
                 {'command': 'git checkout --theirs -- sealed.lock'}), 2)

    def test_a_missing_lock_keeps_the_committed_protection(self):
        (self.root / 'sealed.lock').unlink()
        self.assertEqual(self._edit('domains/toy/domain.json'), 2)

    def test_a_review_without_a_digest_protects_what_the_core_does(self):
        broken = json.loads(self.lock)
        broken['units']['toy']['review'] = {'file': 'x.md'}
        self.write({'sealed.lock': json.dumps(broken)})
        self.assertEqual(
            guard_frozen.sealed_protection(self.root,
                                           json.dumps(broken).encode()),
            {'domains/toy/domain.json', 'x.md'})
        self.assertEqual(self._edit('x.md'), 2)
        self.assertEqual(self._edit('domains/toy/domain.json'), 2)
        self.assertEqual(self._edit('domains/toy/setup_review_agent.md'), 0)

    def test_when_neither_lock_parses_it_protects_more(self):
        # A lock that this hook does not read is committed, such as one of a
        # newer schema, and the one in the work tree has conflict markers.
        newer = {
            'schema': 3,
            'units': {
                'toy:claim': {
                    'files': {
                        'domains/toy/claims/claim.json': _DIGEST
                    },
                    'review': {
                        'file': 'results/claim/review.md'
                    }
                }
            },
            'attestations': {
                'k': {
                    'files': {
                        'domains/toy/challenges/q/calibration.json': _DIGEST
                    }
                }
            }
        }
        self.commit({'sealed.lock': json.dumps(newer)})
        self.write({'sealed.lock': '<<<<<<< HEAD\n{}\n=======\n'})
        for name in (
                'sealed.lock',
                # What the last version that parses protects.
                'domains/toy/domain.json',
                'domains/toy/setup_review_agent.md',
                # What the version that does not parse names.
                'domains/toy/claims/claim.json',
                'results/claim/review.md',
                'domains/toy/challenges/q/calibration.json'):
            with self.subTest(name=name):
                self.assertEqual(self._edit(name), 2)
        self.assertEqual(self._edit('notes/x.md'), 0)

    def test_without_a_committed_lock_only_the_lock_is_blocked(self):
        self.git('rm', '-q', 'sealed.lock')
        self.git('commit', '-q', '-m', 'no lock')
        self.write({'sealed.lock': 'not json'})
        self.assertEqual(self._edit('sealed.lock'), 2)
        self.assertEqual(self._edit('domains/toy/domain.json'), 0)


if __name__ == '__main__':
    unittest.main()
