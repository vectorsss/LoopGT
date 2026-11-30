"""Tests for the Claude Code hook agents/claude-code/hooks/guard_frozen.py."""

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

_HOOK = (pathlib.Path(__file__).resolve().parents[2] / 'agents' /
         'claude-code' / 'hooks' / 'guard_frozen.py')

# Variables that change what the hook allows; the tests set them themselves.
_SESSION = ('LOOPGT_MAINTAINER', 'LOOPGT_ROLE', 'LOOPGT_RUN_DIR')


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
                            'domains/toy/domain.json': 'abc'
                        }
                    }
                }
            }))
        self.environ = {
            name: value
            for name, value in os.environ.items()
            if name not in _SESSION
        }
        self.environ['CLAUDE_PROJECT_DIR'] = str(self.root)

    def _run(self, tool_name: str, tool_input: dict) -> int:
        event = {
            'tool_name': tool_name,
            'tool_input': tool_input,
            'cwd': str(self.root)
        }
        completed = subprocess.run([sys.executable, str(_HOOK)],
                                   input=json.dumps(event),
                                   env=self.environ,
                                   capture_output=True,
                                   text=True,
                                   check=False)
        return completed.returncode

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

    def test_maintainer_session_may_change_frozen_files_and_lock(self):
        self.environ['LOOPGT_MAINTAINER'] = '1'
        for path in ('loopgt/core/freeze.py', 'FROZEN'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 0)
        self._assert_bash(0, 'python -m loopgt freeze lock',
                          'sed -i s/a/b/ loopgt/core/freeze.py')

    def test_maintainer_session_keeps_seals_locks_and_hook(self):
        self.environ['LOOPGT_MAINTAINER'] = '1'
        for path in ('frozen.lock', 'sealed.lock', 'domains/toy/domain.json',
                     '.claude/settings.json'):
            with self.subTest(path=path):
                self.assertEqual(self._edit(path), 2)
        self._assert_bash(2, 'python -m loopgt unseal toy',
                          'rm domains/toy/domain.json', 'echo x > frozen.lock')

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

    def test_unreadable_seal_file_does_not_break_the_hook(self):
        (self.root / 'sealed.lock').write_text('not json')
        self.assertEqual(self._edit('notes/x.md'), 0)
        self.assertEqual(self._edit('sealed.lock'), 2)

    def test_malformed_event_is_allowed(self):
        completed = subprocess.run([sys.executable, str(_HOOK)],
                                   input='not json',
                                   env=self.environ,
                                   capture_output=True,
                                   text=True,
                                   check=False)
        self.assertEqual(completed.returncode, 0)


if __name__ == '__main__':
    unittest.main()
