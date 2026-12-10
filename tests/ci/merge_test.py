"""Tests for ci.gate.merge."""

import contextlib
import io
import json
import pathlib
import re
import tempfile
import unittest
from unittest import mock

from ci.gate import classes
from ci.gate import maintainers
from ci.gate import merge
from tests import git_fixture

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_HEAD = 'a' * 40
_APP = 15368
_REQUIRED = (merge.Check('Lint', _APP), merge.Check('Unit tests', _APP))
_POLICY = {
    part:
        classes.OWNER if part in (classes.PROTECTED,
                                  classes.PUBLIC_TEXT) else classes.AUTO
    for part in classes.PARTS
}


def _pull(**changes: object) -> dict:
    """A pull request as GitHub gives it, with some fields changed."""
    found = {
        'number': 7,
        'state': 'open',
        'draft': False,
        'user': {
            'login': 'owner'
        },
        'labels': [{
            'name': 'documentation'
        }],
        'head': {
            'ref': 'fix',
            'sha': _HEAD
        },
        'base': {
            'ref': 'main',
            'repo': {
                'default_branch': 'main'
            }
        },
    }
    found.update(changes)
    return found


def _run(name: str,
         conclusion: str | None = 'success',
         status: str = 'completed',
         number: int = 1,
         app: int = _APP) -> dict:
    return {
        'name': name,
        'id': number,
        'status': status,
        'conclusion': conclusion,
        'app': {
            'id': app
        }
    }


def _runs(*runs: dict) -> tuple[merge.Run, ...]:
    return merge.parse_runs(json.dumps(list(runs)))


class ParseTest(unittest.TestCase):
    """Reading what GitHub says."""

    def test_a_pull_request(self):
        self.assertEqual(
            merge.parse_pull(json.dumps(_pull())),
            merge.Pull(number=7,
                       state='open',
                       draft=False,
                       base='main',
                       default='main',
                       branch='fix',
                       head=_HEAD,
                       author='owner',
                       labels=frozenset({'documentation'})))

    def test_what_is_no_pull_request(self):
        for text, words in (
            ('', 'is not JSON'),
            ('[]', 'has no "labels"'),
            (json.dumps(_pull(number='7')), '"number" of .* is no int'),
            (json.dumps(_pull(number=True)), '"number" of .* is no int'),
            (json.dumps(_pull(draft='no')), '"draft" of .* is no bool'),
            (json.dumps(_pull(user=None)), 'has no "user.login"'),
            (json.dumps(_pull(labels=['hold'])), 'a label .* has no "name"'),
            (json.dumps(_pull(head={
                'ref': 'fix',
                'sha': 'HEAD'
            })), '"head.sha" of .* is no commit'),
            (json.dumps(_pull(base={'ref': 'main'})),
             'has no "base.repo.default_branch"'),
        ):
            with self.subTest(text=text[:40]):
                with self.assertRaisesRegex(merge.MergeError, words):
                    merge.parse_pull(text)

    def test_check_runs(self):
        self.assertEqual(
            _runs(_run('Lint'), _run('Tests', None, 'queued', 2, 9)),
            (merge.Run('Lint', _APP, 1, 'completed',
                       'success'), merge.Run('Tests', 9, 2, 'queued', '')))

    def test_what_is_no_list_of_check_runs(self):
        for text, words in (
            ('{', 'is not JSON'),
            ('{}', 'is no list'),
            ('[{}]', 'has no "conclusion"'),
            (json.dumps([_run('Lint', conclusion=1)]), 'is no text'),
            (json.dumps([{
                **_run('Lint'), 'app': None
            }]), 'has no "app.id"'),
        ):
            with self.subTest(text=text):
                with self.assertRaisesRegex(merge.MergeError, words):
                    merge.parse_runs(text)


class RequiredTest(unittest.TestCase):
    """The checks that the ruleset requires."""

    def test_the_ruleset_of_the_repository_reads(self):
        required = merge.load_required()
        self.assertEqual(len(required), 7)
        self.assertEqual({check.app for check in required}, {_APP})
        self.assertIn(merge.Check('Protected files', _APP), required)
        self.assertIn(merge.Check('Result review', _APP), required)

    def test_every_required_check_is_a_job_of_a_workflow(self):
        jobs = set()
        for name in ('ci.yml', 'gate.yml'):
            text = (_ROOT / '.github/workflows' / name).read_text()
            jobs.update(re.findall(r'^    name: (.+)$', text, re.M))
        for check in merge.load_required():
            pattern = re.sub(r'3\\.(10|x)', r'\\$\\{\\{ matrix\\.python \\}\\}',
                             re.escape(check.context))
            self.assertTrue(any(re.fullmatch(pattern, job) for job in jobs),
                            check.context)

    def test_a_ruleset_that_requires_nothing_is_refused(self):
        for text, words in (
            ('', 'is not JSON'),
            ('{}', 'has no "rules"'),
            ('{"rules": [{"type": "deletion"}]}', 'requires no check'),
            (json.dumps({
                'rules': [{
                    'type': 'required_status_checks',
                    'parameters': {
                        'required_status_checks': []
                    }
                }]
            }), 'requires no check'),
            (json.dumps({
                'rules': [{
                    'type': 'required_status_checks',
                    'parameters': {
                        'required_status_checks': [{
                            'context': 'Lint'
                        }]
                    }
                }]
            }), 'has no "integration_id"'),
        ):
            with self.subTest(text=text[:40]):
                with self.assertRaisesRegex(merge.MergeError, words):
                    merge.parse_required(text)

    def test_a_ruleset_that_is_gone_is_an_error(self):
        with mock.patch.object(merge, '_RULESET_FILE', _ROOT / 'no' / 'file'):
            with self.assertRaisesRegex(merge.MergeError, 'cannot read'):
                merge.load_required()


class HeldTest(unittest.TestCase):
    """What the workflow never takes, whatever it holds."""

    def held(self, **changes: object) -> list[str]:
        """Why a pull request with these fields is not taken."""
        return merge.held(merge.parse_pull(json.dumps(_pull(**changes))))

    def test_an_open_pull_request_to_the_default_branch_is_taken(self):
        self.assertEqual(self.held(), [])

    def test_each_reason_is_named(self):
        self.assertEqual(self.held(state='closed'),
                         ['it is not open: its state is "closed"'])
        self.assertEqual(self.held(draft=True), ['it is a draft'])
        self.assertEqual(
            self.held(base={
                'ref': 'paper/toy',
                'repo': {
                    'default_branch': 'main'
                }
            }), ['its base is "paper/toy", not the default branch "main"'])
        self.assertEqual(
            self.held(labels=[{
                'name': 'bug'
            }, {
                'name': merge.HOLD
            }]), ['it carries the label "hold"'])
        self.assertEqual(
            len(self.held(state='closed', draft=True, labels=[{
                'name': 'hold'
            }])), 3)

    def test_only_the_label_itself_holds(self):
        self.assertEqual(
            self.held(labels=[{
                'name': 'Hold'
            }, {
                'name': 'on hold'
            }]), [])


class UnmetTest(unittest.TestCase):
    """Whether the required checks passed."""

    def test_all_passed(self):
        self.assertEqual(
            merge.unmet(
                _REQUIRED,
                _runs(_run('Lint'), _run('Unit tests'), _run('More',
                                                             'failure'))), [])

    def test_a_check_that_did_not_run_end_or_succeed(self):
        self.assertEqual(
            merge.unmet(_REQUIRED, _runs(_run('Lint'))),
            ['its required check "Unit tests" has not run on its head'])
        self.assertEqual(
            merge.unmet(
                _REQUIRED,
                _runs(_run('Lint', None, 'in_progress'),
                      _run('Unit tests', 'failure'))), [
                          'its required check "Lint" has not ended: its status '
                          'is "in_progress"',
                          'its required check "Unit tests" ended with "failure"'
                      ])
        for conclusion in ('skipped', 'neutral', 'cancelled', None):
            with self.subTest(conclusion=conclusion):
                self.assertEqual(
                    len(
                        merge.unmet(
                            _REQUIRED,
                            _runs(_run('Lint', conclusion),
                                  _run('Unit tests')))), 1)

    def test_a_run_of_another_app_does_not_count(self):
        self.assertEqual(
            merge.unmet(_REQUIRED, _runs(_run('Lint', app=1),
                                         _run('Unit tests'))),
            ['its required check "Lint" has not run on its head'])

    def test_the_last_run_of_a_check_counts(self):
        first = _run('Lint', 'failure', number=3)
        again = _run('Lint', number=8)
        tests = _run('Unit tests', number=5)
        self.assertEqual(merge.unmet(_REQUIRED, _runs(first, again, tests)), [])
        self.assertEqual(merge.unmet(_REQUIRED, _runs(again, first, tests)), [])
        failed = _run('Lint', 'failure', number=9)
        self.assertEqual(merge.unmet(_REQUIRED, _runs(again, failed, tests)),
                         ['its required check "Lint" ended with "failure"'])


class MainTest(git_fixture.GitTestCase):
    """The command of the workflow."""

    def setUp(self):
        super().setUp()
        self.target = self.commit({
            'loopgt/tool.py': 'x = 1\n',
            'ci/check.py': 'y = 1\n'
        })
        self.author = sorted(maintainers.load())[0]
        # pylint: disable-next=consider-using-with
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = pathlib.Path(folder.name)
        policy = mock.patch.object(classes, 'load_policy', return_value=_POLICY)
        policy.start()
        self.addCleanup(policy.stop)
        self.passed = [
            _run(check.context, app=check.app)
            for check in merge.load_required()
        ]

    def run_main(self,
                 pull: dict | None = None,
                 runs: list[dict] | None = None,
                 text: str | None = None) -> tuple[int, str, str]:
        """Runs the command on the branch.

        Args:
            pull: The fields of the pull request that differ from an open
                one of a maintainer at the branch's head.
            runs: Its check runs; by default every required one passed.
            text: What the file of the pull request holds, if not ``pull``.

        Returns:
            The exit code, what it printed and what it wrote as its output.
        """
        head = self.git('rev-parse', 'HEAD').strip()
        found = _pull(head={
            'ref': 'fix',
            'sha': head
        },
                      user={'login': self.author})
        found.update(pull or {})
        (self.folder / 'pull.json').write_text(text or json.dumps(found))
        (self.folder / 'checks.json').write_text(
            json.dumps(self.passed if runs is None else runs))
        output = self.folder / 'output'
        output.write_text('')
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = merge.main([
                '--pull',
                str(self.folder / 'pull.json'), '--checks',
                str(self.folder / 'checks.json'), '--root',
                str(self.root), '--target', self.target, '--output',
                str(output), '--summary',
                str(self.folder / 'summary.md')
            ])
        return code, out.getvalue(), output.read_text()

    def test_code_of_a_maintainer_with_its_checks_is_merged(self):
        head = self.commit({'loopgt/tool.py': 'x = 2\n'})
        code, text, output = self.run_main()
        self.assertEqual(code, 0)
        self.assertEqual(output, f'merge=true\nnumber=7\nhead={head}\n')
        self.assertIn('\n    code: 1 path(s)\n', text)
        self.assertIn(f'Pull request 7 at {head}.\nThe workflow merges it:',
                      text)
        self.assertEqual((self.folder / 'summary.md').read_text(),
                         '## Merge\n\n```\n' + text + '```\n')

    def test_what_the_policy_gives_to_the_owner_is_left(self):
        self.commit({'README.md': 'A project.\n'})
        code, text, output = self.run_main()
        self.assertEqual(code, 0)
        self.assertTrue(output.startswith('merge=false\n'))
        self.assertIn('its part "public_text" is the owner\'s by the policy',
                      text)
        self.assertIn(
            'The workflow leaves it, because\n'
            f'    by {classes.POLICY_PATH} the owner merges it\n', text)

    def test_the_pull_request_of_anybody_else_is_left(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        for author in ('outsider', 'loopgt-agent[bot]'):
            with self.subTest(author=author):
                _, text, output = self.run_main({'user': {'login': author}})
                self.assertTrue(output.startswith('merge=false\n'))
                self.assertIn(f'its author "{author}" is no maintainer', text)

    def test_a_label_a_draft_or_a_missing_check_holds_it(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        for pull, runs, words in (
            ({
                'labels': [{
                    'name': 'hold'
                }]
            }, None, 'it carries the label "hold"'),
            ({
                'draft': True
            }, None, 'it is a draft'),
            ({
                'state': 'closed'
            }, None, 'it is not open: its state is "closed"'),
            ({}, [], 'its required check "Lint" has not run on its head'),
        ):
            with self.subTest(words=words):
                code, text, output = self.run_main(pull, runs)
                self.assertEqual(code, 0)
                self.assertTrue(output.startswith('merge=false\n'))
                self.assertIn(f'\n    {words}\n', text)
                self.assertNotIn('the owner merges it', text)

    def test_a_branch_behind_its_base_is_left(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        self.git('checkout', '-q', '-b', 'moved', self.target)
        self.target = self.commit({'docs/new.md': 'New.\n'})
        self.git('checkout', '-q', '-')
        _, text, output = self.run_main()
        self.assertTrue(output.startswith('merge=false\n'))
        self.assertIn('its head does not contain "main"', text)
        # Only what the branch changed is placed, not what its base gained.
        self.assertIn('\n    code: 1 path(s)\n', text)

    def test_what_does_not_read_is_an_error_and_merges_nothing(self):
        self.commit({'loopgt/tool.py': 'x = 2\n'})
        code, text, output = self.run_main(text='{}')
        self.assertEqual(code, 2)
        self.assertIn('error: the pull request has no "labels"', text)
        self.assertEqual(output, '')
        code, text, output = self.run_main(
            {'head': {
                'ref': 'fix',
                'sha': 'b' * 40
            }})
        self.assertEqual(code, 2)
        self.assertIn('error: git merge-base', text)
        self.assertEqual(output, '')
        with mock.patch.object(merge, '_RULESET_FILE', _ROOT / 'no' / 'file'):
            code, text, output = self.run_main()
        self.assertEqual(code, 2)
        self.assertIn(f'error: cannot read {merge.RULESET_PATH}', text)
        self.assertEqual(output, '')


class WorkflowTest(unittest.TestCase):
    """What the workflow file keeps."""

    def setUp(self):
        super().setUp()
        self.text = (_ROOT / '.github/workflows/merge.yml').read_text()
        self.decide, self.merge = self.text.split('\n  merge:\n')

    def test_no_trigger_is_a_pull_requests_own_event(self):
        triggers = self.text.split('\non:\n')[1].split('\npermissions:')[0]
        self.assertEqual(
            re.findall(r'^  (\w+):', triggers, re.M),
            ['workflow_run', 'pull_request_target', 'workflow_dispatch'])

    def test_it_follows_the_workflows_of_the_required_checks(self):
        names = set()
        for name in ('ci.yml', 'gate.yml'):
            text = (_ROOT / '.github/workflows' / name).read_text()
            names.update(re.findall(r'^name: (.+)$', text, re.M))
        self.assertEqual(names, {'CI', 'Gate'})
        self.assertIn('    workflows: [CI, Gate]\n', self.text)

    def test_the_job_with_the_key_runs_nothing_of_the_repository(self):
        self.assertIn('\n    environment: merge\n', self.merge)
        self.assertIn('\n    permissions: {}\n', self.merge)
        self.assertIn("if: needs.decide.outputs.merge == 'true'", self.merge)
        for words in ('actions/checkout', 'python', './.github/', 'PR_TREE'):
            self.assertNotIn(words, self.merge)

    def test_the_job_that_reads_the_pull_request_holds_no_secret(self):
        self.assertNotIn('environment:', self.decide)
        self.assertNotIn('secrets.', self.decide)
        self.assertNotIn(': write', self.decide)
        self.assertIn('persist-credentials: false', self.decide)

    def test_an_action_of_another_repository_is_pinned_to_a_commit(self):
        used = re.findall(r'uses: (\S+)', self.text)
        self.assertEqual(len(used), 4)
        for action in used:
            if not action.startswith('./'):
                self.assertRegex(action, r'@[0-9a-f]{40}$')

    def test_it_merges_the_commit_that_was_decided_or_nothing(self):
        self.assertIn('HEAD: ${{ needs.decide.outputs.head }}', self.merge)
        self.assertIn('-f commit_id="${HEAD}"', self.merge)
        self.assertIn('-f sha="${HEAD}"', self.merge)
        self.assertIn('.head.sha != $head', self.merge)

    def test_the_label_is_the_one_that_the_decision_reads(self):
        self.assertIn(f'.name == "{merge.HOLD}"', self.merge)


if __name__ == '__main__':
    unittest.main()
