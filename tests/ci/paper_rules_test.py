"""Tests of what each part of a paper's pull request answers for.

The ledger and the commit messages of every segment, links and lock files,
the words of the checks for a merge commit that is no stage, and the audit
gate's rule for checked results.
"""

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from loopgt.records import ledger
from ci.gate import commit_messages
from ci.gate import lean_lint
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import stages
from ci import git
from ci.lean import audit_gate
from tests import fake_paper
from tests import fake_repo

_LONG_SUBJECT = 'Prove ' + 'a very long statement ' * 4
_UNSEALED = ('FAIL: better_bound: status "approved" needs a sealed or frozen '
             'claim')
_RECORD = f'results/{fake_paper.CLAIM}/{ledger.RECORD_NAME}'
_CLAIM_FILE = f'domains/toy/claims/{fake_paper.CLAIM}.json'


class _PaperTestCase(fake_paper.TestCase):
    """A paper, and the owner's own work on it."""

    def _manual(self, build) -> str:
        """Adds the owner's own work, as a stage."""
        return self.stage(f'{stages.TRAILER}: manual', build, 'fix')

    def _note(self) -> None:
        """Commits one new file, which no rule minds."""
        number = len(list(self.root.glob('note-*.txt'))) + 1
        (self.root / f'note-{number}.txt').write_text('A note.\n')
        self.commit(f'Add note {number}')

    def _link(self, path: str, target: str) -> None:
        """Commits a symbolic link in place of a file.

        Args:
            path: The link, from the root. A file that is there is kept, at
                the target.
            target: Where the link leads, from its own directory.
        """
        file = self.root / path
        if file.is_file():
            file.rename(file.parent / target)
        file.symlink_to(target)
        self.commit(f'Link {file.name}')


class SegmentTest(_PaperTestCase):
    """Every part of a paper's pull request is read by itself."""

    def test_the_ledger_reads_the_owners_own_stage(self):
        self.add_setup()
        side = self.start()
        # Only a sealed claim is approved, and the seal comes a stage later.
        self.write_claim('SUBSTANTIVE', status='approved')
        self.merge(side, f'{stages.TRAILER}: manual')
        self.add_claim_seal()
        code, output = self.gate(review_gate)
        self.assertEqual(code, 1)
        own, sealing = output.split('Stage "seal ')
        self.assertIn('Stage "manual"', own)
        self.assertIn(_UNSEALED, own)
        self.assertNotIn('FAIL', sealing)

    def test_the_ledger_reads_the_commits_that_no_stage_names(self):
        self.add_setup()
        side = self.start()
        self.write_claim('SUBSTANTIVE', status='approved')
        self.git('switch', '-q', fake_paper.BRANCH)
        self.git('merge', '-q', '--ff-only', side)
        self.git('branch', '-q', '-D', side)
        self.add_claim_seal()
        code, output = self.gate(review_gate)
        self.assertEqual(code, 1)
        plain, sealing = output.split('Stage "seal ')
        self.assertIn('on the branch itself, which no stage names', plain)
        self.assertIn(_UNSEALED, plain)
        self.assertNotIn('FAIL', sealing)

    def test_a_strict_stage_answers_for_its_own_messages_only(self):
        self.add_setup()

        def build():
            (self.root / 'other.txt').write_text('Something.\n')
            self.commit(_LONG_SUBJECT)

        self._manual(build)
        self.stage(f'{stages.TRAILER}: calibrate toy', self._note)
        code, output = self.gate(commit_messages)
        self.assertEqual(code, 0, output)
        self.assertIn('These have a subject of more than 72', output)
        self.assertNotIn('FAIL', output)

    def test_the_checks_take_no_index_from_a_commit_hook(self):
        # Inside a hook of ``git commit`` in the main work tree git exports
        # this path, which leads nowhere from another work tree.
        self.add_setup()
        self.add_claim()
        self._manual(self._note)
        with mock.patch.dict(os.environ, {'GIT_INDEX_FILE': '.git/index'}):
            for module in fake_paper.MODULES:
                with self.subTest(module=module.__name__):
                    code, output = self.gate(module)
                    self.assertNotIn('error:', output)
                    self.assertIn(code, (0, 1), output)
        self.assertEqual(self.git('worktree', 'list').count('\n'), 0)

    def test_a_merge_commit_with_a_wrong_unit_says_so_in_every_check(self):
        self.add_setup()
        side = self.start()
        self.write_claim()
        # The unit of a claim names its domain.
        merge = self.merge(side,
                           f'{stages.TRAILER}: research {fake_paper.CLAIM}')
        short = merge[:12]
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(f'FAIL: the merge commit {short} is not a stage', output)
        self.assertIn(
            f'    what the merge commit {short} brings, which is no '
            'stage: 3 commit(s), the strict rules', output)
        code, output = self.gate(commit_messages)
        self.assertEqual(code, 1)
        self.assertIn(
            f'FAIL: the merge commit {short} has a LoopGT-Stage line but '
            'is no stage; Protected files says what is wrong with it.', output)
        self.assertNotIn('which only the owner writes', output)
        code, output = self.gate(review_gate)
        self.assertEqual(code, 1)
        self.assertIn(
            f'FAIL: the merge commit {short} is no stage, so the results '
            'that it brings cannot be read commit by commit', output)
        self.assertNotIn('linear history', output)
        # A check that prints a heading for every segment names it so too.
        _, output = self.gate(lean_lint)
        self.assertIn(
            f'What the merge commit {short} brings, which is no stage:\n',
            output)
        self.assertNotIn('on the branch itself', output)

    def test_a_stage_line_inside_a_merge_that_names_none_is_the_agents(self):
        self.add_setup()
        side = self.start()
        (self.root / 'note.txt').write_text('A note.\n')
        inner = self.commit(f'Add a note\n\n{stages.TRAILER}: manual')
        self.git('switch', '-q', fake_paper.BRANCH)
        self.git('merge', '-q', '--no-ff', side, '-m', 'Merge a branch')
        code, output = self.gate(commit_messages)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: these have a LoopGT-Stage line, which only the owner '
            'writes, in the merge commit of a stage (AGENTS.md):\n'
            f'    {inner[:12]}', output)
        self.assertNotIn('has a LoopGT-Stage line but is no stage', output)

    def test_the_index_of_a_paper_is_regenerated_by_a_stage(self):
        self.add_setup()

        def index():
            path = self.root / ledger.INDEX_PATH
            path.parent.mkdir(exist_ok=True)
            path.touch()
            self.assertTrue(ledger.update_index(self.root))
            self.commit('Regenerate the index of the results')

        self.stage(f'{stages.TRAILER}: index', index, 'seal')
        # The Setup is on main, with its row; a stage of the paper then
        # changes what the row shows of the pack.
        self.base = self.git('rev-parse', 'HEAD')

        def findings():
            (self.root / 'domains/toy' /
             ledger.FINDINGS_NAME).write_text('Nothing yet.\n')
            self.commit('Record the findings')

        self.stage(f'{stages.TRAILER}: calibrate toy', findings)
        code, output = self.gate(results_index)
        self.assertEqual(code, 0, output)
        self.assertIn(
            'so that row can be its own: regenerate the index with '
            f'`{results_index.REGENERATE}`, on a branch of its own, merged by '
            'a merge commit (git merge --no-ff) with the line '
            f'"{stages.TRAILER}: index" (docs/ci.md, "Stages of a paper"), or '
            'after the merge.', output)
        self.assertNotIn('here or after the merge', output)
        # Which is what then passes, where a commit on the branch does not.
        self.assertTrue(ledger.update_index(self.root))
        self.commit('Regenerate the index of the results')
        code, output = self.gate(results_index)
        self.assertEqual(code, 1)
        self.assertIn('on the branch itself, which no stage names, may not',
                      output)
        self.git('reset', '-q', '--hard', 'HEAD^')
        self.stage(f'{stages.TRAILER}: index', index, 'seal')
        code, output = self.gate(results_index)
        self.assertEqual(code, 0, output)
        self.assertIn('matches the ledger', output)

    def test_every_check_writes_its_summary_and_reports_a_git_error(self):
        self.add_setup()
        self.add_calibration()
        summary = self.root / 'runs' / 'summary.md'
        summary.parent.mkdir(exist_ok=True)
        for module in fake_paper.MODULES:
            with self.subTest(module=module.__name__):
                if module is not review_gate:
                    summary.write_text('')
                    code, output = self.gate(module,
                                             more=('--summary', str(summary)))
                    self.assertEqual(code, 0, output)
                    self.assertTrue(summary.read_text().startswith('## '))
                code, output = self.gate(module, more=('--head', 'nowhere'))
                self.assertEqual(code, 2, output)
                self.assertIn('error:', output)


class LinkTest(_PaperTestCase):
    """The checks read what git stores, so not through a link."""

    def test_a_strict_stage_and_a_pipelines_add_no_link(self):
        self.add_setup()
        tip = self.git('rev-parse', 'HEAD')
        words = ('may not add or change a symbolic link or a submodule, '
                 'because the checks read the files that git stores: '
                 'domains/toy/notes.md')

        def build():
            self._link('domains/toy/notes.md', 'domain.json')

        for line, only in (('calibrate toy', True), ('setup toy', True),
                           (f'challenge toy@{fake_paper.QUESTION}',
                            False), (f'seal toy:{fake_paper.CLAIM}',
                                     False), ('index', False)):
            with self.subTest(line=line):
                self.stage(f'{stages.TRAILER}: {line}', build, 'seal')
                code, output = self.gate(protected)
                self.assertEqual(code, 1)
                self.assertIn(f'FAIL: the stage "{line}" {words}', output)
                # The other kinds also have a shape that the path breaks.
                self.assertEqual(output.count('FAIL') == 1, only, output)
                self.git('reset', '-q', '--hard', tip)
        # A commit on the branch itself is strict too.
        build()
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(f'which no stage names, {words}', output)
        self.git('reset', '-q', '--hard', tip)
        # The owner's own work is not asked, staged or not.
        self._manual(build)
        self.assertEqual(self.gate(protected)[0], 0)
        self.assertEqual(self.gate(protected, branch='fix')[0], 0)
        # Any other pull request is, under the strict rules.
        for branch, author in (('agent/x', fake_paper.OWNER), ('fix',
                                                               'outsider')):
            with self.subTest(branch=branch, author=author):
                code, output = self.gate(protected, branch, author)
                self.assertEqual(code, 1)
                self.assertIn(f'FAIL: the pull request {words}', output)

    def test_a_submodule_that_gitmodules_hides_is_seen(self):
        # A ``.gitmodules`` file can tell git to leave a submodule out of
        # every comparison, and a pull request can add that file.
        self.add_setup()

        def build():
            (self.root / '.gitmodules').write_text(
                '[submodule "sub"]\n\tpath = sub\n\turl = ./nowhere\n'
                '\tignore = all\n')
            # An empty directory is a submodule that is not checked out.
            (self.root / 'sub').mkdir()
            self.git('update-index', '--add', '--cacheinfo',
                     f'160000,{self.base},sub')
            self.commit('Add a submodule')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        hidden = self.git('diff', '--name-only', 'HEAD^1', 'HEAD^2').split()
        self.assertEqual(hidden, ['.gitmodules'])
        segment = self.plan().segments[-1]
        self.assertEqual(
            git.changed_between(self.root, segment.base, segment.head),
            ['.gitmodules', 'sub'])
        self.assertEqual(git.changed_in_commit(self.root, segment.head),
                         ['.gitmodules', 'sub'])
        self.assertEqual(protected.links(self.root, segment.base, segment.head),
                         ['sub'])
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: the stage "calibrate toy" may not add or change a symbolic '
            'link or a submodule, because the checks read the files that git '
            'stores: sub', output)

    def test_the_lock_files_are_regular_files(self):
        self.add_setup()
        self._manual(
            lambda: self._link('sealed.lock', 'domains/toy/seals.json'))
        words = ('may not leave a lock file as anything but a regular file: '
                 'sealed.lock (git mode 120000)')
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(f'FAIL: the stage "manual" {words}', output)
        # Also in a maintainer's pull request that is not a paper's.
        code, output = self.gate(protected, branch='fix')
        self.assertEqual(code, 1)
        self.assertIn(f'FAIL: the pull request {words}', output)
        # A later stage that leaves the link there answers for it too.
        self._manual(self._note)
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertEqual(output.count(words), 2, output)
        self.git('reset', '-q', '--hard', 'HEAD^')

        # And one that puts the file back does not undo the stage before.
        def restore():
            (self.root / 'sealed.lock').unlink()
            (self.root / 'domains/toy/seals.json').rename(self.root /
                                                          'sealed.lock')
            self.commit('Put the lock back')

        self._manual(restore)
        self.assertEqual(protected.lock_problems(self.root, 'HEAD'), [])
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertEqual(output.count(words), 1, output)


class AuditTest(_PaperTestCase):
    """The audit gate on the pull request of a paper."""

    def setUp(self):
        super().setUp()
        self.theorem = fake_repo.claim_names(namespaced=True)[0]

    def _audit(self, **statuses: str) -> tuple[int, str]:
        """Runs the audit gate on a report of the claim's theorem.

        Args:
            **statuses: The status of each audited theorem, by its last
                name; ``claim`` is the theorem of the claim.
        """
        targets = [{
            'theorem':
                self.theorem if name == 'claim' else f'LoopGT.Toy.{name}',
            'status':
                status
        } for name, status in statuses.items()]
        with tempfile.TemporaryDirectory() as directory:
            (pathlib.Path(directory) / 'toy.json').write_text(
                json.dumps({'targets': targets}))
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                code = audit_gate.main([
                    '--head-dir', directory, '--root',
                    str(self.root), '--base', self.base, '--head', 'HEAD'
                ])
        return code, output.getvalue()

    def _checked(self, grade: str, status: str) -> None:
        self.add_setup()
        self.add_claim(grade)
        # A candidate says nothing that the audit has to bear out.
        self.assertEqual(self._audit(claim='sorry')[0], 0)
        self.add_claim_seal()
        record = json.loads((self.root / _RECORD).read_text())
        self.assertEqual(record['status'], status)
        code, output = self._audit(claim='sorry')
        self.assertEqual(code, 1)
        self.assertIn(
            f'FAIL: toy: {self.theorem}: the result better_bound is {status}, '
            'but its theorem is sorry', output)
        code, output = self._audit()
        self.assertEqual(code, 1)
        self.assertIn('but its theorem is not audited', output)
        self.assertEqual(self._audit(claim='proved')[0], 0)

    def test_a_verified_result_is_proved(self):
        self._checked('INCREMENTAL', 'verified')

    def test_an_approved_result_is_proved(self):
        self._checked('SUBSTANTIVE', 'approved')

    def _rewrite(self, **fields) -> None:
        """Changes fields of the claim's record, as the owner's own work."""

        def build():
            path = self.root / _RECORD
            path.write_text(
                json.dumps({
                    **json.loads(path.read_text()),
                    **fields
                }, indent=2) + '\n')
            self.commit('Change the record')

        self._manual(build)

    def test_the_record_does_not_choose_what_is_checked(self):
        self.add_setup()
        self.add_claim()
        self.add_claim_seal()
        tip = self.git('rev-parse', 'HEAD')
        # Another theorem, which is proved; and trust levels whose check is
        # not the Lean audit alone, with and without a theorem in the
        # record: the claim names one, so it is asked for.
        for fields in ({
                'lean_theorem': 'LoopGT.Toy.calibration'
        }, {
                'trust_level': 'L2'
        }, {
                'trust_level': 'L4'
        }, {
                'trust_level': 'L4',
                'lean_theorem': None
        }):
            with self.subTest(fields=fields):
                self._rewrite(**fields)
                code, output = self._audit(claim='sorry', calibration='proved')
                self.assertEqual(code, 1)
                self.assertIn(
                    f'FAIL: toy: {self.theorem}: the result better_bound is '
                    'verified, but its theorem is sorry', output)
                self.git('reset', '-q', '--hard', tip)
        # The theorem that the record names is asked for as well.
        self._rewrite(lean_theorem='LoopGT.Toy.calibration')
        code, output = self._audit(claim='proved', calibration='sorry')
        self.assertEqual(code, 1)
        self.assertIn('FAIL: toy: LoopGT.Toy.calibration: the result', output)
        self.assertEqual(
            self._audit(claim='proved', calibration='proved')[0], 0)

    def test_a_record_or_a_claim_that_is_a_link_fails(self):
        self.add_setup()
        self.add_claim()
        self.add_claim_seal()
        tip = self.git('rev-parse', 'HEAD')
        for path in (_RECORD, _CLAIM_FILE):
            with self.subTest(path=path):
                self._manual(lambda path=path: self._link(path, 'copy.json'))
                # The tools read through the link, and so see what was there.
                self.assertEqual(json.loads((self.root / path).read_text()),
                                 json.loads(self.git('show', f'{tip}:{path}')))
                code, output = self._audit(claim='proved')
                self.assertEqual(code, 1)
                self.assertIn(
                    f'FAIL: {path} is not a regular file (git mode 120000)',
                    output)
                self.git('reset', '-q', '--hard', tip)

        for path, text in ((_RECORD, '[]\n'), (_RECORD, 'null\n'),
                           (_CLAIM_FILE, '[]\n'), (_CLAIM_FILE, 'null\n'),
                           (_CLAIM_FILE, 'not JSON\n')):
            with self.subTest(path=path, text=text):

                def build(path=path, text=text):
                    (self.root / path).write_text(text)
                    self.commit('Break a file')

                self._manual(build)
                code, output = self._audit(claim='proved')
                self.assertEqual(code, 1)
                self.assertIn(
                    f'FAIL: {path} is not JSON' if 'not' in text else
                    f'FAIL: {path} is not a JSON object', output)
                self.git('reset', '-q', '--hard', tip)

    def test_a_status_that_is_no_string_says_nothing(self):
        self.add_setup()
        self.add_claim()
        self.add_claim_seal()
        for status in (['verified'], {'status': 'verified'}, 5, None):
            with self.subTest(status=status):
                self._rewrite(status=status)
                # The ledger refuses such a record; this check does not
                # stop on it.
                code, output = self._audit(claim='sorry')
                self.assertEqual(code, 0, output)
                self.assertIn('audit gate OK', output)
                self.git('reset', '-q', '--hard', 'HEAD^')


if __name__ == '__main__':
    unittest.main()
