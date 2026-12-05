"""Tests for ci.gate.stages and for the gate on the pull request of a paper."""

import contextlib
import io
import os
import subprocess
import unittest
from unittest import mock

from ci.gate import commit_messages
from ci.gate import maintainers
from ci.gate import stages
from ci import git
from tests import git_fixture
from tests import stage_fixture

_LONG_SUBJECT = 'Prove ' + 'a very long statement ' * 4


class ReadStageTest(unittest.TestCase):
    """The line that names a stage."""

    def test_each_kind_names_its_units(self):
        for line, kind, units in (
            ('setup toy', 'setup', ('toy',)),
            ('calibrate toy', 'calibrate', ('toy',)),
            ('survey toy', 'survey', ('toy',)),
            ('challenge toy@worst_ratio', 'challenge', ('toy@worst_ratio',)),
            ('attest toy@worst_ratio', 'attest', ('toy@worst_ratio',)),
            ('solve toy:ratio_lower_2', 'solve', ('toy:ratio_lower_2',)),
            ('research toy:better_bound', 'research', ('toy:better_bound',)),
            ('seal toy:one toy:two', 'seal', ('toy:one', 'toy:two')),
            ('index', 'index', ()),
            ('manual', 'manual', ()),
            ('manual a fix of the docs', 'manual', ()),
        ):
            with self.subTest(line=line):
                self.assertEqual(
                    stages.read_stage(f'Merge.\n\n{stages.TRAILER}: {line}\n'),
                    (stages.Stage(kind, units), ''))

    def test_a_message_without_the_line_names_none(self):
        self.assertEqual(stages.read_stage('Merge.\n\nA body.\n'), (None, ''))

    def test_the_line_starts_in_the_first_column_in_any_case(self):
        self.assertEqual(stages.stage_lines('x\n\nloopgt-stage : index\r\n'),
                         ['index'])
        # git indents the messages it quotes, in a squash for example.
        for message in ('x\n\n    LoopGT-Stage: manual\n',
                        'x\n\n\tLoopGT-Stage: manual\n',
                        'Explain the LoopGT-Stage: manual line\n'):
            with self.subTest(message=message):
                self.assertEqual(stages.stage_lines(message), [])
                self.assertEqual(stages.read_stage(message), (None, ''))

    def test_malformed_lines_say_why(self):
        for line, words in (
            ('', 'names no kind of stage: the kinds are setup,'),
            ('   ', 'names no kind of stage'),
            ('bogus toy', '"bogus" is no kind of stage: the kinds are setup,'),
            ('setup', 'names one setup unit, but its line names none'),
            ('setup toy:claim', 'names one setup unit'),
            ('setup toy other', 'names one setup unit'),
            ('challenge toy', 'names one challenge unit'),
            ('attest toy:claim', 'names one challenge unit'),
            ('attest toy@a toy@b', 'names one challenge unit'),
            ('research toy@question', 'names one claim unit'),
            ('seal', 'names one or more claim units, but its line names none'),
            ('seal toy', 'names one or more claim units, which "toy" is not'),
            ('index toy', 'the stage "index" names no unit, but "toy" follows'),
            ('research Toy:claim', 'is not a unit name'),
        ):
            with self.subTest(line=line):
                stage, problem = stages.read_stage(
                    f'Merge.\n\n{stages.TRAILER}:{line}')
                self.assertIsNone(stage)
                self.assertIn(words, problem)
        stage, problem = stages.read_stage(
            f'x\n\n{stages.TRAILER}: index\n{stages.TRAILER}: manual')
        self.assertIsNone(stage)
        self.assertIn('2 LoopGT-Stage lines', problem)


class PlanTest(stage_fixture.BranchTestCase):
    """How a pull request is cut into segments."""

    def test_only_a_maintainers_paper_is_staged(self):
        self.stage('research toy:claim', {'b.txt': 'b\n'})
        for rules in (stage_fixture.rules('fix'),
                      stage_fixture.rules('agent/x'),
                      stage_fixture.rules(stage_fixture.BRANCH, 'outsider')):
            with self.subTest(rules=str(rules)):
                plan = self.plan(rules)
                self.assertFalse(plan.staged)
                self.assertEqual(plan.segments,
                                 (stages.Segment(self.base, 'HEAD', rules),))
                self.assertEqual(plan.problems, ())
                self.assertEqual(plan.segments[0].heading, '')
        self.assertTrue(self.plan().staged)

    def test_a_stage_is_the_segment_of_a_merged_pull_request(self):
        merge, tip = self.stage('research toy:claim', {'b.txt': 'b\n'},
                                {'c.txt': 'c\n'})
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assertEqual((segment.base, segment.head, segment.commit),
                         (self.base, tip, merge))
        self.assertEqual((segment.kind, segment.units, segment.name),
                         ('research', ('toy:claim',), 'research toy:claim'))
        self.assertTrue(segment.rules.strict)
        self.assertEqual(segment.label, 'the stage "research toy:claim"')
        self.assertIn('Stage "research toy:claim"', segment.heading)
        self.assertEqual(stages.table(plan, self.root), [
            '    research toy:claim: 2 commit(s), the strict rules; merged in '
            f'{merge[:12]} by Test'
        ])

    def test_each_kind_gets_its_rules(self):
        for line, strict in (('calibrate toy', True), ('survey toy', True),
                             ('research toy:claim', True),
                             ('solve toy:claim', True), ('setup toy', False),
                             ('challenge toy@question',
                              False), ('attest toy@question',
                                       False), ('seal toy:claim', False),
                             ('index', False), ('manual', False)):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self.stage(line, {'b.txt': 'b\n'})
                (segment,) = self.plan().segments
                self.assertEqual(segment.rules.strict, strict)
                self.assertEqual((segment.rules.branch, segment.rules.author),
                                 (stage_fixture.BRANCH, 'owner'))

    def test_a_commit_on_the_branch_is_strict_and_names_nothing(self):
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.commit({'c.txt': 'c\n'}, 'Two.')
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)
        self.assertIn('on the branch itself, which no stage names',
                      segment.label)
        self.assertEqual(stages.table(plan, self.root), [
            f'    commits {self.base[:12]}..{self.head()[:12]} on the branch '
            'itself, which no stage names: 2 commit(s), the strict rules'
        ])
        # Not even the owner's line makes such a commit the owner's.
        for line in ('manual', 'seal toy:claim', 'bogus'):
            with self.subTest(line=line):
                self.commit({'d.txt': f'{line}\n'},
                            f'More.\n\n{stages.TRAILER}: {line}')
                plan = self.plan()
                self.assert_problem(
                    plan, f'{self.head()[:12]} has a LoopGT-Stage line, but '
                    'only a merge commit names a stage')
                (segment,) = plan.segments
                self.assert_unnamed(segment, self.base)

    def test_the_owners_own_work_is_a_stage_called_manual(self):
        merge, tip = self.stage('manual a fix of the docs', {'b.txt': 'b\n'})
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assertEqual(
            (segment.kind, segment.base, segment.head, segment.commit),
            (stages.MANUAL, self.base, tip, merge))
        self.assertFalse(segment.rules.strict)
        self.assertEqual(stages.table(plan, self.root), [
            '    manual: 1 commit(s), the owner\'s rules, the owner\'s own '
            'work, which no stage\'s rules check; merged in '
            f'{merge[:12]} by Test'
        ])

    def test_stages_and_commits_follow_each_other(self):
        first = self.commit({'b.txt': 'b\n'}, 'One.')
        merge, tip = self.stage('survey toy', {'c.txt': 'c\n'})
        last = self.commit({'d.txt': 'd\n'}, 'Two.')
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual([(segment.kind, segment.base, segment.head)
                          for segment in plan.segments],
                         [(stages.UNMARKED, self.base, first),
                          ('survey', first, tip),
                          (stages.UNMARKED, merge, last)])

    def test_a_merge_that_names_no_stage_is_a_problem_and_strict(self):
        before = self.head()
        self.git('switch', '-q', 'main')
        self.commit({'m.txt': 'm\n'}, 'On main.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'main', '-m', 'Merge main.')
        plan = self.plan()
        self.assert_problem(plan, f'{self.head()[:12]} names no stage')
        self.assert_problem(plan, 'git rebase --rebase-merges')
        self.assert_problem(plan, 'git merge --no-ff')
        (segment,) = plan.segments
        self.assert_unnamed(segment, before)
        # Its commits are not the branch's own, and the report says so.
        merge = self.head()
        self.assertEqual(segment.commit, merge)
        words = f'the merge commit {merge[:12]} brings, which is no stage'
        self.assertEqual(segment.label, f'what {words},')
        self.assertEqual(segment.heading, f'What {words}:\n')
        self.assertIn(f'    what {words}: 2 commit(s), the strict rules',
                      stages.table(plan, self.root))
        # A commit made on the branch after it is a segment of its own.
        last = self.commit({'c.txt': 'c\n'}, 'More.')
        plan = self.plan()
        self.assertEqual([(segment.base, segment.head, segment.commit)
                          for segment in plan.segments],
                         [(before, merge, merge), (merge, last, '')])
        self.assertIn('on the branch itself, which no stage names',
                      plan.segments[1].label)

    def test_a_merge_with_a_malformed_line_is_a_problem_and_strict(self):
        for line, words in (
            ('bogus toy', 'is not a stage: "bogus" is no kind of stage'),
            ('', 'is not a stage: its LoopGT-Stage line names no kind'),
            ('index toy', 'is not a stage: the stage "index" names no unit'),
        ):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self.stage(line, {'b.txt': 'b\n'})
                plan = self.plan()
                self.assert_problem(plan, words)
                (segment,) = plan.segments
                self.assert_unnamed(segment, self.base)

    def test_a_stage_starts_at_the_commit_it_is_merged_into(self):
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.git('switch', '-q', '-c', 'side', self.base)
        tip = self.commit({'c.txt': 'c\n'}, 'Work.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: survey toy')
        plan = self.plan()
        self.assert_problem(
            plan, f'does not start at the commit it was merged into '
            f'({self.git("rev-parse", "HEAD^1")[:12]}), but at '
            f'{self.base[:12]}. Rebase its branch onto the tip of the '
            'paper\'s branch and merge it again')
        # The merge joins two lines of work, which is not an edit of the
        # owner's in the merge commit.
        self.assertEqual(len(plan.problems), 1, plan.problems)
        # Its segment is still what the stage's branch changed, under the
        # rules of the stage.
        self.assertEqual((plan.segments[1].base, plan.segments[1].head),
                         (self.base, tip))
        self.assertEqual(
            [(segment.kind, segment.rules.strict) for segment in plan.segments],
            [(stages.UNMARKED, True), ('survey', True)])

    def test_a_stage_from_another_history_is_a_problem_and_strict(self):
        self.git('switch', '-q', '--orphan', 'other')
        self.commit({'z.txt': 'z\n'}, 'Elsewhere.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', '--allow-unrelated-histories',
                 'other', '-m', f'Merge.\n\n{stages.TRAILER}: seal toy:claim')
        plan = self.plan()
        self.assert_problem(plan, 'the two share no history')
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)

    def test_a_merge_that_changes_files_itself_is_a_problem(self):
        self.git('switch', '-q', '-c', 'side')
        tip = self.commit({'b.txt': 'b\n'}, 'Work.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', '--no-commit', 'side')
        merge = self.commit({'extra.txt': 'x\n'},
                            f'Merge.\n\n{stages.TRAILER}: survey toy')
        plan = self.plan()
        self.assert_problem(plan, 'changes files itself')
        # The stage keeps its kind and its rules.
        (segment,) = plan.segments
        self.assertEqual(
            (segment.kind, segment.base, segment.head, segment.commit),
            ('survey', self.base, tip, merge))
        self.assertTrue(segment.rules.strict)

    def test_a_stage_holds_no_merge_and_no_stage_line(self):
        self.git('switch', '-q', '-c', 'side')
        self.commit({'b.txt': 'b\n'}, 'Work.')
        self.git('switch', '-q', '-c', 'inner')
        self.commit({'c.txt': 'c\n'}, 'Inner work.')
        self.git('switch', '-q', 'side')
        self.git('merge', '-q', '--no-ff', 'inner', '-m', 'Merge inner.')
        self.commit({'d.txt': 'd\n'},
                    f'More.\n\n{stages.TRAILER}: seal toy:claim')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: research toy:claim')
        plan = self.plan()
        self.assert_problem(plan, 'holds the merge commit')
        self.assert_problem(
            plan, 'only a merge commit on the branch itself names '
            'a stage')
        (segment,) = plan.segments
        self.assertEqual(segment.kind, 'research')
        self.assertTrue(segment.rules.strict)

    def test_a_merge_of_two_branches_is_a_problem_and_strict(self):
        self.git('switch', '-q', '-c', 'one')
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.git('switch', '-q', '-c', 'two', self.base)
        self.commit({'c.txt': 'c\n'}, 'Two.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--no-ff', 'one', 'two', '-m',
                 f'Merge.\n\n{stages.TRAILER}: index')
        plan = self.plan()
        self.assert_problem(plan, 'merges more than one branch')
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)


class FastForwardTest(stage_fixture.BranchTestCase):
    """A stage's branch that reaches the paper's branch without a merge."""

    def _side(self, message: str) -> str:
        self.git('switch', '-q', '-c', 'side')
        self.commit({'b.txt': 'b\n'}, 'Work.')
        tip = self.commit({'AGENTS.md': 'Other rules.\n'}, message)
        self.git('switch', '-q', stage_fixture.BRANCH)
        return tip

    def test_a_fast_forward_makes_its_commits_strict(self):
        self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        # What git does by default with a branch that starts at the tip; the
        # message of the merge, with the owner's line, is dropped.
        self.git('merge', '-q', '--ff-only', 'side')
        self.assertEqual(self.git('rev-list', '--merges', f'{self.base}..HEAD'),
                         '')
        plan = self.plan()
        self.assert_problem(
            plan, 'has a LoopGT-Stage line, but only a merge '
            'commit names a stage')
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)

    def test_a_cherry_pick_makes_its_commit_strict(self):
        tip = self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        self.git('cherry-pick', tip)
        plan = self.plan()
        self.assert_problem(plan, 'only a merge commit names a stage')
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)

    def test_a_squash_quotes_the_line_which_then_names_nothing(self):
        self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        self.git('merge', '-q', '--squash', 'side')
        self.git('commit', '-q', '--no-edit')
        message = git.message(self.root, 'HEAD')
        self.assertIn(f'    {stages.TRAILER}: manual', message)
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assert_unnamed(segment, self.base)

    def test_the_gate_cannot_tell_who_made_a_merge_commit(self):
        # The limit of the form: a merge commit made on a stage's branch
        # reads as a stage once that branch is fast-forwarded. So the
        # paper's branch advances only by merges of its owner, and the
        # report names who committed each one.
        tip = self._side('Change the rules')
        self.git('switch', '-q', '--detach', self.base)
        self.git('-c', 'user.name=Somebody else', 'merge', '-q', '--no-ff', tip,
                 '-m', f'Merge.\n\n{stages.TRAILER}: manual')
        forged = self.head()
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('merge', '-q', '--ff-only', forged)
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assertEqual(segment.kind, stages.MANUAL)
        self.assertFalse(segment.rules.strict)
        self.assertTrue(
            stages.table(plan, self.root)[0].endswith(
                f'merged in {forged[:12]} by Somebody '
                'else'))
        # A rebase that keeps the merges keeps their authors, and commits
        # them again in the name of whoever rebased.
        self.git('switch', '-q', 'main')
        self.commit({'m.txt': 'm\n'}, 'On main.')
        self.git('switch', '-q', stage_fixture.BRANCH)
        self.git('rebase', '-q', '--rebase-merges', 'main')
        self.base = self.git('rev-parse', 'main')
        plan = self.plan()
        self.assertEqual([segment.kind for segment in plan.segments],
                         [stages.MANUAL])
        self.assertTrue(
            stages.table(plan, self.root)[0].endswith(
                f'merged in {self.head()[:12]} by Somebody else (committed '
                'by Test)'))

    def test_the_message_of_a_tag_can_name_a_stage(self):
        # The other limit of the form: git copies the message of an
        # annotated tag into the merge commit that brings the tag in. So
        # the owner merges branches, with a message of their own.
        tip = self._side('Change the rules')
        self.git('tag', '-a', 'done', tip, '-m',
                 f'Done.\n\n{stages.TRAILER}: manual')
        self.git('merge', '-q', '--no-ff', '--no-edit', 'done')
        self.assertIn(f'\n{stages.TRAILER}: manual',
                      git.message(self.root, 'HEAD'))
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual([segment.kind for segment in plan.segments],
                         [stages.MANUAL])
        # With a message of the owner's the tag's is not taken.
        self.git('reset', '-q', '--hard', self.base)
        self.git('merge', '-q', '--no-ff', 'done', '-m',
                 f'Merge.\n\n{stages.TRAILER}: calibrate toy')
        self.assertEqual([(segment.kind, segment.rules.strict)
                          for segment in self.plan().segments],
                         [('calibrate', True)])


class TreeTest(stage_fixture.BranchTestCase):
    """The files that a segment's checks read."""

    def test_a_segment_reads_the_files_of_its_own_last_commit(self):
        self.stage('survey toy', {'b.txt': 'first\n'})
        self.commit({'b.txt': 'second\n'}, 'More.')
        first, last = self.plan().segments
        with stages.tree(self.root, last, 'HEAD') as tree:
            self.assertEqual(tree, self.root)
        with stages.tree(self.root, first, 'HEAD') as tree:
            self.assertNotEqual(tree, self.root)
            self.assertEqual((tree / 'b.txt').read_text(), 'first\n')
            self.assertEqual(git.resolve(tree, 'HEAD'), first.head)
            kept = tree
        self.assertFalse(kept.exists())
        self.assertEqual(len(self.git('worktree', 'list').splitlines()), 1)
        self.assertEqual((self.root / 'b.txt').read_text(), 'second\n')

    def test_paths_are_read_from_the_root_wherever_git_runs(self):
        # ``root`` is any directory inside the repository.
        inside = self.root / 'domains' / 'toy'
        self.assertEqual(git.mode(inside, 'HEAD', 'a.txt'), '100644')
        self.assertEqual(git.mode(inside, 'HEAD', 'domains'), '040000')
        self.assertIsNone(git.mode(inside, 'HEAD', 'domain.json'))
        # And letter by letter: a colon starts no pattern.
        self.assertIsNone(git.mode(self.root, 'HEAD', ':a.txt'))
        self.assertIsNone(git.mode(self.root, 'HEAD', '*.txt'))
        self.assertEqual(git.files_at(self.root, 'HEAD', ':domains'), [])
        self.assertEqual(git.files_at(inside, 'HEAD', 'domains'),
                         ['domains/toy/domain.json'])
        self.assertEqual(git.show(inside, 'HEAD', 'a.txt'), b'a\n')

    def test_a_revision_that_cannot_be_checked_out_is_an_error(self):
        with self.assertRaises(git.GitError):
            with git.work_tree(self.root, 'no-such-revision'):
                pass
        self.assertEqual(len(self.git('worktree', 'list').splitlines()), 1)

    def test_the_tree_does_not_take_the_callers_index(self):
        # git exports its index to the hooks of a commit.
        self.commit({'b.txt': 'b\n'}, 'More.')
        index = self.root / '.git' / 'index'
        before = index.read_bytes()
        with mock.patch.dict(os.environ, {'GIT_INDEX_FILE': str(index)}):
            with git.work_tree(self.root, self.base) as tree:
                self.assertFalse((tree / 'b.txt').exists())
        self.assertEqual(index.read_bytes(), before)
        self.assertEqual(self.git('status', '--porcelain'), '')


class StageLineTest(git_fixture.GitTestCase):
    """Only the owner writes a stage line."""

    def setUp(self):
        super().setUp()
        self.base = self.commit({'a.txt': 'a\n'}, 'Start.')
        self.commit({'b.txt': 'b\n'},
                    f'Add b\n\n{stages.TRAILER}: seal toy:claim')

    def _main(self, branch: str, author: str) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=stage_fixture.OWNERS):
            code = commit_messages.main([
                '--root',
                str(self.root), '--base', self.base, '--head', 'HEAD',
                '--branch', branch, '--author', author
            ])
        return code, output.getvalue()

    def test_it_fails_under_the_strict_rules(self):
        self.assertEqual(commit_messages.staged(self.root, self.base, 'HEAD'),
                         [self.git('rev-parse', 'HEAD')])
        for branch, author in (('agent/x', 'owner'), ('fix', 'outsider'),
                               (stage_fixture.BRANCH, 'outsider')):
            with self.subTest(branch=branch, author=author):
                code, output = self._main(branch, author)
                self.assertEqual(code, 1)
                self.assertIn('FAIL: these have a LoopGT-Stage line', output)

    def test_it_means_nothing_in_a_maintainers_other_pull_request(self):
        code, output = self._main('fix', 'owner')
        self.assertEqual(code, 0)
        self.assertNotIn('LoopGT-Stage', output)

    def test_a_message_that_is_not_utf_8_is_read_all_the_same(self):
        # ``git commit`` would store the message as UTF-8, so the commit is
        # written as it is, with a name and a message in Latin-1.
        tree = self.git('rev-parse', 'HEAD^{tree}')
        parent = self.git('rev-parse', 'HEAD')
        who = b'Zo\xeb Tester <tester@example.com> 1700000000 +0000'
        raw = (f'tree {tree}\nparent {parent}\n'.encode() + b'author ' + who +
               b'\ncommitter ' + who + b'\n\nProve a bound by Erd\xf6s, ' +
               _LONG_SUBJECT.encode() + b'\n')
        made = subprocess.run(
            ['git', 'hash-object', '-t', 'commit', '-w', '--stdin'],
            cwd=self.root,
            input=raw,
            capture_output=True,
            check=True).stdout.decode().strip()
        self.git('reset', '-q', '--hard', made)
        stored = subprocess.run(['git', 'cat-file', 'commit', 'HEAD'],
                                cwd=self.root,
                                capture_output=True,
                                check=True).stdout
        self.assertIn(b'Erd\xf6s', stored)
        self.assertIn('Erd', git.message(self.root, 'HEAD'))
        self.assertIn('Erd', git.subject(self.root, 'HEAD'))
        self.assertIn(' Tester', git.author(self.root, 'HEAD'))
        self.assertIn(' Tester', git.committer(self.root, 'HEAD'))
        self.assertEqual(
            len(
                stages.plan(self.root, self.base, 'HEAD',
                            stage_fixture.rules()).segments), 1)
        for branch in ('agent/x', stage_fixture.BRANCH):
            with self.subTest(branch=branch):
                code, output = self._main(branch, 'owner')
                self.assertEqual(code, 1)
                self.assertIn('Prove a bound by Erd', output)


if __name__ == '__main__':
    unittest.main()
