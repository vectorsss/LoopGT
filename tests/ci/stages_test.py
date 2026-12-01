"""Tests for ci.gate.stages and for the gate on the pull request of a paper."""

import contextlib
import io
import json
import os
import pathlib
import subprocess
import sys
import unittest
from unittest import mock

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import unit_runs
from ci.gate import commit_messages
from ci.gate import maintainers
from ci.gate import stages
from ci import git
from tests import git_fixture

_ROOT = pathlib.Path(__file__).resolve().parents[2]
_BRANCH = 'paper/toy-1201-0000'
_OWNERS = frozenset({'owner'})
_MANIFEST = json.dumps({
    'name': 'toy',
    'title': 'Toy',
    'lean_module': 'LoopGT.Domains.Toy',
    'result_classes': ['bound'],
    'targets': [],
})
_LONG_SUBJECT = 'Prove ' + 'a very long statement ' * 4


def _rules(branch: str = _BRANCH, author: str = 'owner') -> maintainers.Rules:
    return maintainers.rules(branch, author, _OWNERS)


def _lock(**units: str) -> str:
    """A ``sealed.lock`` whose units hold one made-up hash each."""
    return json.dumps({
        'units': {
            name.replace('__', ':').replace('_at_', '@'): {
                'files': {
                    'x': digest
                }
            } for name, digest in units.items()
        }
    }) + '\n'


class ReadStageTest(unittest.TestCase):
    """The line that names a stage."""

    def test_each_kind_names_its_units(self):
        for line, kind, units in (
            ('setup toy', 'setup', ('toy',)),
            ('calibrate toy', 'calibrate', ('toy',)),
            ('survey toy', 'survey', ('toy',)),
            ('challenge toy@worst_ratio', 'challenge', ('toy@worst_ratio',)),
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
            ('setup', 'names one setup unit'),
            ('setup toy:claim', 'names one setup unit'),
            ('setup toy other', 'names one setup unit'),
            ('challenge toy', 'names one challenge unit'),
            ('research toy@question', 'names one claim unit'),
            ('seal', 'names one or more claim units'),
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


class _BranchTestCase(git_fixture.GitTestCase):
    """The branch of a paper on a base with one domain."""

    def setUp(self):
        super().setUp()
        self.base = self.commit(
            {
                'domains/toy/domain.json': _MANIFEST,
                'a.txt': 'a\n'
            }, 'Start.')
        self.git('switch', '-q', '-c', _BRANCH)

    def _head(self) -> str:
        return self.git('rev-parse', 'HEAD')

    def _stage(self, line: str, *commits: dict) -> tuple[str, str]:
        """Merges a branch of the given commits; returns merge and tip."""
        self.git('switch', '-q', '-c', 'side')
        for number, files in enumerate(commits, 1):
            self.commit(files, f'Work {number}.')
        tip = self._head()
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: {line}')
        self.git('branch', '-q', '-D', 'side')
        return self._head(), tip

    def _plan(self, rules: maintainers.Rules | None = None) -> stages.Plan:
        return stages.plan(self.root, self.base, 'HEAD', rules or _rules())

    def _assert_problem(self, plan: stages.Plan, words: str) -> None:
        self.assertTrue(any(words in problem for problem in plan.problems),
                        plan.problems)

    def _assert_unnamed(self, segment: stages.Segment, base: str) -> None:
        """Asserts that a segment is strict and runs from ``base`` to HEAD."""
        self.assertEqual((segment.kind, segment.base, segment.head),
                         (stages.UNMARKED, base, self._head()))
        self.assertTrue(segment.rules.strict)


class PlanTest(_BranchTestCase):
    """How a pull request is cut into segments."""

    def test_only_a_maintainers_paper_is_staged(self):
        self._stage('research toy:claim', {'b.txt': 'b\n'})
        for rules in (_rules('fix'), _rules('agent/x'),
                      _rules(_BRANCH, 'outsider')):
            with self.subTest(rules=str(rules)):
                plan = self._plan(rules)
                self.assertFalse(plan.staged)
                self.assertEqual(plan.segments,
                                 (stages.Segment(self.base, 'HEAD', rules),))
                self.assertEqual(plan.problems, ())
                self.assertEqual(plan.segments[0].heading, '')
        self.assertTrue(self._plan().staged)

    def test_a_stage_is_the_segment_of_a_merged_pull_request(self):
        merge, tip = self._stage('research toy:claim', {'b.txt': 'b\n'},
                                 {'c.txt': 'c\n'})
        plan = self._plan()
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
                              False), ('seal toy:claim', False),
                             ('index', False), ('manual', False)):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self._stage(line, {'b.txt': 'b\n'})
                (segment,) = self._plan().segments
                self.assertEqual(segment.rules.strict, strict)
                self.assertEqual((segment.rules.branch, segment.rules.author),
                                 (_BRANCH, 'owner'))

    def test_a_commit_on_the_branch_is_strict_and_names_nothing(self):
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.commit({'c.txt': 'c\n'}, 'Two.')
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)
        self.assertIn('on the branch itself, which no stage names',
                      segment.label)
        self.assertEqual(stages.table(plan, self.root), [
            f'    commits {self.base[:12]}..{self._head()[:12]} on the branch '
            'itself, which no stage names: 2 commit(s), the strict rules'
        ])
        # Not even the owner's line makes such a commit the owner's.
        for line in ('manual', 'seal toy:claim', 'bogus'):
            with self.subTest(line=line):
                self.commit({'d.txt': f'{line}\n'},
                            f'More.\n\n{stages.TRAILER}: {line}')
                plan = self._plan()
                self._assert_problem(
                    plan, f'{self._head()[:12]} has a LoopGT-Stage line, but '
                    'only a merge commit names a stage')
                (segment,) = plan.segments
                self._assert_unnamed(segment, self.base)

    def test_the_owners_own_work_is_a_stage_called_manual(self):
        merge, tip = self._stage('manual a fix of the docs', {'b.txt': 'b\n'})
        plan = self._plan()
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
        merge, tip = self._stage('survey toy', {'c.txt': 'c\n'})
        last = self.commit({'d.txt': 'd\n'}, 'Two.')
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual([(segment.kind, segment.base, segment.head)
                          for segment in plan.segments],
                         [(stages.UNMARKED, self.base, first),
                          ('survey', first, tip),
                          (stages.UNMARKED, merge, last)])

    def test_a_merge_that_names_no_stage_is_a_problem_and_strict(self):
        before = self._head()
        self.git('switch', '-q', 'main')
        self.commit({'m.txt': 'm\n'}, 'On main.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'main', '-m', 'Merge main.')
        plan = self._plan()
        self._assert_problem(plan, f'{self._head()[:12]} names no stage')
        self._assert_problem(plan, 'git rebase --rebase-merges')
        self._assert_problem(plan, 'git merge --no-ff')
        (segment,) = plan.segments
        self._assert_unnamed(segment, before)

    def test_a_merge_with_a_malformed_line_is_a_problem_and_strict(self):
        for line, words in (
            ('bogus toy', 'is not a stage: "bogus" is no kind of stage'),
            ('', 'is not a stage: its LoopGT-Stage line names no kind'),
            ('index toy', 'is not a stage: the stage "index" names no unit'),
        ):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self._stage(line, {'b.txt': 'b\n'})
                plan = self._plan()
                self._assert_problem(plan, words)
                (segment,) = plan.segments
                self._assert_unnamed(segment, self.base)

    def test_a_stage_starts_at_the_commit_it_is_merged_into(self):
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.git('switch', '-q', '-c', 'side', self.base)
        tip = self.commit({'c.txt': 'c\n'}, 'Work.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: survey toy')
        plan = self._plan()
        self._assert_problem(
            plan, 'does not start at the commit it was '
            'merged into')
        # Its segment is still what the stage's branch changed.
        self.assertEqual((plan.segments[1].base, plan.segments[1].head),
                         (self.base, tip))

    def test_a_stage_from_another_history_is_a_problem_and_strict(self):
        self.git('switch', '-q', '--orphan', 'other')
        self.commit({'z.txt': 'z\n'}, 'Elsewhere.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', '--allow-unrelated-histories',
                 'other', '-m', f'Merge.\n\n{stages.TRAILER}: seal toy:claim')
        plan = self._plan()
        self._assert_problem(plan, 'the two share no history')
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)

    def test_a_merge_that_changes_files_itself_is_a_problem(self):
        self.git('switch', '-q', '-c', 'side')
        self.commit({'b.txt': 'b\n'}, 'Work.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', '--no-commit', 'side')
        self.commit({'extra.txt': 'x\n'},
                    f'Merge.\n\n{stages.TRAILER}: survey toy')
        self._assert_problem(self._plan(), 'changes files itself')

    def test_a_stage_holds_no_merge_and_no_stage_line(self):
        self.git('switch', '-q', '-c', 'side')
        self.commit({'b.txt': 'b\n'}, 'Work.')
        self.git('switch', '-q', '-c', 'inner')
        self.commit({'c.txt': 'c\n'}, 'Inner work.')
        self.git('switch', '-q', 'side')
        self.git('merge', '-q', '--no-ff', 'inner', '-m', 'Merge inner.')
        self.commit({'d.txt': 'd\n'},
                    f'More.\n\n{stages.TRAILER}: seal toy:claim')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'side', '-m',
                 f'Merge.\n\n{stages.TRAILER}: research toy:claim')
        plan = self._plan()
        self._assert_problem(plan, 'holds the merge commit')
        self._assert_problem(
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
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'one', 'two', '-m',
                 f'Merge.\n\n{stages.TRAILER}: index')
        plan = self._plan()
        self._assert_problem(plan, 'merges more than one branch')
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)


class FastForwardTest(_BranchTestCase):
    """A stage's branch that reaches the paper's branch without a merge."""

    def _side(self, message: str) -> str:
        self.git('switch', '-q', '-c', 'side')
        self.commit({'b.txt': 'b\n'}, 'Work.')
        tip = self.commit({'AGENTS.md': 'Other rules.\n'}, message)
        self.git('switch', '-q', _BRANCH)
        return tip

    def test_a_fast_forward_makes_its_commits_strict(self):
        self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        # What git does by default with a branch that starts at the tip; the
        # message of the merge, with the owner's line, is dropped.
        self.git('merge', '-q', '--ff-only', 'side')
        self.assertEqual(self.git('rev-list', '--merges', f'{self.base}..HEAD'),
                         '')
        plan = self._plan()
        self._assert_problem(
            plan, 'has a LoopGT-Stage line, but only a merge '
            'commit names a stage')
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)

    def test_a_cherry_pick_makes_its_commit_strict(self):
        tip = self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        self.git('cherry-pick', tip)
        plan = self._plan()
        self._assert_problem(plan, 'only a merge commit names a stage')
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)

    def test_a_squash_quotes_the_line_which_then_names_nothing(self):
        self._side(f'Change the rules\n\n{stages.TRAILER}: manual')
        self.git('merge', '-q', '--squash', 'side')
        self.git('commit', '-q', '--no-edit')
        message = git.message(self.root, 'HEAD')
        self.assertIn(f'    {stages.TRAILER}: manual', message)
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self._assert_unnamed(segment, self.base)

    def test_the_gate_cannot_tell_who_made_a_merge_commit(self):
        # The limit of the form: a merge commit made on a stage's branch
        # reads as a stage once that branch is fast-forwarded. So the
        # paper's branch advances only by merges of its owner, and the
        # report names who committed each one.
        tip = self._side('Change the rules')
        self.git('switch', '-q', '--detach', self.base)
        self.git('-c', 'user.name=Somebody else', 'merge', '-q', '--no-ff', tip,
                 '-m', f'Merge.\n\n{stages.TRAILER}: manual')
        forged = self._head()
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--ff-only', forged)
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        (segment,) = plan.segments
        self.assertEqual(segment.kind, stages.MANUAL)
        self.assertFalse(segment.rules.strict)
        self.assertTrue(
            stages.table(plan, self.root)[0].endswith(
                f'merged in {forged[:12]} by Somebody '
                'else'))


class ShapeTest(_BranchTestCase):
    """A pipeline's stage changes only what its pipeline writes."""

    def _problems(self, words: str) -> list[str]:
        return [
            problem for problem in self._plan().problems if words in problem
        ]

    def _refused(self, line: str, *paths: str) -> list[str]:
        """Merges a stage that adds the paths; returns those it may not."""
        self._stage(
            line, {
                path:
                    f'{_MANIFEST}\n' if path.endswith('domain.json') else 'x\n'
                for path in paths
            })
        found = [
            problem.split(' changes ')[1].split(',')[0]
            for problem in self._problems('which its pipeline does not write')
        ]
        self.git('reset', '-q', '--hard', 'HEAD^')
        return found

    def test_the_stage_of_a_setup(self):
        allowed = ('domains/toy/domain.json', 'domains/toy/checkers.py',
                   'domains/toy/fixtures/valid/one.json',
                   'domains/toy/sources.json', 'domains/toy/runs.json',
                   'domains/toy/setup_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'lean/LoopGT/Domains/Toy/Proofs.lean',
                   'lean/LoopGT/Domains/Toy/Lemmas/One.lean',
                   'lean/LoopGT/Domains/Toy.lean', 'lean/LoopGT.lean',
                   'sealed.lock', 'results/README.md')
        refused = ('domains/toy/frontier.md', 'domains/toy/questions.json',
                   'domains/toy/challenges/q.json', 'domains/toy/claims/c.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Q.lean',
                   'lean/LoopGT/Domains/Toy/Claims/C.lean',
                   'domains/other/domain.json',
                   'lean/LoopGT/Domains/Other/Setup.lean',
                   'lean/LoopGT/Core.lean', 'README.md',
                   'results/c/result.json')
        self.assertEqual(self._refused('setup toy', *allowed), [])
        self.assertEqual(sorted(self._refused('setup toy', *refused)),
                         sorted(refused))

    def test_a_setup_does_not_choose_its_lean_directory(self):
        # The manifest is the stage's own file, so its word is not taken:
        # only the module of the layout gives a Lean directory.
        for module, path in (
            ('LoopGT.Domains.Other', 'lean/LoopGT/Domains/Other/Setup.lean'),
            ('LoopGT.Domains', 'lean/LoopGT/Domains/Other/Claims/C.lean'),
            ('LoopGT', 'lean/LoopGT/Core.lean'),
            (5, 'lean/LoopGT/Domains/Toy/Setup.lean'),
        ):
            with self.subTest(module=module):
                manifest = json.dumps({
                    **json.loads(_MANIFEST), 'lean_module': module
                })
                self._stage('setup toy', {
                    'domains/toy/domain.json': manifest,
                    path: 'x\n'
                })
                self.assertEqual(len(self._problems(f'changes {path}')), 1)
                self.git('reset', '-q', '--hard', 'HEAD^')
        self._stage(
            'setup toy', {
                'domains/toy/domain.json': 'not JSON',
                'lean/LoopGT/Domains/Toy/Setup.lean': 'x\n'
            })
        self.assertEqual(len(self._problems('changes lean/LoopGT/Domains')), 1)

    def test_a_stage_of_a_pack_without_a_manifest_has_no_lean_files(self):
        self.assertEqual(
            self._refused('setup other',
                          'lean/LoopGT/Domains/Other/Setup.lean'),
            ['lean/LoopGT/Domains/Other/Setup.lean'])
        self.assertEqual(
            self._refused('challenge other@q',
                          'lean/LoopGT/Domains/Other/Challenges/Q.lean'),
            ['lean/LoopGT/Domains/Other/Challenges/Q.lean'])

    def test_the_stage_of_a_challenge(self):
        allowed = ('domains/toy/challenges/worst_ratio.json',
                   'domains/toy/challenges/worst_ratio_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean',
                   'domains/toy/runs.json', 'sealed.lock', 'results/README.md')
        refused = ('domains/toy/challenges/other.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Other.lean',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'results/c/result.json')
        self.assertEqual(self._refused('challenge toy@worst_ratio', *allowed),
                         [])
        self.assertEqual(
            sorted(self._refused('challenge toy@worst_ratio', *refused)),
            sorted(refused))

    def test_a_challenge_writes_the_open_questions_only_to_register_one(self):
        open_questions = ('domains/toy/frontier.md',
                          'domains/toy/questions.json')
        # No register has the question of a hypothesis: the pipeline adds it.
        self.assertEqual(
            self._refused('challenge toy@worst_ratio', *open_questions), [])
        for register in (json.dumps({'worst_ratio': {}}), 'not JSON', '[]'):
            with self.subTest(register=register):
                self.git('reset', '-q', '--hard', self.base)
                self.commit({'domains/toy/questions.json': register},
                            'Register.')
                self._stage(
                    'challenge toy@worst_ratio', {
                        'domains/toy/frontier.md': 'x\n',
                        'domains/toy/questions.json': '{}\n'
                    })
                self.assertEqual(
                    len(self._problems('which its pipeline does not write')), 2)
        self.git('reset', '-q', '--hard', self.base)
        self.commit({'domains/toy/questions.json': json.dumps({'another': {}})},
                    'Register another.')
        self.assertEqual(
            self._refused('challenge toy@worst_ratio', *open_questions), [])

    def test_the_stages_of_a_seal_and_of_the_index(self):
        self.assertEqual(
            self._refused('seal toy:one toy:two', 'sealed.lock',
                          'results/README.md', 'results/one/result.json',
                          'results/two/result.json'), [])
        self.assertEqual(
            self._refused('seal toy:one', 'results/two/result.json',
                          'results/one/review.md'),
            ['results/one/review.md', 'results/two/result.json'])
        self.assertEqual(self._refused('index', 'results/README.md'), [])
        self.assertEqual(self._refused('index', 'sealed.lock'), ['sealed.lock'])

    def test_every_commit_counts_and_so_does_every_kind_of_change(self):
        # The first of two commits, where a pipeline commits what its agents
        # wrote; the last one is the seal.
        self._stage('setup toy', {'README.md': 'x\n'},
                    {'domains/toy/checkers.py': 'x\n'})
        self.assertEqual(len(self._problems('changes README.md')), 1)
        # A file that the base has, changed and then deleted.
        for text in ('changed\n', None):
            with self.subTest(text=text):
                self.git('reset', '-q', '--hard', self.base)
                self._stage('index', {'a.txt': text})
                self.assertEqual(len(self._problems('changes a.txt')), 1)

    def test_an_agents_stage_and_the_owners_own_have_no_shape(self):
        for line in ('research toy:claim', 'manual'):
            with self.subTest(line=line):
                self.assertEqual(
                    self._refused(line, 'README.md', 'sealed.lock'), [])
                self._stage(line, {'sealed.lock': _lock(toy='1')})
                self.assertEqual(self._plan().problems, ())
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_stage_seals_the_units_it_names(self):
        self.commit({'sealed.lock': _lock(toy='1')}, 'A sealed Setup.')
        for line, lock, words in (
            ('seal toy:one', _lock(toy='1', toy__one='2'), ''),
            ('seal toy:one toy:two', _lock(toy='1', toy__one='2',
                                           toy__two='3'), ''),
            ('challenge toy@q', _lock(toy='1', toy_at_q='2'), ''),
            ('setup other', _lock(toy='1', other='2'), ''),
                # An unsealed draft of a challenge seals nothing.
            ('challenge toy@q', _lock(toy='1'), ''),
            ('seal toy:one', _lock(toy='1', toy__two='2'),
             'the stage "seal toy:one" seals toy:two: a stage seals exactly '
             'the units that its line names'),
            ('seal toy:one', _lock(toy='1', toy__one='2', toy__two='3'),
             'seals toy:one, toy:two: a stage seals exactly'),
            ('seal toy:one', _lock(toy='1'), 'seals no unit'),
            ('challenge toy@q', _lock(toy='1', toy__claim='2'),
             'the stage "challenge toy@q" seals toy:claim: a stage seals no '
             'unit but the one that its line names'),
            ('setup other', _lock(toy='1', other='2', toy_at_q='3'),
             'seals other, toy@q: a stage seals no unit but the one'),
        ):
            with self.subTest(line=line, lock=lock):
                self._stage(line, {'sealed.lock': lock})
                found = self._problems(' seals ')
                self.assertEqual(len(found), 1 if words else 0, found)
                if words:
                    self.assertIn(words, found[0])
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_a_stage_changes_and_removes_no_seal(self):
        self.commit({'sealed.lock': _lock(toy='1', toy__old='1')},
                    'Two sealed units.')
        for lock, names in ((_lock(toy='changed', toy__old='1', toy__one='2'),
                             ['toy']), (_lock(toy__one='2'), ['toy',
                                                              'toy:old'])):
            with self.subTest(lock=lock):
                self._stage('seal toy:one', {'sealed.lock': lock})
                self.assertEqual([
                    problem.split('the seal of ')[1].split(':')[0] +
                    (':old' if 'toy:old' in problem else '')
                    for problem in self._problems('changes or removes the seal')
                ], names)
                self.git('reset', '-q', '--hard', 'HEAD^')

    def test_the_paths_are_those_of_the_records_modules(self):
        # Repeated in ci/gate/stages.py so that it imports only ci and the
        # frozen core.
        self.assertEqual(stages.INDEX_PATH, ledger.INDEX_PATH)
        self.assertEqual(stages.RECORD_NAME, ledger.RECORD_NAME)
        self.assertEqual(stages.RUNS_NAME, unit_runs.FILE_NAME)
        self.assertEqual(f'domains/toy/{stages.FRONTIER_NAME}',
                         frontier.path('toy'))
        self.assertEqual(f'domains/toy/{stages.REGISTER_NAME}',
                         questions.path('toy'))

    def test_the_checks_of_protected_files_import_only_the_frozen_core(self):
        done = subprocess.run([
            sys.executable, '-c', 'import sys\n'
            'from ci.gate import protected, commit_messages, lean_lint\n'
            'print("\\n".join(sorted(name for name in sys.modules '
            'if name.startswith("loopgt."))))'
        ],
                              cwd=_ROOT,
                              capture_output=True,
                              text=True,
                              check=True)
        loaded = done.stdout.split()
        self.assertIn('loopgt.core.freeze', loaded)
        self.assertEqual(
            [name for name in loaded if not name.startswith('loopgt.core')], [])


class TreeTest(_BranchTestCase):
    """The files that a segment's checks read."""

    def test_a_segment_reads_the_files_of_its_own_last_commit(self):
        self._stage('survey toy', {'b.txt': 'first\n'})
        self.commit({'b.txt': 'second\n'}, 'More.')
        first, last = self._plan().segments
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
                maintainers, 'load', return_value=_OWNERS):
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
                               (_BRANCH, 'outsider')):
            with self.subTest(branch=branch, author=author):
                code, output = self._main(branch, author)
                self.assertEqual(code, 1)
                self.assertIn('FAIL: these have a LoopGT-Stage line', output)

    def test_it_means_nothing_in_a_maintainers_other_pull_request(self):
        code, output = self._main('fix', 'owner')
        self.assertEqual(code, 0)
        self.assertNotIn('LoopGT-Stage', output)

    def test_a_message_that_is_not_utf_8_is_read_all_the_same(self):
        (self.root / 'message').write_bytes(b'Prove a bound by Erd\xf6s, ' +
                                            _LONG_SUBJECT.encode() + b'\n')
        self.git('commit', '-q', '--allow-empty', '-F', 'message')
        self.assertIn('Erd', git.message(self.root, 'HEAD'))
        self.assertEqual(
            len(stages.plan(self.root, self.base, 'HEAD', _rules()).segments),
            1)
        for branch in ('agent/x', _BRANCH):
            with self.subTest(branch=branch):
                code, output = self._main(branch, 'owner')
                self.assertEqual(code, 1)
                self.assertIn('Prove a bound by Erd', output)


if __name__ == '__main__':
    unittest.main()
