"""Tests for ci.gate.stages and for the gate on the pull request of a paper."""

import contextlib
import io
import json
import unittest
from unittest import mock

from loopgt.records import ledger
from loopgt.records import scaffold
from ci.gate import commit_messages
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import stages
from ci import git
from tests import fake_paper
from tests import git_fixture

_BRANCH = 'paper/toy-1201-0000'
_OWNERS = frozenset({'owner'})
_MANIFEST = json.dumps({
    'name': 'toy',
    'title': 'Toy',
    'lean_module': 'LoopGT.Domains.Toy',
    'result_classes': ['bound'],
    'targets': [],
})


def _rules(branch: str = _BRANCH, author: str = 'owner') -> maintainers.Rules:
    return maintainers.rules(branch, author, _OWNERS)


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

    def test_the_key_is_read_whatever_its_case(self):
        self.assertEqual(stages.stage_lines('x\n\nloopgt-stage : index\n'),
                         ['index'])

    def test_malformed_lines_say_why(self):
        for line, words in (
            ('bogus toy', 'names no stage'),
            ('setup', 'names one setup unit'),
            ('setup toy:claim', 'names one setup unit'),
            ('setup toy other', 'names one setup unit'),
            ('challenge toy', 'names one challenge unit'),
            ('research toy@question', 'names one claim unit'),
            ('seal', 'names one or more claim units'),
            ('index toy', 'names no stage'),
            ('research Toy:claim', 'is not a unit name'),
        ):
            with self.subTest(line=line):
                stage, problem = stages.read_stage(
                    f'Merge.\n\n{stages.TRAILER}: {line}')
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
        self.assertIn('Stage "research toy:claim"', segment.heading)
        self.assertEqual(
            stages.table(plan, self.root),
            ['    research toy:claim: 2 commit(s), the strict '
             'rules'])

    def test_each_kind_gets_its_rules(self):
        for line, strict in (('calibrate toy', True), ('survey toy', True),
                             ('research toy:claim', True),
                             ('solve toy:claim', True), ('setup toy', False),
                             ('challenge toy@question', False),
                             ('seal toy:claim', False), ('index', False)):
            with self.subTest(line=line):
                self.git('reset', '-q', '--hard', self.base)
                self._stage(line, {'sealed.lock': '{}\n'})
                (segment,) = self._plan().segments
                self.assertEqual(segment.rules.strict, strict)
                self.assertEqual((segment.rules.branch, segment.rules.author),
                                 (_BRANCH, 'owner'))

    def test_a_commit_on_the_branch_is_strict_unless_it_is_manual(self):
        first = self.commit({'b.txt': 'b\n'}, 'One.')
        second = self.commit({'c.txt': 'c\n'}, 'Two.')
        third = self.commit({'d.txt': 'd\n'},
                            f'Three.\n\n{stages.TRAILER}: manual')
        fourth = self.commit({'e.txt': 'e\n'},
                             f'Four.\n\n{stages.TRAILER}: manual a fix')
        fifth = self.commit({'f.txt': 'f\n'}, 'Five.')
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual(
            [(segment.kind, segment.base, segment.head, segment.rules.strict)
             for segment in plan.segments],
            [(stages.UNMARKED, self.base, second, True),
             (stages.MANUAL, second, fourth, False),
             (stages.UNMARKED, fourth, fifth, True)])
        del first, third  # Inside the segments.
        self.assertIn('the owner\'s own work, which no stage checks',
                      stages.table(plan, self.root)[1])

    def test_stages_and_commits_follow_each_other(self):
        self.commit({'b.txt': 'b\n'}, f'One.\n\n{stages.TRAILER}: manual')
        merge, tip = self._stage('survey toy', {'c.txt': 'c\n'})
        last = self.commit({'d.txt': 'd\n'},
                           f'Two.\n\n{stages.TRAILER}: manual')
        plan = self._plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual(
            [(segment.kind, segment.head) for segment in plan.segments],
            [(stages.MANUAL, self.git('rev-parse', f'{merge}^1')),
             ('survey', tip), (stages.MANUAL, last)])
        # The commit after a stage starts at its merge commit.
        self.assertEqual(plan.segments[2].base, merge)

    def test_a_merge_that_names_no_stage_is_a_problem_and_strict(self):
        before = self._head()
        self.git('switch', '-q', 'main')
        self.commit({'m.txt': 'm\n'}, 'On main.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'main', '-m', 'Merge main.')
        plan = self._plan()
        self._assert_problem(plan, 'names no stage')
        self._assert_problem(plan, 'git rebase --rebase-merges')
        (segment,) = plan.segments
        self.assertEqual((segment.kind, segment.base, segment.head),
                         (stages.UNMARKED, before, self._head()))
        self.assertTrue(segment.rules.strict)

    def test_a_merge_cannot_be_manual_and_a_commit_cannot_be_a_stage(self):
        self._stage('manual', {'b.txt': 'b\n'})
        self._assert_problem(self._plan(), 'marks a commit, not a merge')
        self.git('reset', '-q', '--hard', self.base)
        self.commit({'b.txt': 'b\n'}, f'One.\n\n{stages.TRAILER}: seal toy:c')
        plan = self._plan()
        self._assert_problem(
            plan, 'a commit on the branch itself can only be '
            '"manual"')
        self.assertTrue(plan.segments[0].rules.strict)

    def test_a_malformed_line_is_a_problem(self):
        self._stage('bogus toy', {'b.txt': 'b\n'})
        plan = self._plan()
        self._assert_problem(plan, '"bogus toy" names no stage')
        self.assertTrue(plan.segments[0].rules.strict)

    def test_a_stage_starts_at_the_commit_it_is_merged_into(self):
        self.commit({'b.txt': 'b\n'}, f'One.\n\n{stages.TRAILER}: manual')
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
            plan, 'only a commit on the branch itself names '
            'a stage')

    def test_a_merge_of_two_branches_is_a_problem(self):
        self.git('switch', '-q', '-c', 'one')
        self.commit({'b.txt': 'b\n'}, 'One.')
        self.git('switch', '-q', '-c', 'two', self.base)
        self.commit({'c.txt': 'c\n'}, 'Two.')
        self.git('switch', '-q', _BRANCH)
        self.git('merge', '-q', '--no-ff', 'one', 'two', '-m',
                 f'Merge.\n\n{stages.TRAILER}: survey toy')
        plan = self._plan()
        self._assert_problem(plan, 'merges more than one branch')
        self.assertTrue(plan.segments[0].rules.strict)


class ShapeTest(_BranchTestCase):
    """A pipeline's stage changes only what its pipeline writes."""

    def _refused(self, line: str, *paths: str) -> list[str]:
        self.git('reset', '-q', '--hard', self.base)
        self._stage(
            line, {
                path:
                    f'{_MANIFEST}\n' if path.endswith('domain.json') else 'x\n'
                for path in paths
            })
        return [
            problem.split(' changes ')[1].split(',')[0]
            for problem in self._plan().problems
            if 'which its pipeline does not write' in problem
        ]

    def test_the_stage_of_a_setup(self):
        allowed = ('domains/toy/domain.json', 'domains/toy/checkers.py',
                   'domains/toy/fixtures/valid/one.json',
                   'domains/toy/sources.json', 'domains/toy/runs.json',
                   'domains/toy/setup_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'lean/LoopGT/Domains/Toy.lean', 'lean/LoopGT.lean',
                   'sealed.lock', 'results/README.md')
        refused = ('domains/toy/frontier.md', 'domains/toy/questions.json',
                   'domains/toy/challenges/q.json', 'domains/toy/claims/c.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Q.lean',
                   'lean/LoopGT/Domains/Toy/Claims/C.lean',
                   'domains/other/domain.json', 'lean/LoopGT/Core.lean',
                   'README.md', 'results/c/result.json')
        self.assertEqual(self._refused('setup toy', *allowed), [])
        self.assertEqual(sorted(self._refused('setup toy', *refused)),
                         sorted(refused))

    def test_the_stage_of_a_challenge(self):
        allowed = ('domains/toy/challenges/worst_ratio.json',
                   'domains/toy/challenges/worst_ratio_review_agent.md',
                   'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean',
                   'domains/toy/runs.json', 'domains/toy/frontier.md',
                   'domains/toy/questions.json', 'sealed.lock',
                   'results/README.md')
        refused = ('domains/toy/challenges/other.json',
                   'lean/LoopGT/Domains/Toy/Challenges/Other.lean',
                   'lean/LoopGT/Domains/Toy/Setup.lean',
                   'results/c/result.json')
        self.assertEqual(self._refused('challenge toy@worst_ratio', *allowed),
                         [])
        self.assertEqual(
            sorted(self._refused('challenge toy@worst_ratio', *refused)),
            sorted(refused))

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

    def test_an_agents_stage_has_no_shape(self):
        self.assertEqual(self._refused('research toy:claim', 'README.md'), [])


class TreeTest(_BranchTestCase):
    """The files that a segment's checks read."""

    def test_a_segment_reads_the_files_of_its_own_last_commit(self):
        self._stage('survey toy', {'b.txt': 'first\n'})
        self.commit({'b.txt': 'second\n'}, f'More.\n\n{stages.TRAILER}: manual')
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


class StageLineTest(git_fixture.GitTestCase):
    """Only the owner's pipelines write a stage line."""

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


class PaperTest(fake_paper.TestCase):
    """The checks of gate.yml on a paper built by the pipelines."""

    def test_a_whole_paper_passes_every_check(self):
        self.add_paper()
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual(
            [(segment.name, segment.rules.strict) for segment in plan.segments],
            [('setup toy', False), ('calibrate toy', True),
             ('survey toy', True), ('challenge toy@worst_ratio', False),
             ('research toy:better_bound', True),
             ('seal toy:better_bound', False),
             (f'solve toy:{fake_paper.SOLUTION}', True),
             (f'seal toy:{fake_paper.SOLUTION}', False)])
        self.assertEqual(self.failures(), [])
        _, output = self.gate(protected)
        self.assertIn('read stage by stage', output)
        self.assertIn('    calibrate toy: 3 commit(s), the strict rules',
                      output)
        self.assertIn('    setup toy: 2 commit(s), the owner\'s rules', output)
        _, output = self.gate(review_gate)
        self.assertIn('Stage "research toy:better_bound"', output)
        self.assertIn('its stage "research" holds what agents committed',
                      output)

    def test_the_same_commits_fail_where_they_are_not_staged(self):
        self.add_paper()
        mixed = self.failures(branch='everything')
        self.assertTrue(
            any('must not change a domain\'s open questions' in line
                for line in mixed), mixed)
        self.assertTrue(
            any('must not change a challenge' in line for line in mixed), mixed)
        outside = self.failures(author='outsider')
        self.assertTrue(
            any('may not change protected paths' in line for line in outside),
            outside)
        self.assertTrue(
            any('have a LoopGT-Stage line' in line for line in outside),
            outside)

    def test_a_stage_is_judged_by_its_own_last_commit(self):
        self.add_setup()
        self.add_survey()
        self.add_challenge()
        self.add_solution()
        self.add_solution_seal()
        solved = self.plan().segments[3]
        self.assertEqual(solved.kind, 'solve')
        # The seal that follows sets the solution's status, so the files at
        # the end are no longer what `new-solution` wrote.
        late = review_gate.check(self.root, solved.base, solved.head, True)
        self.assertTrue(
            any('is not what `new-solution` writes' in problem
                for problem in late.problems), late.problems)
        with stages.tree(self.root, solved, 'HEAD') as tree:
            self.assertEqual(
                review_gate.check(tree, solved.base, solved.head,
                                  True).problems, [])
        self.assertEqual(self.failures(), [])

    def test_a_stage_of_a_claim_leaves_the_open_questions_alone(self):
        self.add_setup()
        self.add_survey()
        side = self.start()
        self.write_claim()
        path = self.root / 'domains/toy/frontier.md'
        path.write_text(path.read_text() + '\nMore.\n')
        self.commit('Change the open questions')
        self.merge(side, f'{stages.TRAILER}: research toy:{fake_paper.CLAIM}')
        failures = self.failures()
        self.assertTrue(
            any('domains/toy/frontier.md: a pull request that touches a '
                'result must not change a domain\'s open questions' in line
                for line in failures), failures)

    def test_a_strict_stage_changes_no_protected_path_and_not_the_index(self):
        self.add_setup()

        def build():
            (self.root / 'AGENTS.md').write_text('Other rules.\n')
            index = self.root / ledger.INDEX_PATH
            index.parent.mkdir(exist_ok=True)
            index.write_text('Another index.\n')
            self.commit('Change the rules')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: under the strict rules the stage "calibrate toy" may not '
            'change protected paths. It changes: AGENTS.md', output)
        code, output = self.gate(results_index)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: the stage "calibrate toy" is under the strict rules and '
            f'may not change {ledger.INDEX_PATH}', output)

    def test_the_owners_own_commit_says_that_it_is_manual(self):
        self.add_setup()
        (self.root / 'AGENTS.md').write_text('Other rules.\n')
        self.commit('Change the rules')
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: under the strict rules the stage "unmarked" may not change '
            'protected paths. It changes: AGENTS.md', output)
        self.git('commit', '-q', '--amend', '-m',
                 f'Change the rules\n\n{stages.TRAILER}: manual')
        code, output = self.gate(protected)
        self.assertEqual(code, 0, output)
        self.assertIn(
            '    manual: 1 commit(s), the owner\'s rules: the owner\'s own '
            'work, which no stage checks', output)
        self.assertEqual(self.failures(), [])

    def test_a_pipelines_stage_changes_only_what_its_pipeline_writes(self):
        side = self.start('seal')
        self.write_setup()
        (self.root / 'README.md').write_text('Something else.\n')
        self.commit('Change the README')
        self.merge(side, f'{stages.TRAILER}: setup toy')
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: the stage "setup toy" changes README.md, which its '
            'pipeline does not write', output)

    def test_a_stage_holds_one_solution(self):
        self.add_setup()
        self.add_survey()
        self.add_challenge()

        def build():
            for value in ('17/12', '3/2'):
                scaffold.new_solution(self.root, fake_paper.QUESTION, 'lower',
                                      value)
            self.commit('Solve it twice')

        self.stage(f'{stages.TRAILER}: solve toy:{fake_paper.SOLUTION}', build)
        failures = self.failures()
        self.assertTrue(
            any('a pull request adds one solution' in line
                for line in failures), failures)

    def test_the_index_matches_at_the_end(self):
        self.add_setup()
        self.add_claim()
        # A claim arrives without its row, which no stage of an agent adds.
        code, output = self.gate(results_index)
        self.assertEqual(code, 1)
        self.assertIn('differs from what the ledger generates', output)

        def build():
            self.assertTrue(ledger.update_index(self.root))
            self.commit('Regenerate the index of the results')

        self.stage(f'{stages.TRAILER}: index', build, 'seal')
        self.assertEqual(self.failures(), [])

    def _move_main(self) -> None:
        self.git('switch', '-q', 'main')
        (self.root / 'notes.txt').write_text('On main.\n')
        self.commit('Change main')
        self.git('switch', '-q', fake_paper.BRANCH)

    def test_a_rebase_that_keeps_the_merges_keeps_the_stages(self):
        self.add_paper()
        names = [segment.name for segment in self.plan().segments]
        self._move_main()
        self.git('rebase', '-q', '--rebase-merges', 'main')
        self.base = self.git('rev-parse', 'main')
        plan = self.plan()
        self.assertEqual(plan.problems, ())
        self.assertEqual([segment.name for segment in plan.segments], names)
        # The seals hold what the files say, not which commits made them.
        self.assertEqual(self.failures(), [])

    def test_a_rebase_that_flattens_the_branch_makes_everything_strict(self):
        self.add_setup()
        self.add_calibration()
        self._move_main()
        self.git('rebase', '-q', 'main')
        self.base = self.git('rev-parse', 'main')
        plan = self.plan()
        self.assertEqual(
            [(segment.kind, segment.rules.strict) for segment in plan.segments],
            [(stages.UNMARKED, True)])
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn('the stage "unmarked" may not change protected paths',
                      output)

    def test_main_is_taken_by_a_rebase_not_by_a_merge(self):
        self.add_setup()
        self._move_main()
        self.git('merge', '-q', '--no-ff', 'main', '-m', 'Merge main')
        self.base = self.git('merge-base', 'main', 'HEAD')
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn('names no stage', output)
        self.assertIn('git rebase --rebase-merges', output)


if __name__ == '__main__':
    unittest.main()
