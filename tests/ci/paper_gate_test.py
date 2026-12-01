"""Tests of the gate on the pull request of a paper built by the pipelines."""

import unittest

from loopgt.records import ledger
from loopgt.records import scaffold
from loopgt.records import sources
from loopgt.records import unit_runs
from ci.gate import commit_messages
from ci.gate import lean_lint
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import source_records
from ci.gate import stages
from ci.lean import audit_gate
from tests import fake_paper
from tests import fake_repo
from tests.records import unit_runs_test

_LONG_SUBJECT = 'Prove ' + 'a very long statement ' * 4


class PaperTest(fake_paper.TestCase):
    """The checks of gate.yml on a paper built by the pipelines."""

    def _manual(self, build) -> str:
        """Adds the owner's own work, as a stage."""
        return self.stage(f'{stages.TRAILER}: manual', build, 'fix')

    def _note(self) -> None:
        """Commits one new file, which no rule minds."""
        number = len(list(self.root.glob('note-*.txt'))) + 1
        (self.root / f'note-{number}.txt').write_text('A note.\n')
        self.commit(f'Add note {number}')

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
        self.assertIn(
            '    calibrate toy: 3 commit(s), the strict rules; merged in '
            f'{plan.segments[1].commit[:12]} by Test', output)
        self.assertIn('    setup toy: 2 commit(s), the owner\'s rules; merged',
                      output)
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
        self._manual(self._note)
        code, output = self.gate(review_gate)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: domains/toy/frontier.md: a pull request that touches a '
            'result must not change a domain\'s open questions', output)
        # The stage has a third commit, which only the strict rules refuse.
        self.assertIn('two commits per review round', output)

    def test_the_ledger_reads_every_stage(self):
        self.add_setup()
        side = self.start()
        # Only a sealed claim is approved, and the seal comes a stage later.
        self.write_claim('SUBSTANTIVE', status='approved')
        self.merge(side, f'{stages.TRAILER}: research toy:{fake_paper.CLAIM}')
        self.add_claim_seal()
        self.assertEqual(
            ledger.validate(self.root,
                            ledger.load_all(self.root)[0][0]), [])
        code, output = self.gate(review_gate)
        self.assertEqual(code, 1)
        research, sealing = output.split('Stage "seal ')
        self.assertIn(
            'FAIL: better_bound: status "approved" needs a sealed or frozen '
            'claim', research)
        self.assertNotIn('FAIL', sealing)

    def test_a_strict_stage_changes_no_protected_path_and_not_the_index(self):
        self.add_setup()
        sealed = 'lean/LoopGT/Domains/Toy/Setup.lean'

        def build():
            (self.root / 'AGENTS.md').write_text('Other rules.\n')
            # Protected since the stage before this one sealed it.
            (self.root / sealed).write_text('def setup := 2\n')
            index = self.root / ledger.INDEX_PATH
            index.parent.mkdir(exist_ok=True)
            index.write_text('Another index.\n')
            self.commit('Change the rules')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        self._manual(self._note)
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: under the strict rules the stage "calibrate toy" may not '
            f'change protected paths: AGENTS.md, {sealed}\n', output)
        code, output = self.gate(results_index)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: under the strict rules the stage "calibrate toy" may not '
            f'change {ledger.INDEX_PATH}', output)
        self.assertIn(
            'merged by a merge commit (git merge --no-ff) with the line '
            f'"{stages.TRAILER}: index"', output)

    def test_the_owners_own_change_is_a_stage_called_manual(self):
        self.add_setup()
        tip = self.git('rev-parse', 'HEAD')

        def build():
            (self.root / 'AGENTS.md').write_text('Other rules.\n')
            self.commit('Change the rules')

        build()
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            f'FAIL: under the strict rules the commits {tip[:12]}..'
            f'{self.git("rev-parse", "HEAD")[:12]} on the branch itself, which '
            'no stage names, may not change protected paths: '
            'AGENTS.md', output)
        self.git('commit', '-q', '--amend', '-m',
                 f'Change the rules\n\n{stages.TRAILER}: manual')
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn('only a merge commit names a stage', output)
        self.assertIn('may not change protected paths', output)
        self.git('reset', '-q', '--hard', tip)
        merge = self._manual(build)
        code, output = self.gate(protected)
        self.assertEqual(code, 0, output)
        self.assertIn(
            '    manual: 1 commit(s), the owner\'s rules, the owner\'s own '
            f'work, which no stage\'s rules check; merged in {merge[:12]} by '
            'Test', output)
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

    def test_the_messages_of_a_strict_stage_are_checked(self):
        self.add_setup()

        def build():
            (self.root / 'other.txt').write_text('Something.\n')
            self.commit(_LONG_SUBJECT)

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        # A stage that passes does not make up for one that fails.
        self._manual(self._note)
        code, output = self.gate(commit_messages)
        self.assertEqual(code, 1)
        self.assertIn('FAIL: these have a subject of more than 72', output)
        self.assertIn('git rebase -i --rebase-merges', output)
        self.assertNotIn('git rebase -i on the branch', output)
        self.git('reset', '-q', '--hard', 'HEAD^^')
        self._manual(build)
        code, output = self.gate(commit_messages)
        self.assertEqual(code, 0)
        self.assertIn('These have a subject of more than 72', output)

    def test_the_lean_files_of_a_strict_stage_are_checked(self):
        self.add_setup()

        def build():
            path = self.root / 'lean/LoopGT/Domains/Toy/Extra.lean'
            path.write_text('axiom bad : False\n')
            self.commit('Add an axiom')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        self._manual(self._note)
        code, output = self.gate(lean_lint)
        self.assertEqual(code, 1)
        self.assertIn(
            'FAIL: these Lean files hold what the strict rules '
            'forbid', output)
        self.git('reset', '-q', '--hard', 'HEAD^^')
        self._manual(build)
        self.stage(f'{stages.TRAILER}: calibrate toy', self._note)
        code, output = self.gate(lean_lint)
        self.assertEqual(code, 0)
        self.assertIn('Reported, never a failure', output)

    def test_the_source_records_of_a_strict_stage_are_checked(self):
        self.add_setup()

        def build():
            path = self.root / sources.model_path('toy')
            record = fake_repo.source(title='Another bound')
            del record['uses']
            path.write_text(
                sources.render([*sources.parse(path.read_text()), record]))
            self.commit('Add a source')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        self._manual(self._note)
        code, output = self.gate(source_records)
        self.assertEqual(code, 1)
        self.assertIn('maintainer\'s pull request may add source records to it',
                      output)
        self.git('reset', '-q', '--hard', 'HEAD^^')
        self._manual(build)
        self.assertEqual(self.gate(source_records)[0], 0)

    def test_the_records_of_runs_of_a_strict_stage_are_checked(self):
        self.add_setup()

        def build():
            path = self.root / 'domains/toy' / unit_runs.FILE_NAME
            entries = unit_runs.parse(path.read_text())
            path.write_text(
                unit_runs.dump([
                    *entries,
                    unit_runs_test.entry('20261201T000000Z-prover-fake-ab12')
                ]))
            (self.root / 'other.txt').write_text('Something.\n')
            self.commit('Record a run and add a file')

        self.stage(f'{stages.TRAILER}: calibrate toy', build)
        self._manual(self._note)
        code, output = self.gate(run_records)
        self.assertEqual(code, 1)
        self.assertIn('which changes nothing else', output)

    def test_the_index_matches_at_the_end(self):
        self.add_setup()
        self.add_claim()
        # A claim arrives without its row, which no stage of an agent adds.
        code, output = self.gate(results_index)
        self.assertEqual(code, 1)
        self.assertIn('differs from what the ledger generates', output)
        self.assertIn(
            'on a branch of its own, merged by a merge commit (git merge '
            f'--no-ff) with the line "{stages.TRAILER}: index"', output)

        def build():
            self.assertTrue(ledger.update_index(self.root))
            self.commit('Regenerate the index of the results')

        self.stage(f'{stages.TRAILER}: index', build, 'seal')
        self.assertEqual(self.failures(), [])

    def test_a_checked_result_is_proved_at_the_end(self):
        self.add_setup()
        self.add_claim()
        theorem = fake_repo.claim_names(namespaced=True)[0]
        # A candidate says nothing that the audit has to bear out.
        self.assertEqual(
            audit_gate.results_checked(self.root, self.base, 'HEAD'), ({}, []))
        self.add_claim_seal()
        checked, unread = audit_gate.results_checked(self.root, self.base,
                                                     'HEAD')
        self.assertEqual(unread, [])
        self.assertEqual(
            checked, {'toy': {
                theorem: 'the result better_bound is verified'
            }})
        self.assertEqual(
            audit_gate.compare({'toy': {
                theorem: 'proved'
            }}, {}, {}, checked), [])
        # A later stage of the same paper left a `sorry` under it. The base
        # has no such target, so the rule on the base says nothing.
        self.assertEqual(
            audit_gate.compare({'toy': {
                theorem: 'sorry'
            }}, {}, {}, checked), [
                f'toy: {theorem}: the result better_bound is verified, but '
                'its theorem is sorry'
            ])
        self.assertIn('not audited', audit_gate.compare({}, {}, {}, checked)[0])
        # What a later pull request does not touch, it does not answer for.
        head = self.git('rev-parse', 'HEAD')
        self.assertEqual(audit_gate.results_checked(self.root, head, 'HEAD'),
                         ({}, []))

    def test_a_verified_solution_is_named_once(self):
        self.add_setup()
        self.add_survey()
        self.add_challenge()
        self.add_solution()
        self.add_solution_seal()
        required = audit_gate.solutions_touched(self.root, self.base, 'HEAD')
        checked, _ = audit_gate.results_checked(self.root, self.base, 'HEAD')
        (theorem,) = required['toy']
        self.assertEqual(list(checked['toy']), [theorem])
        self.assertEqual(
            len(
                audit_gate.compare({'toy': {
                    theorem: 'sorry'
                }}, {}, required, checked)), 1)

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
        self.git('-c', 'rebase.rebaseMerges=false', 'rebase', '-q', 'main')
        self.base = self.git('rev-parse', 'main')
        plan = self.plan()
        self.assertEqual(
            [(segment.kind, segment.rules.strict) for segment in plan.segments],
            [(stages.UNMARKED, True)])
        code, output = self.gate(protected)
        self.assertEqual(code, 1)
        self.assertIn(
            'on the branch itself, which no stage names, may not change '
            'protected paths', output)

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
