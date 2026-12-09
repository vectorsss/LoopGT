"""Tests for loopgt.pipelines.auto_informal.

The agents are scripted; git, the work trees, the runs and the gate are
real.
"""

import json
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import auto_informal
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import informal_solve
from loopgt.pipelines import pipeline
from loopgt.records import ledger
from loopgt.records import unit_runs
from ci.gate import commit_messages
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import source_records
from tests import fake_repo
from tests.pipelines import informal_solve_test
from tests.records import informal_test

QUESTION = informal_test.QUESTION
UNIT = informal_test.UNIT
ENVIRON = informal_solve_test.ENVIRON
UPPER = informal_solve_test.UPPER
LOWER = informal_solve_test.LOWER
_UPPER_BRANCH = 'agent/informal-worst-ratio-upper-3-over-2'
_NOT_TESTED = ('the checks of an informal proof have not been tested on toy: '
               'run python -m loopgt informal-selftest toy')


class AutoInformalTest(informal_solve_test.SolveTestCase):
    """auto-solve --informal on the toy challenge, a bound with two sides."""

    def setUp(self):
        super().setUp()
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.git_runner = fake_repo.RecordingRunner()

    def auto(self,
             agent,
             deliver=delivery.COMMIT,
             environ=None,
             **options) -> auto_informal.AutoInformalOutcome:
        """Runs auto-solve --informal with a scripted agent."""
        options.setdefault('rounds', 1)
        return auto_informal.auto_informal(
            self.root,
            QUESTION,
            auto_informal.AutoInformalOptions(
                scheduler=informal_solve.InformalOptions(**options),
                deliver=deliver),
            environ=ENVIRON if environ is None else environ,
            executor=fake_repo.reporting(agent),
            git_runner=self.git_runner,
            log=self.logged.append)

    def pass_selftest(self, problems=(), environ=None) -> None:
        """Leaves the outcome of a self-test of the checks of now."""
        prompts, models = informal_selftest.signature(self.root, environ or
                                                      ENVIRON)
        path = (informal_selftest.folder(self.root, 'toy') /
                informal_selftest.OUTCOME_NAME)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps({
                'domain': 'toy',
                'base': self.base,
                'prompts': prompts,
                'models': models,
                'drafts': [],
                'problems': list(problems)
            }))

    def git(self, *args: str) -> str:
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def files(self, commit: str) -> list[str]:
        """What a commit changes."""
        return self.git('show', '--name-only', '--format=', commit).split()

    def record(self, branch: str, result: str) -> dict:
        """The record of a result on a branch."""
        return json.loads(
            self.git('show', f'{branch}:results/{result}/result.json'))

    def assert_gate_passes(self, branch: str) -> None:
        """The gate takes the branch as a pull request under the strict
        rules, in a work tree of its head, and the ledger its result."""
        head = self.git('rev-parse', branch)
        self.git('switch', '-q', branch)
        try:
            self.assertEqual(
                review_gate.check(self.root, self.base, head, True).problems,
                [])
            self.assertEqual(
                run_records.check(self.root, self.base, head, True).problems,
                [])
            self.assertEqual(
                source_records.check(self.root, self.base, head, True).problems,
                [])
            self.assertEqual(
                results_index.check(self.root, self.base, head, True).problems,
                [])
            messages = commit_messages.check(self.root, self.base, head)
            self.assertEqual([
                found.failures for found in messages.values() if found.failures
            ], [])
            results, problems = ledger.load_all(self.root)
            self.assertEqual(problems, [])
            for result in results:
                self.assertEqual(ledger.validate(self.root, result), [])
        finally:
            self.git('switch', '-q', 'main')


class DeliveryTest(AutoInformalTest):
    """The branch and the pull request of an accepted draft."""

    def test_an_accepted_draft_is_a_result_in_two_commits(self):
        self.pass_selftest()
        outcome = self.auto(informal_solve_test.ScriptedProvers())
        self.assertEqual((outcome.challenge, outcome.attempts, outcome.refused,
                          outcome.not_delivered, sorted(outcome.accepted)),
                         (UNIT, 2, '', {}, ['lower', 'upper']))
        self.assertEqual([(found.side, found.result, found.value, found.grade,
                           found.conflict, found.problems)
                          for found in outcome.results],
                         [('lower', LOWER, '5/4', 'INCREMENTAL', '', ()),
                          ('upper', UPPER, '3/2', 'INCREMENTAL', '', ())])
        found = outcome.results[1]
        self.assertEqual(
            (found.branch, found.delivered.pushed, found.delivered.commits),
            (_UPPER_BRANCH, False, found.commits))
        research, review = found.commits
        self.assertEqual(
            self.git('rev-list', f'{self.base}..{found.branch}').split(),
            [review, research])
        folder = f'results/{UPPER}'
        self.assertEqual(self.files(research), [
            f'{folder}/claim.md', f'{folder}/evidence.md', f'{folder}/proof.md',
            f'{folder}/result.json', f'{folder}/sources.json'
        ])
        attempt = outcome.accepted['upper']
        runs = [
            attempt['run_id'],
            *json.loads(informal_solve.state_path(
                self.root, UNIT).read_text())['attempts'][1]['runs']
        ]
        self.assertEqual(
            self.files(review),
            sorted([
                f'{folder}/result.json', f'{folder}/review.md',
                f'{folder}/review_draft.md', f'{folder}/review_fidelity.md',
                f'{folder}/review_lemmas.md', f'{folder}/review_refutation.md',
                f'{folder}/review_round.md', f'{folder}/review_second.md',
                f'{folder}/runs.json', f'{folder}/summary.md'
            ] + [
                f'{folder}/runs/{run_id}/{name}' for run_id in runs
                for name in ('output.txt', 'prompt.md', 'run.json')
                # The scripted checks leave no last message.
                if name != 'output.txt' or run_id == attempt['run_id']
            ]))
        # The record: the prover's run in the research, the review after it.
        before = json.loads(self.git('show',
                                     f'{research}:{folder}/result.json'))
        self.assertEqual((before['research_run'], before['review_run'],
                          before['review_verdict'], before['status']),
                         (attempt['run_id'], None, None, 'candidate'))
        record = self.record(found.branch, UPPER)
        review_run = runs[7]
        self.assertRegex(review_run, '-reviewer-')
        self.assertEqual(
            (record['research_run'], record['review_run'],
             record['review_verdict'], record['review_significance'],
             record['status'], record['unverified_sources']),
            (attempt['run_id'], review_run, 'APPROVE', 'INCREMENTAL',
             'candidate', []))
        self.assertEqual([
            entry['run_id'] for entry in unit_runs.parse(
                self.git('show', f'{found.branch}:{folder}/runs.json'))
        ], runs)
        self.assertEqual([
            self.git('log', '--format=%B', '-1', commit).strip()
            for commit in (research, review)
        ], [
            'Prove worst_ratio informally: upper 3/2\n\nInformal Prover '
            f'run {attempt["run_id"]} wrote the proof, and the numerical '
            'test of its checks wrote the evidence. No machine read the '
            'proof: agents checked it.',
            f'Record the review of {UPPER}\n\nThe review of record, run '
            f'{review_run}, ended with VERDICT: APPROVE, graded '
            'INCREMENTAL, after the checks before it passed.'
        ])
        self.assert_gate_passes(found.branch)
        self.assert_gate_passes(outcome.results[0].branch)
        # The provers' branches are gone, and the attempts' file names the
        # results'.
        self.assertEqual(
            sorted(self.branches()),
            sorted(['main', found.branch, outcome.results[0].branch]))
        state = json.loads(
            informal_solve.state_path(self.root, UNIT).read_text())
        self.assertEqual(
            (state['attempts'][1]['branch'], state['attempts'][1]['delivered']),
            (found.branch, {
                'commits': [research, review]
            }))
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.assertEqual(self.git('branch', '--show-current'), 'main')
        self.assertEqual(self.git_runner.remote_calls(), [])

    def test_the_summary_names_each_check_and_its_run(self):
        self.pass_selftest()
        outcome = self.auto(informal_solve_test.ScriptedProvers(),
                            sides=('upper',),
                            provers=1)
        found = outcome.results[0]
        text = self.git('show', f'{found.branch}:results/{UPPER}/summary.md')
        record = self.record(found.branch, UPPER)
        run = '`{}` (backend `fake`, model `claude-fable-5-2`)'
        self.assertEqual(
            text.split('\n')[:12], [
                f'# Summary: `{UPPER}`', '', record['claim'], '',
                'No machine read the proof, [proof.md](proof.md). Agents '
                'checked it, in the order of `docs/review_modes.md`, '
                '"Informal results", and found no error: that is all that '
                'the rows below say.', '', '## Review record', '',
                'Written by `auto-solve --informal` from the reports of the '
                'checks and the records of their runs. The reasons are in '
                '[review.md](review.md).', '',
                '*   `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.',
                '*   Informal Prover\'s run: ' +
                run.format(record['research_run']) + '.'
            ])
        rows = [line for line in text.split('\n') if line.startswith('| `')]
        self.assertEqual([row.split(' | ')[0] for row in rows], [
            '| `numeric`', '| `fidelity`', '| `draft`', '| `lemmas`',
            '| `refutation`', '| `review`', '| `second`'
        ])
        self.assertEqual(
            rows[5], '| `review` | [review.md](review.md) | ' +
            run.format(record['review_run']) +
            ' | `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE` |')
        self.assertIn('*   Unverified sources: none.\n\n| Check | Report |',
                      text)
        # Each run has the model that the record of runs keeps for it: the
        # one its agent reported, not the one it was set to.
        runs = json.loads(
            self.git('show',
                     f'{found.branch}:results/{UPPER}/runs.json'))['runs']
        self.assertEqual(len(runs), 8)
        for entry in runs:
            self.assertIn(run.format(entry['run_id']), text)
            self.assertEqual(entry['model'], 'claude-fable-5-2')
        self.assert_gate_passes(found.branch)

    def test_pr_pushes_and_opens_a_pull_request_of_each(self):
        self.pass_selftest()
        outcome = self.auto(informal_solve_test.ScriptedProvers(),
                            deliver=delivery.PR)
        remote = [argv for argv, _ in self.git_runner.remote_calls()]
        for found in outcome.results:
            self.assertIn(['git', 'push', '-u', 'origin', found.branch], remote)
            self.assertTrue(found.delivered.pushed)
            self.assertEqual(found.delivered.pull_request,
                             'https://github.com/o/r/pull/9')
        created = [argv for argv in remote if argv[1:3] == ['pr', 'create']]
        self.assertEqual(len(created), 2)
        self.assertEqual(created[1][created[1].index('--title') + 1],
                         'Prove worst_ratio informally: upper 3/2')
        self.assertEqual(
            created[1][created[1].index('--body') + 1],
            f'The informal result `{UPPER}` of the challenge '
            '`toy@worst_ratio`: upper 3/2, proved in natural language.\n\n'
            f'No machine read its proof, `results/{UPPER}/proof.md`. Agents '
            'checked it in the order of `docs/review_modes.md`, "Informal '
            'results", and the review of record ended with `VERDICT: '
            'APPROVE`, graded `INCREMENTAL`. Passing these checks says that '
            'agents found no error, and nothing more.\n\nQuestion: Q1\n\n'
            'After its merge, `python -m loopgt seal-solutions` gives it its '
            'row in the index of the results.\n')

    def test_a_later_call_goes_on_from_what_is_written(self):
        self.pass_selftest()
        agent = informal_solve_test.ScriptedProvers()
        first = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual(self.git_runner.remote_calls(), [])
        again = self.auto(agent,
                          deliver=delivery.PUSH,
                          sides=('upper',),
                          provers=1,
                          rounds=3)
        self.assertEqual(
            (again.attempts, again.results[0].commits, again.results[0].branch),
            (1, first.results[0].commits, _UPPER_BRANCH))
        self.assertEqual([argv for argv, _ in self.git_runner.remote_calls()],
                         [['git', 'push', '-u', 'origin', _UPPER_BRANCH]])
        self.assertTrue(again.results[0].delivered.pushed)
        self.assertEqual(sorted(agent.tasks), [1])
        nothing = self.auto(agent,
                            deliver=delivery.NONE,
                            sides=('upper',),
                            provers=1)
        self.assertEqual(
            (nothing.results, nothing.not_delivered, sorted(nothing.accepted)),
            ((), {}, ['upper']))


class NotDeliveredTest(AutoInformalTest):
    """What stays on its prover's branch, and why."""

    def test_nothing_is_delivered_before_the_selftest_passes(self):
        agent = informal_solve_test.ScriptedProvers()
        outcome = self.auto(agent, deliver=delivery.PR)
        self.assertEqual((outcome.results, outcome.not_delivered), ((), {
            LOWER: _NOT_TESTED,
            UPPER: _NOT_TESTED
        }))
        branches = sorted(
            found['branch'] for found in outcome.accepted.values())
        self.assertEqual(sorted(self.branches()), sorted(['main', *branches]))
        self.assertEqual(self.git_runner.remote_calls(), [])
        self.pass_selftest(['the forged draft false_lemma was accepted'])
        outcome = self.auto(agent)
        self.assertEqual(
            outcome.not_delivered[UPPER],
            'the checks did not pass their self-test: the forged draft '
            'false_lemma was accepted')
        # Once it passes, the drafts that waited are delivered, and no
        # prover runs again.
        self.pass_selftest()
        outcome = self.auto(agent, rounds=4)
        self.assertEqual(
            ([found.result for found in outcome.results
             ], outcome.not_delivered, outcome.attempts, sorted(agent.tasks)),
            ([LOWER, UPPER], {}, 2, [1, 2]))
        self.assert_gate_passes(outcome.results[1].branch)

    def test_a_draft_that_may_no_longer_be_claimed_stays(self):
        agent = informal_solve_test.ScriptedProvers()
        waiting = self.auto(agent, sides=('upper',), provers=1)
        self.write_solution('upper', '7/5')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'A solution')
        self.pass_selftest()
        outcome = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual((outcome.results, outcome.not_delivered), ((), {
            UPPER: 'the verified solution worst_ratio_upper_7_over_5 already '
                   'proves it in Lean, or more'
        }))
        self.assertIn(waiting.accepted['upper']['branch'], self.branches())

    def test_a_draft_without_its_reports_or_its_challenge_stays(self):
        agent = informal_solve_test.ScriptedProvers()
        self.auto(agent, sides=('upper',), provers=1)
        self.pass_selftest()
        kept = informal_solve.kept_path(self.root, UNIT, 1)
        (kept / 'review.md').rename(kept / 'review.md.away')
        outcome = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual(
            outcome.not_delivered, {
                UPPER: 'the reports of its checks are not in '
                       'runs/solve/toy@worst_ratio.informal/1 on this machine'
            })
        (kept / 'review.md.away').rename(kept / 'review.md')
        state_path = informal_solve.state_path(self.root, UNIT)
        state = json.loads(state_path.read_text())
        state['attempts'][0]['run_id'] = (
            '20261209T000000Z-informal_prover-fake-0000')
        state_path.write_text(json.dumps(state))
        outcome = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual(
            outcome.not_delivered, {
                UPPER: 'the record of the run '
                       '20261209T000000Z-informal_prover-fake-0000 is not in '
                       'runs/ on this machine'
            })
        self.assertEqual(self.branches().count(_UPPER_BRANCH), 0)

    def test_a_draft_with_a_run_that_the_gate_refuses_stays(self):
        agent = informal_solve_test.ScriptedProvers()
        waiting = self.auto(agent, sides=('upper',), provers=1)
        self.pass_selftest()
        state = json.loads(
            informal_solve.state_path(self.root, UNIT).read_text())
        run_id = state['attempts'][0]['runs'][2]
        path = self.root / 'runs' / run_id / 'run.json'
        record = json.loads(path.read_text())
        path.write_text(json.dumps({**record, 'effort': None}))
        outcome = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual(
            outcome.not_delivered, {
                UPPER: f'the run {run_id} was not recorded with effort, which '
                       'the gate asks of a new entry'
            })
        path.write_text(json.dumps({**record, 'status': 'voided'}))
        outcome = self.auto(agent, sides=('upper',), provers=1)
        self.assertEqual(outcome.not_delivered,
                         {UPPER: f'the run {run_id} has the status "voided"'})
        self.assertIn(waiting.accepted['upper']['branch'], self.branches())

    def test_a_draft_that_other_checks_accepted_stays(self):
        agent = informal_solve_test.ScriptedProvers()
        waiting = self.auto(agent, sides=('upper',), provers=1)
        branch = waiting.accepted['upper']['branch']
        # The self-test passes, but for another model of the review and
        # another prompt of the readings than those that read the draft.
        environ = {**ENVIRON, 'LOOPGT_MODEL_REVIEWER': 'a-later-model'}
        prompt = self.root / 'agents' / 'prompts' / 'informal_verify.md'
        prompt.parent.mkdir(parents=True, exist_ok=True)
        prompt.write_text('Read it twice.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Another prompt')
        self.pass_selftest(environ=environ)
        outcome = self.auto(agent, sides=('upper',), provers=1, environ=environ)
        self.assertEqual((outcome.results, outcome.attempts), ((), 1))
        self.assertEqual(
            outcome.not_delivered[UPPER],
            'the checks that accepted it are not those of now, and the '
            'self-test speaks only for these: '
            'agents/prompts/informal_verify.md, the model of the check '
            '`draft`, the model of the check `review`, the model of the '
            'check `round` changed since. '
            f'Delete its branch {branch} to have provers work in its '
            'direction again')
        self.assertIn(branch, self.branches())

    def test_a_result_in_conflict_is_delivered_and_named(self):
        other = self.write_informal('lower', '8/5', **informal_test.APPROVED)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'An informal result')
        self.base = self.git('rev-parse', 'HEAD')
        self.pass_selftest()
        outcome = self.auto(informal_solve_test.ScriptedProvers(),
                            deliver=delivery.PR,
                            sides=('upper',),
                            provers=1)
        self.assertEqual(
            [(found.result, found.conflict) for found in outcome.results],
            [(UPPER, other)])
        created = [
            argv for argv, _ in self.git_runner.remote_calls()
            if argv[1:3] == ['pr', 'create']
        ]
        self.assertIn(
            f'\n\nIt cannot hold together with the informal result `{other}` '
            'of the other side: once both are approved, they are in '
            'conflict, neither stands, and a person reads both.\n\n',
            created[0][created[0].index('--body') + 1])

    def test_the_estimate_starts_nothing(self):
        lines = auto_informal.estimate(
            self.root, QUESTION,
            informal_solve.InformalOptions(provers=3, rounds=2), ENVIRON)
        self.assertEqual(lines, [
            'toy@worst_ratio: a round starts 3 Informal Prover(s), in the '
            'direction(s) lower, upper: about 2.1M weighted tokens, which is '
            'assumed, since no such run is on record.',
            'The checks of a round take between 2.1M, if the numerical test '
            'or the fidelity check stops every draft, and 9.8M, if the best '
            'draft of each direction goes through every check; more if a '
            'draft is stopped late and the next one of its direction enters.',
            'At most 2 round(s) from this commit, those run before counted, '
            'so about 23.8M at most. The rounds end with the first that '
            'accepts a draft.', f'Nothing would be delivered now: '
            f'{_NOT_TESTED}.'
        ])
        self.pass_selftest()
        other = self.write_informal('lower', '8/5', **informal_test.APPROVED)
        lines = auto_informal.estimate(
            self.root, QUESTION,
            informal_solve.InformalOptions(sides=('upper',), provers=1, cap=1),
            ENVIRON)
        self.assertEqual(
            lines[0][:86],
            'toy@worst_ratio: a round starts 1 Informal Prover(s), '
            'in the direction(s) upper: about')
        self.assertEqual(lines[3:], [
            'No round would start now: 1 informal result(s) of toy wait for '
            f'a person to read them, and the cap is 1: {other}. Sign one off '
            'in its record ("human_signoff"), or raise the cap.'
        ])
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'no register has the question "none"'):
            auto_informal.estimate(self.root, 'none',
                                   informal_solve.InformalOptions(), ENVIRON)
        self.assertEqual(self.branches(), ['main'])

    def test_it_starts_on_main_outside_every_run(self):
        agent = informal_solve_test.ScriptedProvers()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'this is an agent\'s run'):
            self.auto(agent,
                      environ={
                          **ENVIRON, run_record.RUN_DIR_ENV: 'runs/x'
                      })
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'unknown delivery "merge"'):
            self.auto(agent, deliver='merge')
        self.git('switch', '-q', '-c', 'side')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'start auto-solve --informal on main'):
            self.auto(agent)
        self.git('switch', '-q', 'main')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'no register has the question "none"'):
            auto_informal.auto_informal(self.root,
                                        'none',
                                        environ=ENVIRON,
                                        git_runner=self.git_runner)
        self.assertEqual(agent.tasks, {})


if __name__ == '__main__':
    unittest.main()
