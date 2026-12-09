"""Tests for loopgt.pipelines.informal_solve.

The agents are scripted; git, the work trees and the runs are real.
"""

import json
import re
import shutil
import unittest

from loopgt.core import challenges
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import informal_checks
from loopgt.pipelines import informal_runs
from loopgt.pipelines import informal_selftest
from loopgt.pipelines import informal_solve
from loopgt.pipelines import pipeline
from loopgt.pipelines import solve
from loopgt.records import informal
from loopgt.records import informal_new
from loopgt.records import scaffold
from tests import fake_repo
from tests.pipelines import informal_round_test
from tests.pipelines import informal_runs_test
from tests.records import informal_test

QUESTION = informal_test.QUESTION
UNIT = informal_test.UNIT
ENVIRON = informal_runs_test.SECOND_ENVIRON
UPPER = 'worst_ratio_upper_3_over_2_informal'
LOWER = 'worst_ratio_lower_5_over_4_informal'


def _write_draft(cwd, side, value, plan) -> None:
    """Writes an informal result as a prover does: the files of the
    scaffold, then its proof."""
    if plan.get('unscaffolded'):
        files = informal_new.files(cwd, 'toy', QUESTION, side,
                                   informal_test.value(value))
        for path, text in files.items():
            (cwd / path).parent.mkdir(parents=True, exist_ok=True)
            (cwd / path).write_text(text)
        proof = cwd / list(files)[-1]
    else:
        proof = scaffold.new_informal(cwd, QUESTION, side, value)[-1]
    if not plan.get('comment'):
        proof.write_text(
            informal_test.blueprint(
                informal.expression('toy', QUESTION, side,
                                    informal_test.value(value))))
    if plan.get('no_sources'):
        (proof.parent / 'sources.json').write_text('{"sources": []}\n')
    elif not plan.get('no_file_of_sources'):
        fake_repo.write_sources(proof.parent)


class ScriptedProvers:
    """Plays the Informal Provers of the rounds, and the checks as
    ``informal_round_test.ScriptedChecks`` does.

    A prover scaffolds an informal result of its direction, writes a
    blueprint and commits it, unless its plan says otherwise. The plans are
    by the number of the attempt, which a prover reads off its branch.

    Attributes:
        checks: The checks; ``checks.ran`` lists their runs.
        plans: How each prover departs from that: ``value``, ``side``,
            ``commit``, ``extra``, ``comment``, ``no_sources``,
            ``no_file_of_sources``, ``unscaffolded``, ``code``.
        tasks: The task of each prover, by the number of its attempt.
        earlier: The files under ``runs/earlier/`` that each prover found.
    """

    def __init__(self, plans=None, checks=None):
        self.checks = informal_round_test.ScriptedChecks(checks)
        self.plans = plans or {}
        self.tasks: dict[int, str] = {}
        self.earlier: dict[int, list[str]] = {}

    def __call__(self, argv, cwd, env, stdin):
        run_dir = cwd / env[run_record.RUN_DIR_ENV]
        task = (run_dir / 'prompt.md').read_text()
        if 'Prove in natural language, as an informal result' not in task:
            return self.checks(argv, cwd, env, stdin)
        number = int(
            fake_repo.git(cwd, 'rev-parse', '--abbrev-ref',
                          'HEAD').rsplit('-', 1)[1])
        side = re.search(r'the direction `(\w+)`', task).group(1)
        plan = self.plans.get(number, {})
        self.tasks[number] = task
        earlier = cwd / 'runs' / 'earlier'
        self.earlier[number] = sorted(
            path.relative_to(earlier).as_posix()
            for path in earlier.rglob('*')
            if path.is_file())
        value = plan.get('value', '3/2' if side == 'upper' else '5/4')
        side = plan.get('side', side)
        _write_draft(cwd, side, value, plan)
        for name in plan.get('extra', ()):
            (cwd / name).parent.mkdir(parents=True, exist_ok=True)
            (cwd / name).write_text('changed\n')
        if plan.get('commit', True):
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', f'Prove {side} {value}')
        (run_dir / run_record.OUTPUT_NAME).write_text(
            f'Done.\nATTEMPT: proved {value}\nMETHOD: by a count\n'
            f'OBSTACLE: {plan.get("obstacle", "none")}\nSEARCHED: none\n')
        return plan.get('code', 0)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SolveTestCase(informal_test.InformalTestCase):
    """A sealed, calibrated challenge in a repository with git."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        (self.root / 'agents' / 'roles' /
         'informal_prover.md').write_text('# Role: informal_prover\n')
        fake_repo.init_git(self.root)
        self.logged: list[str] = []

    def solve(self, agent, environ=None, **options):
        """Runs the rounds with a scripted agent."""
        options.setdefault('rounds', 1)
        return informal_solve.solve(
            self.root,
            'toy',
            QUESTION,
            informal_solve.InformalOptions(**options),
            environ=ENVIRON if environ is None else environ,
            executor=fake_repo.reporting(agent),
            git_runner=fake_repo.git_runner,
            log=self.logged.append)

    def branches(self) -> list[str]:
        """The branches of the repository."""
        return fake_repo.git(self.root, 'branch', '--format',
                             '%(refname:short)').split()

    def outcomes(self, outcome) -> list[tuple]:
        """The side, the outcome and the check of each attempt."""
        return [(attempt['side'], attempt['outcome'], attempt['check'])
                for attempt in outcome.attempts]


class RoundsTest(SolveTestCase):
    """Rounds of provers and the checks of their drafts."""

    def test_a_round_gives_each_direction_a_prover(self):
        agent = ScriptedProvers()
        outcome = self.solve(agent, rounds=2)
        self.assertEqual(self.outcomes(outcome), [('lower', 'accepted', ''),
                                                  ('upper', 'accepted', '')])
        self.assertEqual(outcome.challenge, UNIT)
        self.assertEqual((outcome.refused, sorted(outcome.accepted)),
                         ('', ['lower', 'upper']))
        upper = outcome.accepted['upper']
        self.assertEqual((upper['result'], upper['value'], upper['number']),
                         (UPPER, '3/2', 2))
        self.assertRegex(upper['branch'],
                         r'^agent/informal-worst-ratio-upper-\d{4}-\d{4}-2$')
        self.assertEqual(fake_repo.git(self.root, 'rev-parse', upper['branch']),
                         upper['commit'])
        self.assertEqual(
            sorted(self.branches()),
            sorted(
                ['main', upper['branch'], outcome.accepted['lower']['branch']]))
        # The two directions were read together, and every check ran.
        names = [entry[0] for entry in agent.checks.ran]
        self.assertEqual(names.count('round'), 1)
        self.assertEqual(names.count('second'), 2)
        # A draft was accepted, so the second round does not start.
        self.assertEqual(sorted(agent.tasks), [1, 2])
        state = json.loads(
            informal_solve.state_path(self.root, UNIT).read_text())
        self.assertEqual((state['rounds'], len(state['attempts'])), (1, 2))
        attempt = state['attempts'][1]
        self.assertEqual(
            (attempt['said'], attempt['method'], attempt['obstacle'],
             attempt['round'], attempt['problems'], len(
                 attempt['runs']), attempt['lemmas']),
            ('proved 3/2', 'by a count', 'none', 1, [], 8, [1, 2]))
        self.assertEqual(attempt['base'],
                         fake_repo.git(self.root, 'rev-parse', 'HEAD'))
        self.assertEqual([(found['check'], found['outcome'], found['words'])
                          for found in attempt['checks']],
                         [('numeric', 'passed', {
                             'NUMERIC': 'passes'
                         }),
                          ('fidelity', 'passed', {
                              'FIDELITY': 'faithful',
                              'BASELINE': 'respected'
                          }), ('draft', 'passed', {
                              'PROOF': 'sound'
                          }), ('lemmas', 'passed', {
                              'PROOF': 'sound'
                          }), ('round', 'passed', {
                              'PROOF': 'sound'
                          }),
                          ('refutation', 'passed', {
                              'HYPOTHESES': 'satisfied',
                              'REFUTATION': 'none'
                          }),
                          ('review', 'passed', {
                              'SIGNIFICANCE': 'INCREMENTAL',
                              'VERDICT': 'APPROVE'
                          }),
                          ('second', 'passed', {
                              'SIGNIFICANCE': 'INCREMENTAL',
                              'VERDICT': 'APPROVE'
                          })])
        self.assertEqual([found['run_id'] for found in attempt['checks']],
                         attempt['runs'])
        self.assertRegex(attempt['checks'][6]['run_id'], '-reviewer-')
        # It names what the checks were, as a self-test does.
        prompts, models = informal_selftest.signature(self.root, ENVIRON)
        self.assertEqual(attempt['signature'], {
            'prompts': prompts,
            'models': models
        })
        self.assertEqual((models['review'], models['second']),
                         ('fake/default/default', 'fake/another-model/default'))
        kept = informal_solve.kept_path(self.root, UNIT, 2)
        self.assertEqual(sorted(path.name for path in kept.iterdir()), [
            'evidence.md', 'proof.md', 'review.md', 'review_draft.md',
            'review_fidelity.md', 'review_lemmas.md', 'review_refutation.md',
            'review_round.md', 'review_second.md'
        ])
        self.assertIn('## Lemma 2.', (kept / 'proof.md').read_text())
        # The provers' runs and those of the checks: 2 and 15, the reading
        # of the two drafts together counted once.
        self.assertEqual(len(outcome.run_ids), 17)
        self.assertEqual(len(set(outcome.run_ids)), 17)
        self.assertIn('have not been tested on toy', outcome.selftest)
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        task = agent.tasks[2]
        self.assertIn(
            'Prove in natural language, as an informal result, the direction '
            '`upper` of the challenge `toy@worst_ratio`, as '
            '`agents/roles/informal_prover.md` and '
            '`agents/prompts/informal_proof.md` say, in this work tree.', task)
        self.assertIn(
            '*   Nothing is proved of `upper` yet, in Lean or in natural '
            'language, beyond the baseline of the challenge.', task)
        self.assertNotIn('Earlier attempts', task)
        self.assertEqual(agent.earlier, {1: [], 2: []})

    def test_a_brief_names_what_solvers_tried_in_lean(self):
        state = solve.state_path(self.root, UNIT)
        state.parent.mkdir(parents=True, exist_ok=True)
        state.write_text(
            json.dumps({
                'challenge':
                    UNIT,
                'attempts': [{
                    'side': 'upper',
                    'run_id': 's1',
                    'outcome': 'failed',
                    'value': None,
                    'method': 'LP duality',
                    'obstacle': 'the dual is weak',
                    'searched': ''
                }, {
                    'side': 'upper',
                    'run_id': 's2',
                    'outcome': 'not verified',
                    'value': '8/5',
                    'method': 'a potential',
                    'obstacle': 'a case of three players',
                    'searched': 'weights up to 10'
                }, {
                    'side': 'lower',
                    'run_id': 's3',
                    'outcome': 'verified',
                    'value': '6/5',
                    'method': 'a cycle',
                    'obstacle': 'none',
                    'searched': ''
                }, 'no attempt']
            }))
        agent = ScriptedProvers()
        self.solve(agent, sides=('upper',), provers=1)
        self.assertIn(
            '\nAttempts of Solvers in this direction, who prove in Lean '
            '(`agents/roles/solver.md`), as their runs reported them. What '
            'stopped a formal proof need not stop yours:\n\n'
            '*   Run `s1`: failed. Method: LP duality. Obstacle: the dual is '
            'weak.\n'
            '*   Run `s2`: not verified, 8/5. Method: a potential. Obstacle: '
            'a case of three players. Searched without success: weights up '
            'to 10.\n\nIn this run: ', agent.tasks[1])
        self.assertNotIn('`s3`', agent.tasks[1])
        self.assertEqual(len(informal_solve.solver_attempts(self.root, UNIT)),
                         3)
        self.assertEqual(informal_solve.solver_attempts(self.root, 'toy@none'),
                         [])

    def test_what_stopped_a_draft_goes_into_the_next_brief(self):
        agent = ScriptedProvers(
            {1: {
                'commit': False,
                'obstacle': 'no instance found'
            }}, {('lemmas', UPPER): ['fails']})
        outcome = self.solve(agent, rounds=2)
        self.assertEqual(self.outcomes(outcome),
                         [('lower', 'no draft', ''),
                          ('upper', 'stopped', 'lemmas'),
                          ('lower', 'accepted', ''), ('upper', 'accepted', '')])
        first = outcome.attempts[0]
        self.assertEqual((first['problems'], first['result'], first['commit']),
                         (['it commits nothing'], None, None))
        stopped = outcome.attempts[1]
        self.assertEqual(
            (stopped['result'], stopped['value'], len(
                stopped['runs']), stopped['lemmas']), (UPPER, '3/2', 4, [2]))
        self.assertEqual(
            stopped['reason'],
            'the reading `lemmas` grades the proof wrong: Lemma 1 (wrong)')
        # Only the accepted drafts keep their branches.
        self.assertEqual(len(self.branches()), 3)
        self.assertNotIn(stopped['branch'], self.branches())
        self.assertEqual(
            json.loads(informal_solve.state_path(self.root,
                                                 UNIT).read_text())['rounds'],
            2)
        task = agent.tasks[4]
        self.assertIn('Earlier attempts in this direction:', task)
        self.assertRegex(
            task, r'\*   Attempt 2, run `[^`]+informal_prover[^`]+`: stopped '
            r'at the check `lemmas`, 3/2\. Why: the reading `lemmas` grades '
            r'the proof wrong: Lemma 1 \(wrong\)\. Method: by a count\. '
            r'Obstacle: none\. Its proof and the reports of its checks: '
            r'`runs/earlier/2/` in this work tree\.\n')
        self.assertNotIn('Attempt 1', task)
        # The lemma that no check faulted is in the ledger, for both
        # directions.
        ledger_lines = (
            '\nLemmas of earlier drafts in which the numerical test and two '
            'readings found no fault. You may take one over as a lemma of '
            'yours, with its proof: the checks read it again there.\n\n'
            '*   Attempt 2, `upper` 3/2: Lemma 2 of '
            '`runs/earlier/2/proof.md`.\n\nIn this run: ')
        self.assertIn(ledger_lines, task)
        kept = [
            '2/evidence.md', '2/proof.md', '2/review_draft.md',
            '2/review_fidelity.md', '2/review_lemmas.md'
        ]
        self.assertEqual(agent.earlier[4], kept)
        task = agent.tasks[3]
        self.assertRegex(
            task, r'\*   Attempt 1, run `[^`]+`: no draft\. Why: it commits '
            r'nothing\. Method: by a count\. Obstacle: no instance found\.\n')
        self.assertNotIn('Attempt 2, run', task)
        self.assertIn(ledger_lines, task)
        self.assertEqual(agent.earlier[3], kept)
        # The ignored copies did not get into the draft of the round.
        self.assertEqual(
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          outcome.accepted['upper']['commit']).split(),
            [
                f'results/{UPPER}/claim.md', f'results/{UPPER}/proof.md',
                f'results/{UPPER}/result.json', f'results/{UPPER}/sources.json'
            ])

    def test_what_a_prover_committed_may_be_no_draft(self):
        cases = (
            ({
                'code': 1
            }, 'the run ended with status "failed"'),
            ({
                'extra': ['README.md']
            }, "it changes files that are not a prover's: README.md"),
            ({
                'extra': [f'results/{UPPER}/review.md']
            }, f"not a prover's: results/{UPPER}/review.md"),
            ({
                'extra': [f'results/{UPPER}/evidence.md']
            }, f"not a prover's: results/{UPPER}/evidence.md"),
            ({
                'extra': ['results/another/notes.md']
            }, 'it does not commit one informal result: it changes another, '
             f'{UPPER}'),
            ({
                'comment': True
            }, 'it still holds a comment'),
            ({
                'no_sources': True
            }, f'{UPPER}: sources.json: lists no source'),
            ({
                'no_file_of_sources': True
            }, 'it has no sources.json: a new result lists what it cites'),
            ({
                'side': 'lower',
                'value': '6/5'
            }, 'its result is not of the direction `upper` of '
             'toy@worst_ratio'),
        )
        for plan, reason in cases:
            with self.subTest(plan=plan):
                agent = ScriptedProvers({1: {'commit': False}, 2: plan})
                outcome = self.solve(agent)
                attempt = outcome.attempts[-1]
                self.assertEqual((attempt['outcome'], attempt['side']),
                                 ('no draft', 'upper'))
                self.assertIn(reason, '; '.join(attempt['problems']))
                self.assertEqual(agent.checks.ran, [])
                self.assertEqual(self.branches(), ['main'])
                shutil.rmtree(informal_solve.state_path(self.root, UNIT).parent)

    def test_a_draft_says_more_than_is_known(self):
        self.write_solution('upper', '3/2')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'A solution')
        agent = ScriptedProvers({
            1: {
                'commit': False
            },
            2: {
                'unscaffolded': True
            }
        })
        outcome = self.solve(agent)
        self.assertEqual(outcome.attempts[1]['problems'], [
            'the verified solution worst_ratio_upper_3_over_2 already proves '
            'it in Lean, or more'
        ])
        self.assertIn(
            '*   The best `upper` in Lean: 3/2, by the verified solution '
            '`worst_ratio_upper_3_over_2`.', agent.tasks[2])
        self.assertEqual(agent.checks.ran, [])

    def test_one_direction_alone(self):
        agent = ScriptedProvers({1: {'value': '7/5'}})
        outcome = self.solve(agent, sides=('upper',), provers=1)
        self.assertEqual(self.outcomes(outcome), [('upper', 'accepted', '')])
        accepted = outcome.accepted['upper']
        # An accepted draft ends the rounds of its direction.
        again = self.solve(agent, sides=('upper',), provers=1, rounds=5)
        self.assertEqual((again.attempts, again.accepted, again.run_ids),
                         (outcome.attempts, outcome.accepted, ()))
        # Another direction goes on, and its draft holds together with the
        # one accepted.
        agent = ScriptedProvers({2: {'value': '29/20'}, 3: {'value': '4/3'}})
        outcome = self.solve(agent, sides=('lower',), provers=1, rounds=2)
        self.assertEqual(
            self.outcomes(outcome)[1:], [('lower', 'no draft', '')])
        self.assertEqual(outcome.attempts[1]['problems'], [
            'it cannot hold together with the draft '
            '`worst_ratio_upper_7_over_5_informal` of the direction `upper`, '
            f'which was accepted before it on the branch `{accepted["branch"]}`'
            ': one of the two is wrong, and no check says which'
        ])
        self.assertIn(
            '*   The best `upper` in natural language: 7/5, by '
            '`worst_ratio_upper_7_over_5_informal` on the branch '
            f'`{accepted["branch"]}`, which agents checked and Lean did not.',
            agent.tasks[2])
        self.assertEqual(agent.checks.ran, [])
        outcome = self.solve(agent, sides=('lower',), provers=1, rounds=3)
        self.assertEqual(
            self.outcomes(outcome)[2:], [('lower', 'accepted', '')])
        self.assertEqual(
            {
                side: found['value'] for side, found in outcome.accepted.items()
            }, {
                'upper': '7/5',
                'lower': '4/3'
            })
        # A draft waits whatever the base has become since, until the
        # repository holds its result.
        (self.root / 'README.md').write_text('changed\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Another base')
        outcome = self.solve(agent, sides=('upper',), provers=1)
        self.assertEqual(
            (sorted(outcome.accepted), len(outcome.attempts), outcome.run_ids),
            (['lower', 'upper'], 3, ()))
        fake_repo.git(self.root, 'merge', '-q', '--no-edit', accepted['branch'])
        outcome = self.solve(agent, sides=('upper',), provers=1, rounds=0)
        self.assertEqual(sorted(outcome.accepted), ['lower'])
        # Without the branch of a draft, nothing of it is left to deliver.
        fake_repo.git(self.root, 'branch', '-q', '-D',
                      outcome.accepted['lower']['branch'])
        outcome = self.solve(agent, sides=('upper',), provers=1, rounds=0)
        self.assertEqual(outcome.accepted, {})

    def test_the_rounds_end_at_their_number_or_at_the_budget(self):
        stops = {('numeric', UPPER): ['fails'] * 9}
        nothing = {number: {'commit': False} for number in range(1, 19, 2)}
        agent = ScriptedProvers(nothing, stops)
        outcome = self.solve(agent, rounds=2)
        self.assertEqual(len(outcome.attempts), 4)
        self.assertEqual(outcome.accepted, {})
        # The rounds of a base are counted over the calls.
        self.assertEqual(len(self.solve(agent, rounds=2).attempts), 4)
        self.assertEqual(len(self.solve(agent, rounds=3, budget=1).attempts), 6)
        # Two provers and one check, 23 weighted tokens each, spend a
        # budget of 60 in one round.
        self.assertEqual(len(self.solve(agent, rounds=9, budget=60).attempts),
                         8)
        self.assertIn(
            'toy@worst_ratio: the budget of 60 tokens is spent: the runs of '
            'this command used 69, weighted, so no further round starts. Run '
            'it again to go on, with a budget for the next rounds', self.logged)
        self.assertEqual(len(self.solve(agent, rounds=9, budget=100).attempts),
                         12)
        self.assertIn('toy@worst_ratio: 69 of a budget of 100 tokens spent',
                      self.logged)
        for options, message in (({
                'provers': 0
        }, 'provers is a number from 1'), ({
                'budget': 0
        }, 'a budget is above 0')):
            with self.assertRaisesRegex(pipeline.PipelineError, message):
                self.solve(agent, **options)

    def test_more_provers_than_directions_share_them(self):
        agent = ScriptedProvers({3: {'value': '4/3'}})
        outcome = self.solve(agent, provers=3)
        self.assertEqual(self.outcomes(outcome), [('lower', 'set aside', ''),
                                                  ('upper', 'accepted', ''),
                                                  ('lower', 'accepted', '')])
        self.assertEqual(outcome.accepted['lower']['value'], '4/3')
        self.assertEqual(outcome.attempts[0]['reason'],
                         'a better draft of its direction passed every check')
        self.assertEqual(len(self.branches()), 3)

    def test_nothing_starts_where_it_cannot_end(self):
        agent = ScriptedProvers()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'set LOOPGT_BACKEND_SECOND_REVIEWER'):
            self.solve(agent, environ=fake_repo.ENVIRON)
        outcome = self.solve(agent, cap=0)
        self.assertEqual(
            outcome.refused,
            '0 informal result(s) of toy wait for a person to read them, and '
            'the cap is 0: . Sign one off in its record ("human_signoff"), or '
            'raise the cap')
        self.assertEqual((agent.tasks, outcome.attempts), ({}, ()))
        (self.root / 'README.md').write_text('changed\n')
        with self.assertRaisesRegex(delivery.DeliveryError,
                                    'uncommitted changes'):
            self.solve(agent)
        (self.root / 'README.md').unlink()
        with self.assertRaisesRegex(pipeline.PipelineError, 'no_such'):
            informal_solve.solve(self.root,
                                 'toy',
                                 'no_such',
                                 environ=ENVIRON,
                                 git_runner=fake_repo.git_runner)
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'toy@worst_ratio has no direction "proof": its directions '
                'are lower, upper'):
            self.solve(agent, sides=('upper', 'proof'))
        self.assertEqual(agent.tasks, {})

    def test_a_round_whose_checks_do_not_end_is_recorded(self):

        class Voiding(ScriptedProvers):
            """Changes a protected file during the first check."""

            def __call__(self, argv, cwd, env, stdin):
                task = (cwd / env[run_record.RUN_DIR_ENV] /
                        'prompt.md').read_text()
                if 'Test the lemmas of the informal result' in task:
                    path = cwd / 'domains' / 'toy' / 'domain.json'
                    text = path.read_text()
                    path.unlink()
                    path.write_text(text + '\n')
                return super().__call__(argv, cwd, env, stdin)

        agent = Voiding({1: {'commit': False}})
        with self.assertRaisesRegex(pipeline.PipelineError, 'voided'):
            self.solve(agent)
        state = json.loads(
            informal_solve.state_path(self.root, UNIT).read_text())
        self.assertEqual(
            (state['rounds'], [(attempt['side'], attempt['outcome'])
                               for attempt in state['attempts']]),
            (1, [('lower', 'no draft'), ('upper', 'not checked')]))
        self.assertIn('the checks of the round did not end',
                      state['attempts'][1]['reason'])
        self.assertEqual(self.branches(), ['main'])
        self.assertTrue((informal_solve.kept_path(self.root, UNIT, 2) /
                         'proof.md').is_file())


class KnownTest(informal_test.InformalTestCase):
    """The best of each direction, in Lean and in natural language."""

    def test_verified_solutions_and_standing_results_count(self):
        self.assertEqual(informal_solve.known(self.root, 'toy', QUESTION), {})
        self.write_solution('upper', '2')
        self.write_solution('upper', '7/4')
        self.write_solution('upper', '3/2', status='candidate')
        self.write_informal('upper', '5/3', **informal_test.APPROVED)
        self.write_informal('upper', '8/5')
        self.write_informal('lower', '5/4', **informal_test.APPROVED)
        self.write_informal('lower', '6/5', **informal_test.APPROVED)
        self.assertEqual(
            informal_solve.known(self.root, 'toy', QUESTION), {
                'upper': {
                    'lean': {
                        'claim': 'worst_ratio_upper_7_over_4',
                        'value': '7/4'
                    },
                    'informal': {
                        'result': 'worst_ratio_upper_5_over_3_informal',
                        'value': '5/3'
                    }
                },
                'lower': {
                    'informal': {
                        'result': 'worst_ratio_lower_5_over_4_informal',
                        'value': '5/4'
                    }
                }
            })

    def test_the_lemmas_that_no_check_faulted_enter_the_ledger(self):

        def lemmas(*findings):
            return informal_solve.passed_lemmas(
                informal_runs.Draft(UPPER,
                                    'c0ffee',
                                    'toy',
                                    QUESTION,
                                    'upper',
                                    informal_test.value('3/2'),
                                    3,
                                    findings=[
                                        informal_checks.Finding(
                                            name,
                                            outcome,
                                            lemmas=tuple(faulted))
                                        for name, outcome, faulted in findings
                                    ]))

        passed, failed, unread = (informal_checks.PASSED,
                                  informal_checks.FAILED,
                                  informal_checks.UNREAD)
        first = [('numeric', passed, ()), ('fidelity', passed, ()),
                 ('draft', passed, ())]
        self.assertEqual(lemmas(*first, ('lemmas', passed, ())), [1, 2, 3])
        self.assertEqual(lemmas(*first, ('lemmas', failed, (2,))), [1, 3])
        # A report that did not come about says nothing; the one after it
        # counts.
        self.assertEqual(
            lemmas(*first, ('lemmas', unread, ()), ('lemmas', failed, (1, 3))),
            [2])
        self.assertEqual(lemmas(*first, ('lemmas', unread, ())), [])
        # The reading of each lemma alone did not run.
        self.assertEqual(lemmas(*first), [])
        self.assertEqual(lemmas(*first[:2], ('draft', failed, (1,))), [])
        self.assertEqual(lemmas(('numeric', failed, (3,))), [])
        self.assertEqual(lemmas(), [])

    def test_a_brief_names_what_is_to_beat(self):
        challenge = challenges.load(self.root, 'toy', QUESTION)
        text = informal_solve.brief(
            challenge, 'lower', {
                'lower': {
                    'lean': {
                        'claim': 'worst_ratio_lower_6_over_5',
                        'value': '6/5'
                    },
                    'informal': {
                        'result': 'worst_ratio_lower_5_over_4_informal',
                        'value': '5/4'
                    }
                }
            }, [], [])
        self.assertEqual(
            text.split('\n')[2:7], [
                '*   The best `lower` in Lean: 6/5, by the verified solution '
                '`worst_ratio_lower_6_over_5`.',
                '*   The best `lower` in natural language: 5/4, by '
                '`worst_ratio_lower_5_over_4_informal`, which agents checked '
                'and Lean did not.',
                '*   Nothing is proved of `upper` yet, in Lean or in natural '
                'language, beyond the baseline of the challenge.', '',
                'In this run: one informal result, in this direction, '
                'strictly better than the best of this direction named at the '
                'top of this task, in Lean and in natural language; the '
                'values of the attempts set no bar. Commit its directory on '
                'the branch you are on; do not push and open no pull request: '
                'the scheduler that started you has the draft checked. End '
                'with the four lines of `agents/prompts/informal_proof.md`, '
                'step 6.'
            ])
        attempts = [{
            'number': 4,
            'side': 'upper',
            'value': '3/2',
            'outcome': 'stopped',
            'lemmas': [1, 3]
        }, {
            'number': 5,
            'side': 'upper',
            'value': '8/5',
            'outcome': 'stopped',
            'lemmas': [2]
        }, {
            'number': 6,
            'side': 'lower',
            'value': '5/4',
            'run_id': 'run-6',
            'outcome': 'set aside',
            'reason': 'a better draft of its direction passed every check',
            'lemmas': []
        }]
        text = informal_solve.brief(challenge, 'lower', {}, attempts, [4, 6])
        self.assertEqual(
            text.split('\n')[2:13], [
                '*   Nothing is proved of `lower` yet, in Lean or in natural '
                'language, beyond the baseline of the challenge.',
                '*   Nothing is proved of `upper` yet, in Lean or in natural '
                'language, beyond the baseline of the challenge.', '',
                'Earlier attempts in this direction:', '',
                '*   Attempt 6, run `run-6`: set aside, 5/4. Why: a better '
                'draft of its direction passed every check. Its proof and the '
                'reports of its checks: `runs/earlier/6/` in this work tree.',
                '',
                'Lemmas of earlier drafts in which the numerical test and two '
                'readings found no fault. You may take one over as a lemma of '
                'yours, with its proof: the checks read it again there.', '',
                '*   Attempt 4, `upper` 3/2: Lemma 1, Lemma 3 of '
                '`runs/earlier/4/proof.md`.', ''
            ])


if __name__ == '__main__':
    unittest.main()
