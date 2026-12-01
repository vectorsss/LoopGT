"""Tests for loopgt.pipelines.challenge, with scripted stand-in agents."""

import json
import unittest

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import scaffold
from ci.gate import review_gate
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
_JSON = 'domains/toy/challenges/worst_ratio.json'
_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
_REVIEW = 'domains/toy/challenges/worst_ratio_review_agent.md'
_FRONTIER = '''Written by agents, not reviewed.

# Toy

## The worst ratio

*   **Id.** `worst_ratio`
*   **Question.** How large can the ratio get on a valid instance?
*   **Lower bound.** SECRET-LOWER from somewhere.
*   **Upper bound.** SECRET-UPPER.
*   **Our claims.** None.
*   **Beyond the Setup.** Nothing.

## Proposals

None.
'''


class ScriptedAgents:
    """Stand-ins for the Modeler and the Setup Reviewer.

    Attributes:
        roles: The roles that ran, in order.
        tasks: The prompt each run was given, in order.
    """

    def __init__(self, verdicts, records=None, reviewer_action=None):
        """Initializes the script.

        Args:
            verdicts: The verdict the reviewer writes in each of its runs;
                '' means it writes no review file.
            records: The JSON record the Modeler writes in each of its runs.
                Defaults to a well-formed one every time.
            reviewer_action: Extra action of the reviewer, given the root.
        """
        self._verdicts = list(verdicts)
        self._records = list(records or [])
        self._reviewer_action = reviewer_action
        self.roles = []
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        role = env['LOOPGT_ROLE']
        self.roles.append(role)
        self.tasks.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if role == 'modeler':
            record = self._records.pop(0) if self._records else None
            fake_repo.write_challenge(cwd, record=record)
            lean = cwd / _LEAN
            lean.write_text(lean.read_text() +
                            f'-- draft {self.roles.count("modeler")}\n')
            return 0
        if self._reviewer_action is not None:
            self._reviewer_action(cwd)
        verdict = self._verdicts.pop(0)
        if verdict:
            (cwd / _REVIEW).write_text(f'Review.\n\nVERDICT: {verdict}\n')
        return 0


def _no_link():
    record = fake_repo.challenge_record()
    record['lower']['baseline'] = 'Smith (2010), Theorem 1'
    return record


class _ChallengeTestCase(fake_repo.TestCase):
    """A sealed Setup with one open question."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)
        (self.root / 'domains/toy/frontier.md').write_text(_FRONTIER)

    def _auto_challenge(self, agents, **options):
        return challenge.auto_challenge(self.root,
                                        'toy',
                                        'worst_ratio',
                                        challenge.ChallengeOptions(**options),
                                        environ=fake_repo.ENVIRON,
                                        executor=agents,
                                        build_runner=fake_repo.lean_ok,
                                        git_runner=fake_repo.git_runner,
                                        log=lambda message: None)


class AutoChallengeTest(_ChallengeTestCase):
    """The unattended challenge pipeline."""

    def test_approved_challenge_is_sealed_in_one_round(self):
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual((outcome.rounds, outcome.resumed_from), (1, 'draft'))
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertEqual(seal.level(self.root, _UNIT), seal.AGENT)
        self.assertEqual(sorted(outcome.entry['files']), [_JSON, _LEAN])
        self.assertEqual(outcome.entry['review']['run_id'], outcome.run_ids[1])
        self.assertEqual(freeze.check(self.root), [])
        drafter, reviewer = agents.tasks[0], agents.tasks[1]
        for task in (drafter, reviewer):
            self.assertIn('Question Q1 (`worst_ratio`)', task)
            self.assertIn('How large can the ratio get', task)
            self.assertNotIn('SECRET', task)
        self.assertIn('new-challenge toy worst_ratio --kind bound', drafter)
        self.assertIn('from the literature', drafter)
        self.assertIn('# Unit under review', reviewer)
        self.assertIn(_LEAN, reviewer)
        kept = (self.root / 'runs' / outcome.run_ids[1] /
                'worst_ratio_review_agent.md')
        self.assertIn('VERDICT: APPROVE', kept.read_text())

    def test_objections_go_back_to_the_modeler(self):
        agents = ScriptedAgents(['REVISE', 'APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertEqual(
            agents.roles,
            ['modeler', 'setup_reviewer', 'modeler', 'setup_reviewer'])
        self.assertIn('revision round', agents.tasks[2])
        self.assertIn(_REVIEW, agents.tasks[2])

    def test_a_malformed_draft_goes_back_before_any_review(self):
        agents = ScriptedAgents(['APPROVE'], records=[_no_link()])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['modeler', 'modeler', 'setup_reviewer'])
        self.assertIn('baseline', agents.tasks[1])

    def test_a_refused_build_goes_back_to_the_modeler(self):
        agents = ScriptedAgents(['APPROVE', 'APPROVE'])
        builds = []

        def runner(command, cwd):
            del cwd  # Unused.
            builds.append(command[-1])
            failing = 'Challenges' in command[-1] and len(builds) <= 2
            return (1, 'unknown identifier') if failing else (0, '')

        outcome = challenge.auto_challenge(self.root,
                                           'toy',
                                           'worst_ratio',
                                           environ=fake_repo.ENVIRON,
                                           executor=agents,
                                           build_runner=runner,
                                           log=lambda message: None)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertIn('Sealing was refused', agents.tasks[2])

    def test_round_limit_leaves_a_draft_with_its_reviews(self):
        agents = ScriptedAgents(['REVISE', 'REVISE'])
        outcome = self._auto_challenge(agents, max_rounds=2)
        self.assertFalse(outcome.sealed)
        self.assertEqual(seal.level(self.root, _UNIT), seal.DRAFT)
        self.assertEqual(len(outcome.review_rounds), 2)
        self.assertIn(_REVIEW, outcome.last_objection)

    def test_runs_are_recorded_in_the_domains_record(self):
        outcome = self._auto_challenge(ScriptedAgents(['APPROVE']))
        record = json.loads(
            (self.root / 'domains/toy/runs.json').read_text())['runs']
        self.assertEqual([entry['run_id'] for entry in record],
                         list(outcome.run_ids))
        self.assertEqual({entry['round'] for entry in record}, {1})

    def test_a_draft_setup_is_refused_before_any_run(self):
        seal.unseal(self.root, 'toy')
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(pipeline.PipelineError, 'is a draft'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, [])

    def test_a_question_that_is_not_open_is_refused(self):
        fake_repo.write_question(self.root, status='known')
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(pipeline.PipelineError, 'not an open'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, [])


class AutoChallengeResumeTest(_ChallengeTestCase):
    """The pipeline continues a challenge that exists."""

    def test_an_existing_draft_starts_with_the_review(self):
        fake_repo.write_challenge(self.root)
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'review')
        self.assertEqual(agents.roles, ['setup_reviewer'])

    def test_an_approved_unchanged_draft_is_sealed_without_a_run(self):
        fake_repo.write_challenge(self.root)
        fake_repo.review(self.root, _UNIT)
        agents = ScriptedAgents([])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'seal')
        self.assertEqual(agents.roles, [])

    def test_an_unanswered_review_goes_to_the_modeler_first(self):
        fake_repo.write_challenge(self.root)
        fake_repo.review(self.root, _UNIT, 'REVISE')
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'draft')
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])

    def test_a_sealed_challenge_is_refused(self):
        self._auto_challenge(ScriptedAgents(['APPROVE']))
        with self.assertRaisesRegex(pipeline.PipelineError, 'already at'):
            self._auto_challenge(ScriptedAgents(['APPROVE']))


class AutoChallengeDeliveryTest(_ChallengeTestCase):
    """Delivering a sealed challenge as two commits."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)

    def _files(self, commit):
        return fake_repo.git(self.root, 'show', '--name-only', '--format=',
                             commit).split()

    def test_commit_makes_the_draft_and_then_the_seal(self):
        outcome = self._auto_challenge(ScriptedAgents(['APPROVE']),
                                       deliver=delivery.COMMIT)
        delivered = outcome.delivered
        self.assertTrue(delivered.branch.startswith('seal/worst-ratio-'))
        draft, sealing = delivered.commits[0], delivered.commits[1]
        files = sorted(self._files(draft))
        self.assertEqual([
            name for name in files if not name.startswith('domains/toy/runs/')
        ], [_JSON, 'domains/toy/runs.json', _LEAN])
        # The published files of the runs go with their record.
        self.assertEqual(
            {
                name.split('/')[3].split('-')[1]
                for name in files
                if name.startswith('domains/toy/runs/')
            }, {'modeler', 'setup_reviewer'})
        self.assertEqual(sorted(self._files(sealing)), [_REVIEW, 'sealed.lock'])
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%s', sealing),
            'Seal the challenge worst_ratio')
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_a_seal_that_raises_a_result_commits_the_index(self):
        fake_repo.write_claim(self.root)
        statement = (self.root /
                     'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean')
        statement.write_text(
            'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n'
            '\ndef Stmt_claim : Prop := True\n')
        seal.seal(self.root,
                  'toy:better_bound',
                  fake_repo.review(self.root, 'toy:better_bound').run_id,
                  runner=fake_repo.lean_ok)
        (self.root / 'results/better_bound/result.json').write_text(
            json.dumps({
                'id': 'better_bound',
                'domain': 'toy',
                'result_class': 'bound',
                'claim': 'An observation.',
                'trust_level': 'L5',
                'status': 'evidence'
            }))
        self.assertTrue(ledger.update_index(self.root))
        self.assertIn('| evidence | - | draft |',
                      (self.root / ledger.INDEX_PATH).read_text())
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Add a result.')
        outcome = self._auto_challenge(ScriptedAgents(['APPROVE']),
                                       deliver=delivery.COMMIT)
        sealing = outcome.delivered.commits[-1]
        self.assertEqual(sorted(self._files(sealing)),
                         [_REVIEW, ledger.INDEX_PATH, 'sealed.lock'])
        self.assertIn(
            '| evidence | - | agent |',
            fake_repo.git(self.root, 'show', f'{sealing}:{ledger.INDEX_PATH}'))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_pr_pushes_and_opens_a_pull_request(self):
        outcome = self._auto_challenge(ScriptedAgents(['APPROVE']),
                                       deliver=delivery.PR)
        self.assertTrue(outcome.delivered.pushed)
        self.assertTrue(outcome.delivered.pull_request)


class HypothesisTest(_ChallengeTestCase):
    """The hypothesis of a reduction is reviewed as submitted, then
    registered."""

    _UNIT = 'toy@big_conjecture'
    _REVIEW = 'domains/toy/challenges/big_conjecture_review_agent.md'

    def setUp(self):
        super().setUp()
        fake_repo.write_challenge(self.root)
        seal.seal(self.root,
                  'toy@worst_ratio',
                  fake_repo.review(self.root, 'toy@worst_ratio').run_id,
                  runner=fake_repo.lean_ok)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')

    def _agents(self, verdict):

        def review(cwd):
            del cwd  # Unused.

        agents = ScriptedAgents([], reviewer_action=review)
        agents_call = agents.__call__

        def call(argv, cwd, env, stdin):
            if env['LOOPGT_ROLE'] == 'setup_reviewer':
                agents.roles.append('setup_reviewer')
                agents.tasks.append(
                    (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
                (cwd /
                 self._REVIEW).write_text(f'Review.\n\nVERDICT: {verdict}\n')
                return 0
            return agents_call(argv, cwd, env, stdin)

        return agents, call

    def _run(self, call, deliver=delivery.NONE):
        return challenge.auto_challenge(self.root,
                                        'toy',
                                        'big_conjecture',
                                        challenge.ChallengeOptions(
                                            kind='conjecture', deliver=deliver),
                                        environ=fake_repo.ENVIRON,
                                        executor=call,
                                        build_runner=fake_repo.lean_ok,
                                        git_runner=fake_repo.git_runner,
                                        log=lambda message: None)

    def test_an_approved_hypothesis_is_sealed_and_registered(self):
        agents, call = self._agents('APPROVE')
        outcome = self._run(call)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertIn('worst_ratio_lower_17_over_12_assuming_big_conjecture',
                      agents.tasks[0])
        self.assertEqual(seal.level(self.root, self._UNIT), seal.AGENT)
        register = json.loads(
            (self.root / 'domains/toy/questions.json').read_text())
        self.assertEqual((register['big_conjecture']['number'],
                          register['big_conjecture']['status']), (2, 'open'))
        text = (self.root / 'domains/toy/frontier.md').read_text()
        self.assertEqual(frontier.problems(text), [])
        self.assertIn('*   **Id.** `big_conjecture`', text)
        self.assertEqual(questions.mismatches(text, register, True), [])

    def test_its_seal_commit_registers_it_and_passes_the_gate(self):
        fake_repo.init_git(self.root)
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        _, call = self._agents('APPROVE')
        outcome = self._run(call, delivery.COMMIT)
        sealing = outcome.delivered.commits[-1]
        self.assertEqual(
            sorted(
                fake_repo.git(self.root, 'show', '--name-only', '--format=',
                              sealing).split()),
            sorted([
                self._REVIEW, 'domains/toy/frontier.md',
                'domains/toy/questions.json', ledger.INDEX_PATH, 'sealed.lock'
            ]))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertEqual(
            review_gate.check(self.root, base, sealing, False).problems, [])

    def test_a_review_that_asks_for_changes_ends_it(self):
        agents, call = self._agents('REVISE')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'reviewed as it was submitted'):
            self._run(call)
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)


if __name__ == '__main__':
    unittest.main()
