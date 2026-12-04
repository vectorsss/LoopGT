"""Tests for loopgt.pipelines.research with scripted agents."""

import json
import os
import pathlib
import shutil
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import pipeline
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from ci.gate import review_gate
from tests import fake_repo
from tests import fake_research

_CLAIM = fake_research.CLAIM
_RESULT = fake_research.RESULT
_OLD_RESEARCH_RUN = fake_research.OLD_RESEARCH_RUN
_CHECKPOINT = fake_research.CHECKPOINT


class NegativeExampleTest(unittest.TestCase):
    """Reading the entry a Reviewer drafts for a claim graded KNOWN."""

    def test_section_ends_at_the_next_heading_of_its_level(self):
        review = ('# Review\n\n## B. Significance: KNOWN\n\nKnown.\n\n'
                  '## Negative example\n\n*   **Claim:** x.\n\n'
                  '### Note\n\nkept\n\n## Suggestions\n\nnone\n\n'
                  'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n')
        self.assertEqual(research_outcome.negative_example(review),
                         '*   **Claim:** x.\n\n### Note\n\nkept')

    def test_section_ends_at_the_grade(self):
        review = ('## negative example\n\n*   **Claim:** y.\n\n'
                  'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n')
        self.assertEqual(research_outcome.negative_example(review),
                         '*   **Claim:** y.')

    def test_missing_or_empty_section(self):
        self.assertIsNone(
            research_outcome.negative_example('## Summary\n\nx\n'))
        self.assertIsNone(
            research_outcome.negative_example(
                '## Negative example\n\n## Next\n'))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class AutoResearchTest(fake_research.TestCase):
    """One unattended round of the research loop."""

    def test_round_on_a_new_agent_branch(self):
        agent = fake_research.ScriptedResearcher()
        outcome = self.research_one(agent)
        self.assertTrue(outcome.branch.startswith('agent/toy-research-'))
        self.assertEqual(len(outcome.commits), 2)
        self.assertEqual(outcome.verdicts, {_CLAIM: 'REVISE'})
        self.assertEqual(outcome.grades, {_CLAIM: 'SUBSTANTIVE'})
        self.assertEqual(outcome.statuses, {_CLAIM: 'candidate'})
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.next_steps, ())
        self.assertIn('agents/prompts/research_loop.md', agent.tasks[0])
        self.assertIn('next round', agent.tasks[0])
        self.assertFalse(outcome.delivered.pushed)

    def test_approval_names_the_seal_command(self):
        for grade in ('SUBSTANTIVE', 'INCREMENTAL'):
            outcome = self.research_one(
                fake_research.ScriptedResearcher(reviews=[('APPROVE', grade)]))
            self.assertEqual(len(outcome.next_steps), 1)
            self.assertIn(f'seal-claim {_CLAIM} --deliver pr',
                          outcome.next_steps[0])
            self.assertEqual(outcome.negative_examples, {})
            fake_repo.git(self.root, 'switch', '-q', 'main')
            fake_repo.git(self.root, 'branch', '-q', '-D', outcome.branch)

    def test_known_approval_is_closed_with_the_reviews_entry(self):
        entry = ('*   **Claim:** a better bound.\n'
                 '    **Why rejected:** sound, but in the source.\n'
                 '    **Lesson:** read the source first.')
        agent = fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'KNOWN')],
            review_body=f'## B. Significance: KNOWN\n\nIn the source.\n\n'
            f'## Negative example\n\n{entry}\n\n## Unverified sources\n\n'
            'none')
        outcome = self.research_one(agent, delivery.PR)
        self.assertEqual(len(outcome.next_steps), 1)
        self.assertIn('closed without merging', outcome.next_steps[0])
        self.assertIn(f'gh pr close {outcome.branch}', outcome.next_steps[0])
        self.assertNotIn('seal-claim', outcome.next_steps[0])
        self.assertEqual(outcome.negative_examples, {_CLAIM: entry})
        # pylint: disable-next=protected-access
        summary = research_outcome.summary(outcome, 'toy', None)
        self.assertIn(research_outcome.NEGATIVE_EXAMPLES, summary)
        self.assertIn(entry, summary)

    def test_known_approval_without_a_drafted_entry_gets_one(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')]))
        entry = outcome.negative_examples[_CLAIM]
        self.assertIn('**Claim:** A better bound.', entry)
        self.assertIn(outcome.branch, entry)
        self.assertIn('**Lesson:**', entry)

    def test_later_round_continues_the_branch_and_its_pull_request(self):
        first = self.research_one(fake_research.ScriptedResearcher(),
                                  delivery.PR)
        self.assertEqual(first.delivered.pull_request,
                         'https://github.com/o/r/pull/9')
        second = self.research_one(fake_research.ScriptedResearcher('APPROVE'),
                                   delivery.PR)
        self.assertEqual(second.branch, first.branch)
        self.assertEqual(len(second.commits), 2)
        self.assertEqual(len(second.delivered.commits), 4)

    def test_result_that_names_another_research_run_is_a_problem(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher(own_run=False))
        self.assertTrue(
            any('not this run' in problem for problem in outcome.problems),
            outcome.problems)

    def test_draft_setup_is_refused(self):
        (self.root / 'sealed.lock').unlink()
        with self.assertRaisesRegex(pipeline.PipelineError, 'draft'):
            self.research(fake_research.ScriptedResearcher())

    def test_dirty_work_tree_is_refused(self):
        (self.root / 'stray.txt').write_text('x\n')
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            self.research(fake_research.ScriptedResearcher())

    def test_other_branch_is_refused(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'seal/x')
        with self.assertRaisesRegex(delivery.DeliveryError, 'seal/x'):
            self.research(fake_research.ScriptedResearcher())

    def test_run_without_commits_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'no commit'):
            self.research(fake_research.ScriptedResearcher(commit=False))

    def test_last_round_without_a_final_verdict_has_a_stall_report(self):
        agent = fake_research.ScriptedResearcher(
            review_body=('## Required changes\n\n1.  [proof] Close the case '
                         'n = 1.\n\n## Suggestions\n\nnone'))
        for number in range(1, claim_review.MAX_ROUNDS + 1):
            outcome = self.research_one(agent, delivery.PR)
            if number < claim_review.MAX_ROUNDS:
                self.assertEqual(outcome.stalled, {})
        rounds = outcome.stalled[_CLAIM]
        self.assertEqual(len(rounds), claim_review.MAX_ROUNDS)
        self.assertEqual({review.verdict for review in rounds}, {'REVISE'})
        self.assertEqual(
            [[change.kind for change in review.changes] for review in rounds],
            [['proof']] * 5)
        # pylint: disable-next=protected-access
        summary = research_outcome.summary(outcome, 'toy', None)
        self.assertIn('used its 5 review rounds', summary)
        self.assertIn('[proof] rounds 1, 2, 3, 4, 5', summary)

    def test_round_limit_matches_the_review_gate(self):
        self.assertEqual(claim_review.MAX_ROUNDS, review_gate.MAX_ROUNDS)


_BY_BOT = {
    'url': 'https://github.com/o/r/pull/8',
    'author': {
        'login': 'app/example-bot',
        'is_bot': True
    }
}
_BY_OWNER = {
    'url': 'https://github.com/o/r/pull/8',
    'author': {
        'login': 'someone',
        'is_bot': False
    }
}


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class BotDeliveryTest(fake_research.TestCase):
    """auto-research with --bot: the agents and the delivery act as the bot."""

    def setUp(self):
        super().setUp()
        self.environ = {**fake_repo.bot_environ(self), 'GH_TOKEN': 'owner'}

    def _research_as(self, agent, recorder, bot):
        """Runs one round with pr delivery and returns its outcome."""
        outcomes = research.auto_research(self.root,
                                          'toy',
                                          research_outcome.ResearchOptions(
                                              deliver=delivery.PR, bot=bot),
                                          environ=self.environ,
                                          executor=agent,
                                          git_runner=recorder,
                                          log=lambda message: None)
        self.assertEqual(len(outcomes), 1)
        return outcomes[0]

    def test_bot_pushes_and_opens_the_pull_request(self):
        agent = fake_research.ScriptedResearcher()
        recorder = fake_repo.RecordingRunner()
        outcome = self._research_as(agent, recorder, bot=True)
        self.assertEqual(outcome.delivered.pull_request,
                         'https://github.com/o/r/pull/9')
        remote = recorder.remote_calls()
        self.assertEqual([argv[:3] for argv, env in remote],
                         [['gh', 'pr', 'list'], ['git', 'push', '-u'],
                          ['gh', 'pr', 'list'], ['gh', 'pr', 'create']])
        # The review commit is the bot's as well; git runs nothing else as it.
        commits = [(argv, env)
                   for argv, env in recorder.calls
                   if env is not None and (argv, env) not in remote]
        self.assertIn(['git', 'commit'], [argv[:2] for argv, _ in commits])
        self.assertEqual({argv[1] for argv, _ in commits} -
                         {'add', 'diff', 'ls-files', 'commit', 'rev-parse'},
                         set())
        for argv, env in remote + commits:
            self.assertEqual(env['GIT_AUTHOR_NAME'], 'example-bot[bot]', argv)
            self.assertNotIn('GH_TOKEN', env)
            self.assertIn('bot credential', env['GIT_CONFIG_VALUE_1'])
            # The delivery's bot files are gone afterwards.
            self.assertFalse(pathlib.Path(env['GIT_CONFIG_GLOBAL']).exists())
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%an <%ae> %cn'),
            f'{fake_repo.BOT.login} <{fake_repo.BOT.email}> '
            f'{fake_repo.BOT.login}')
        for run_id in (outcome.run_id, outcome.review_run):
            record = pipeline.read_record(self.root, run_id)
            self.assertEqual(record['identity'], 'example-bot[bot]')
        # Runs the Researcher starts inherit the bot (runner, Nested runs).
        for env in (agent.envs[0], agent.review_envs[0]):
            self.assertEqual(env['LOOPGT_BOT'], '1')
            self.assertNotIn('GH_TOKEN', env)

    def test_later_round_of_the_bots_pull_request_is_the_bots(self):
        self._research_as(fake_research.ScriptedResearcher(),
                          fake_repo.RecordingRunner(), True)
        agent = fake_research.ScriptedResearcher('APPROVE')
        recorder = fake_repo.RecordingRunner(open_pull_request=_BY_BOT)
        outcome = self._research_as(agent, recorder, bot=True)
        self.assertEqual(outcome.delivered.pull_request, _BY_BOT['url'])
        self.assertEqual(len(outcome.delivered.commits), 4)
        self.assertFalse([
            argv for argv, env in recorder.calls
            if argv[:3] == ['gh', 'pr', 'create']
        ])

    def test_later_round_as_the_other_identity_is_refused_first(self):
        first = self._research_as(fake_research.ScriptedResearcher(),
                                  fake_repo.RecordingRunner(), True)
        for bot, opened_by, message in ((False, _BY_BOT, 'add --bot'),
                                        (True, _BY_OWNER, 'without --bot')):
            with self.subTest(bot=bot):
                agent = fake_research.ScriptedResearcher()
                recorder = fake_repo.RecordingRunner(
                    open_pull_request=opened_by)
                with self.assertRaisesRegex(delivery.DeliveryError, message):
                    self._research_as(agent, recorder, bot=bot)
                self.assertEqual(agent.tasks, [])
                self.assertFalse([
                    argv for argv, env in recorder.remote_calls()
                    if argv[:2] == ['git', 'push']
                ])
                self.assertEqual(
                    fake_repo.git(self.root, 'branch', '--show-current'),
                    first.branch)

    def test_missing_bot_is_refused_before_any_branch(self):
        self.environ['LOOPGT_BOT_DIR'] = str(self.root.parent / 'no-bot')
        agent = fake_research.ScriptedResearcher()
        with self.assertRaisesRegex(run_record.RunRefusedError, 'bot create'):
            self._research_as(agent, fake_repo.RecordingRunner(), True)
        self.assertEqual(agent.tasks, [])
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         'main')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class CandidatesTest(fake_research.TestCase):
    """Going on with a new candidate after a final outcome below SUBSTANTIVE."""

    def _commits_of(self, branch):
        return fake_repo.git(self.root, 'rev-list', f'main..{branch}').split()

    def test_one_candidate_by_default(self):
        agent = fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')])
        outcomes = self.research(agent)
        self.assertEqual(len(outcomes), 1)
        self.assertEqual(len(agent.tasks), 1)

    def test_known_approval_goes_on_until_a_substantive_one(self):
        agent = fake_research.ScriptedResearcher(
            reviews=[('APPROVE',
                      'KNOWN'), ('REJECT',
                                 'SUBSTANTIVE'), ('APPROVE', 'SUBSTANTIVE')])
        outcomes = self.research(agent, delivery.PR, candidates=5)
        self.assertEqual([outcome.grades[_CLAIM] for outcome in outcomes],
                         ['KNOWN', 'SUBSTANTIVE', 'SUBSTANTIVE'])
        self.assertEqual([outcome.statuses[_CLAIM] for outcome in outcomes],
                         ['candidate', 'rejected', 'candidate'])
        branches = [outcome.branch for outcome in outcomes]
        self.assertEqual(len(set(branches)), 3)
        self.assertTrue(branches[1].endswith('-2'), branches)
        for outcome in outcomes:
            self.assertEqual(len(self._commits_of(outcome.branch)), 2)
            self.assertEqual(outcome.delivered.branch, outcome.branch)
            self.assertTrue(outcome.delivered.pull_request)
        self.assertNotIn('already took', agent.tasks[0])
        self.assertIn(
            f'{_CLAIM} on the branch {branches[0]}: APPROVE, graded '
            'KNOWN', agent.tasks[1])
        self.assertIn(f'git show {branches[0]}:{_RESULT}/review.md',
                      agent.tasks[1])
        self.assertIn(f'{branches[1]}: REJECT', agent.tasks[2])
        self.assertEqual(len(outcomes[2].next_steps), 1)

    def test_claim_under_review_does_not_go_on(self):
        agent = fake_research.ScriptedResearcher(reviews=[('REVISE', 'KNOWN')])
        self.assertEqual(len(self.research(agent, candidates=3)), 1)

    def test_limit_of_candidates(self):
        agent = fake_research.ScriptedResearcher(reviews=[('APPROVE',
                                                           'INCREMENTAL')])
        self.assertEqual(len(self.research(agent, candidates=2)), 2)
        self.assertEqual(len(agent.tasks), 2)

    def test_round_with_problems_does_not_go_on(self):
        agent = fake_research.ScriptedResearcher(own_run=False,
                                                 reviews=[('APPROVE', 'KNOWN')])
        self.assertEqual(len(self.research(agent, candidates=3)), 1)

    def test_round_with_no_claim_goes_on_with_the_next_candidate(self):
        later = fake_research.ScriptedResearcher(reviews=[('APPROVE',
                                                           'SUBSTANTIVE')])
        agent = fake_research.InOrder(fake_research.NoClaimResearcher(), later)
        outcomes = self.research(agent, candidates=3)
        self.assertEqual(agent.runs, 2)
        self.assertEqual(len(outcomes), 2)
        first, second = outcomes[0], outcomes[1]
        self.assertEqual(first.no_claim, f'notes/no_claim_{first.run_id}.md')
        self.assertEqual(first.branch, 'main')
        self.assertEqual(self.agent_branches(), [second.branch])
        self.assertTrue(second.branch.endswith('-2'), second.branch)
        self.assertEqual(second.verdicts, {_CLAIM: 'APPROVE'})
        self.assertIn(
            f'Run {first.run_id} found no claim. Its reasons, with the '
            f'candidates it dropped: {first.no_claim}', later.tasks[0])

    def test_round_with_no_claim_counts_toward_the_limit(self):
        agent = fake_research.NoClaimResearcher()
        outcomes = self.research(agent, candidates=2)
        self.assertEqual(len(agent.tasks), 2)
        self.assertEqual([bool(outcome.no_claim) for outcome in outcomes],
                         [True, True])

    def test_fewer_than_one_candidate_is_refused(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'at least 1'):
            self.research(fake_research.ScriptedResearcher(), candidates=0)

    def test_interrupted_candidate_stops_the_sequence(self):
        agent = fake_research.InOrder(
            fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')]),
            fake_research.InterruptedResearcher())
        outcomes = self.research(agent, candidates=3)
        self.assertEqual(agent.runs, 2)
        self.assertEqual(len(outcomes), 2)
        self.assertIsNone(outcomes[0].interrupted)
        self.assertIsNotNone(outcomes[1].interrupted)
        self.assertTrue(outcomes[1].branch.endswith('-2'), outcomes[1].branch)
        self.assertIn('remaining candidates did not start',
                      outcomes[1].next_steps[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class InterruptedRoundTest(fake_research.TestCase):
    """A round that ended before its first commit, and its resume."""

    def _interrupt(self, **agent_options):
        """Runs a round that is interrupted and returns its outcome."""
        outcome = self.research_one(
            fake_research.InterruptedResearcher(**agent_options))
        self.assertIsNotNone(outcome.interrupted)
        return outcome

    def _resume(self, agent):
        """Continues the interrupted round with this agent."""
        return self.research_one(agent)

    def test_uncommitted_claim_is_an_interrupted_round(self):
        recorder = fake_repo.RecordingRunner()
        outcomes = research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(deliver=delivery.PR, bot=False),
            environ=fake_repo.ENVIRON,
            executor=fake_research.InterruptedResearcher(),
            git_runner=recorder,
            log=lambda message: None)
        self.assertEqual(len(outcomes), 1)
        outcome = outcomes[0]
        left = outcome.interrupted
        self.assertEqual(left.runs, (outcome.run_id,))
        self.assertEqual(left.status, 'completed')
        self.assertEqual(left.exit_code, 0)
        self.assertEqual(left.branch, outcome.branch)
        self.assertIn(f'{_RESULT}/claim.md', left.changes)
        self.assertEqual(left.checkpoints, (_CHECKPOINT,))
        self.assertIn('develop one new claim', left.task)
        self.assertIsNone(left.re_review)
        self.assertEqual(outcome.commits, ())
        self.assertEqual(outcome.verdicts, {})
        self.assertFalse(research_outcome.goes_on(outcome))
        # Nothing to deliver: no push, no pull request.
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual([
            argv for argv, _ in recorder.remote_calls()
            if argv[:3] != ['gh', 'pr', 'list']
        ], [])
        self.assertEqual(len(outcome.next_steps), 1)
        self.assertIn(
            'continue the round on that branch, from its checkpoint: '
            '`python -m loopgt auto-research toy --deliver pr`',
            outcome.next_steps[0])
        record = json.loads((self.root / 'runs' / outcome.run_id /
                             interruption.RECORD_NAME).read_text())
        self.assertEqual(record['changes'], list(left.changes))
        self.assertEqual(record['head'],
                         fake_repo.git(self.root, 'rev-parse', 'HEAD'))

    def test_checkpoint_alone_is_an_interrupted_round(self):
        outcome = self._interrupt(claim=False)
        self.assertEqual(outcome.interrupted.changes, ())
        self.assertEqual(outcome.interrupted.checkpoints, (_CHECKPOINT,))

    def test_checkpoint_from_before_the_run_does_not_count(self):
        (self.root / 'notes').mkdir()
        checkpoint = self.root / _CHECKPOINT
        checkpoint.write_text('An older round.\n')
        os.utime(checkpoint, (1_000_000_000, 1_000_000_000))
        with self.assertRaisesRegex(pipeline.PipelineError, 'left no work'):
            self.research(fake_research.ScriptedResearcher(commit=False))

    def test_failed_run_with_work_is_interrupted(self):
        outcome = self._interrupt(exit_code=1)
        self.assertEqual(outcome.interrupted.status, 'failed')
        self.assertEqual(outcome.interrupted.exit_code, 1)
        agent = fake_research.ScriptedResearcher('APPROVE')
        self._resume(agent)
        self.assertIn(f'run {outcome.run_id} exited with code 1',
                      agent.tasks[0])

    def test_failed_run_without_work_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError, '"failed"'):
            self.research(
                fake_research.InterruptedResearcher(exit_code=1,
                                                    claim=False,
                                                    checkpoint=False))

    def test_voided_run_is_never_interrupted(self):
        with self.assertRaisesRegex(pipeline.PipelineError, '"voided"'):
            self.research(
                fake_research.InterruptedResearcher(touch_frozen=True))
        self.assertEqual(
            list((self.root / 'runs').glob(f'*/{interruption.RECORD_NAME}')),
            [])

    def test_resume_continues_the_round_with_its_work(self):
        first = self._interrupt()
        # A hand edit of a file the round left is still the round's work.
        (self.root / _RESULT / 'claim.md').write_text('A better bound, v2.\n')
        agent = fake_research.ScriptedResearcher('APPROVE')
        outcome = self._resume(agent)
        self.assertIsNone(outcome.interrupted)
        self.assertEqual(outcome.branch, first.branch)
        self.assertEqual(len(outcome.commits), 2)
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(outcome.problems, ())
        task = agent.tasks[0]
        self.assertIn(
            'Resume an interrupted round on this branch, '
            f'{first.branch}.', task)
        self.assertIn(f'The Researcher run {first.run_id} ended', task)
        self.assertIn(f'{_RESULT}/claim.md', task)
        self.assertIn(f'Checkpoint: {_CHECKPOINT}. Read it first.', task)
        self.assertIn(f'runs/{first.run_id}/', task)
        self.assertIn('commit the research and stop there. Start no Reviewer;',
                      task)
        self.assertIn('Set research_run in result.json to your own run id',
                      task)
        self.assertIn('> Domain: toy. Follow agents/prompts/research_loop.md',
                      task)
        # The round is committed and approved now: a later run resumes
        # nothing, and starts no agent.
        later = fake_research.ScriptedResearcher()
        self.assertIsNone(self.research_one(later).interrupted)
        self.assertEqual(later.tasks, [])

    def test_resume_refuses_changes_the_round_did_not_leave(self):
        self._interrupt()
        (self.root / 'stray.txt').write_text('x\n')
        agent = fake_research.ScriptedResearcher()
        with self.assertRaisesRegex(delivery.DeliveryError,
                                    'did not leave: stray.txt'):
            self.research(agent)
        self.assertEqual(agent.tasks, [])

    def test_resume_refuses_a_new_review(self):
        self._interrupt()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'without --re-review'):
            self.research(fake_research.ScriptedReReview(), re_review=_CLAIM)

    def test_malformed_records_are_ignored(self):
        first = self._interrupt()
        for run_id, text in (('20991231T000000Z-researcher-fake-aaaa',
                              'not json'),
                             ('20991231T000001Z-researcher-fake-bbbb',
                              json.dumps({
                                  'runs': [],
                                  'branch': first.branch
                              }))):
            (self.root / 'runs' / run_id).mkdir()
            (self.root / 'runs' / run_id /
             interruption.RECORD_NAME).write_text(text)
        agent = fake_research.ScriptedResearcher('APPROVE')
        self._resume(agent)
        self.assertIn(f'The Researcher run {first.run_id} ended',
                      agent.tasks[0])

    def test_interruption_does_not_apply_on_another_branch(self):
        self._interrupt()
        fake_repo.git(self.root, 'switch', '-q', 'main')
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            self.research(fake_research.ScriptedResearcher())

    def test_second_interruption_names_both_runs(self):
        first = self._interrupt()
        second = self._resume(
            fake_research.InterruptedResearcher(checkpoint=False))
        left = second.interrupted
        self.assertEqual(left.runs, (first.run_id, second.run_id))
        self.assertEqual(left.checkpoints, (_CHECKPOINT,))
        self.assertEqual(left.task, first.interrupted.task)
        agent = fake_research.ScriptedResearcher('APPROVE')
        self.assertIsNone(self._resume(agent).interrupted)
        self.assertIn(f'runs/{first.run_id}/, runs/{second.run_id}/',
                      agent.tasks[0])
        self.assertIn(f'The Researcher run {second.run_id} ended',
                      agent.tasks[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class NoClaimRoundTest(fake_research.TestCase):
    """A round that ends with no claim, and runs that only look like one."""

    def test_round_with_no_claim_is_complete(self):
        recorder = fake_repo.RecordingRunner()
        outcomes = research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(deliver=delivery.PR),
            environ=fake_repo.ENVIRON,
            executor=fake_research.NoClaimResearcher(),
            git_runner=recorder,
            log=lambda message: None)
        self.assertEqual(len(outcomes), 1)
        outcome = outcomes[0]
        self.assertEqual(outcome.no_claim,
                         f'notes/no_claim_{outcome.run_id}.md')
        self.assertTrue((self.root / outcome.no_claim).is_file())
        # Its checkpoint does not make it an interrupted round.
        self.assertIsNone(outcome.interrupted)
        self.assertEqual(
            list((self.root / 'runs').glob(f'*/{interruption.RECORD_NAME}')),
            [])
        self.assertEqual(outcome.commits, ())
        self.assertEqual(outcome.next_steps, ())
        self.assertTrue(research_outcome.goes_on(outcome))
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual([
            argv for argv, _ in recorder.remote_calls()
            if argv[:3] != ['gh', 'pr', 'list']
        ], [])
        # The branch the round created has no commit, so it is gone.
        self.assertEqual(outcome.branch, 'main')
        self.assertEqual(self.current_branch(), 'main')
        self.assertEqual(self.agent_branches(), [])

    def test_branch_the_round_did_not_create_stays(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/toy-earlier')
        outcome = self.research_one(fake_research.NoClaimResearcher())
        self.assertIsNotNone(outcome.no_claim)
        self.assertEqual(outcome.branch, 'agent/toy-earlier')
        self.assertEqual(self.current_branch(), 'agent/toy-earlier')
        self.assertEqual(self.agent_branches(), ['agent/toy-earlier'])

    def test_line_with_uncommitted_work_is_an_interrupted_round(self):
        outcome = self.research_one(fake_research.NoClaimResearcher(claim=True))
        self.assertIsNone(outcome.no_claim)
        self.assertIn(f'domains/toy/claims/{_CLAIM}.json',
                      outcome.interrupted.changes)

    def test_checkpoint_without_the_line_is_an_interrupted_round(self):
        outcome = self.research_one(
            fake_research.NoClaimResearcher(line='Done.'))
        self.assertIsNone(outcome.no_claim)
        self.assertEqual(outcome.interrupted.checkpoints, (_CHECKPOINT,))

    def test_no_line_and_no_work_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'left no work'):
            self.research(
                fake_research.NoClaimResearcher(line='Done.', checkpoint=False))

    def test_line_must_end_the_final_message(self):
        agent = fake_research.NoClaimResearcher(
            line=f'{interruption.NO_CLAIM_LINE}\nOr not.', checkpoint=False)
        with self.assertRaisesRegex(pipeline.PipelineError, 'left no work'):
            self.research(agent)

    def test_line_of_a_failed_run_does_not_count(self):
        with self.assertRaisesRegex(pipeline.PipelineError, '"failed"'):
            self.research(
                fake_research.NoClaimResearcher(exit_code=1, checkpoint=False))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class ReReviewTest(fake_research.TestCase):
    """A new review of a claim judged under the earlier rubric."""

    def setUp(self):
        super().setUp()
        self.branch = 'agent/toy-research-1121-1824'
        fake_repo.git(self.root, 'switch', '-q', '-c', self.branch)
        fake_repo.write_claim(self.root)
        (self.root / _RESULT).mkdir(parents=True)
        (self.root / _RESULT / 'claim.md').write_text('A better bound.\n')
        (self.root / _RESULT / 'result.json').write_text(
            fake_repo.result_record(None, _OLD_RESEARCH_RUN))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Research.')

    def _old_review(self, grade=''):
        fake_research.review_and_commit(self.root, _OLD_RESEARCH_RUN, 'REJECT',
                                        grade)

    def test_new_review_is_a_round_on_the_same_branch(self):
        self._old_review()
        agent = fake_research.ScriptedReReview()
        outcome = self.research_one(agent, delivery.PR, re_review=_CLAIM)
        self.assertEqual(outcome.branch, self.branch)
        self.assertEqual(len(outcome.commits), 2)
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(outcome.grades, {_CLAIM: 'KNOWN'})
        self.assertEqual(outcome.problems, ())
        self.assertEqual(len(outcome.delivered.commits), 4)
        self.assertIn('New review under the current rubric', agent.tasks[0])
        self.assertIn(f'for {_CLAIM};', agent.tasks[0])
        self.assertIn('closed without merging', outcome.next_steps[0])
        self.assertIn(_CLAIM, outcome.negative_examples)

    def test_new_review_may_go_on_with_a_new_candidate(self):
        self._old_review()
        rereview = fake_research.ScriptedReReview()
        researcher = fake_research.ScriptedResearcher('APPROVE')
        outcomes = self.research(fake_research.InOrder(rereview, researcher),
                                 re_review=_CLAIM,
                                 candidates=2)
        self.assertEqual(len(outcomes), 2)
        self.assertEqual(outcomes[0].branch, self.branch)
        self.assertNotEqual(outcomes[1].branch, self.branch)
        self.assertNotIn('New review', researcher.tasks[0])
        self.assertIn(self.branch, researcher.tasks[0])

    def test_changing_the_claim_is_a_problem(self):
        self._old_review()
        outcome = self.research_one(
            fake_research.ScriptedReReview(change_claim=True), re_review=_CLAIM)
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn(f'this round changed {_RESULT}/claim.md',
                      outcome.problems[0])

    def test_review_under_the_current_rubric_is_refused(self):
        self._old_review('INCREMENTAL')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'already has a grade'):
            self.research(fake_research.ScriptedReReview(), re_review=_CLAIM)

    def test_claim_without_a_review_is_refused(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'no verdict'):
            self.research(fake_research.ScriptedReReview(), re_review=_CLAIM)

    def test_unknown_claim_is_refused(self):
        self._old_review()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'not a claim on this branch'):
            self.research(fake_research.ScriptedReReview(),
                          re_review='other_bound')

    def test_branch_without_main_is_refused(self):
        self._old_review()
        fake_repo.git(self.root, 'switch', '-q', 'main')
        (self.root / 'news.txt').write_text('A changed rubric.\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Change the rubric.')
        fake_repo.git(self.root, 'switch', '-q', self.branch)
        with self.assertRaisesRegex(pipeline.PipelineError, 'Rebase it'):
            self.research(fake_research.ScriptedReReview(), re_review=_CLAIM)


if __name__ == '__main__':
    unittest.main()
