"""Tests for loopgt.pipelines.claim_review.

The review that the pipeline starts.
"""

import dataclasses
import json
import pathlib
import shutil
import unittest

from loopgt.launcher import run_record
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from ci.gate import commit_messages
from ci.gate import review_gate
from tests import fake_repo
from tests import fake_research

_CLAIM = fake_research.CLAIM
_RESULT = fake_research.RESULT
_LIST = ('B. Hao and C. Michini, "A bound", ACM TEAC,\n'
         '    doi:10.1145/1. I read the preprint.')


class SectionTest(unittest.TestCase):
    """Reading and replacing a section of a Markdown file."""

    _TEXT = '# T\n\nIntro.\n\n## Review record\n\nOld.\n\n### Sub\n\nx\n'

    def test_section_holds_its_subsections(self):
        self.assertEqual(
            claim_review.section(self._TEXT + '\n## Next\n\ny\n',
                                 'review Record'), 'Old.\n\n### Sub\n\nx')

    def test_heading_may_end_with_a_colon(self):
        self.assertEqual(claim_review.section('## Other:\n\nx\n', 'Other'), 'x')
        self.assertIsNone(claim_review.section('## Others\n\nx\n', 'Other'))

    def test_missing_and_empty_section(self):
        self.assertIsNone(claim_review.section(self._TEXT, 'Other'))
        self.assertEqual(claim_review.section('## Other\n\n## N\n', 'Other'),
                         '')

    def test_section_ends_at_the_grade(self):
        self.assertEqual(
            claim_review.section('## Other\n\nx\n\nSIGNIFICANCE: KNOWN\n',
                                 'Other'), 'x')

    def test_replaced_section_stays_where_it_is(self):
        self.assertEqual(
            claim_review.replace_section(self._TEXT + '\n## Next\n\ny\n',
                                         'Review record', 'New.\n'),
            '# T\n\nIntro.\n\n## Review record\n\nNew.\n\n## Next\n\ny\n')

    def test_replacing_twice_is_replacing_once(self):
        once = claim_review.replace_section(self._TEXT, 'Review record', 'New.')
        self.assertEqual(once, '# T\n\nIntro.\n\n## Review record\n\nNew.\n')
        self.assertEqual(
            claim_review.replace_section(once, 'Review record', 'New.'), once)

    def test_removed_section(self):
        for after in ('', '\n## Next\n\ny\n'):
            self.assertEqual(
                claim_review.remove_section(self._TEXT + after,
                                            'Review record'),
                f'# T\n\nIntro.\n{after}')
        self.assertEqual(claim_review.remove_section(self._TEXT, 'Other'),
                         self._TEXT)
        self.assertEqual(claim_review.remove_section('## Other\n\nx', 'Other'),
                         '\n')

    def test_absent_section_is_appended(self):
        self.assertEqual(
            claim_review.replace_section('# T\n', 'Review record', 'New.'),
            '# T\n\n## Review record\n\nNew.\n')


class UnverifiedSourcesTest(unittest.TestCase):
    """Reading the sources that a Reviewer could not read."""

    def _read(self, body):
        return claim_review.unverified_sources(
            f'# Review\n\n## Unverified sources\n\n{body}\n\n'
            'SIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n')

    def test_one_entry_per_item_without_its_details(self):
        self.assertEqual(
            self._read(f'*   {_LIST}\n    *   It might state another\n'
                       '        bound.\n    *   Confidence: high.\n'
                       '*   D. Fotakis, "Paths", 2010.\n\n'
                       '    Not opened.\n'),
            ('B. Hao and C. Michini, "A bound", ACM TEAC, doi:10.1145/1. I '
             'read the preprint.', 'D. Fotakis, "Paths", 2010.'))

    def test_numbered_and_indented_lists(self):
        for body in (
                '1.  Smith (2010).\n2)  Jones (2011).',
                '  - Smith (2010).\n  - Jones (2011).',
                ' 9. Smith (2010).\n10. Jones (2011).',
                '- Smith (2010).\n - Jones (2011).',
                'Not read:\n   * Smith (2010).\n\t\t* x\n   * Jones (2011).',
                '* Smith (2010).\n\t* a detail\n* Jones\n(2011).'):
            with self.subTest(body=body):
                self.assertEqual(self._read(body),
                                 ('Smith (2010).', 'Jones (2011).'))

    def test_remarks_around_a_list_are_no_sources(self):
        self.assertEqual(
            self._read('I could not read:\n\n*   Smith (2010).\n\n'
                       'Nothing else matters.'), ('Smith (2010).',))

    def test_section_without_a_list_is_read_by_paragraph(self):
        self.assertEqual(
            self._read('I could not read Smith\n(2010).\n\nNor Jones (2011).'),
            ('I could not read Smith (2010).', 'Nor Jones (2011).'))
        self.assertEqual(self._read('I could not read:\n\n    Smith (2010).'),
                         ('I could not read:', 'Smith (2010).'))

    def test_headings_are_no_sources(self):
        self.assertEqual(
            self._read('### From my search\n\nSmith (2010).\n'
                       '### From theirs\n\nJones (2011).'),
            ('Smith (2010).', 'Jones (2011).'))

    def test_none(self):
        for body in ('none', 'None.', '*   None.', '**none**',
                     'None. I read the\nauthors\' version of one.'):
            with self.subTest(body=body):
                self.assertEqual(self._read(body), ())

    def test_what_is_not_none_is_never_read_as_none(self):
        for body in ('None of the surveys.', 'None, except Smith (2010).',
                     'Nonetheless (2010).', '### Smith (2010)'):
            with self.subTest(body=body):
                self.assertEqual(self._read(body), (body,))

    def test_list_after_none_counts(self):
        self.assertEqual(self._read('None.\n\n*   Smith (2010).'),
                         ('Smith (2010).',))

    def test_missing_section(self):
        self.assertIsNone(
            claim_review.unverified_sources('# Review\n\nVERDICT: APPROVE\n'))

    def test_empty_section_does_not_say_none(self):
        for body in ('', '\n', '   \n\n'):
            with self.subTest(body=body):
                self.assertIsNone(
                    claim_review.unverified_sources(
                        f'# Review\n\n## Unverified sources\n{body}\n'
                        '## Suggestions\n\nnone\n'))


class GateTest(unittest.TestCase):
    """What must agree with the CI gate, which shares no code with it."""

    def test_names_agree(self):
        self.assertEqual(claim_review.BOOKKEEPING_FIELDS,
                         review_gate.BOOKKEEPING_FIELDS)
        self.assertEqual(claim_review.VERDICTS, review_gate.VERDICTS)
        self.assertEqual(claim_review.REJECTED, review_gate.REJECTED)

    def test_review_files(self):
        for name, expected in (('review.md', True), ('review_literature.md',
                                                     True),
                               ('review_x/y.md', False), ('review_.txt', False),
                               ('reviews.md', False), ('claim.md', False)):
            with self.subTest(name=name):
                self.assertEqual(
                    claim_review.is_review_file('c', f'results/c/{name}'),
                    expected)
        self.assertFalse(claim_review.is_review_file('c',
                                                     'results/d/review.md'))
        self.assertFalse(claim_review.is_review_file('c', 'review.md'))

    def test_commit_messages_have_the_form_of_agents_md(self):
        for claim in ('c', 'a_claim_' * 12):
            with self.subTest(claim=claim):
                # pylint: disable-next=protected-access
                message = claim_review._message(
                    claim, 5, 'REVISE', 'KNOWN',
                    '20261124T152256Z-reviewer-claude-code-f545')
                self.assertEqual(commit_messages.failures(message), [])
                self.assertEqual(commit_messages.remarks(message), [])
                self.assertIn(claim, message)


class _ReviewTestCase(fake_research.TestCase):
    """Rounds of research, with what they leave in the repository."""

    def git(self, *args):
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def record(self):
        """Returns the claim's result.json."""
        return json.loads((self.root / _RESULT / 'result.json').read_text())

    def summary(self):
        """Returns the claim's summary.md."""
        return (self.root / _RESULT / 'summary.md').read_text()

    def subjects(self):
        """Returns the subjects of the branch's commits, oldest first."""
        return self.git('log', '--reverse', '--format=%s',
                        'main..HEAD').splitlines()

    def run_ids(self, role):
        """Returns the runs of a role on the claim's rounds, oldest first."""
        return sorted(path.name
                      for path in (self.root / 'runs').iterdir()
                      if f'-{role}-' in path.name)

    def wait(self, agent, reason, deliver=delivery.PR, **options):
        """Runs a round that ends without a review and returns its outcome."""
        recorder = fake_repo.RecordingRunner()
        outcomes = research.auto_research(self.root,
                                          'toy',
                                          research_outcome.ResearchOptions(
                                              deliver=deliver, **options),
                                          environ=fake_repo.ENVIRON,
                                          executor=agent,
                                          git_runner=recorder,
                                          log=lambda message: None)
        outcome = outcomes[-1]
        self.assertEqual(outcome.waiting, _CLAIM)
        self.assertIsNone(outcome.review_run)
        self.assertEqual(outcome.verdicts, {_CLAIM: None})
        self.assertEqual(outcome.statuses, {_CLAIM: 'candidate'})
        self.assertFalse(research_outcome.goes_on(outcome))
        # Nothing is delivered.
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual([
            argv for argv, _ in recorder.remote_calls()
            if argv[:3] != ['gh', 'pr', 'list']
        ], [])
        self.assertEqual(len(outcome.next_steps), 1)
        self.assertRegex(outcome.next_steps[0], reason)
        return outcome

    def finish(self, agent, deliver=delivery.PR, **options):
        """Runs on a waiting round and expects only the Reviewer to run."""
        researchers = self.run_ids('researcher')
        outcome = self.research_one(agent, deliver, **options)
        self.assertEqual(self.run_ids('researcher'), researchers)
        self.assertEqual(agent.tasks, [])
        self.assertIsNone(outcome.waiting)
        return outcome


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RoundTest(_ReviewTestCase):
    """A round is two runs, and the pipeline records the review."""

    def test_round_is_two_runs_started_by_the_pipeline(self):
        agent = fake_research.ScriptedResearcher()
        outcome = self.research_one(agent)
        self.assertEqual(len(agent.tasks), 1)
        self.assertEqual(len(agent.reviews), 1)
        self.assertIn('Start no Reviewer', agent.tasks[0])
        self.assertIn('unattended round', agent.tasks[0])
        self.assertIn(f'Review {_RESULT}.', agent.reviews[0])
        self.assertIn('never end your turn', agent.reviews[0])
        record = pipeline.read_record(self.root, outcome.review_run)
        self.assertEqual(record['role'], 'reviewer')
        self.assertEqual(record['reviewed_unit'], f'toy:{_CLAIM}')
        self.assertTrue(all(record['reviewed_files'].values()))
        self.assertTrue(record['headless'])
        self.assertIsNone(record['parent_run'])
        self.assertEqual(record['base_commit'], outcome.commits[0])

    def test_reviewer_runs_with_the_settings_of_its_role(self):
        agent = fake_research.ScriptedResearcher()
        research.auto_research(
            self.root,
            'toy',
            environ={
                **fake_repo.ENVIRON, 'LOOPGT_PERMISSION': 'auto',
                'LOOPGT_PERMISSION_REVIEWER': 'unrestricted',
                'LOOPGT_MODEL_RESEARCHER': 'one',
                'LOOPGT_MODEL_REVIEWER': 'another'
            },
            executor=agent,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        records = [
            pipeline.read_record(self.root,
                                 self.run_ids(role)[-1])
            for role in ('researcher', 'reviewer')
        ]
        self.assertEqual([record['model'] for record in records],
                         ['one', 'another'])
        self.assertEqual([record['permission'] for record in records],
                         ['auto', 'unrestricted'])
        self.assertIn('(backend `fake`, model `another`)', self.summary())

    def test_review_commit_holds_the_review_and_its_bookkeeping(self):
        agent = fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'INCREMENTAL')],
            summary='# Better bound\n\nIt is better.\n',
            during_review=lambda root:
            (root / _RESULT / 'review_literature.md').write_text('Found.\n'))
        outcome = self.research_one(agent)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(self.subjects(),
                         ['Research.', f'Record the review of {_CLAIM}'])
        self.assertEqual(
            self.git('log', '-1', '--format=%b'),
            f'Round 1 of {_CLAIM} ended with APPROVE, graded INCREMENTAL, in '
            f'the review run {outcome.review_run}.')
        self.assertEqual(
            self.git('diff', '--name-only', 'HEAD^', 'HEAD').splitlines(), [
                f'{_RESULT}/{name}'
                for name in ('result.json', 'review.md', 'review_literature.md',
                             'runs.json', 'summary.md')
            ])
        self.assertEqual(self.git('status', '--porcelain'), '')
        record = self.record()
        self.assertEqual(record['review_verdict'], 'APPROVE')
        self.assertEqual(record['review_significance'], 'INCREMENTAL')
        self.assertEqual(record['review_run'], outcome.review_run)
        self.assertEqual(record['research_run'], outcome.run_id)
        self.assertEqual(record['unverified_sources'], [])
        self.assertEqual(record['status'], 'candidate')
        self.assertEqual(
            self.summary(), '# Better bound\n\nIt is better.\n\n'
            '## Review record\n\n'
            'Written by `auto-research` from the review and the record of its '
            'run. The reasons are in [review.md](review.md).\n\n'
            '*   Round 1: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.\n'
            f'*   Review run: `{outcome.review_run}` (backend `fake`).\n'
            '*   Unverified sources: none.\n')
        # A copy stays with the run.
        run_dir = self.root / 'runs' / outcome.review_run
        self.assertEqual((run_dir / 'review.md').read_text(),
                         (self.root / _RESULT / 'review.md').read_text())
        self.assertEqual((run_dir / 'review_literature.md').read_text(),
                         'Found.\n')

    def test_review_commits_pass_the_gate(self):
        agent = fake_research.ScriptedResearcher(
            reviews=[('REVISE', 'SUBSTANTIVE'), ('APPROVE', 'SUBSTANTIVE')])
        self.research_one(agent)
        self.research_one(agent)
        report = review_gate.check(self.root,
                                   self.git('rev-parse', 'main'),
                                   self.git('rev-parse', 'HEAD'),
                                   strict=True)
        # The claim of fake_repo is not declared in the claim's namespace.
        self.assertEqual([
            problem for problem in report.problems if 'namespace' not in problem
        ], [])

    def test_review_without_the_section_is_a_problem(self):
        outcome = self.research_one(
            fake_research.ScriptedResearcher(review_body='Looks right.'))
        self.assertEqual(outcome.verdicts, {_CLAIM: 'REVISE'})
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn('no section "Unverified sources"', outcome.problems[0])
        self.assertFalse(research_outcome.goes_on(outcome))

    def test_reject_sets_the_status(self):
        outcome = self.research_one(fake_research.ScriptedResearcher('REJECT'))
        self.assertEqual(outcome.statuses, {_CLAIM: 'rejected'})
        self.assertEqual(outcome.problems, ())

    def test_revise_in_the_last_round_sets_the_status(self):
        agent = fake_research.ScriptedResearcher('REVISE')
        statuses = [
            self.research_one(agent).statuses[_CLAIM]
            for _ in range(review_gate.MAX_ROUNDS)
        ]
        self.assertEqual(statuses, ['candidate'] * 4 + ['rejected'])

    def test_approval_in_the_last_round_keeps_the_status(self):
        agent = fake_research.ScriptedResearcher(
            reviews=[('REVISE', 'KNOWN')] * 4 + [('APPROVE', 'KNOWN')])
        for _ in range(review_gate.MAX_ROUNDS):
            outcome = self.research_one(agent)
        self.assertEqual(outcome.statuses, {_CLAIM: 'candidate'})

    def test_later_review_finds_the_earlier_and_replaces_its_record(self):
        found = []
        agent = fake_research.ScriptedResearcher(reviews=[('REVISE', 'KNOWN'),
                                                          ('APPROVE', 'KNOWN')],
                                                 summary='# Better bound\n')
        self.research_one(agent)
        first = (self.root / _RESULT / 'review.md').read_text()
        later = fake_research.ScriptedResearcher('APPROVE', summary=None)
        text = later.review_text

        def review_text():
            found.append((self.root / _RESULT / 'review.md').read_text())
            return text()

        later.review_text = review_text
        outcome = self.research_one(later)
        self.assertEqual(found, [first])
        self.assertEqual(outcome.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(self.summary().count('## Review record'), 1)
        self.assertIn(
            '*   Round 2: `SIGNIFICANCE: SUBSTANTIVE`, `VERDICT: '
            'APPROVE`.', self.summary())

    def test_reviewer_may_delete_an_earlier_review_file(self):
        literature = self.root / _RESULT / 'review_literature.md'
        self.research_one(
            fake_research.ScriptedResearcher(
                during_review=lambda root: literature.write_text('Found.\n')))
        self.assertTrue(literature.is_file())
        outcome = self.research_one(
            fake_research.ScriptedResearcher(
                'APPROVE', during_review=lambda root: literature.unlink()))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.assertNotIn('review_literature.md', self.git('ls-files', _RESULT))

    def test_missing_summary_says_so(self):
        self.research_one(fake_research.ScriptedResearcher())
        self.assertTrue(self.summary().startswith(
            f'# Summary: `{_CLAIM}`\n\nThe Researcher wrote none.\n\n'
            '## Review record\n'))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class WaitingTest(_ReviewTestCase):
    """Rounds that wait for their review, and the run that brings it."""

    def _assert_waits_cleanly(self, outcome, subjects=('Research.',)):
        """Expects the branch at its research commit, with a clean tree."""
        self.assertEqual(self.current_branch(), outcome.branch)
        self.assertEqual(self.git('status', '--porcelain'), '')
        self.assertEqual(self.subjects(), list(subjects))

    def test_failed_reviewer_and_the_run_that_only_reviews(self):
        outcome = self.wait(
            fake_research.ScriptedResearcher('APPROVE', review_exit_code=1),
            'ended with status "failed"')
        self.assertEqual(len(outcome.commits), 1)
        self._assert_waits_cleanly(outcome)
        self.assertIn(
            'on that branch: `python -m loopgt auto-research toy '
            '--deliver pr`', outcome.next_steps[0])
        self.assertNotIn('remaining candidates', outcome.next_steps[0])
        # What the Reviewer wrote is taken back and kept with its run.
        kept = self.root / 'runs' / self.run_ids('reviewer')[-1] / 'review.md'
        self.assertIn('VERDICT: APPROVE', kept.read_text())
        self.assertFalse((self.root / _RESULT / 'review.md').exists())
        self.assertIsNone(self.record()['review_verdict'])
        later = fake_research.ScriptedResearcher('APPROVE')
        finished = self.finish(later)
        self.assertEqual(len(later.reviews), 1)
        self.assertEqual(finished.branch, outcome.branch)
        self.assertEqual(finished.run_id, outcome.run_id)
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(finished.problems, ())
        self.assertEqual(len(finished.commits), 1)
        self.assertEqual(len(finished.delivered.commits), 2)
        self.assertTrue(finished.delivered.pull_request)
        self.assertEqual(self.record()['review_run'], finished.review_run)

    def test_waiting_round_never_goes_on(self):
        outcome = self.wait(
            fake_research.ScriptedResearcher(review_exit_code=1), 'failed')
        # Not even if the Researcher left the status at rejected.
        self.assertFalse(
            research_outcome.goes_on(
                dataclasses.replace(outcome, statuses={_CLAIM: 'rejected'})))

    def test_log_says_what_runs_and_that_the_round_waits(self):
        messages = []

        def run(agent):
            research.auto_research(self.root,
                                   'toy',
                                   environ=fake_repo.ENVIRON,
                                   executor=agent,
                                   git_runner=fake_repo.git_runner,
                                   log=messages.append)

        run(fake_research.ScriptedResearcher(review_exit_code=1))
        self.assertIn(f': {_CLAIM} waits for its review', messages[-1])
        messages.clear()
        run(fake_research.ScriptedResearcher('APPROVE'))
        self.assertIn('so only the Reviewer runs', messages[0])
        self.assertIn(f': {_CLAIM} APPROVE/SUBSTANTIVE/candidate', messages[-1])

    def test_reviewed_round_is_followed_by_a_researcher_again(self):
        self.wait(fake_research.ScriptedResearcher(review_exit_code=1),
                  'failed')
        self.finish(fake_research.ScriptedResearcher())
        later = fake_research.ScriptedResearcher('APPROVE')
        self.research_one(later)
        self.assertEqual(len(later.tasks), 1)
        self.assertEqual(len(self.subjects()), 4)

    def test_reviewer_that_is_not_installed(self):

        def agent(argv, cwd, env, stdin):
            if env['LOOPGT_ROLE'] == 'reviewer':
                raise run_record.AgentNotFoundError(
                    '`fake-agent` was not found.')
            return researcher(argv, cwd, env, stdin)

        researcher = fake_research.ScriptedResearcher()
        outcome = self.wait(
            agent, r'The Reviewer did not start: `fake-agent` was not '
            r'found\. To continue, run')
        self._assert_waits_cleanly(outcome)
        self.finish(fake_research.ScriptedResearcher('APPROVE'))

    def test_review_that_cannot_be_recorded(self):
        for verdict, grade, reason in (
            ('', '', 'wrote no new results/better_bound/review.md'),
            ('APPROVE', '', r'\(found: no grade, APPROVE\)'),
            ('MAYBE', 'KNOWN', r'\(found: KNOWN, MAYBE\)'),
            ('APPROVE', 'GREAT', r'\(found: GREAT, APPROVE\)')):
            with self.subTest(verdict=verdict, grade=grade):
                outcome = self.wait(
                    fake_research.ScriptedResearcher(reviews=[(verdict,
                                                               grade)]), reason)
                self._assert_waits_cleanly(outcome)
                self.git('switch', '-q', 'main')
                self.git('branch', '-q', '-D', outcome.branch)

    def test_earlier_review_does_not_stand_in_for_a_missing_one(self):
        self.research_one(fake_research.ScriptedResearcher('REVISE'))
        earlier = (self.root / _RESULT / 'review.md').read_text()
        subjects = ['Research.', f'Record the review of {_CLAIM}', 'Research.']
        outcome = self.wait(
            fake_research.ScriptedResearcher(reviews=[('', '')]),
            'wrote no new')
        self.assertEqual(len(outcome.commits), 1)
        self._assert_waits_cleanly(outcome, subjects)
        # A second run that brings no review makes no commit at all.
        outcome = self.wait(
            fake_research.ScriptedResearcher('APPROVE', review_exit_code=1),
            'failed')
        self.assertEqual(outcome.commits, ())
        self._assert_waits_cleanly(outcome, subjects)
        self.assertEqual((self.root / _RESULT / 'review.md').read_text(),
                         earlier)
        self.assertIsNone(self.record()['review_verdict'])
        finished = self.finish(fake_research.ScriptedResearcher('APPROVE'))
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})
        self.assertIn('Round 2:', self.summary())

    def test_reviewer_that_changes_other_files(self):

        def meddle(root):
            (root / _RESULT / 'claim.md').write_text('A best bound.\n')
            (root / 'stray.txt').write_text('x\n')

        outcome = self.wait(
            fake_research.ScriptedResearcher('APPROVE', during_review=meddle),
            rf'changed files that are not its review: {_RESULT}/claim\.md, '
            r'stray\.txt\. Discard')
        # Its review is taken back; the changes are the operator's to discard.
        self.assertFalse((self.root / _RESULT / 'review.md').exists())
        self.assertEqual((self.root / 'stray.txt').read_text(), 'x\n')
        self.assertEqual(self.git('rev-parse', 'HEAD'), outcome.commits[-1])
        agent = fake_research.ScriptedResearcher()
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            self.research(agent)
        self.assertEqual(agent.reviews, [])
        (self.root / 'stray.txt').unlink()
        self.git('checkout', '-q', '--', _RESULT)
        self.finish(fake_research.ScriptedResearcher('APPROVE'))

    def test_staged_review_files_are_taken_back_too(self):
        outcome = self.wait(
            fake_research.ScriptedResearcher(
                review_exit_code=1,
                during_review=lambda root: fake_repo.git(root, 'add', '-A')),
            'failed')
        self._assert_waits_cleanly(outcome)

    def test_reviewer_that_commits_is_an_error(self):

        def commit(root):
            fake_repo.git(root, 'add', '-A')
            fake_repo.git(root, 'commit', '-q', '-m', 'Mine.')

        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'committed or left the branch, so its review was not recorded'):
            self.research(
                fake_research.ScriptedResearcher(during_review=commit))
        # Going back, as the message says, makes it a waiting round again.
        self.git('reset', '-q', '--hard', 'HEAD^')
        self.finish(fake_research.ScriptedResearcher('APPROVE'))

    def test_voided_review_is_an_error(self):

        def touch_frozen(root):
            (root / 'verifier.py').unlink()
            (root / 'verifier.py').write_text('# changed\n')

        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'reviewer run .* "voided"'):
            self.research(
                fake_research.ScriptedResearcher('APPROVE',
                                                 during_review=touch_frozen))
        self.assertIsNone(self.record()['review_verdict'])
        self.assertEqual(self.subjects(), ['Research.'])

    def test_uncommitted_research_stops_the_review(self):
        agent = fake_research.ScriptedResearcher(during_research=lambda root: (
            root / 'forgotten.lean').write_text('x\n'))
        self.wait(agent, r'did not start, because .*: forgotten\.lean\. Add '
                  'them')
        self.assertEqual(agent.reviews, [])
        self.assertEqual(self.run_ids('reviewer'), [])
        (self.root / 'forgotten.lean').unlink()
        self.finish(fake_research.ScriptedResearcher('APPROVE'))

    def test_remaining_candidates_do_not_start(self):
        agent = fake_research.InOrder(
            fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')]),
            fake_research.ScriptedResearcher(review_exit_code=1))
        outcome = self.wait(agent,
                            'The remaining candidates did not start',
                            deliver=delivery.NONE,
                            candidates=3)
        self.assertEqual(agent.runs, 2)
        self.assertTrue(outcome.branch.endswith('-2'), outcome.branch)

    def test_review_may_go_on_with_a_new_candidate(self):
        outcome = self.wait(
            fake_research.ScriptedResearcher(review_exit_code=1), 'failed')
        agent = fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'KNOWN'), ('APPROVE', 'SUBSTANTIVE')])
        outcomes = self.research(agent, candidates=2)
        self.assertEqual(len(agent.tasks), 1)
        self.assertEqual(len(agent.reviews), 2)
        self.assertEqual(outcomes[0].branch, outcome.branch)
        self.assertNotEqual(outcomes[1].branch, outcome.branch)
        self.assertIn(outcome.branch, agent.tasks[0])

    def test_only_the_reviewers_settings_matter_for_its_review(self):
        self.wait(fake_research.ScriptedResearcher(review_exit_code=1),
                  'failed')
        agent = fake_research.ScriptedResearcher('APPROVE')
        outcomes = research.auto_research(
            self.root,
            'toy',
            environ={
                **fake_repo.ENVIRON, 'LOOPGT_BACKEND_RESEARCHER': 'other'
            },
            executor=agent,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertEqual(outcomes[0].verdicts, {_CLAIM: 'APPROVE'})

    def test_bookkeeping_commit_after_a_review_is_no_research(self):
        self.research_one(fake_research.ScriptedResearcher('REVISE'))
        (self.root / _RESULT / 'review_literature.md').write_text('Found.\n')
        record = self.record()
        record['unverified_sources'] = ['Smith (2010)']
        (self.root / _RESULT / 'result.json').write_text(json.dumps(record))
        with (self.root / _RESULT / 'summary.md').open('a') as summary:
            summary.write('\nMore.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Bookkeeping.')
        agent = fake_research.ScriptedResearcher('APPROVE')
        self.research_one(agent)
        self.assertEqual(len(agent.tasks), 1)

    def test_changed_claim_files_after_a_review_are_research(self):
        self.research_one(fake_research.ScriptedResearcher('REVISE'))
        claims = 'lean/LoopGT/Domains/Toy/Claims'
        for name in (f'{claims}/BetterBound/Proof.lean',
                     f'{claims}/BetterBound.lean',
                     f'domains/toy/claims/{_CLAIM}.json',
                     f'{_RESULT}/response.md'):
            with self.subTest(name=name):
                path = self.root / name
                path.parent.mkdir(exist_ok=True)
                text = path.read_text() if path.is_file() else ''
                path.write_text(text + '\n')
                self.git('add', '-A')
                self.git('commit', '-q', '-m', 'Repair it.')
                # Each review differs from the last, as real ones do.
                self.finish(
                    fake_research.ScriptedResearcher(
                        'REVISE', review_body=f'After {name}.'), delivery.NONE)

    def test_only_the_branch_counts(self):
        # A claim that main holds, reviewed there and changed afterwards.
        fake_repo.write_claim(self.root)
        (self.root / _RESULT).mkdir(parents=True)
        (self.root / _RESULT / 'result.json').write_text(
            fake_repo.result_record(None, fake_research.OLD_RESEARCH_RUN))
        fake_research.review_and_commit(self.root,
                                        fake_research.OLD_RESEARCH_RUN,
                                        'APPROVE', 'KNOWN')
        (self.root / _RESULT / 'claim.md').write_text('A better bound.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Change it on main.')
        self.git('switch', '-q', '-c', 'agent/toy-summary')
        (self.root / _RESULT / 'summary.md').write_text('A summary.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Summarise it.')
        agent = fake_research.NoClaimResearcher()
        self.assertIsNotNone(self.research_one(agent).no_claim)
        self.assertEqual(len(agent.tasks), 1)
        # The same for a result that the branch deletes.
        self.git('rm', '-q', '-r', _RESULT)
        self.git('commit', '-q', '-m', 'Delete it.')
        self.assertIsNotNone(self.research_one(agent).no_claim)
        self.assertEqual(len(agent.tasks), 2)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class UnreviewableTest(_ReviewTestCase):
    """Waiting claims whose review could not count, and odd research."""

    def setUp(self):
        super().setUp()
        self.outcome = self.wait(
            fake_research.ScriptedResearcher(review_exit_code=1), 'failed')

    def _commit(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if text is None:
            path.unlink()
        else:
            path.write_text(text)
        self.git('add', '-A')
        self.git('commit', '-q', '--amend', '--no-edit')

    def _assert_refused(self, message, domain='toy'):
        agent = fake_research.ScriptedResearcher()
        with self.assertRaisesRegex(pipeline.PipelineError, message):
            research.auto_research(self.root,
                                   domain,
                                   environ=fake_repo.ENVIRON,
                                   executor=agent,
                                   git_runner=fake_repo.git_runner,
                                   log=lambda message: None)
        self.assertEqual((agent.tasks, agent.reviews), ([], []))

    def test_unreadable_record(self):
        self._commit(f'{_RESULT}/result.json', '{}')
        self._assert_refused('missing or unreadable; .*KeyError')

    def test_missing_record(self):
        self._commit(f'{_RESULT}/result.json', None)
        self._assert_refused('missing or unreadable')

    def test_claim_of_another_domain(self):
        record = self.record()
        record['domain'] = 'other'
        self._commit(f'{_RESULT}/result.json', json.dumps(record))
        self._assert_refused('belongs to other, not to toy')

    def test_incomplete_unit(self):
        unit = f'domains/toy/claims/{_CLAIM}.json'
        self._commit(unit, None)
        self._assert_refused(f'its claim unit lacks {unit}')

    def test_voided_research(self):
        path = self.root / 'runs' / self.outcome.run_id / 'run.json'
        record = json.loads(path.read_text())
        path.write_text(json.dumps({**record, 'status': 'voided'}))
        self._assert_refused('was voided, so its commit must not be reviewed')

    def test_research_run_of_another_machine_is_reviewed(self):
        shutil.rmtree(self.root / 'runs' / self.outcome.run_id)
        self.finish(fake_research.ScriptedResearcher('APPROVE'))

    def test_two_claims(self):
        self._commit('results/second_bound/claim.md', 'Another bound.\n')
        self._assert_refused(
            'more than one waits for its review on this branch: better_bound, '
            'second_bound')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class OddResearchTest(_ReviewTestCase):
    """Researchers that do not stop at one research commit of a claim."""

    def test_researcher_that_commits_a_review_is_a_problem(self):

        def review(root):
            (root / _RESULT / 'review.md').write_text(
                'Mine.\n\nSIGNIFICANCE: SUBSTANTIVE\nVERDICT: APPROVE\n')
            fake_repo.git(root, 'add', '-A')
            fake_repo.git(root, 'commit', '-q', '-m', 'Review.')

        agent = fake_research.ScriptedResearcher(during_research=review)
        outcome = self.research_one(agent)
        self.assertEqual(agent.reviews, [])
        self.assertIsNone(outcome.review_run)
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn(
            f'committed review files ({_RESULT}/review.md), so the '
            'pipeline started no Reviewer', outcome.problems[0])
        self.assertFalse(research_outcome.goes_on(outcome))

    def test_any_review_file_in_the_research_commit_is_a_problem(self):

        def amend(root):
            (root / _RESULT / 'review_literature.md').write_text('Mine.\n')
            fake_repo.git(root, 'add', '-A')
            fake_repo.git(root, 'commit', '-q', '--amend', '--no-edit')

        agent = fake_research.ScriptedResearcher(during_research=amend)
        outcome = self.research_one(agent)
        self.assertEqual(agent.reviews, [])
        self.assertIn(
            f'committed review files ({_RESULT}/review_literature.md)',
            outcome.problems[0])

    def test_commit_without_a_claim_is_a_problem(self):

        class Wanderer(fake_research.ScriptedResearcher):
            """Commits a file that belongs to no claim."""

            def research(self, cwd, run_id):
                (cwd / 'notes.txt').write_text('Nothing.\n')
                fake_repo.git(cwd, 'add', '-A')
                fake_repo.git(cwd, 'commit', '-q', '-m', 'Nothing.')
                return 0

        agent = Wanderer()
        outcome = self.research_one(agent)
        self.assertEqual(agent.reviews, [])
        self.assertEqual(outcome.verdicts, {})
        self.assertEqual(len(outcome.problems), 1, outcome.problems)
        self.assertIn('committed no change of a claim', outcome.problems[0])

    def test_researcher_that_leaves_the_branch_is_an_error(self):
        agent = fake_research.ScriptedResearcher(
            during_research=lambda root: fake_repo.git(root, 'switch', '-q',
                                                       '-c', 'elsewhere'))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'left HEAD on "elsewhere", not on agent/'):
            self.research(agent)
        self.assertEqual(agent.reviews, [])

    def test_failed_researcher_with_a_commit_is_reviewed_by_the_next_run(self):

        class Failing(fake_research.ScriptedResearcher):
            """Commits its claim and then exits with an error."""

            def research(self, cwd, run_id):
                super().research(cwd, run_id)
                return 1

        agent = Failing()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'researcher run .* "failed"'):
            self.research(agent)
        self.assertEqual(agent.reviews, [])
        self.finish(fake_research.ScriptedResearcher('APPROVE'))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class WaitingReReviewTest(_ReviewTestCase):
    """A new review under the current rubric that waits for its Reviewer."""

    def setUp(self):
        super().setUp()
        self.git('switch', '-q', '-c', 'agent/toy-research-1121-1824')
        fake_repo.write_claim(self.root)
        (self.root / _RESULT).mkdir(parents=True)
        (self.root / _RESULT / 'claim.md').write_text('A better bound.\n')
        (self.root / _RESULT / 'result.json').write_text(
            fake_repo.result_record(None, fake_research.OLD_RESEARCH_RUN))
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Research.')
        fake_research.review_and_commit(self.root,
                                        fake_research.OLD_RESEARCH_RUN,
                                        'REVISE', '')

    def _wait(self, **options):
        return self.wait(fake_research.ScriptedReReview(review_exit_code=1,
                                                        **options),
                         'failed',
                         re_review=_CLAIM)

    def test_command_repeats_the_re_review(self):
        outcome = self._wait()
        self.assertIn(f'auto-research toy --re-review {_CLAIM} --deliver pr`',
                      outcome.next_steps[0])
        finished = self.finish(fake_research.ScriptedReReview(),
                               re_review=_CLAIM)
        self.assertEqual(finished.verdicts, {_CLAIM: 'APPROVE'})
        self.assertEqual(finished.problems, ())
        self.assertEqual(len(finished.delivered.commits), 4)

    def test_changed_claim_is_still_a_problem(self):
        self._wait(change_claim=True)
        finished = self.finish(fake_research.ScriptedReReview(),
                               re_review=_CLAIM)
        self.assertEqual(len(finished.problems), 1, finished.problems)
        self.assertIn(f'this round changed {_RESULT}/claim.md',
                      finished.problems[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class BotReviewTest(_ReviewTestCase):
    """A waiting round whose review is the bot's."""

    def test_review_commit_is_the_bots_and_the_owner_stays_out(self):
        environ = fake_repo.bot_environ(self)
        self.wait(fake_research.ScriptedResearcher(review_exit_code=1),
                  'failed')
        agent = fake_research.ScriptedResearcher('APPROVE')
        outcomes = research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(bot=True),
            environ=environ,
            executor=agent,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertEqual(agent.tasks, [])
        self.assertEqual(agent.review_envs[0]['LOOPGT_BOT'], '1')
        self.assertEqual(
            self.git('log', '--reverse', '--format=%an',
                     'main..HEAD').splitlines(), ['Test', fake_repo.BOT.login])
        record = pipeline.read_record(self.root, outcomes[0].review_run)
        self.assertEqual(record['identity'], fake_repo.BOT.login)

    def test_command_names_the_bot(self):
        environ = fake_repo.bot_environ(self)
        outcomes = research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(bot=True, deliver=delivery.PR),
            environ=environ,
            executor=fake_research.ScriptedResearcher(review_exit_code=1),
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertIn('auto-research toy --bot --deliver pr`',
                      outcomes[0].next_steps[0])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RestoreTest(fake_repo.TestCase):
    """Taking files back to HEAD."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)

    def test_tracked_new_staged_and_deleted_files(self):
        roles = 'agents/roles'
        (self.root / roles / 'prover.md').write_text('changed\n')
        (self.root / roles / 'modeler.md').unlink()
        for name in ('new.md', 'staged.md', 'kept.md'):
            (self.root / name).write_text('x\n')
        fake_repo.git(self.root, 'add', 'staged.md')
        self.repository.restore([
            f'{roles}/prover.md', f'{roles}/modeler.md', 'new.md', 'staged.md',
            'never.md'
        ])
        self.assertEqual(self.repository.changed_paths(), ['kept.md'])
        self.assertEqual((self.root / roles / 'prover.md').read_text(),
                         '# Role: prover\n')
        self.assertFalse(pathlib.Path(self.root / 'new.md').exists())


if __name__ == '__main__':
    unittest.main()
