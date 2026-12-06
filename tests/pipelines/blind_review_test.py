"""Tests for loopgt.pipelines.blind_review with scripted Reviewers."""

import json
import shutil
import unittest
from unittest import mock

from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import blind_review
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import revision
from tests import fake_repo
from tests import fake_research

_CLAIM = fake_research.CLAIM
_RESULT = fake_research.RESULT
_REVIEW = ('Blind.\n\n## Required changes\n\n1.  [wording] Cite Smith (2010).\n'
           '    Done when: `claim.md` cites it.\n\n'
           '## Unverified sources\n\nnone\n\n'
           'SIGNIFICANCE: INCREMENTAL\nVERDICT: REVISE\n')


class _Reviewer:
    """Plays the blind Reviewer.

    Attributes:
        prompt: Its prompt, or None if it did not start.
        env: Its environment.
        found: What it found in the result's directory, by file name.
        head: The branch and the commit it found, and ``git diff``.
    """

    def __init__(self, review=_REVIEW, exit_code=0, during=None):
        """Initializes the stand-in.

        Args:
            review: The review it writes; '' writes none.
            exit_code: Its exit code.
            during: What it does, given the root, after it wrote its review.
        """
        self._review = review
        self._exit_code = exit_code
        self._during = during
        self.prompt = None
        self.env = None
        self.found = {}
        self.head = ()

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        self.env = dict(env)
        self.found = {
            path.name: path.read_text() for path in (cwd / _RESULT).iterdir()
        }
        self.head = (fake_repo.git(cwd, 'branch', '--show-current'),
                     fake_repo.git(cwd, 'rev-parse',
                                   'HEAD'), fake_repo.git(cwd, 'diff'))
        if self._review:
            (cwd / _RESULT / 'review.md').write_text(self._review)
            (cwd / _RESULT / 'review_literature.md').write_text('Found.\n')
        if self._during:
            self._during(cwd)
        return self._exit_code


class _BlindTestCase(fake_research.TestCase):
    """A branch with a claim that its second round approved."""

    def setUp(self):
        super().setUp()
        self.branch = 'agent/toy-research'
        self.git('switch', '-q', '-c', self.branch)
        fake_repo.write_claim(self.root)
        self.commits = [
            self.commit({
                'claim.md': 'A bound, round 1.\n',
                'result.json': self._record(None),
                'summary.md': '# Round 1\n'
            }),
            self.commit({
                'review.md':
                    'One.\n\nSIGNIFICANCE: KNOWN\nVERDICT: REVISE\n',
                'review_literature.md':
                    'First.\n',
                # It names the earlier Reviewer, so the Reviewer does not see
                # it, nor what that Reviewer was asked and answered.
                'runs.json':
                    '{"runs": []}\n',
                'runs/20261127T100000Z-reviewer-fake-0001/output.txt':
                    'The earlier review said REVISE.\n',
                'result.json':
                    self._record('REVISE', 'KNOWN', 'r1'),
                'summary.md':
                    '# Round 1\n\n## Review record\n\nREVISE\n'
            }),
            self.commit({
                'claim.md': 'A bound, round 2.\n',
                'response.md': 'Done.\n',
                'result.json': self._record(None),
                'summary.md': '# Round 2\n\n## Review record\n\nREVISE\n'
            }),
            self.commit({
                'review.md': 'Two.\n\nSIGNIFICANCE: KNOWN\nVERDICT: APPROVE\n',
                'result.json': self._record('APPROVE', 'KNOWN', 'r2'),
                'summary.md': '# Round 2\n\n## Review record\n\nAPPROVE\n'
            }),
        ]
        self.before = self.state()

    def _record(self, verdict, grade=None, review_run=None):
        return fake_repo.result_record(verdict, fake_research.OLD_RESEARCH_RUN,
                                       review_run, grade)

    def commit(self, files):
        """Commits files of the result and returns the commit."""
        for name, content in files.items():
            path = self.root / _RESULT / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'A commit.')
        return self.git('rev-parse', 'HEAD')

    def git(self, *args):
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def state(self):
        """Returns HEAD, the branches, the work tree and all commits."""
        return (self.git('branch',
                         '--show-current'), self.git('rev-parse', 'HEAD'),
                self.git('for-each-ref'), self.git('status', '--porcelain'),
                self.git('rev-list', '--all', '--count'))

    def review(self, agent, commit=None, environ=None, **options):
        """Runs a blind review."""
        return blind_review.blind_review(self.root,
                                         _CLAIM,
                                         blind_review.BlindReviewOptions(
                                             commit=commit, **options),
                                         environ=environ or fake_repo.ENVIRON,
                                         executor=agent,
                                         git_runner=fake_repo.git_runner,
                                         log=lambda message: None)

    def assert_as_before(self):
        """Expects HEAD, the branches and the work tree to be as before."""
        self.assertEqual(self.state(), self.before)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class BlindReviewTest(_BlindTestCase):
    """A blind review, and what it leaves."""

    def test_reviewer_sees_the_claim_without_its_reviews(self):
        agent = _Reviewer()
        outcome = self.review(agent)
        self.assertEqual(sorted(agent.found),
                         ['claim.md', 'result.json', 'summary.md'])
        self.assertEqual(agent.head, ('', self.commits[2], ''))
        self.assertEqual(agent.found['summary.md'], '# Round 2\n')
        record = json.loads(agent.found['result.json'])
        self.assertIsNone(record['review_verdict'])
        self.assertEqual(outcome.commit, self.commits[2])
        self.assertEqual(outcome.claim, _CLAIM)

    def test_a_sealed_claim_is_reviewed_without_its_seal(self):
        # The seal protects the claim's review, so the review runs with the
        # seal out of sealed.lock too, staged, and the seal comes back.
        run_id = fake_repo.review(self.root,
                                  f'toy:{_CLAIM}',
                                  significance='KNOWN').run_id
        seal.seal(self.root, f'toy:{_CLAIM}', run_id, runner=fake_repo.lean_ok)
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Seal the claim.')
        sealed = self.git('rev-parse', 'HEAD')
        self.before = self.state()
        agent = _Reviewer()
        outcome = self.review(agent, sealed)
        self.assertNotIn('review.md', agent.found)
        self.assertEqual((outcome.commit, outcome.verdict), (sealed, 'REVISE'))
        self.assert_as_before()
        self.assertEqual(seal.level(self.root, f'toy:{_CLAIM}'), seal.AGENT)
        self.assertEqual(freeze.check(self.root), [])

    def test_task_forbids_what_could_still_be_read(self):
        agent = _Reviewer()
        self.review(agent)
        for text in (f'Review {_RESULT}.', 'blind review',
                     'nothing under runs/ except your own run directory',
                     'nothing under notes/, no other branch, no commit but '
                     'HEAD and no pull request', 'no log, no show',
                     'Commit nothing', 'never end your turn',
                     f'`toy:{_CLAIM}`'):
            with self.subTest(text=text):
                self.assertIn(text, ' '.join(agent.prompt.split()))

    def test_review_is_only_in_the_run_directory(self):
        outcome = self.review(_Reviewer())
        self.assert_as_before()
        run_dir = f'runs/{outcome.run_id}'
        self.assertEqual(
            outcome.files,
            (f'{run_dir}/review.md', f'{run_dir}/review_literature.md'))
        self.assertEqual((self.root / outcome.files[0]).read_text(), _REVIEW)
        self.assertEqual((self.root / outcome.files[1]).read_text(), 'Found.\n')
        self.assertEqual((outcome.verdict, outcome.grade),
                         ('REVISE', 'INCREMENTAL'))
        # The branch still has the review of its last round.
        self.assertIn('VERDICT: APPROVE',
                      (self.root / _RESULT / 'review.md').read_text())
        self.assertFalse((self.root / run_dir / 'changed').exists())

    def test_run_is_a_review_run_with_the_settings_of_its_role(self):
        outcome = self.review(_Reviewer(),
                              environ={
                                  **fake_repo.ENVIRON, 'LOOPGT_MODEL': 'one',
                                  'LOOPGT_MODEL_REVIEWER': 'another',
                                  'LOOPGT_PERMISSION_REVIEWER': 'unrestricted'
                              })
        record = pipeline.read_record(self.root, outcome.run_id)
        self.assertEqual(record['role'], 'reviewer')
        self.assertEqual(record['model'], 'another')
        self.assertEqual(record['permission'], 'unrestricted')
        self.assertTrue(record['headless'])
        self.assertEqual(record['base_commit'], self.commits[2])
        self.assertEqual(record['reviewed_unit'], f'toy:{_CLAIM}')
        self.assertTrue(all(record['reviewed_files'].values()))

    def test_permission_of_the_command_line(self):
        outcome = self.review(_Reviewer(), permission='unrestricted')
        record = pipeline.read_record(self.root, outcome.run_id)
        self.assertEqual(record['permission'], 'unrestricted')

    def test_bot(self):
        agent = _Reviewer()
        outcome = self.review(agent,
                              environ=fake_repo.bot_environ(self),
                              bot=True)
        self.assertEqual(agent.env['LOOPGT_BOT'], '1')
        record = pipeline.read_record(self.root, outcome.run_id)
        self.assertEqual(record['identity'], fake_repo.BOT.login)
        self.assert_as_before()

    def test_review_is_an_input_for_a_revision(self):
        outcome = self.review(_Reviewer())
        asked = revision.read(self.root, _CLAIM, self.root / outcome.files[0])
        self.assertIn('[wording] Cite Smith (2010).', asked.changes)
        agent = fake_research.ScriptedResearcher('APPROVE')
        revised = self.research_one(agent, revise=asked)
        self.assertIn('> 1.  [wording] Cite Smith (2010).', agent.tasks[0])
        self.assertEqual(revised.verdicts, {_CLAIM: 'APPROVE'})

    def test_chosen_commit(self):
        for name in (self.commits[0], self.commits[0][:10], f'{self.branch}~3'):
            with self.subTest(name=name):
                agent = _Reviewer()
                outcome = self.review(agent, name)
                self.assertEqual(outcome.commit, self.commits[0])
                self.assertEqual(agent.head, ('', self.commits[0], ''))
                self.assertEqual(agent.found['summary.md'], '# Round 1\n')
                self.assert_as_before()

    def test_review_commit_loses_its_review(self):
        agent = _Reviewer()
        self.review(agent, 'HEAD')
        self.assertEqual(sorted(agent.found),
                         ['claim.md', 'result.json', 'summary.md'])
        record = json.loads(agent.found['result.json'])
        self.assertEqual([
            record['status'], record['review_verdict'],
            record['review_significance'], record['review_run']
        ], ['candidate', None, None, None])
        self.assertEqual(agent.head[2], '')
        self.assertNotIn('Review record', agent.found['summary.md'])
        self.assert_as_before()

    def test_commit_of_another_branch_is_reviewed_from_main(self):
        self.git('switch', '-q', 'main')
        self.before = self.state()
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                f'missing or unreadable at .* branch of '
                f'{_CLAIM}'):
            self.review(_Reviewer())
        outcome = self.review(_Reviewer(), self.commits[2])
        self.assertEqual(outcome.commit, self.commits[2])
        self.assert_as_before()

    def test_detached_head_stays_detached(self):
        self.git('switch', '-q', '--detach', self.commits[3])
        self.before = self.state()
        self.review(_Reviewer())
        self.assert_as_before()

    def test_claim_that_waits_for_its_review(self):
        waiting = self.commit({'claim.md': 'A bound, round 3.\n'})
        self.before = self.state()
        agent = _Reviewer()
        outcome = self.review(agent)
        self.assertEqual(outcome.commit, waiting)
        self.assertEqual(agent.head, ('', waiting, ''))
        self.assertNotIn('review.md', agent.found)
        self.assert_as_before()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class LastResearchCommitTest(_BlindTestCase):
    """Finding the commit to review."""

    def _last(self):
        return claim_review.last_research_commit(
            self.root, delivery.Repository(self.root, fake_repo.git_runner),
            'toy', _CLAIM)

    def test_review_commits_do_not_count(self):
        self.assertEqual(self._last(), self.commits[2])

    def test_bookkeeping_does_not_count(self):
        record = json.loads((self.root / _RESULT / 'result.json').read_text())
        record['status'] = 'verified'
        self.commit({'result.json': json.dumps(record)})
        self.commit({'summary.md': 'x\n'})
        self.commit({'runs.json': '{"runs": []}\n\n'})
        self.commit({'review_more.md': 'x\n'})
        self.commit({'../../other.txt': 'x\n'})
        self.assertEqual(self._last(), self.commits[2])

    def test_what_is_reviewed_and_the_proof_count(self):
        lean = '../../lean/LoopGT/Domains/Toy/Claims/BetterBound'
        unit = f'../../domains/toy/claims/{_CLAIM}.json'
        record = json.loads((self.root / _RESULT / 'result.json').read_text())
        record['research_run'] = 'another'
        target = json.loads((self.root / _RESULT / unit).read_text())
        target['theorem'] += '_2'
        for name, content in (('evidence.md', 'x\n'), ('response.md', 'x\n'),
                              ('result.json',
                               json.dumps(record)), (unit, json.dumps(target)),
                              (f'{lean}.lean', 'x\n'), (f'{lean}/Proof.lean',
                                                        'x\n')):
            with self.subTest(name=name):
                self.assertEqual(self.commit({name: content}), self._last())

    def test_merged_claim(self):
        self.git('switch', '-q', 'main')
        (self.root / 'other.txt').write_text('x\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Something else.')
        self.git('merge', '-q', '--no-ff', '-m', 'Merge it.', self.branch)
        self.assertEqual(self._last(), self.commits[2])

    def test_merge_of_two_changes_does_not_count(self):
        self.git('switch', '-q', '-c', 'side')
        changes = [self.commit({'evidence.md': 'x\n'})]
        self.git('switch', '-q', self.branch)
        changes.append(self.commit({'response.md': 'x\n'}))
        self.git('merge', '-q', '-m', 'Merge it.', 'side')
        self.assertIn(self._last(), changes)

    def test_bookkeeping_on_another_line_of_history_does_not_count(self):
        self.git('branch', '-q', 'side')
        research = self.commit({'evidence.md': 'x\n'})
        self.git('switch', '-q', 'side')
        self.commit({'summary.md': 'x\n'})
        self.git('merge', '-q', '-m', 'Merge it.', self.branch)
        self.assertEqual(self._last(), research)

    def test_claim_of_the_first_commit(self):
        self.git('checkout', '-q', '--orphan', 'fresh')
        self.git('commit', '-q', '-m', 'Everything.')
        self.assertEqual(self._last(), self.git('rev-parse', 'HEAD'))

    def test_unknown_claim(self):
        self.assertIsNone(
            claim_review.last_research_commit(
                self.root, delivery.Repository(self.root, fake_repo.git_runner),
                'toy', 'other_bound'))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RefusedBlindReviewTest(_BlindTestCase):
    """Reviews that do not start."""

    def _assert_refused(self, error, message, commit=None, **options):
        agent = _Reviewer()
        with self.assertRaisesRegex(error, message):
            self.review(agent, commit, **options)
        self.assertIsNone(agent.prompt)

    def test_dirty_work_tree(self):
        (self.root / 'stray.txt').write_text('x\n')
        self._assert_refused(delivery.DeliveryError, 'uncommitted changes')
        self.assertEqual((self.root / 'stray.txt').read_text(), 'x\n')

    def test_another_run(self):
        record = self.root / 'runs' / 'busy' / 'run.json'
        record.parent.mkdir()
        record.write_text('{"status": "running"}')
        self._assert_refused(pipeline.PipelineError, 'still say "running"')
        self.assert_as_before()

    def test_unknown_commit(self):
        self._assert_refused(pipeline.PipelineError, 'no commit "nowhere"',
                             'nowhere')
        self.assert_as_before()

    def test_claim_that_no_commit_changes(self):
        with mock.patch.object(claim_review,
                               'last_research_commit',
                               return_value=None):
            self._assert_refused(pipeline.PipelineError,
                                 f'no commit on HEAD changes {_CLAIM}')
        self.assert_as_before()

    def test_commit_without_the_claim(self):
        self._assert_refused(pipeline.PipelineError, 'missing or unreadable at',
                             'main')
        self.assert_as_before()

    def test_unreadable_record(self):
        for text in ('not json', '[]', '{}'):
            with self.subTest(text=text):
                (self.root / _RESULT / 'result.json').write_text(text)
                self.git('commit', '-q', '-a', '-m', 'Break it.')
                self._assert_refused(pipeline.PipelineError, 'unreadable')

    def test_incomplete_unit(self):
        unit = f'domains/toy/claims/{_CLAIM}.json'
        self.git('rm', '-q', unit)
        self.git('commit', '-q', '-m', 'Break it.')
        self.before = self.state()
        self._assert_refused(pipeline.PipelineError,
                             f'no complete claim unit at .*: {unit} missing')
        self.assert_as_before()

    def test_unknown_domain(self):
        self.git('rm', '-q', '-r', 'domains/toy')
        self.git('commit', '-q', '-m', 'Break it.')
        self.before = self.state()
        self._assert_refused(domains.DomainError,
                             'toy',
                             'HEAD',
                             allow_unlocked=True)
        self.assert_as_before()

    def test_unusable_settings(self):
        self._assert_refused(
            run_record.RunRefusedError,
            'reviewer: a headless run cannot work',
            environ={
                **fake_repo.ENVIRON, 'LOOPGT_PERMISSION_REVIEWER': 'guarded'
            })
        self.assert_as_before()

    def test_frozen_files_changed_at_the_commit(self):
        (self.root / 'verifier.py').write_text('VERSION = 2\n')
        self.git('commit', '-q', '-a', '-m', 'Change it.')
        changed = self.git('rev-parse', 'HEAD')
        self.git('revert', '--no-edit', 'HEAD')
        self.before = self.state()
        self._assert_refused(run_record.RunRefusedError, 'frozen files',
                             changed)
        self.assert_as_before()
        self.review(_Reviewer(), changed, allow_unlocked=True)
        self.assert_as_before()

    def test_commit_whose_lock_this_version_cannot_read(self):
        # A lock from before the migration of the seals to schema 2.
        (self.root / 'sealed.lock').write_text('{"units": {}}\n')
        self.git('add', 'sealed.lock')
        self.git('commit', '-q', '-m', 'Write a lock of schema 1.')
        old = self.git('rev-parse', 'HEAD')
        self.git('revert', '--no-edit', 'HEAD')
        self.before = self.state()
        self._assert_refused(pipeline.PipelineError,
                             'cannot be read by this version.*--commit HEAD',
                             old)
        self.assert_as_before()

    def test_agent_that_does_not_start(self):

        def missing(argv, cwd, env, stdin):
            del argv, cwd, env, stdin  # Unused.
            raise run_record.AgentNotFoundError('`fake-agent` was not found')

        with self.assertRaisesRegex(run_record.AgentNotFoundError,
                                    'fake-agent'):
            self.review(missing)
        self.assert_as_before()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class FailedBlindReviewTest(_BlindTestCase):
    """Reviews that come to nothing."""

    def _assert_fails(self, message, agent, as_before=True):
        """Expects no review; returns the run directory."""
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    f'{message}.*There is no blind review'):
            self.review(agent)
        if as_before:
            self.assert_as_before()
        return self.root / agent.env['LOOPGT_RUN_DIR']

    def _meddle(self, message, during, **options):
        """Expects the same of a Reviewer that does something else as well."""
        run_dir = self._assert_fails(message, _Reviewer(during=during),
                                     **options)
        # What the Reviewer wrote is kept all the same.
        self.assertEqual((run_dir / 'review.md').read_text(), _REVIEW)
        return run_dir

    def test_failed_run(self):
        run_dir = self._assert_fails('ended with status "failed"',
                                     _Reviewer(exit_code=1))
        self.assertEqual((run_dir / 'review.md').read_text(), _REVIEW)

    def test_no_review(self):
        run_dir = self._assert_fails('wrote no review.md', _Reviewer(review=''))
        self.assertFalse((run_dir / 'review.md').exists())

    def test_review_without_a_grade_or_a_verdict(self):
        for review, found in (('VERDICT: APPROVE\n', 'no grade, APPROVE'),
                              ('SIGNIFICANCE: KNOWN\n', 'no grade, no verdict'),
                              ('SIGNIFICANCE: BIG\nVERDICT: REVISE\n',
                               'BIG, REVISE'),
                              ('SIGNIFICANCE: KNOWN\nVERDICT: MAYBE\n',
                               'KNOWN, MAYBE')):
            with self.subTest(review=review):
                self._assert_fails(rf'\(found: {found}\)',
                                   _Reviewer(review=review))

    def test_changed_files(self):

        def meddle(root):
            (root / _RESULT / 'claim.md').write_text('A best bound.\n')
            (root / _RESULT / 'result.json').write_text('{}\n')
            (root / 'agents/roles/prover.md').unlink()
            (root / 'deep').mkdir()
            (root / 'deep' / 'stray.txt').write_text('x\n')

        run_dir = self._meddle(
            f'not its review: agents/roles/prover.md, deep/stray.txt, '
            f'{_RESULT}/claim.md, {_RESULT}/result.json', meddle)
        changed = run_dir / 'changed'
        self.assertEqual((changed / _RESULT / 'claim.md').read_text(),
                         'A best bound.\n')
        self.assertEqual((changed / _RESULT / 'result.json').read_text(),
                         '{}\n')
        self.assertEqual((changed / 'deep/stray.txt').read_text(), 'x\n')

    def test_staged_changes(self):

        def meddle(root):
            (root / _RESULT / 'claim.md').write_text('A best bound.\n')
            (root / 'stray.txt').write_text('x\n')
            fake_repo.git(root, 'add', '-A')

        self._meddle(f'{_RESULT}/claim.md, stray.txt', meddle)

    def test_deleted_result(self):
        self._assert_fails(
            f'not its review: {_RESULT}/claim.md, {_RESULT}/result.json, '
            f'{_RESULT}/summary.md',
            _Reviewer(during=lambda root: shutil.rmtree(root / _RESULT)))

    def test_earlier_files_brought_back(self):
        for name in ('response.md', 'review_literature.md', 'summary.md'):
            with self.subTest(name=name):
                path = f'{_RESULT}/{name}'
                self._meddle(
                    f'brought back files that are not its review: {path}',
                    lambda root, path=path: fake_repo.git(
                        root, 'checkout', 'HEAD', '--', path))

    def test_new_response(self):
        self._meddle(
            f'not its review: {_RESULT}/response.md', lambda root:
            (root / _RESULT / 'response.md').write_text('x\n'))

    def test_earlier_review_does_not_stand_in_for_a_missing_one(self):
        run_dir = self._assert_fails(
            f'not its review: {_RESULT}/review.md',
            _Reviewer(
                review='',
                during=lambda root: fake_repo.git(
                    root, 'checkout', 'HEAD', '--', f'{_RESULT}/review.md')))
        self.assertFalse((run_dir / 'review.md').exists())

    def test_commit(self):

        def commit(root):
            fake_repo.git(root, 'add', '-A')
            fake_repo.git(root, 'commit', '-q', '-m', 'Mine.')

        # The commit stays in the repository, but on no branch.
        self._meddle('left .* or committed on it', commit)

    def test_other_branch(self):
        self._meddle(
            'left .* or committed on it', lambda root: fake_repo.git(
                root, 'switch', '-q', '--discard-changes', 'main'))

    def test_new_branch(self):
        self._meddle('ended with other branches: mine',
                     lambda root: fake_repo.git(root, 'branch', 'mine'),
                     as_before=False)
        self.git('branch', '-D', 'mine')
        self.assert_as_before()

    def test_voided_run(self):

        def touch_frozen(root):
            (root / 'verifier.py').unlink()
            (root / 'verifier.py').write_text('# changed\n')

        run_dir = self._meddle('was voided: it changed verifier.py',
                               touch_frozen)
        self.assertEqual((run_dir / 'changed' / 'verifier.py').read_text(),
                         '# changed\n')

    def test_exception_during_the_run(self):

        def interrupt(root):
            (root / 'stray.txt').write_text('x\n')
            raise KeyboardInterrupt

        agent = _Reviewer(during=interrupt)
        with self.assertRaises(KeyboardInterrupt):
            self.review(agent)
        self.assert_as_before()
        run_dir = self.root / agent.env['LOOPGT_RUN_DIR']
        self.assertEqual((run_dir / 'review.md').read_text(), _REVIEW)
        self.assertEqual((run_dir / 'changed/stray.txt').read_text(), 'x\n')

    def test_return_that_fails_says_what_to_do(self):

        def git_runner(argv, cwd, env=None):
            if list(argv) == ['git', 'switch', '-q', self.branch]:
                return 1, 'no'
            return fake_repo.git_runner(argv, cwd, env)

        with self.assertRaisesRegex(
                pipeline.PipelineError,
                f'(?s)could not return .* git switch -f {self.branch}'):
            blind_review.blind_review(self.root,
                                      _CLAIM,
                                      environ=fake_repo.ENVIRON,
                                      executor=_Reviewer(),
                                      git_runner=git_runner,
                                      log=lambda message: None)


class MaskTest(unittest.TestCase):
    """Taking the traces of a review out of a record."""

    def _mask(self, **fields):
        # pylint: disable-next=protected-access
        return json.loads(blind_review._mask_record(json.dumps(fields)))

    def test_fields_of_a_review(self):
        self.assertEqual(
            self._mask(id='ü',
                       status='verified',
                       review_verdict='APPROVE',
                       review_significance='KNOWN',
                       review_run='r1',
                       research_run='r0'), {
                           'id': 'ü',
                           'status': 'candidate',
                           'review_verdict': None,
                           'review_significance': None,
                           'review_run': None,
                           'research_run': 'r0'
                       })

    def test_record_of_no_review_stays_as_it_is(self):
        for text in ('{"status":"candidate","review_verdict":null}',
                     '{"status":"evidence"}', 'not json', '[]'):
            # pylint: disable-next=protected-access
            self.assertEqual(blind_review._mask_record(text), text)


if __name__ == '__main__':
    unittest.main()
