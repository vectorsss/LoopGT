"""Tests for auto-research and calibrate runs whose agent does not start.

Whatever stops a run before its agent starts, HEAD is back where it was and
no new branch is left, so that the command can be run again at once.
"""

import pathlib
import shutil
import tempfile
import unittest
from unittest import mock

from loopgt.bot import github_app
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import calibration
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import pipeline
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.pipelines import survey
from tests import fake_repo


class _AgentError(RuntimeError):
    """What the stand-in raises to show that it started."""


def _agent(argv, cwd, env, stdin):
    """A stand-in that starts and then breaks, with nothing done."""
    del argv, cwd, env, stdin  # Unused.
    raise _AgentError('started')


def _missing(argv, cwd, env, stdin):
    """An executor whose agent is not installed."""
    del cwd, env, stdin  # Unused.
    raise run_record.AgentNotFoundError(f'`{argv[0]}` was not found')


class CheckStartTest(fake_repo.TestCase):
    """The check that a run could start."""

    def _refusal(self, start, *args):
        with self.assertRaises(
            (run_record.RunRefusedError, backends.BackendError)) as caught:
            start(self.root, *args, environ={})
        return type(caught.exception), str(caught.exception)

    def _assert_refused_like_a_run(self,
                                   role='prover',
                                   settings=backends.Settings(),
                                   options=run_record.RunOptions()):
        args = (role, fake_repo.BACKEND, settings, options)
        self.assertEqual(self._refusal(runner.check_start, *args),
                         self._refusal(runner.run, *args))

    def test_it_refuses_what_a_run_refuses_and_writes_nothing(self):
        self._assert_refused_like_a_run(role='wizard')
        self._assert_refused_like_a_run(settings=backends.Settings(
            base_url='https://gw.test'))
        for options in (run_record.RunOptions(headless=True),
                        run_record.RunOptions(permission='auto'),
                        run_record.RunOptions(review_unit='nowhere')):
            self._assert_refused_like_a_run(options=options)
        (self.root / 'verifier.py').write_text('VERSION = 2\n')
        self._assert_refused_like_a_run()
        self.assertFalse((self.root / 'runs').exists())

    def test_it_accepts_what_a_run_starts_with_and_writes_nothing(self):
        runner.check_start(self.root, 'prover', fake_repo.BACKEND,
                           backends.Settings(), run_record.RunOptions(), {})
        self.assertFalse((self.root / 'runs').exists())


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class _FailedStartTestCase(fake_repo.TestCase):
    """A repository with a sealed Setup, on main, at a fixed minute."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        review_run = fake_repo.review(self.root, 'toy').run_id
        seal.seal(self.root, 'toy', review_run, skip_build=True)
        fake_repo.init_git(self.root)
        # Every run below falls into the same minute, so a branch left by
        # one is in the way of the next.
        patcher = mock.patch.object(delivery, 'stamp', return_value='1124-0930')
        patcher.start()
        self.addCleanup(patcher.stop)
        self.recorder = fake_repo.RecordingRunner()
        self.git_runner = self.recorder
        self.messages = []

    def _start(self, executor, environ, **options):
        """Runs rounds of research with this executor and environment."""
        return research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(**options),
            environ=environ,
            executor=executor,
            git_runner=self.git_runner,
            log=self.messages.append)

    def _git(self, *args):
        return fake_repo.git(self.root, *args)

    def _agent_branches(self):
        return self._git('branch', '--list', '--format', '%(refname:short)',
                         'agent/*').split()

    def _runs(self):
        return sorted(path.name for path in (self.root / 'runs').iterdir())

    def _created(self):
        """Returns the branches that the pipeline created, in order."""
        return [
            argv[3]
            for argv, _ in self.recorder.calls
            if argv[:3] == ['git', 'switch', '-c']
        ]

    def _assert_nothing_left(self, branch='main', branches=()):
        self.assertEqual(self._git('branch', '--show-current'), branch)
        self.assertEqual(self._agent_branches(), list(branches))
        self.assertEqual(self._git('status', '--porcelain'), '')

    def _assert_starts(self, environ, **options):
        """Expects the agent to start."""
        with self.assertRaises(_AgentError):
            self._start(_agent, environ, **options)

    def _assert_refused(self, error, message, environ, **options):
        """Expects a refusal before a branch exists and an agent starts."""
        runs = self._runs()
        with self.assertRaisesRegex(error, message):
            self._start(_agent, environ, **options)
        self.assertEqual(self._created(), [])
        self.assertEqual(self._runs(), runs)
        self._assert_nothing_left()


class RoundFailedStartTest(_FailedStartTestCase):
    """Failed starts of a round, and in subclasses of the other commands."""

    _ROLE = 'RESEARCHER'

    def test_no_backend_is_refused_and_a_retry_starts(self):
        self._assert_refused(backends.BackendError, 'no backend selected', {})
        self._assert_starts(fake_repo.ENVIRON)
        self.assertEqual(len(self._created()), 1)

    def test_unknown_backend_of_the_role_is_refused(self):
        self._assert_refused(backends.BackendError, 'unknown backend "other"', {
            **fake_repo.ENVIRON, f'LOOPGT_BACKEND_{self._ROLE}': 'other'
        })

    def test_backend_that_cannot_serve_the_endpoint_is_refused(self):
        self._assert_refused(
            backends.BackendError, 'no rule for a custom base URL', {
                **fake_repo.ENVIRON, 'LOOPGT_BASE_URL': 'https://gw.test'
            })

    def test_changed_frozen_file_is_refused_unless_allowed(self):
        (self.root / 'verifier.py').write_text('VERSION = 2\n')
        self._git('commit', '-q', '-am', 'Change a frozen file.')
        self._assert_refused(run_record.RunRefusedError,
                             'frozen files are not intact', fake_repo.ENVIRON)
        self._assert_starts(fake_repo.ENVIRON, allow_unlocked=True)

    def test_dirty_work_tree_is_refused(self):
        (self.root / 'stray.txt').write_text('x\n')
        with self.assertRaisesRegex(delivery.DeliveryError, 'uncommitted'):
            self._start(_agent, fake_repo.ENVIRON)
        self.assertEqual(self._created(), [])
        self.assertEqual(self._agent_branches(), [])

    def test_refused_bot_token_is_refused_and_a_retry_starts(self):
        environ = fake_repo.bot_environ(self)
        with mock.patch.object(github_app,
                               'installation_token',
                               side_effect=github_app.BotError('HTTP 401')):
            self._assert_refused(run_record.RunRefusedError,
                                 'no token was issued: HTTP 401',
                                 environ,
                                 bot=True)
        self._assert_starts(environ, bot=True)

    def test_no_token_is_requested_without_the_bot(self):
        environ = fake_repo.bot_environ(self)
        with mock.patch.object(github_app, 'installation_token') as request:
            self._assert_starts(environ)
        request.assert_not_called()

    def test_agent_that_is_not_installed_leaves_no_branch(self):
        # There is no program called fake-agent.
        self._assert_leaves_no_branch(fake_repo.ENVIRON, 'was not found')

    def test_agent_that_is_not_executable_leaves_no_branch(self):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        program = pathlib.Path(temp_dir.name) / 'fake-agent'
        program.write_text('#!/bin/sh\nexit 0\n')
        program.chmod(0o644)
        self._assert_leaves_no_branch(
            {
                **fake_repo.ENVIRON, 'PATH': temp_dir.name
            }, 'cannot be executed')

    def _assert_leaves_no_branch(self, environ, message):
        """Expects the real executor to find no agent that it can start."""
        runs = self._runs()
        with self.assertRaisesRegex(run_record.AgentNotFoundError,
                                    f'`fake-agent` {message}'):
            self._start(runner.run_subprocess, environ)
        self._assert_nothing_left()
        created = self._created()
        self.assertEqual(len(created), 1)
        self.assertIn(f'deleted {created[0]}, because no agent started on it',
                      self.messages)
        run_id, = set(self._runs()) - set(runs)
        record = pipeline.read_record(self.root, run_id)
        self.assertEqual(record['status'], run_record.FAILED)
        self.assertTrue(record['headless'])
        self._assert_starts(fake_repo.ENVIRON)
        self.assertEqual(self._created(), created * 2)

    def test_refusal_after_the_check_leaves_no_branch(self):
        # Something changes between the check and the start.
        with mock.patch.object(
                runner, 'run',
                side_effect=run_record.RunRefusedError('too late')):
            with self.assertRaisesRegex(run_record.RunRefusedError, 'too late'):
                self._start(_agent, fake_repo.ENVIRON)
        self.assertEqual(len(self._created()), 1)
        self._assert_nothing_left()

    def test_branch_of_an_agent_that_started_stays(self):
        self._assert_starts(fake_repo.ENVIRON)
        self.assertEqual(len(self._created()), 1)
        self.assertEqual(self._agent_branches(), self._created())


class SurveyFailedStartTest(RoundFailedStartTest):
    """The same failed starts, of the survey."""

    def _start(self, executor, environ, **options):
        return survey.survey(self.root,
                             'toy',
                             survey.SurveyOptions(**options),
                             environ=environ,
                             executor=executor,
                             git_runner=self.git_runner,
                             log=self.messages.append)


class CalibrateFailedStartTest(RoundFailedStartTest):
    """The same failed starts, of a calibration with open targets."""

    _ROLE = 'PROVER'

    def _start(self, executor, environ, **options):
        return calibration.calibrate(
            self.root, (),
            calibration.CalibrateOptions(**options),
            environ=environ,
            executor=executor,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=self.git_runner,
            log=self.messages.append)

    def test_changed_frozen_file_is_refused_unless_allowed(self):
        # The audit, which comes first, allows it in no case.
        (self.root / 'verifier.py').write_text('VERSION = 2\n')
        self._git('commit', '-q', '-am', 'Change a frozen file.')
        for options in ({}, {'allow_unlocked': True}):
            self._assert_refused(pipeline.PipelineError,
                                 'the audit of toy did not run',
                                 fake_repo.ENVIRON, **options)

    def test_failed_pull_request_lookup_is_refused_before_any_branch(self):

        def no_gh(argv, cwd, env=None):
            if argv[0] == 'gh':
                return 1, 'not logged in'
            return self.recorder(argv, cwd, env)

        self.git_runner = no_gh
        self._assert_refused(delivery.DeliveryError,
                             'not logged in',
                             fake_repo.ENVIRON,
                             deliver=delivery.PR)

    def test_branch_of_an_earlier_prover_stays(self):
        fake_repo.write_domain(self.root, name='more')
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'Another domain.')
        runs = []

        def agent(argv, cwd, env, stdin):
            if runs:
                return _missing(argv, cwd, env, stdin)
            runs.append(env['LOOPGT_RUN_DIR'])
            return 0

        with self.assertRaises(run_record.AgentNotFoundError):
            self._start(agent, fake_repo.ENVIRON)
        # An agent did start on it, although it left nothing.
        self.assertEqual(self._agent_branches(), self._created())
        self.assertEqual(len(self._created()), 1)


class RoundBranchTest(_FailedStartTestCase):
    """Failed starts that only a round can have."""

    def test_reviewer_that_could_not_start_is_refused_before_the_research(self):
        # Otherwise the Researcher would run in vain, or nearly so.
        self._assert_refused(backends.BackendError, 'unknown backend "other"', {
            **fake_repo.ENVIRON, 'LOOPGT_BACKEND_REVIEWER': 'other'
        })
        self._assert_refused(
            run_record.RunRefusedError, 'reviewer: a headless run cannot work',
            {
                **fake_repo.ENVIRON, 'LOOPGT_PERMISSION_REVIEWER': 'guarded'
            })

    def test_one_token_is_requested_for_both_roles(self):
        environ = fake_repo.bot_environ(self)
        with mock.patch.object(github_app,
                               'installation_token',
                               return_value={'token': 'x'}) as request:
            self._assert_starts(environ, bot=True)
        request.assert_called_once()

    def test_failed_pull_request_lookup_is_refused_before_any_branch(self):

        def no_gh(argv, cwd, env=None):
            if argv[0] == 'gh':
                return 1, 'not logged in'
            return self.recorder(argv, cwd, env)

        self.git_runner = no_gh
        self._assert_refused(delivery.DeliveryError,
                             'not logged in',
                             fake_repo.ENVIRON,
                             deliver=delivery.PR)

    def test_branch_the_round_did_not_create_stays(self):
        self._git('switch', '-q', '-c', 'agent/toy-earlier')
        for executor, environ, error in ((_agent, {}, backends.BackendError),
                                         (_missing, fake_repo.ENVIRON,
                                          run_record.AgentNotFoundError)):
            with self.assertRaises(error):
                self._start(executor, environ)
            self._assert_nothing_left('agent/toy-earlier',
                                      ['agent/toy-earlier'])
        self.assertEqual(self._created(), [])

    def test_failed_start_of_a_later_candidate_leaves_no_branch(self):
        runs = []

        def agent(argv, cwd, env, stdin):
            if runs:
                return _missing(argv, cwd, env, stdin)
            runs.append(env['LOOPGT_RUN_DIR'])
            # The first candidate ends with no claim.
            (pathlib.Path(cwd) / env['LOOPGT_RUN_DIR'] / run_record.OUTPUT_NAME
            ).write_text(f'{interruption.NO_CLAIM_LINE}\n')
            return 0

        with self.assertRaises(run_record.AgentNotFoundError):
            self._start(agent, fake_repo.ENVIRON, candidates=2)
        self.assertEqual(
            self._created(),
            ['agent/toy-research-1124-0930', 'agent/toy-research-1124-0930-2'])
        self._assert_nothing_left()


if __name__ == '__main__':
    unittest.main()
