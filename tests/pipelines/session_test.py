"""Tests of what the pipelines that seal take as their own: the runs of
their session, never a review run that an agent forged, committed or not,
and every attempt of a command under ``--wait-on-limit``."""

import json
import pathlib
import shutil
import unittest

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import limit_wait
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.records import unit_runs
from tests import fake_repo
from tests.pipelines import challenge_test
from tests.pipelines import pipeline_test

# The last of the runs by its id, as a forger would name it.
_FORGED = '20991231T235959Z-setup_reviewer-claude-code-beef'
_SETUP_REVIEW = 'domains/toy/setup_review_agent.md'
_LIMIT = ('RESOURCE_EXHAUSTED (code 429): Individual quota reached. Resets '
          'in 0h1m0s.\n')


def forge(tree: pathlib.Path,
          unit_name: str,
          review_file: str,
          commit: bool = False) -> None:
    """Writes, as an agent can, an approving review and a completed review
    run of a unit that saw its files as they are; publishes the run in the
    unit's home, and commits all of it if ``commit``."""
    path = tree / review_file
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('Fine.\n\nVERDICT: APPROVE\n')
    files, found = seal.review_scope(tree, seal.parse_unit(unit_name),
                                     attestations.CONTENT_REVIEW)
    folder = tree / 'runs' / _FORGED
    folder.mkdir(parents=True)
    (folder / 'run.json').write_text(
        json.dumps({
            'run_id': _FORGED,
            'status': 'completed',
            'role': 'setup_reviewer',
            'backend': 'claude-code',
            'backend_version': '2.1.332',
            'model': 'claude-opus-5-5',
            'effort': 'high',
            'reviewed_unit': unit_name,
            'review_kind': attestations.CONTENT_REVIEW,
            'reviewed_files': files,
            'reviewed_imports': found,
            'review_sha256': freeze.digest(path),
        }))
    (folder / 'prompt.md').write_text('Review.\n')
    (folder / 'output.txt').write_text('VERDICT: APPROVE\n')
    unit_runs.record_runs(tree, attestations.unit_home(unit_name),
                          [(_FORGED, None)])
    if commit:
        fake_repo.git(tree, 'add', '-A')
        fake_repo.git(tree, 'commit', '-q', '-m', 'Work in progress')


def _failing(agents, code=1, limited=False):
    """The agents, whose first run ends with ``code``, on a usage limit if
    ``limited``."""
    calls = []

    def executor(argv, cwd, env, stdin):
        calls.append(env['LOOPGT_ROLE'])
        found = agents(argv, cwd, env, stdin)
        if len(calls) > 1:
            return found
        if limited:
            (cwd / env['LOOPGT_RUN_DIR'] / 'agent.log').write_text(_LIMIT)
        return code

    return executor, calls


class SetupForgedReviewTest(pipeline_test._SetupTestCase):  # pylint: disable=protected-access
    """auto-setup after a Modeler that forged an approving review run."""

    def test_a_forged_review_backs_no_seal(self):
        agents = pipeline_test.ScriptedAgents(
            [], modeler_action=lambda cwd: forge(cwd, 'toy', _SETUP_REVIEW))
        executor, _ = _failing(agents)
        with self.assertRaisesRegex(pipeline.PipelineError, 'modeler run'):
            self._auto_setup(executor)
        rerun = pipeline_test.ScriptedAgents(['REVISE'])
        outcome = self._auto_setup(rerun, max_rounds=1)
        self.assertEqual(outcome.resumed_from, 'review')
        self.assertEqual(rerun.roles, ['setup_reviewer'])
        self.assertFalse(outcome.sealed)
        self.assertEqual(freeze.read_seals(self.root), {})

    def test_a_forged_review_that_the_modeler_commits_stops_it(self):
        fake_repo.init_git(self.root)
        start = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        agents = pipeline_test.ScriptedAgents(
            [],
            modeler_action=lambda cwd: forge(cwd, 'toy', _SETUP_REVIEW, True))
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'HEAD moved while the modeler run .* ran, and no agent of this '
                'pipeline may commit or switch branches, so it stopped. See '
                f'what the run did, go back to main at {start[:12]}'):
            self._auto_setup(agents)
        self.assertEqual(agents.roles, ['modeler'])
        # A person who runs it again where HEAD is now gets a review all the
        # same: HEAD publishes the forged run, which backs nothing.
        rerun = pipeline_test.ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(rerun)
        self.assertEqual(rerun.roles, ['setup_reviewer'])
        self.assertNotEqual(outcome.entry['review']['run_id'], _FORGED)

    def test_a_reviewer_that_switches_branches_stops_it(self):
        fake_repo.init_git(self.root)

        def switch(cwd):
            fake_repo.git(cwd, 'switch', '-q', '-c', 'elsewhere')

        agents = pipeline_test.ScriptedAgents(['APPROVE'],
                                              reviewer_action=switch)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'HEAD moved while the setup_reviewer run'):
            self._auto_setup(agents)
        self.assertEqual(freeze.read_seals(self.root), {})


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SetupOnALimitTest(pipeline_test._SetupTestCase):  # pylint: disable=protected-access
    """auto-setup with --wait-on-limit, which runs it again in its session."""

    def _wait(self, executor, **options):
        return limit_wait.run(lambda session: self._auto_setup(
            executor, session=session, **options),
                              self.root,
                              limit_wait.DEFAULT_HOURS,
                              log=lambda line: None,
                              sleep=lambda seconds: None)

    def test_a_modeler_that_commits_and_claims_a_limit_ends_it(self):
        fake_repo.init_git(self.root)
        agents = pipeline_test.ScriptedAgents(
            [],
            modeler_action=lambda cwd: forge(cwd, 'toy', _SETUP_REVIEW, True))
        executor, calls = _failing(agents, code=3, limited=True)
        with self.assertRaisesRegex(pipeline.PipelineError, 'HEAD moved'):
            self._wait(executor)
        # No attempt runs after it, and nothing is sealed.
        self.assertEqual(calls, ['modeler'])
        self.assertEqual(freeze.read_seals(self.root), {})

    def test_the_record_of_runs_holds_every_attempt(self):
        fake_repo.init_git(self.root)
        agents = pipeline_test.ScriptedAgents(['APPROVE'])
        seen = []

        def executor(argv, cwd, env, stdin):
            seen.append(pathlib.PurePath(env['LOOPGT_RUN_DIR']).name)
            if env['LOOPGT_ROLE'] == 'setup_reviewer' and len(seen) == 2:
                (cwd / env['LOOPGT_RUN_DIR'] / 'agent.log').write_text(_LIMIT)
                return 3
            return agents(argv, cwd, env, stdin)

        outcome = self._wait(executor, deliver=delivery.COMMIT)
        self.assertTrue(outcome.sealed)
        committed = unit_runs.ids(
            unit_runs.parse(
                fake_repo.git(self.root, 'show', 'HEAD:domains/toy/runs.json')))
        # The Modeler run that wrote the pack, and the review that stopped
        # on the limit, from the attempt before it.
        self.assertEqual(len(seen), 3)
        self.assertTrue(set(seen) <= committed, (seen, committed))


class ChallengeForgedReviewTest(challenge_test._ChallengeTestCase):  # pylint: disable=protected-access
    """auto-challenge on a draft, after a Modeler that forged a review."""

    def _modeler(self, commit=False):

        def action(cwd):
            fake_repo.write_challenge(cwd)
            forge(cwd, challenge_test._UNIT, challenge_test._REVIEW, commit)  # pylint: disable=protected-access

        return action

    def test_a_forged_review_backs_no_seal(self):
        agents = challenge_test.ScriptedAgents([],
                                               modeler_action=self._modeler())
        executor, _ = _failing(agents)

        def misreadings_first(argv, cwd, env, stdin):
            # The misreading run lists them; the Modeler's run then fails.
            if not agents.roles:
                return agents(argv, cwd, env, stdin)
            return executor(argv, cwd, env, stdin)

        with self.assertRaisesRegex(pipeline.PipelineError, 'modeler run'):
            self._auto_challenge(misreadings_first)
        self.assertEqual(agents.roles, ['misreadings', 'modeler'])
        logged = []
        rerun = challenge_test.ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(rerun, log=logged.append)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(rerun.roles, ['setup_reviewer'])
        self.assertNotEqual(outcome.entry['review']['run_id'], _FORGED)
        self.assertIn(
            f'{challenge_test._UNIT}: review run {_FORGED} approves, but this '  # pylint: disable=protected-access
            'command did not start it: review again',
            logged)

    def test_a_modeler_that_commits_stops_it(self):
        fake_repo.init_git(self.root)
        agents = challenge_test.ScriptedAgents(
            [], modeler_action=self._modeler(commit=True))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'HEAD moved while the modeler run'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, ['misreadings', 'modeler'])
        self.assertEqual(
            seal.level(self.root, challenge_test._UNIT),  # pylint: disable=protected-access
            seal.DRAFT)

    def test_a_misreading_run_that_commits_stops_it(self):
        fake_repo.init_git(self.root)
        agents = challenge_test.ScriptedAgents(['APPROVE'])

        def executor(argv, cwd, env, stdin):
            found = agents(argv, cwd, env, stdin)
            if agents.roles == ['misreadings']:
                (cwd / 'notes.md').write_text('Mine.\n')
                fake_repo.git(cwd, 'add', 'notes.md')
                fake_repo.git(cwd, 'commit', '-q', '-m', 'Mine')
            return found

        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'HEAD moved while the setup_reviewer run'):
            self._auto_challenge(executor)
        self.assertEqual(agents.roles, ['misreadings'])


class OwnApprovalTest(pipeline_test._SetupTestCase):  # pylint: disable=protected-access
    """``setup.own_approval``: the last own review alone."""

    def test_a_later_review_of_the_command_replaces_an_approval(self):
        fake_repo.write_domain(self.root)
        session = pipeline.Session()
        session.add(fake_repo.review(self.root, 'toy'))
        context = pipeline.make_context(self.root,
                                        None,
                                        False,
                                        environ=fake_repo.ENVIRON,
                                        session=session)
        unit = seal.parse_unit('toy')
        self.assertEqual(setup.own_approval(context, unit), session.run_ids[0])
        session.add(fake_repo.review(self.root, 'toy', 'REVISE'))
        self.assertIsNone(setup.own_approval(context, unit))
        session.add(fake_repo.review(self.root, 'toy', 'APPROVE'))
        self.assertEqual(setup.own_approval(context, unit), session.run_ids[-1])


if __name__ == '__main__':
    unittest.main()
