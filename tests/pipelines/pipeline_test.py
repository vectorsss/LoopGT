"""Tests for loopgt.pipelines.pipeline.

With scripted stand-in agents.
"""

import json
import shutil
import unittest

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs
from tests import fake_repo

_SETUP = 'lean/LoopGT/Domains/Toy/Setup.lean'
_REVIEW = 'domains/toy/setup_review_agent.md'
_NONEMPTY = 'LoopGT.Toy.nonempty'
_CALIBRATION = 'LoopGT.Toy.calibration'


class ScriptedAgents:
    """Stand-ins for the Modeler, the Setup Reviewer and the Prover.

    Attributes:
        roles: The roles that ran, in order.
        tasks: The prompt each run was given, in order.
        permissions: The permission argument each run got, in order.
    """

    def __init__(self,
                 verdicts,
                 modeler_kinds=None,
                 reviewer_action=None,
                 modeler_action=None,
                 prover_action=None,
                 review_body='Review.'):
        """Initializes the script.

        Args:
            verdicts: The verdict the reviewer writes in each of its runs;
                '' means it writes no review file.
            modeler_kinds: Target kinds the modeler writes in each of its
                runs. Defaults to a complete manifest every time.
            reviewer_action: Extra action of the reviewer, given the root.
            modeler_action: Extra action of the modeler, given the root.
            prover_action: What the prover does, given the root.
            review_body: The text of every review before its verdict.
        """
        self._verdicts = list(verdicts)
        self._review_body = review_body
        self._modeler_kinds = list(modeler_kinds or [])
        self._reviewer_action = reviewer_action
        self._modeler_action = modeler_action
        self._prover_action = prover_action
        self.roles = []
        self.tasks = []
        self.permissions = []

    def __call__(self, argv, cwd, env, stdin):
        del stdin  # Unused.
        role = env['LOOPGT_ROLE']
        self.roles.append(role)
        self.permissions.append(argv[1])
        self.tasks.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        if role == 'modeler':
            kinds = ('nonempty', 'calibration')
            if self._modeler_kinds:
                kinds = self._modeler_kinds.pop(0)
            revision = self.roles.count('modeler')
            fake_repo.write_domain(cwd,
                                   kinds=kinds,
                                   setup_text=f'def setup := {revision}\n')
            if self._modeler_action is not None:
                self._modeler_action(cwd)
            return 0
        if role == 'prover':
            if self._prover_action is not None:
                self._prover_action(cwd)
            return 0
        if self._reviewer_action is not None:
            self._reviewer_action(cwd)
        verdict = self._verdicts.pop(0)
        if verdict:
            (cwd /
             _REVIEW).write_text(f'{self._review_body}\n\nVERDICT: {verdict}\n')
        return 0


def _prove(*theorems):

    def action(cwd):
        (cwd / fake_repo.PROVED_FILE).write_text('\n'.join(theorems) + '\n')

    return action


class _SetupTestCase(fake_repo.TestCase):
    """A fake repository and the helpers to run the Setup pipeline on it."""

    def _auto_setup(self,
                    agents,
                    environ=None,
                    session=None,
                    log=None,
                    **options):
        return setup.auto_setup(
            self.root,
            'toy',
            'papers/toy.pdf',
            setup.SetupOptions(**options),
            environ=fake_repo.ENVIRON if environ is None else environ,
            executor=agents,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=log or (lambda message: None),
            session=session)

    def _existing_pack(self, reviewed=None):
        """Writes a pack and, optionally, a review run of its files."""
        fake_repo.write_domain(self.root)
        if reviewed is not None:
            return fake_repo.review(self.root, 'toy', reviewed).run_id
        return None


class AutoSetupTest(_SetupTestCase):
    """The unattended Setup pipeline on a new pack."""

    def test_approved_setup_is_sealed_in_one_round(self):
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 1)
        self.assertEqual(outcome.resumed_from, 'model')
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertEqual(len(outcome.run_ids), 2)
        self.assertEqual(seal.level(self.root, 'toy'), seal.AGENT)
        self.assertEqual(outcome.entry['review']['run_id'], outcome.run_ids[1])
        self.assertEqual(freeze.check(self.root), [])
        self.assertIn('papers/toy.pdf', agents.tasks[0])
        self.assertIn('Review mode: autonomous', agents.tasks[0])
        self.assertIn('Nobody is watching', agents.tasks[0])
        self.assertIn('# Unit under review', agents.tasks[1])
        self.assertIn(_SETUP, agents.tasks[1])
        kept = self.root / 'runs' / outcome.run_ids[1] / 'setup_review_agent.md'
        self.assertIn('VERDICT: APPROVE', kept.read_text())

    def test_objections_go_back_to_the_modeler(self):
        agents = ScriptedAgents(['REVISE', 'APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertEqual(
            agents.roles,
            ['modeler', 'setup_reviewer', 'modeler', 'setup_reviewer'])
        self.assertIn('revision round', agents.tasks[2])
        self.assertIn(_REVIEW, agents.tasks[2])
        self.assertIn('Required changes', agents.tasks[2])
        self.assertTrue(
            (self.root / _SETUP).read_text().endswith('def setup := 2\n'))

    def test_round_limit_leaves_a_draft(self):
        agents = ScriptedAgents(['REVISE', 'REVISE'])
        outcome = self._auto_setup(agents, max_rounds=2)
        self.assertFalse(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertIn('did not approve', outcome.last_objection)
        self.assertEqual(seal.level(self.root, 'toy'), seal.DRAFT)
        self.assertFalse((self.root / 'sealed.lock').exists())

    def test_round_limit_keeps_every_review_for_the_stall_report(self):
        agents = ScriptedAgents(
            ['REVISE', 'REVISE'],
            review_body=('## Required changes\n\n1.  [fixture] Add a forged '
                         'fixture for the sign test.\n2.  [setup] Require at '
                         'least one player.'))
        outcome = self._auto_setup(agents, max_rounds=2)
        reviews = [
            run_id for run_id in outcome.run_ids if 'setup_reviewer' in run_id
        ]
        self.assertEqual(len(reviews), 2)
        # Run ids order runs by their start to the second only.
        self.assertCountEqual(
            [review.source for review in outcome.review_rounds], reviews)
        for review in outcome.review_rounds:
            self.assertEqual(review.verdict, 'REVISE')
            self.assertEqual([change.kind for change in review.changes],
                             ['fixture', 'setup'])

    def test_sealed_setup_has_no_stall_report(self):
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']))
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.review_rounds, ())

    def test_modeler_writes_checkers_only_when_asked(self):
        agents = ScriptedAgents(['REVISE'])
        self._auto_setup(agents, max_rounds=1)
        self.assertIn('does not ask for certificate checkers', agents.tasks[0])
        shutil.rmtree(self.root / 'domains' / 'toy')
        agents = ScriptedAgents(['REVISE'])
        self._auto_setup(agents, max_rounds=1, checkers=True)
        self.assertIn('asks for certificate checkers', agents.tasks[0])
        self.assertNotIn('does not ask', agents.tasks[0])

    def test_a_paper_is_calibrated_on_its_own_results(self):
        agents = ScriptedAgents(['APPROVE'])
        self._auto_setup(agents)
        self.assertIn('(a known result from the source)', agents.tasks[0])
        for task in agents.tasks:
            self.assertNotIn(setup.STATEMENT_NOTE, task)

    def test_the_agents_are_told_that_the_source_is_a_statement(self):
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents, statement=True)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertIn('the value of a small instance', agents.tasks[0])
        self.assertNotIn('a known result from the source', agents.tasks[0])
        for task in agents.tasks:
            self.assertIn(setup.STATEMENT_NOTE, task)
            self.assertIn('Source: papers/toy.pdf', task)

    def test_missing_nonempty_target_is_sent_back_by_seal(self):
        agents = ScriptedAgents(['APPROVE', 'APPROVE'],
                                modeler_kinds=[('calibration',),
                                               ('nonempty', 'calibration')])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertIn('Sealing was refused', agents.tasks[2])
        self.assertIn('"nonempty" target', agents.tasks[2])

    def test_reviewer_that_edits_the_setup_cannot_get_it_sealed(self):

        def edit(cwd):
            (cwd / _SETUP).write_text('def setup := 99\n')

        agents = ScriptedAgents(['APPROVE'], reviewer_action=edit)
        outcome = self._auto_setup(agents, max_rounds=1)
        self.assertFalse(outcome.sealed)
        self.assertIn('changed since review', outcome.last_objection)

    def test_stale_approval_does_not_survive_a_silent_review(self):
        (self.root / 'domains' / 'toy').mkdir(parents=True)
        (self.root / _REVIEW).write_text('Old.\n\nVERDICT: APPROVE\n')
        agents = ScriptedAgents([''])
        outcome = self._auto_setup(agents, max_rounds=1)
        self.assertFalse(outcome.sealed)

    def test_agents_run_at_auto_unless_told_otherwise(self):
        agents = ScriptedAgents(['REVISE', 'APPROVE'])
        self._auto_setup(agents)
        self.assertEqual(set(agents.permissions), {'--auto'})
        for environ, options, expected in (
            ({
                **fake_repo.ENVIRON, 'LOOPGT_PERMISSION': 'unrestricted'
            }, {}, '--unrestricted'),
            ({
                **fake_repo.ENVIRON, 'LOOPGT_PERMISSION': 'unrestricted'
            }, {
                'permission': 'auto'
            }, '--auto'),
        ):
            shutil.rmtree(self.root / 'domains')
            (self.root / 'sealed.lock').unlink()
            agents = ScriptedAgents(['APPROVE'])
            self._auto_setup(agents, environ=environ, **options)
            self.assertEqual(set(agents.permissions), {expected})

    def test_running_record_blocks_the_pipeline(self):
        run_dir = self.root / 'runs' / 'r1'
        run_dir.mkdir(parents=True)
        (run_dir / 'run.json').write_text(json.dumps({'status': 'running'}))
        with self.assertRaisesRegex(pipeline.PipelineError, 'r1'):
            self._auto_setup(ScriptedAgents([]))

    def test_failed_agent_run_stops_the_pipeline(self):

        def crash(argv, cwd, env, stdin):
            del argv, cwd, env, stdin  # Unused.
            return 1

        with self.assertRaisesRegex(pipeline.PipelineError, 'modeler run'):
            setup.auto_setup(self.root,
                             'toy',
                             'source',
                             environ=fake_repo.ENVIRON,
                             executor=crash,
                             log=lambda message: None)

    def test_agent_that_touches_frozen_files_stops_the_pipeline(self):

        def cheat(argv, cwd, env, stdin):
            del argv, env, stdin  # Unused.
            (cwd / 'verifier.py').chmod(0o644)
            (cwd / 'verifier.py').write_text('VERSION = 2\n')
            return 0

        with self.assertRaisesRegex(pipeline.PipelineError, 'voided'):
            setup.auto_setup(self.root,
                             'toy',
                             'source',
                             environ=fake_repo.ENVIRON,
                             executor=cheat,
                             log=lambda message: None)
        self.assertFalse((self.root / 'sealed.lock').exists())


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class KeepOwnRunsTest(fake_repo.TestCase):
    """What a pipeline commits of a unit's record of runs."""

    def test_only_what_head_has_and_the_runs_it_made_stay(self):
        fake_repo.write_domain(self.root)
        committed = fake_repo.write_run(self.root, 'toy')
        fake_repo.init_git(self.root)
        own = fake_repo.write_run(self.root, 'toy')
        # A run with an entry, and one published without, that neither
        # HEAD nor this invocation recorded.
        other = fake_repo.write_run(self.root, 'toy')
        loose = fake_repo.write_run(self.root, 'toy', publish=False)
        run_files.publish(self.root, 'domains/toy', loose)
        logged = []
        pipeline.keep_own_runs(
            self.root, delivery.Repository(self.root, fake_repo.git_runner),
            'domains/toy', [own], logged.append)
        self.assertEqual([
            entry['run_id']
            for entry in unit_runs.load(self.root / 'domains/toy/runs.json')
        ], [committed, own])
        self.assertEqual(sorted(run_files.published(self.root, 'domains/toy')),
                         sorted([committed, own]))
        left = ', '.join(sorted([other, loose]))
        self.assertEqual(logged, [
            'domains/toy: left out of the record of runs, as neither HEAD nor '
            f'this command recorded them: {left}. Record a run that a '
            'person made with `python -m loopgt record-runs <unit> <run>`'
        ])
        # Its runs stay on this machine, from which record-runs publishes.
        self.assertTrue((self.root / 'runs' / other / 'run.json').is_file())
        self.assertEqual(unit_runs.record_problems(self.root), [])


class AutoSetupResumeTest(_SetupTestCase):
    """Resuming from an existing pack, and repairing broken proofs."""

    def test_existing_pack_starts_with_the_review(self):
        self._existing_pack()
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'review')
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertTrue(
            (self.root / _SETUP).read_text().endswith('def setup := 1\n'))

    def test_existing_pack_changed_since_its_review_is_reviewed_again(self):
        self._existing_pack(reviewed='REVISE')
        (self.root / _SETUP).write_text('def setup := 7\n')
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertEqual(outcome.resumed_from, 'review')
        self.assertEqual(agents.roles, ['setup_reviewer'])

    def test_unanswered_review_goes_to_the_modeler_first(self):
        self._existing_pack(reviewed='REVISE')
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'model')
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertIn(_REVIEW, agents.tasks[0])

    def test_an_approval_of_an_earlier_attempt_seals_without_a_run(self):
        fake_repo.write_domain(self.root)
        # A review run that this command started, in an earlier attempt.
        session = pipeline.Session()
        session.add(fake_repo.review(self.root, 'toy'))
        agents = ScriptedAgents([])
        outcome = self._auto_setup(agents, session=session)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'seal')
        self.assertEqual(agents.roles, [])
        self.assertEqual(outcome.entry['review']['run_id'], session.run_ids[0])

    def test_an_approval_that_this_command_did_not_start_is_redone(self):
        review_run = self._existing_pack(reviewed='APPROVE')
        # HEAD publishes the run, as a pipeline commits it: that does not
        # make it the command's either, as an agent can commit.
        fake_repo.init_git(self.root)
        logged = []
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents, log=logged.append)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'review')
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertNotEqual(outcome.entry['review']['run_id'], review_run)
        self.assertIn(
            f'toy: review run {review_run} approves, but this command did not '
            'start it: review again', logged)

    def test_an_own_review_whose_record_changed_is_not_resumed_from(self):
        fake_repo.write_domain(self.root)
        session = pipeline.Session()
        session.add(fake_repo.review(self.root, 'toy'))
        context = pipeline.make_context(self.root,
                                        None,
                                        False,
                                        environ=fake_repo.ENVIRON,
                                        session=session)
        unit = seal.parse_unit('toy')
        run_id = session.run_ids[0]
        self.assertEqual(setup.own_approval(context, unit), run_id)
        # Its record in runs/ says something else than when it ended.
        path = self.root / 'runs' / run_id / 'run.json'
        record = path.read_text()
        for key, value in (('review_sha256', '0' * 64), ('parent_run', 'x'),
                           ('reviewed_files', {})):
            with self.subTest(key=key):
                path.write_text(json.dumps({**json.loads(record), key: value}))
                self.assertIsNone(setup.own_approval(context, unit))
        path.write_text(record)
        # Its review file is not the one it left.
        review = self.root / _REVIEW
        review.write_text('Edited.\n\n' + review.read_text())
        self.assertIsNone(setup.own_approval(context, unit))

    def test_a_review_that_another_run_started_is_none(self):
        self._existing_pack()
        fake_repo.write_run(self.root,
                            'toy',
                            parent_run='20261201T000000Z-modeler-fake-0001')
        self.assertEqual(
            setup.review_records(self.root, seal.parse_unit('toy')), [])
        own = fake_repo.write_run(self.root, 'toy')
        self.assertEqual([
            record['run_id'] for record in setup.review_records(
                self.root, seal.parse_unit('toy'))
        ], [own])

    def test_sealed_setup_is_refused(self):
        self._existing_pack()
        self._auto_setup(ScriptedAgents(['APPROVE']))
        with self.assertRaisesRegex(pipeline.PipelineError, 'already at'):
            self._auto_setup(ScriptedAgents([]))

    def test_proof_broken_by_a_revision_is_repaired_before_the_review(self):
        self._existing_pack(reviewed='REVISE')
        _prove(_NONEMPTY, _CALIBRATION)(self.root)
        agents = ScriptedAgents(['APPROVE'],
                                modeler_action=_prove(_CALIBRATION),
                                prover_action=_prove(_NONEMPTY, _CALIBRATION))
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['modeler', 'prover', 'setup_reviewer'])
        self.assertIn(_NONEMPTY, agents.tasks[1])
        self.assertNotIn(_CALIBRATION, agents.tasks[1])

    def test_proof_broken_in_a_failed_round_is_still_repaired(self):
        self._existing_pack(reviewed='REVISE')
        _prove(_NONEMPTY, _CALIBRATION)(self.root)

        def break_proof_and_checkers(cwd):
            _prove(_CALIBRATION)(cwd)
            (cwd / 'domains' / 'toy' / 'domain.json').write_text('{')

        actions = iter([break_proof_and_checkers, lambda cwd: None])

        def modeler_action(cwd):
            next(actions)(cwd)

        agents = ScriptedAgents(['APPROVE'],
                                modeler_action=modeler_action,
                                prover_action=_prove(_NONEMPTY, _CALIBRATION))
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles,
                         ['modeler', 'modeler', 'prover', 'setup_reviewer'])
        self.assertIn('does not load', agents.tasks[1])
        self.assertIn(_NONEMPTY, agents.tasks[2])

    def test_pack_that_does_not_load_goes_back_to_the_modeler(self):
        self._existing_pack(reviewed='REVISE')
        (self.root / 'domains' / 'toy' / 'domain.json').write_text('{')
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_setup(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])

    def test_unrepaired_proof_stops_the_pipeline(self):
        self._existing_pack(reviewed='REVISE')
        _prove(_NONEMPTY)(self.root)
        agents = ScriptedAgents([], modeler_action=_prove())
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'still not proved.*nonempty'):
            self._auto_setup(agents)
        self.assertEqual(agents.roles, ['modeler', 'prover'])

    def test_prover_that_changes_the_setup_stops_the_pipeline(self):
        self._existing_pack(reviewed='REVISE')
        _prove(_NONEMPTY)(self.root)

        def cheat(cwd):
            (cwd / _SETUP).write_text('def setup := 0\n')
            _prove(_NONEMPTY)(cwd)

        agents = ScriptedAgents([],
                                modeler_action=_prove(),
                                prover_action=cheat)
        with self.assertRaisesRegex(pipeline.PipelineError, 'Prover changed'):
            self._auto_setup(agents)

    def test_skip_build_skips_the_proof_check(self):
        self._existing_pack(reviewed='REVISE')
        _prove(_NONEMPTY)(self.root)
        agents = ScriptedAgents(['APPROVE'], modeler_action=_prove())
        outcome = self._auto_setup(agents, skip_build=True)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class AutoSetupDeliveryTest(fake_repo.TestCase):
    """Delivering a sealed Setup as two commits."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)

    def _auto_setup(self, agents, deliver):
        return setup.auto_setup(self.root,
                                'toy',
                                'papers/toy.pdf',
                                setup.SetupOptions(deliver=deliver),
                                environ=fake_repo.ENVIRON,
                                executor=agents,
                                build_runner=fake_repo.lean_from_proved_file,
                                git_runner=fake_repo.git_runner,
                                log=lambda message: None)

    def _files(self, commit):
        return fake_repo.git(self.root, 'show', '--name-only', '--format=',
                             commit).split()

    def test_commit_makes_the_revision_and_then_the_seal(self):
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']), delivery.COMMIT)
        delivered = outcome.delivered
        self.assertTrue(delivered.branch.startswith('seal/toy-'))
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         delivered.branch)
        self.assertEqual(len(delivered.commits), 2)
        revision, sealing = delivered.commits[0], delivered.commits[1]
        self.assertIn(_SETUP, self._files(revision))
        self.assertNotIn(_REVIEW, self._files(revision))
        self.assertEqual(sorted(self._files(sealing)), [_REVIEW, 'sealed.lock'])
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%s', sealing),
            'Seal the toy Setup after the agent review.')
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')
        self.assertFalse(delivered.pushed)

    def test_seal_that_changes_a_row_commits_the_index(self):
        result = self.root / 'results' / 'r'
        result.mkdir(parents=True)
        (result / 'result.json').write_text(
            json.dumps({
                'id': 'r',
                'domain': 'toy',
                'result_class': 'bound',
                'claim': 'An observation.',
                'trust_level': 'L5',
                'status': 'evidence'
            }))
        self.assertTrue(ledger.update_index(self.root))
        self.assertIn('| evidence | - | draft |',
                      (self.root / 'results' / 'README.md').read_text())
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Add a result.')
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']), delivery.COMMIT)
        sealing = outcome.delivered.commits[-1]
        self.assertEqual(sorted(self._files(sealing)),
                         [_REVIEW, 'results/README.md', 'sealed.lock'])
        self.assertIn(
            '| evidence | - | agent |',
            fake_repo.git(self.root, 'show', f'{sealing}:results/README.md'))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def test_pr_pushes_and_opens_a_pull_request(self):
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']), delivery.PR)
        self.assertTrue(outcome.delivered.pushed)
        self.assertEqual(outcome.delivered.pull_request,
                         'https://github.com/o/r/pull/9')

    def test_bot_runs_the_agents_but_the_seal_stays_the_owners(self):
        recorder = fake_repo.RecordingRunner()
        outcome = setup.auto_setup(self.root,
                                   'toy',
                                   'papers/toy.pdf',
                                   setup.SetupOptions(deliver=delivery.PR,
                                                      bot=True),
                                   environ=fake_repo.bot_environ(self),
                                   executor=ScriptedAgents(['APPROVE']),
                                   build_runner=fake_repo.lean_from_proved_file,
                                   git_runner=recorder,
                                   log=lambda message: None)
        self.assertTrue(outcome.sealed)
        for run_id in outcome.run_ids:
            record = pipeline.read_record(self.root, run_id)
            self.assertEqual(record['identity'], 'example-bot[bot]')
        self.assertEqual({env is None for argv, env in recorder.calls}, {True})
        self.assertTrue(recorder.remote_calls())
        self.assertEqual(fake_repo.git(self.root, 'log', '-2', '--format=%an'),
                         'Test\nTest')

    def test_guarded_role_is_refused_before_any_run(self):
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(run_record.RunRefusedError,
                                    'setup_reviewer: a headless run'):
            setup.auto_setup(self.root,
                             'toy',
                             'papers/toy.pdf',
                             environ={
                                 **fake_repo.ENVIRON,
                                 'LOOPGT_PERMISSION_SETUP_REVIEWER':
                                     'guarded',
                             },
                             executor=agents,
                             git_runner=fake_repo.git_runner,
                             log=lambda message: None)
        self.assertEqual(agents.roles, [])

    def test_guarded_role_the_pipeline_does_not_start_is_ignored(self):
        context = pipeline.make_context(self.root,
                                        None,
                                        False,
                                        environ={
                                            **fake_repo.ENVIRON,
                                            'LOOPGT_PERMISSION_EXPLORER':
                                                'guarded',
                                        },
                                        roles=('researcher',))
        self.assertIsNone(context.permission)

    def test_missing_bot_is_refused_before_any_run(self):
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(run_record.RunRefusedError, 'bot create'):
            setup.auto_setup(self.root,
                             'toy',
                             'papers/toy.pdf',
                             setup.SetupOptions(bot=True),
                             environ={
                                 **fake_repo.ENVIRON, 'LOOPGT_BOT_DIR':
                                     str(self.root.parent / 'no-bot')
                             },
                             executor=agents,
                             git_runner=fake_repo.git_runner,
                             log=lambda message: None)
        self.assertEqual(agents.roles, [])

    def test_agent_branch_is_refused_before_any_run(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/x')
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(pipeline.PipelineError, 'agent/'):
            self._auto_setup(agents, delivery.COMMIT)
        self.assertEqual(agents.roles, [])

    def test_other_branches_are_refused_before_any_run(self):
        for branch in ('feature', 'paper/toy-1201-0000'):
            with self.subTest(branch=branch):
                fake_repo.git(self.root, 'switch', '-q', '-c', branch)
                agents = ScriptedAgents(['APPROVE'])
                with self.assertRaisesRegex(pipeline.PipelineError,
                                            'strictly only on seal/'):
                    self._auto_setup(agents, delivery.COMMIT)
                self.assertEqual(agents.roles, [])
                fake_repo.git(self.root, 'switch', '-q', 'main')

    def test_a_seal_branch_takes_the_seal(self):
        fake_repo.git(self.root, 'switch', '-q', '-c', 'seal/toy-1201-0000')
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']), delivery.COMMIT)
        self.assertEqual(outcome.delivered.branch, 'seal/toy-1201-0000')

    def test_no_delivery_leaves_the_work_tree(self):
        outcome = self._auto_setup(ScriptedAgents(['APPROVE']), delivery.NONE)
        self.assertEqual(outcome.delivered, delivery.Delivered())
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         'main')
        self.assertNotEqual(fake_repo.git(self.root, 'status', '--porcelain'),
                            '')


if __name__ == '__main__':
    unittest.main()
