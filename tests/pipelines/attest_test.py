"""Tests of ``auto-challenge`` on a sealed challenge: its calibration, with
no change to its seal (``loopgt.pipelines.attest``)."""

import dataclasses
import json
import shutil
import unittest
from unittest import mock

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.pipelines import attest
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.pipelines import stall
from loopgt.records import unit_runs
from tests import fake_repo
from tests.pipelines import challenge_test

UNIT = 'toy@worst_ratio'
JSON = 'domains/toy/challenges/worst_ratio.json'
LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
REVIEW = 'domains/toy/challenges/worst_ratio_review_agent.md'
TARGETS = 'domains/toy/challenges/worst_ratio/calibration.json'
CALIBRATION = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean'
PROOF = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/Proof.lean'
REFUTED = ('lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/'
           'Refuted.lean')
CALIBRATION_REVIEW = ('domains/toy/challenges/worst_ratio/'
                      'calibration_review_agent.md')
SPACE = fake_repo.calibration_namespace()
_MISREADING = '1.  A bound that every instance attains.'


def targets(*extra: dict) -> list[dict]:
    """The calibration of the challenge that ``write_sealed`` writes, with
    more targets."""
    return [*fake_repo.calibration_record(), *extra]


def known(name: str, statement: str | None = None) -> dict:
    """A ``known`` target, named ``name``; its statement's name is
    ``Stmt_<name>`` unless given."""
    return {
        'theorem': f'{SPACE}.{name}',
        'statement': f'{SPACE}.{statement or f"Stmt_{name}"}',
        'kind': 'known',
        'source': fake_repo.BASELINE
    }


def write_calibration(root, found: list[dict], body: str = 'True') -> None:
    """Writes a calibration: its targets, their statements, each ``body``,
    and their proofs."""
    fake_repo.write_targets(root, found)
    fake_repo.write_calibration(root, found)
    statements = root / CALIBRATION
    statements.write_text(''.join(
        f'def {target["statement"]} : Prop := {body}\n' for target in found))


def review(verdict: str, *changes: str) -> str:
    """A review of a calibration with these required changes."""
    listed = ''.join(f'{number}.  {change}\n    Done when: it is done.\n'
                     for number, change in enumerate(changes, 1))
    return (f'Review.\n\n## Required changes\n\n{listed or "none"}\n\n'
            f'## Suggestions\n\nnone\n\nVERDICT: {verdict}\n')


def write_sealed(root) -> dict:
    """Writes a sealed Setup, an open question and its challenge, sealed
    with no calibration, as a seal with the build skipped leaves it.

    Returns:
        The challenge's seal.
    """
    fake_repo.write_domain(root)
    seal.seal(root,
              'toy',
              fake_repo.review(root, 'toy').run_id,
              runner=fake_repo.lean_ok)
    fake_repo.write_question(root)
    (root / 'domains/toy/frontier.md').write_text(challenge_test.FRONTIER)
    fake_repo.write_challenge(
        root, record=fake_repo.challenge_record(calibrated=False))
    with fake_repo.at(fake_repo.SEALED_AT):
        return seal.seal(root,
                         UNIT,
                         fake_repo.review(root, UNIT).run_id,
                         skip_build=True,
                         runner=fake_repo.lean_ok)


class Agents:
    """Plays the Modeler, the Prover and the Setup Reviewer of a sealed
    challenge's calibration, and the run that lists the misreadings.

    Attributes:
        roles: The roles that ran, in order; ``misreadings`` for the run
            that lists them.
        tasks: The task of each run, in order.
        seen: For the run that lists the misreadings: whether the
            challenge's files, its seal and its review were in its tree.
    """

    def __init__(self, modelers=(), provers=(), reviews=('APPROVE',)):
        """Initializes the script.

        Args:
            modelers: What each Modeler's run does, given its tree and its
                run directory; by default it writes the calibration of
                ``targets``.
            provers: What each Prover's run does, likewise; by default
                nothing.
            reviews: The review that each Setup Reviewer's run writes: a
                verdict, or a whole review (``review``).
        """
        self._modelers = list(modelers)
        self._provers = list(provers)
        self._reviews = list(reviews)
        self.roles = []
        self.tasks = []
        self.seen = None

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        role = env['LOOPGT_ROLE']
        run_dir = cwd / env['LOOPGT_RUN_DIR']
        task = (run_dir / 'prompt.md').read_text()
        if role == 'setup_reviewer' and 'Misreadings of the challenge' in task:
            role = 'misreadings'
            (run_dir / 'misreadings.md').write_text(_MISREADING + '\n')
            lock = json.loads((cwd / freeze.SEAL_NAME).read_text())
            self.seen = {
                'files': [(cwd / name).exists() for name in (JSON, LEAN)],
                'review': (cwd / REVIEW).exists(),
                'sealed': UNIT in lock['units'],
                'tree': cwd,
            }
        self.roles.append(role)
        self.tasks.append(task)
        if role == 'modeler':
            action = (self._modelers.pop(0) if self._modelers else
                      lambda tree, _: write_calibration(tree, targets()))
            action(cwd, run_dir)
        elif role == 'prover' and self._provers:
            self._provers.pop(0)(cwd, run_dir)
        elif role == 'setup_reviewer':
            text = self._reviews.pop(0)
            if '\n' not in text:
                text = review(text)
            path = cwd / CALIBRATION_REVIEW
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return 0


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class AttestTestCase(fake_repo.TestCase):
    """A challenge sealed with no calibration, committed on main."""

    def setUp(self):
        super().setUp()
        self.entry = write_sealed(self.root)
        fake_repo.init_git(self.root)
        self.founding = (self.root / REVIEW).read_bytes()

    def run_pipeline(self, agents, **options) -> challenge.ChallengeOutcome:
        """Runs auto-challenge on the sealed challenge."""
        return challenge.auto_challenge(
            self.root,
            'toy',
            'worst_ratio',
            challenge.ChallengeOptions(**options),
            environ=fake_repo.ENVIRON,
            executor=agents,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)

    def stopped(self, agents, message: str, **options) -> attest.NeedsPerson:
        """Runs the pipeline, which must stop for a person, and checks that
        nothing was recorded and the seal is as it was."""
        with self.assertRaisesRegex(attest.NeedsPerson, message) as caught:
            self.run_pipeline(agents, **options)
        self.assertEqual(freeze.read_lock(self.root).attestations, {})
        self.assert_seal_kept()
        return caught.exception

    def assert_seal_kept(self) -> None:
        """Expects the challenge's seal, files and review as they were."""
        self.assertEqual(freeze.read_seals(self.root)[UNIT], self.entry)
        self.assertEqual(seal.level(self.root, UNIT), seal.AGENT)
        self.assertEqual((self.root / REVIEW).read_bytes(), self.founding)

    def proved(self, *theorems: str) -> None:
        """Has the stand-in for Lean prove these theorems."""
        (self.root / fake_repo.PROVED_FILE).write_text(''.join(
            f'{theorem}\n' for theorem in theorems))


class AttestTest(AttestTestCase):
    """The calibration of a sealed challenge, recorded beside its seal."""

    def test_a_sealed_challenge_gets_its_calibration_and_keeps_its_seal(self):
        agents = Agents()
        outcome = self.run_pipeline(agents, deliver=delivery.COMMIT)
        self.assertEqual((outcome.mode, outcome.sealed, outcome.rounds),
                         ('attest', False, 1))
        # Lean proves the calibration as written, so no Prover runs.
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'setup_reviewer'])
        lock = freeze.read_lock(self.root)
        record = lock.attestations[outcome.attested]
        self.assertEqual((record['origin'], record['unit'], record['content']),
                         (attestations.ATTEST, UNIT, self.entry['files']))
        self.assertEqual(record['review']['file'], CALIBRATION_REVIEW)
        self.assertEqual(record['review']['run_id'], outcome.run_ids[2])
        self.assert_seal_kept()
        self.assertIsNone(seal.uncalibrated(self.root, UNIT))
        self.assertEqual(freeze.check(self.root), [])
        # The review was of the calibration, and said so.
        run = pipeline.read_record(self.root, outcome.run_ids[2])
        self.assertEqual((run['review_kind'], run['reviewed_unit']),
                         ('calibration', UNIT))
        self.assertIn('The calibration of a sealed challenge', agents.tasks[2])
        self.assertIn(_MISREADING, agents.tasks[2])
        self.assertIn('The challenge is sealed', agents.tasks[1])
        self.assertIn(f'not {JSON} and not {LEAN}', agents.tasks[1])
        # The targets were registered after the Modeler's run.
        registration = json.loads((self.root / 'runs' / outcome.run_ids[1] /
                                   attest.TARGETS_RECORD).read_text())
        self.assertEqual(sorted(registration['targets']),
                         sorted(target['theorem'] for target in targets()))
        # Two commits: the calibration and its runs, then the record.
        self.assertEqual(len(outcome.delivered.commits), 2)
        calibration, record_commit = outcome.delivered.commits[:2]
        files = self.files(calibration)
        self.assertEqual(
            [name for name in files if not name.startswith('domains/toy/runs')],
            sorted([TARGETS, CALIBRATION, PROOF]))
        self.assertIn('domains/toy/runs.json', files)
        self.assertEqual(self.files(record_commit),
                         [CALIBRATION_REVIEW, freeze.SEAL_NAME])
        self.assertEqual(
            fake_repo.git(self.root, 'log', '-1', '--format=%s', record_commit),
            'Attest the calibration of worst_ratio')
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def files(self, commit: str) -> list[str]:
        """The files that a commit changes, sorted."""
        return sorted(
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          commit).split())

    def test_its_misreadings_are_listed_without_it_and_its_seal(self):
        agents = Agents()
        self.run_pipeline(agents)
        self.assertNotEqual(agents.seen['tree'], self.root)
        self.assertEqual((agents.seen['files'], agents.seen['review'],
                          agents.seen['sealed']),
                         ([False, False], False, False))
        self.assertEqual(
            challenge.last_misreadings(self.root, seal.parse_unit(UNIT)),
            _MISREADING)

    def test_a_calibration_change_goes_back_to_the_modeler(self):
        agents = Agents(reviews=[
            review('REVISE', '[calibration] Add a known target for the '
                   'instance 2.',
                   '[wording] Cite the source of the floor with its '
                   'page.'), 'APPROVE'
        ])
        outcome = self.run_pipeline(agents)
        self.assertTrue(outcome.attested)
        self.assertEqual(agents.roles, [
            'misreadings', 'modeler', 'setup_reviewer', 'modeler',
            'setup_reviewer'
        ])
        self.assertIn(CALIBRATION_REVIEW, agents.tasks[3])
        self.assertIn('each a change of the calibration alone', agents.tasks[3])
        # The review of the content was never touched.
        self.assert_seal_kept()

    def test_a_target_may_be_added_and_replaced_once(self):
        smaller = known('knownSmall')

        def replace(tree, run_dir):
            del run_dir  # Unused.
            write_calibration(tree, targets(smaller), body='1 = 1')

        agents = Agents(modelers=[
            lambda tree, _: write_calibration(tree, targets()), replace
        ],
                        reviews=[
                            review('REVISE',
                                   '[calibration] Add a known target.'),
                            'APPROVE'
                        ])
        outcome = self.run_pipeline(agents)
        self.assertTrue(outcome.attested)
        # The reviewer saw each changed target beside its registered one.
        self.assertIn('registered version first', agents.tasks[4])
        self.assertIn(
            'def LoopGT.Toy.Challenges.WorstRatio.Calibration.Stmt_'
            'lowerMonotone : Prop := 1 = 1', agents.tasks[4])

    def test_a_calibration_that_imports_a_helper_goes_back(self):

        def helper(tree, run_dir):
            del run_dir  # Unused.
            write_calibration(tree, targets())
            statements = tree / CALIBRATION
            statements.write_text(
                'module\n\npublic import LoopGT.Domains.Toy.Challenges.'
                'WorstRatio.Calibration.Helpers\n\n' + statements.read_text())

        agents = Agents(modelers=[helper])
        outcome = self.run_pipeline(agents)
        self.assertTrue(outcome.attested)
        self.assertEqual(
            agents.roles,
            ['misreadings', 'modeler', 'modeler', 'setup_reviewer'])
        self.assertIn('which is a calibration\'s', agents.tasks[2])

    def test_it_resumes_from_an_approving_review_of_the_calibration(self):
        write_calibration(self.root, targets())
        run_id = fake_repo.review(
            self.root, UNIT, review_kind=attestations.CALIBRATION_REVIEW).run_id
        # HEAD publishes the run: a pipeline or a person committed it.
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Review.')
        agents = Agents(reviews=[])
        outcome = self.run_pipeline(agents)
        self.assertEqual((outcome.resumed_from, agents.roles), ('seal', []))
        record = freeze.read_lock(self.root).attestations[outcome.attested]
        self.assertEqual(record['review']['run_id'], run_id)

    def test_a_review_that_head_does_not_publish_is_not_resumed_from(self):
        write_calibration(self.root, targets())
        run_id = fake_repo.review(
            self.root, UNIT, review_kind=attestations.CALIBRATION_REVIEW).run_id
        agents = Agents()
        outcome = self.run_pipeline(agents)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['misreadings', 'setup_reviewer'])
        record = freeze.read_lock(self.root).attestations[outcome.attested]
        self.assertEqual(record['review']['run_id'], outcome.run_ids[-1])
        self.assertNotEqual(record['review']['run_id'], run_id)

    def test_a_review_changed_after_its_run_is_not_resumed_from(self):
        write_calibration(self.root, targets())
        fake_repo.review(self.root,
                         UNIT,
                         review_kind=attestations.CALIBRATION_REVIEW)
        path = self.root / CALIBRATION_REVIEW
        path.write_text('Edited.\n\n' + path.read_text())
        agents = Agents()
        outcome = self.run_pipeline(agents)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['misreadings', 'setup_reviewer'])
        self.assertTrue(outcome.attested)

    def test_a_run_that_a_record_rests_on_is_not_resumed_from(self):
        write_calibration(self.root, targets())
        fake_repo.review(self.root,
                         UNIT,
                         review_kind=attestations.CALIBRATION_REVIEW)
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Review.')
        with fake_repo.at('2026-12-03T00:00:00+00:00'):
            first = self.run_pipeline(Agents(reviews=[])).attested
        seal.revoke(self.root, first, 'A floor of another instance.')
        self.assertIsNotNone(seal.uncalibrated(self.root, UNIT))
        agents = Agents()
        outcome = self.run_pipeline(agents)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['misreadings', 'setup_reviewer'])
        self.assertNotEqual(outcome.attested, first)
        self.assertIsNone(seal.uncalibrated(self.root, UNIT))

    def test_a_round_limit_leaves_the_calibration_with_its_reviews(self):
        agents = Agents(reviews=[
            review('REVISE', '[calibration] Add a known target.'),
            review('REVISE', '[calibration] Add a known target.')
        ])
        outcome = self.run_pipeline(agents, max_rounds=2)
        self.assertIsNone(outcome.attested)
        self.assertEqual(len(outcome.review_rounds), 2)
        self.assertEqual(
            [change.kind for change in outcome.review_rounds[0].changes],
            [stall.CALIBRATION])
        self.assert_seal_kept()

    def test_a_build_that_is_skipped_is_refused(self):
        agents = Agents()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'run without --skip-build'):
            self.run_pipeline(agents, skip_build=True)
        self.assertEqual(agents.roles, [])

    def test_a_calibrated_challenge_is_refused(self):
        self.run_pipeline(Agents())
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'already at review level "agent", and it is calibrated'):
            self.run_pipeline(Agents())

    def test_a_calibration_that_does_not_count_is_revoked_first(self):
        self.run_pipeline(Agents())
        # The published record of its review run is gone, so the record is
        # in force but not valid: no check reads a run of runs/.
        [record] = freeze.read_lock(self.root).attestations.values()
        published = (self.root / 'domains/toy/runs' /
                     record['review']['run_id'])
        for file in published.iterdir():
            file.unlink()
        published.rmdir()
        words = ('in force but does not count.*cannot be read.*publishes '
                 'it.*record-runs toy.*revokes it')
        with self.assertRaisesRegex(pipeline.PipelineError, words):
            self.run_pipeline(Agents())

    def test_a_calibration_whose_review_changed_stops_every_run(self):
        self.run_pipeline(Agents())
        [key] = freeze.read_lock(self.root).attestations
        # Its review is not the one it records: the record is out of force,
        # and freeze check, which every run passes first, names it.
        path = self.root / CALIBRATION_REVIEW
        path.write_text(path.read_text() + '\nMore.\n')
        changed = f'{CALIBRATION_REVIEW}: MODIFIED (attested by {key})'
        self.assertEqual(freeze.check(self.root), [changed])
        agents = Agents()
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    f'MODIFIED \\(attested by {key}\\)'):
            self.run_pipeline(agents)
        self.assertEqual(agents.roles, [])


class TrustTest(AttestTestCase):
    """What an agent writes in runs/ backs no record, and a pipeline commits
    the runs that it made alone."""

    def test_a_review_that_another_run_started_backs_nothing(self):
        fake_repo.report_as_claude_code(self.root)
        fake_repo.git(self.root, 'commit', '-q', '-am', 'Report.')
        nested = {}

        def modeler(tree, run_dir):
            write_calibration(tree, targets())

            def approve(argv, cwd, env, stdin):
                del argv, env, stdin  # Unused.
                path = cwd / CALIBRATION_REVIEW
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('Fine.\n\nVERDICT: APPROVE\n')
                return 0

            # The Modeler starts a review of its own calibration.
            nested['run'] = runner.run(
                tree,
                'setup_reviewer',
                dataclasses.replace(fake_repo.BACKEND, version=('--version',)),
                backends.Settings(),
                run_record.RunOptions(
                    task='Approve this calibration.',
                    review_unit=UNIT,
                    review_kind=attestations.CALIBRATION_REVIEW),
                executor=fake_repo.reporting(approve),
                environ={
                    'LOOPGT_RUN_DIR': str(run_dir.relative_to(tree))
                },
                version_probe=lambda argv, cwd, env: '2.1.332').run_id
            (run_dir / attest.UNDISTINGUISHED_NAME).write_text('Perhaps.\n')

        with self.assertRaisesRegex(attest.NeedsPerson, 'cannot tell apart'):
            self.run_pipeline(Agents(modelers=[modeler]))
        record = pipeline.read_record(self.root, nested['run'])
        self.assertTrue(record['parent_run'])
        self.assertEqual(
            setup.review_records(self.root, seal.parse_unit(UNIT),
                                 'calibration'), [])
        agents = Agents()
        outcome = self.run_pipeline(agents)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertIn('setup_reviewer', agents.roles)
        found = freeze.read_lock(self.root).attestations[outcome.attested]
        self.assertEqual(found['review']['run_id'], outcome.run_ids[-1])

    def test_a_review_that_an_agent_wrote_is_neither_used_nor_committed(self):
        forged = '20261206T235959Z-setup_reviewer-claude-code-beef'

        def modeler(tree, run_dir):
            write_calibration(tree, targets())
            path = tree / CALIBRATION_REVIEW
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('Fine.\n\nVERDICT: APPROVE\n')
            files, found = seal.review_scope(tree, seal.parse_unit(UNIT),
                                             'calibration')
            folder = tree / 'runs' / forged
            folder.mkdir(parents=True)
            (folder / 'run.json').write_text(
                json.dumps({
                    'run_id': forged,
                    'status': 'completed',
                    'role': 'setup_reviewer',
                    'backend': 'claude-code',
                    'reviewed_unit': UNIT,
                    'review_kind': 'calibration',
                    'reviewed_files': files,
                    'reviewed_imports': found,
                    'review_sha256': freeze.digest(path)
                }))
            unit_runs.record_runs(tree, 'domains/toy', [(forged, None)])
            (run_dir / attest.UNDISTINGUISHED_NAME).write_text('Perhaps.\n')

        with self.assertRaisesRegex(attest.NeedsPerson, 'cannot tell apart'):
            self.run_pipeline(Agents(modelers=[modeler]))
        logged = []
        agents = Agents()
        outcome = challenge.auto_challenge(
            self.root,
            'toy',
            'worst_ratio',
            challenge.ChallengeOptions(deliver=delivery.COMMIT),
            environ=fake_repo.ENVIRON,
            executor=agents,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=logged.append)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertIn('setup_reviewer', agents.roles)
        record = freeze.read_lock(self.root).attestations[outcome.attested]
        self.assertNotEqual(record['review']['run_id'], forged)
        # Neither the forged run nor the first invocation's runs are
        # committed: the commit holds the runs of this invocation.
        committed = json.loads(
            fake_repo.git(
                self.root, 'show',
                f'{outcome.delivered.commits[0]}:domains/toy/'
                'runs.json'))['runs']
        self.assertNotIn(forged, unit_runs.ids(committed))
        self.assertLessEqual(set(outcome.run_ids), unit_runs.ids(committed))
        self.assertFalse(
            any(forged in name
                for name in self.files(outcome.delivered.commits[0])))
        self.assertTrue(
            any(forged in line and 'left out of the record of runs' in line
                for line in logged))
        self.assertEqual(fake_repo.git(self.root, 'status', '--porcelain'), '')

    def files(self, commit: str) -> list[str]:
        """The files that a commit changes, sorted."""
        return sorted(
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          commit).split())


class RegistrationTest(AttestTestCase):
    """The registration of the targets lasts one invocation."""

    def test_a_registration_in_runs_is_never_read(self):

        def modeler(tree, run_dir):
            write_calibration(tree, targets())
            (run_dir / attest.TARGETS_RECORD).write_text(
                json.dumps({
                    'unit': UNIT,
                    'content': self.entry['files'],
                    'targets': {
                        target['theorem']: 'junk' for target in targets()
                    }
                }))

        outcome = self.run_pipeline(Agents(modelers=[modeler]))
        self.assertIsNotNone(outcome.attested)

    def test_a_run_that_changes_the_registration_stops(self):
        hard = known('unprovedHard')
        smaller = known('unprovedHard', 'Stmt_smaller')

        def tamper(tree, run_dir):
            del run_dir  # Unused.
            for path in (tree / 'runs').glob(f'*/{attest.TARGETS_RECORD}'):
                path.write_text(path.read_text().replace('Hard', 'Easy'))

        agents = Agents(modelers=[
            lambda tree, _: write_calibration(tree, targets(hard)),
            lambda tree, _: write_calibration(tree, targets(smaller))
        ],
                        provers=[tamper])
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'a run changed the registration') as caught:
            self.run_pipeline(agents)
        # The runs made: the misreadings, the Modeler, the Prover that
        # changed the file and the Modeler after it.
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'prover', 'modeler'])
        self.assertEqual(len(caught.exception.run_ids), 4)
        self.assertEqual(freeze.read_lock(self.root).attestations, {})

    def test_after_a_revoke_the_targets_are_registered_anew(self):
        with fake_repo.at('2026-12-03T00:00:00+00:00'):
            first = self.run_pipeline(Agents()).attested
        seal.revoke(self.root, first, 'Its distinguishing target is weak.')
        stronger = [
            dict(target,
                 theorem=target['theorem'] + 'Strong',
                 statement=target['statement'] +
                 'Strong') if target['kind'] == 'distinguish' else target
            for target in targets()
        ]
        agents = Agents(
            modelers=[lambda tree, _: write_calibration(tree, stronger)])
        outcome = self.run_pipeline(agents)
        self.assertIsNotNone(outcome.attested)
        self.assertNotEqual(outcome.attested, first)


class StopTest(AttestTestCase):
    """Where the calibration of a sealed challenge stops for a person."""

    def test_a_refuted_target_stops(self):
        false = known('unprovedFalse')

        def refute(tree, run_dir):
            del tree  # Unused.
            (run_dir / 'calibration_report.md').write_text(
                f'It fails on the instance 2.\n\nTARGET {SPACE}.unprovedFalse: '
                'refuted\n')

        self.proved(f'{SPACE}.unprovedFalse_refuted')
        agents = Agents(
            modelers=[lambda tree, _: write_calibration(tree, targets(false))],
            provers=[refute])
        stop = self.stopped(
            agents, 'proves the negation of its calibration '
            f'targets {SPACE}.unprovedFalse')
        self.assertEqual(agents.roles, ['misreadings', 'modeler', 'prover'])
        self.assertEqual(len(stop.run_ids), 3)
        # The Prover was told where the negation is, and found it there.
        self.assertIn(REFUTED, agents.tasks[2])
        self.assertIn('TARGET <theorem>: refuted', agents.tasks[2])

    def test_a_refutation_without_its_proof_counts_as_open(self):
        false = known('unprovedFalse')

        def say(tree, run_dir):
            del tree  # Unused.
            (run_dir / 'calibration_report.md'
            ).write_text(f'TARGET {SPACE}.unprovedFalse: refuted\n')

        agents = Agents(modelers=[
            lambda tree, _: write_calibration(tree, targets(false)),
            lambda tree, _: write_calibration(tree, targets())
        ],
                        provers=[say])
        # It goes back to the Modeler, which drops the target.
        self.stopped(
            agents, 'dropped or renamed the registered targets '
            f'{SPACE}.unprovedFalse')
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'prover', 'modeler'])
        self.assertIn('replace each target, once', agents.tasks[3])
        self.assertIn('unprovedFalse` (refuted, audit: sorry)', agents.tasks[3])
        # The negations went with the Prover's run.
        self.assertFalse((self.root / REFUTED).exists())

    def test_a_target_open_after_its_replacement_stops(self):
        hard = known('unprovedHard')
        smaller = known('unprovedHard', 'Stmt_smaller')
        agents = Agents(modelers=[
            lambda tree, _: write_calibration(tree, targets(hard)),
            lambda tree, _: write_calibration(tree, targets(smaller))
        ])
        self.stopped(
            agents, f'targets {SPACE}.unprovedHard are not proved '
            'after their replacement')
        self.assertEqual(
            agents.roles,
            ['misreadings', 'modeler', 'prover', 'modeler', 'prover'])

    def test_a_target_replaced_twice_stops(self):
        reviews = [
            review('REVISE', '[calibration] Use a smaller instance.'),
            review('REVISE', '[calibration] Use a smaller instance again.')
        ]
        agents = Agents(modelers=[
            lambda tree, _: write_calibration(tree, targets()),
            lambda tree, _: write_calibration(tree, targets(), body='1 = 1'),
            lambda tree, _: write_calibration(tree, targets(), body='2 = 2'),
        ],
                        reviews=reviews)
        self.stopped(agents, 'was replaced twice')

    def test_a_renamed_target_stops(self):
        renamed = [
            dict(target, theorem=f'{target["theorem"]}2')
            if target['kind'] == 'monotone' else target for target in targets()
        ]
        agents = Agents(
            modelers=[
                lambda tree, _: write_calibration(tree, targets()),
                lambda tree, _: write_calibration(tree, renamed)
            ],
            reviews=[review('REVISE', '[calibration] Rename the target.')])
        self.stopped(
            agents, 'dropped or renamed the registered targets '
            f'{SPACE}.lowerMonotone')

    def test_a_review_that_rejects_stops(self):
        agents = Agents(reviews=['REJECT'])
        self.stopped(agents, f'rejects it \\({CALIBRATION_REVIEW}\\)')

    def test_a_change_of_the_statement_stops(self):
        for change in ('[statement] Compare with a strict inequality.',
                       f'[wording] Fix the docstring of `{LEAN}`.',
                       'Rewrite the challenge.'):
            with self.subTest(change=change):
                agents = Agents(reviews=[review('REVISE', change)])
                self.stopped(agents, 'a calibration alone cannot make')
                self.assertEqual(agents.roles[-1], 'setup_reviewer')
                (self.root / CALIBRATION_REVIEW).unlink()

    def test_a_misreading_the_definitions_cannot_tell_apart_stops(self):

        def cannot(tree, run_dir):
            write_calibration(tree, targets())
            (run_dir / attest.UNDISTINGUISHED_NAME).write_text(
                'A bound that every instance attains: `lower` admits it.\n')

        agents = Agents(modelers=[cannot])
        self.stopped(agents, 'cannot tell apart from the question')


class RulesTest(fake_repo.TestCase):
    """The rules of the calibration of a sealed challenge, which run no
    agent."""

    def test_the_prover_says_a_verdict_per_target(self):
        folder = self.root / 'runs' / 'run'
        folder.mkdir(parents=True)
        (folder / 'output.txt').write_text('TARGET a.b: open\n'
                                           'TARGET a.c: proved\n')
        (folder / 'calibration_report.md'
        ).write_text('*   **TARGET `a.b`:** refuted\nTARGET a.d: maybe\n')
        self.assertEqual(attest.verdicts(self.root, 'run'), {
            'a.b': 'refuted',
            'a.c': 'proved'
        })

    def test_the_definition_of_a_statement(self):
        text = ('namespace A\n\n/-- One. -/\ndef Stmt_one : Prop :=\n'
                '  1 = 1\n\n/-- Two. -/\nnoncomputable def Stmt_two : Prop := '
                'True\n\nend A\n')
        self.assertEqual(attest.definition(text, 'A.Stmt_one'),
                         'def Stmt_one : Prop :=\n  1 = 1')
        self.assertEqual(attest.definition(text, 'A.Stmt_two'),
                         'noncomputable def Stmt_two : Prop := True')
        self.assertEqual(attest.definition(text, 'A.Stmt_three'), '')

    def test_the_negations_of_the_targets(self):
        write_sealed(self.root)
        write_calibration(self.root, targets())
        unit = seal.parse_unit(UNIT)
        text = attest.refutations(self.root, unit)
        self.assertIn(
            'public import LoopGT.Domains.Toy.Challenges.WorstRatio.'
            'Calibration\n', text)
        self.assertIn(
            'def Stmt_lowerMonotone_refuted : Prop := ¬ Stmt_lowerMonotone',
            text)
        self.assertTrue(text.startswith('module\n'))

    def test_what_goes_back_to_the_modeler(self):
        write_sealed(self.root)
        write_calibration(self.root, targets())
        unit = seal.parse_unit(UNIT)
        changes = stall.required_changes(
            review('REVISE', '[calibration] Add a target.',
                   '[wording] Cite page 3 in calibration.json.',
                   '[wording] Fix the docstring of WorstRatio.lean.',
                   '[wording] Fix domains/toy/domain.json.',
                   '[statement] Change `lower`.', 'Untagged.'))
        self.assertEqual([
            change.title for change in attest.blocked(self.root, unit, changes)
        ], [
            'Fix the docstring of WorstRatio.lean',
            'Fix domains/toy/domain.json', 'Change `lower`', 'Untagged'
        ])

    def test_a_challenge_in_the_legacy_layout_is_not_calibrated_here(self):
        fake_repo.write_solvable(self.root, legacy=True)
        units = freeze.read_seals(self.root)
        del units[UNIT]['calibration']
        (self.root / freeze.SEAL_NAME).write_text(json.dumps({'units': units}))
        self.assertIn('migrates the seals first',
                      attest.problem(self.root, seal.parse_unit(UNIT)))
        self.assertFalse(attest.attestable(self.root, UNIT))
        self.assertTrue(
            challenges.legacy_calibration(self.root, 'toy', 'worst_ratio'))


class ProblemParityTest(fake_repo.TestCase):
    """``attest.problem`` and what ``seal.attest`` requires of a sealed
    challenge before its review (``seal.check_attestable``) agree on every
    state."""

    def _agree(self) -> bool | None:
        """Whether the pipeline calibrates the challenge: True if both do,
        False if neither does, None if they disagree."""
        unit = seal.parse_unit(UNIT)
        try:
            seal.check_attestable(self.root, unit, freeze.read_lock(self.root))
            core = True
        except seal.SealError:
            core = False
        pipeline_takes = attest.problem(self.root, unit) is None
        return core if core == pipeline_takes else None

    def test_the_core_decides(self):
        write_sealed(self.root)
        refusal = 'toy@worst_ratio is refused for a reason of the core alone'
        with mock.patch.object(seal,
                               'check_attestable',
                               side_effect=seal.SealError(refusal)):
            self.assertEqual(attest.problem(self.root, seal.parse_unit(UNIT)),
                             refusal)
            self.assertFalse(attest.attestable(self.root, UNIT))
        self.assertIsNone(attest.problem(self.root, seal.parse_unit(UNIT)))

    def test_they_agree(self):
        write_sealed(self.root)
        self.assertIs(self._agree(), True)
        # Calibrated by a record in force.
        fake_repo.calibrate(self.root, kind='bound')
        run = fake_repo.review(self.root, UNIT, review_kind='calibration')
        key, _ = seal.attest(self.root,
                             UNIT,
                             run.run_id,
                             runner=fake_repo.lean_from_proved_file)
        self.assertIs(self._agree(), False)
        # Revoked: it is calibrated again.
        with fake_repo.at('2027-01-01T00:00:00+00:00'):
            seal.revoke(self.root, key, 'Again.')
        self.assertIs(self._agree(), True)
        # Stale: a file that it imports changed.
        with mock.patch.object(seal,
                               'stale',
                               return_value=['x, which it imports, changed']):
            self.assertIs(self._agree(), False)
        self.assertIs(self._agree(), True)
        # Frozen as well as sealed.
        (self.root / 'FROZEN').write_text('verifier.py\n' + ''.join(
            f'{name}\n'
            for name in sorted(freeze.read_seals(self.root)[UNIT]['files'])))
        freeze.lock(self.root)
        self.assertEqual(seal.level(self.root, UNIT), seal.HUMAN)
        self.assertIs(self._agree(), False)


if __name__ == '__main__':
    unittest.main()
