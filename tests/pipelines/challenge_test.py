"""Tests for loopgt.pipelines.challenge, with scripted stand-in agents."""

import json
import shutil
import unittest

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import challenge
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from loopgt.records import scaffold
from loopgt.records import sources
from ci.gate import review_gate
from tests import fake_repo

_UNIT = 'toy@worst_ratio'
_JSON = 'domains/toy/challenges/worst_ratio.json'
_LEAN = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio.lean'
_REVIEW = 'domains/toy/challenges/worst_ratio_review_agent.md'
_CALIBRATION = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration.lean'
_TARGETS = 'domains/toy/challenges/worst_ratio/calibration.json'
_PROOF = 'lean/LoopGT/Domains/Toy/Challenges/WorstRatio/Calibration/Proof.lean'
_MISREADING = '1.  A bound that every instance attains.'
FRONTIER = '''Written by agents, not reviewed.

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
    """Stand-ins for the Modeler, the Prover and the Setup Reviewer, which
    also lists the misreadings.

    Attributes:
        roles: The roles that ran, in order; ``misreadings`` for a Setup
            Reviewer run that lists them.
        tasks: The prompt each run was given, in order.
        trees: The work tree of each run, in order.
    """

    def __init__(self,
                 verdicts,
                 records=None,
                 reviewer_action=None,
                 prover_action=None,
                 modeler_action=None,
                 review=_REVIEW,
                 watched=(_JSON,)):
        """Initializes the script.

        Args:
            verdicts: The verdict the reviewer writes in each of its runs;
                '' means it writes no review file.
            records: The JSON record the Modeler writes in each of its runs.
                Defaults to a well-formed one every time.
            reviewer_action: Extra action of the reviewer, given the root.
            prover_action: What the Prover does, given its work tree and its
                run's directory; nothing by default.
            modeler_action: What the Modeler does, given its work tree, in
                place of writing a record.
            review: The review file that the reviewer writes.
            watched: Files whose presence in its work tree each run
                records, in ``seen``.
        """
        self._verdicts = list(verdicts)
        self._records = list(records or [])
        self._reviewer_action = reviewer_action
        self._prover_action = prover_action
        self._modeler_action = modeler_action
        self._review = review
        self.roles = []
        self.tasks = []
        self.trees = []
        self._watched = watched
        self.seen = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        role = env['LOOPGT_ROLE']
        run_dir = cwd / env['LOOPGT_RUN_DIR']
        task = (run_dir / 'prompt.md').read_text()
        if role == 'setup_reviewer' and 'Misreadings of the challenge' in task:
            role = 'misreadings'
            (run_dir / 'misreadings.md').write_text(_MISREADING + '\n')
        self.roles.append(role)
        self.tasks.append(task)
        self.trees.append(cwd)
        self.seen.append(tuple((cwd / name).exists() for name in self._watched))
        if role == 'misreadings':
            return 0
        if role == 'prover':
            if self._prover_action is not None:
                self._prover_action(cwd, run_dir)
            return 0
        if role == 'modeler' and self._modeler_action is not None:
            self._modeler_action(cwd)
            return 0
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
            (cwd / self._review).write_text(f'Review.\n\nVERDICT: {verdict}\n')
        return 0


def _with_target(name: str) -> dict:
    """A challenge's record whose calibration has one more ``known`` target,
    named ``name``."""
    record = fake_repo.challenge_record()
    space = fake_repo.calibration_namespace()
    record['calibration'].append({
        'theorem': f'{space}.{name}',
        'statement': f'{space}.Stmt_{name}',
        'kind': 'known',
        'source': fake_repo.BASELINE
    })
    return record


def _no_link():
    record = fake_repo.challenge_record()
    record['lower']['baseline'] = 'Smith (2010), Theorem 1'
    return record


def calibration_record(root, unit=_UNIT) -> dict:
    """The calibration record of a challenge that counts, which must be
    one."""
    found = attestations.effective(root, freeze.read_lock(root), unit,
                                   attestations.CALIBRATION,
                                   attestations.repository_reader(root, unit))
    assert found is not None, seal.uncalibrated(root, unit)
    return found[1]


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
        (self.root / 'domains/toy/frontier.md').write_text(FRONTIER)

    def _auto_challenge(self, agents, session=None, log=None, **options):
        return challenge.auto_challenge(
            self.root,
            'toy',
            'worst_ratio',
            challenge.ChallengeOptions(**options),
            environ=fake_repo.ENVIRON,
            executor=agents,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=log or (lambda message: None),
            session=session)


class AutoChallengeTest(_ChallengeTestCase):
    """The unattended challenge pipeline."""

    def test_approved_challenge_is_sealed_in_one_round(self):
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual((outcome.rounds, outcome.resumed_from), (1, 'draft'))
        # Lean proves the calibration as drafted, so no Prover runs.
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'setup_reviewer'])
        self.assertEqual(seal.level(self.root, _UNIT), seal.AGENT)
        # The seal locks the content; the calibration is recorded beside it,
        # on the same review.
        self.assertEqual(sorted(outcome.entry['files']), [_JSON, _LEAN])
        record = calibration_record(self.root)
        self.assertEqual(record['origin'], attestations.SEAL)
        self.assertEqual(sorted(record['files']),
                         sorted([_CALIBRATION, _TARGETS]))
        self.assertEqual(sorted(record['audit']['proved']), [
            f'{fake_repo.calibration_namespace()}.lowerMonotone',
            f'{fake_repo.calibration_namespace()}.notTheMisreading'
        ])
        self.assertEqual(outcome.entry['review']['run_id'], outcome.run_ids[2])
        self.assertEqual(record['review']['run_id'], outcome.run_ids[2])
        self.assertEqual(freeze.check(self.root), [])
        self.assertIsNone(seal.uncalibrated(self.root, _UNIT))
        misreading, drafter, reviewer = (agents.tasks[0], agents.tasks[1],
                                         agents.tasks[2])
        for task in agents.tasks:
            self.assertIn('Question Q1 (`worst_ratio`)', task)
            self.assertIn('How large can the ratio get', task)
            self.assertNotIn('SECRET', task)
        self.assertIn('agents/prompts/misreadings.md', misreading)
        self.assertIn('new-challenge toy worst_ratio --kind bound', drafter)
        self.assertIn('from the literature', drafter)
        self.assertIn('# Unit under review', reviewer)
        self.assertIn(_LEAN, reviewer)
        self.assertIn(_CALIBRATION, reviewer)
        for task in (drafter, reviewer):
            self.assertIn(_MISREADING, task)
        self.assertIn(
            '| `LoopGT.Toy.Challenges.WorstRatio.Calibration.'
            'notTheMisreading` | proved | none |', reviewer)
        self.assertEqual(
            challenge.last_misreadings(self.root, seal.parse_unit(_UNIT)),
            _MISREADING)
        kept = (self.root / 'runs' / outcome.run_ids[2] /
                'worst_ratio_review_agent.md')
        self.assertIn('VERDICT: APPROVE', kept.read_text())

    def test_objections_go_back_to_the_modeler(self):
        agents = ScriptedAgents(['REVISE', 'APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        # The misreadings are listed once.
        self.assertEqual(agents.roles, [
            'misreadings', 'modeler', 'setup_reviewer', 'modeler',
            'setup_reviewer'
        ])
        self.assertIn('revision round', agents.tasks[3])
        self.assertIn(_REVIEW, agents.tasks[3])
        self.assertIn(_MISREADING, agents.tasks[3])
        # The draft has no records of its sources, so the revision asks for
        # them too, though the objection does not.
        records = sources.challenge_path('toy', 'worst_ratio')
        self.assertIn(records, agents.tasks[1])
        self.assertIn(f'write {records}, which the challenge has not got yet',
                      agents.tasks[3])

    def test_a_malformed_draft_goes_back_before_any_review(self):
        agents = ScriptedAgents(['APPROVE'], records=[_no_link()])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(
            agents.roles,
            ['misreadings', 'modeler', 'modeler', 'setup_reviewer'])
        self.assertIn('baseline', agents.tasks[2])

    def test_a_refused_build_goes_back_to_the_modeler(self):
        agents = ScriptedAgents(['APPROVE', 'APPROVE'])
        builds = []

        def runner(command, cwd):
            if command[-1] == 'LoopGT.Domains.Toy.Challenges.WorstRatio':
                builds.append(command[-1])
                if len(builds) == 1:
                    return 1, 'unknown identifier'
            return fake_repo.lean_from_proved_file(command, cwd)

        outcome = challenge.auto_challenge(self.root,
                                           'toy',
                                           'worst_ratio',
                                           environ=fake_repo.ENVIRON,
                                           executor=agents,
                                           build_runner=runner,
                                           log=lambda message: None)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertIn('Sealing was refused', agents.tasks[3])

    def test_a_calibration_without_a_kind_goes_back_before_any_proof(self):
        agents = ScriptedAgents(
            ['APPROVE'], records=[fake_repo.challenge_record(calibrated=False)])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(
            agents.roles,
            ['misreadings', 'modeler', 'modeler', 'setup_reviewer'])
        self.assertIn('has no calibration', agents.tasks[2])

    def test_the_prover_proves_what_the_audit_finds_open(self):
        theorem = f'{fake_repo.calibration_namespace()}.unprovedYet'

        def prove(tree, run_dir):
            del run_dir  # Unused.
            (tree / fake_repo.PROVED_FILE).write_text(theorem + '\n')
            # It changes the challenge and its calibration too, which the
            # pipeline restores.
            (tree / _LEAN).write_text('def lower (c : Rat) : Prop := False\n')
            (tree / _TARGETS).write_text('{"targets": []}\n')

        agents = ScriptedAgents(['APPROVE'],
                                records=[_with_target('unprovedYet')],
                                prover_action=prove)
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'prover', 'setup_reviewer'])
        self.assertIn(f'`{theorem}` proves', agents.tasks[2])
        self.assertIn('Calibration/Proof.lean', agents.tasks[2])
        # The Prover reports a false target in its report, and gives no
        # verdict per target.
        self.assertIn('calibration_report.md', agents.tasks[2])
        self.assertNotIn('TARGET', agents.tasks[2])
        self.assertIn('-- draft 1', (self.root / _LEAN).read_text())
        self.assertIn('unprovedYet', (self.root / _TARGETS).read_text())
        self.assertIn(theorem, calibration_record(self.root)['audit']['proved'])

    def test_a_target_the_prover_cannot_prove_goes_to_the_modeler(self):

        def report(tree, run_dir):
            del tree  # Unused.
            (run_dir / 'calibration_report.md'
            ).write_text('False: the instance 2 has ratio 1.\n')

        agents = ScriptedAgents(['APPROVE'],
                                records=[_with_target('unprovedYet'), None],
                                prover_action=report)
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.rounds, 2)
        self.assertEqual(
            agents.roles,
            ['misreadings', 'modeler', 'prover', 'modeler', 'setup_reviewer'])
        self.assertIn('could not prove', agents.tasks[3])
        self.assertIn('unprovedYet` (sorry)', agents.tasks[3])
        self.assertIn('False: the instance 2 has ratio 1.', agents.tasks[3])

    def test_a_seal_without_a_build_is_not_calibrated(self):
        agents = ScriptedAgents(['APPROVE'],
                                records=[_with_target('unprovedYet')])
        outcome = self._auto_challenge(agents, skip_build=True)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'setup_reviewer'])
        self.assertIn('The audit has not proved the calibration',
                      agents.tasks[2])
        self.assertNotIn('calibration', outcome.entry)
        self.assertEqual(freeze.read_lock(self.root).attestations, {})
        self.assertIn(f'no calibration of {_UNIT} is in force',
                      seal.uncalibrated(self.root, _UNIT))

    def test_round_limit_leaves_a_draft_with_its_reviews(self):
        agents = ScriptedAgents(['REVISE', 'REVISE'])
        outcome = self._auto_challenge(agents, max_rounds=2)
        self.assertFalse(outcome.sealed)
        self.assertEqual(seal.level(self.root, _UNIT), seal.DRAFT)
        self.assertEqual(len(outcome.review_rounds), 2)
        self.assertIn(_REVIEW, outcome.last_objection)

    def test_runs_are_recorded_in_the_domains_record(self):
        path = self.root / 'domains/toy/runs.json'
        # The review of the Setup, which its own pipeline recorded.
        before = json.loads(path.read_text())['runs']
        outcome = self._auto_challenge(ScriptedAgents(['APPROVE']))
        record = json.loads(path.read_text())['runs']
        self.assertEqual(record[:len(before)], before)
        added = record[len(before):]
        self.assertEqual([entry['run_id'] for entry in added],
                         list(outcome.run_ids))
        self.assertEqual({entry['round'] for entry in added}, {1})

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

    def test_a_question_with_no_statement_yet_is_refused(self):
        (self.root / 'domains/toy/frontier.md').write_text(
            FRONTIER.replace('How large', f'{frontier.NO_STATEMENT} How large'))
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'with no statement yet'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, [])


class AutoChallengeResumeTest(_ChallengeTestCase):
    """The pipeline continues a challenge that exists."""

    def test_an_existing_draft_starts_with_its_calibration(self):
        fake_repo.write_challenge(self.root)
        fake_repo.write_misreadings(self.root)
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertIn(_MISREADING, agents.tasks[0])

    def test_misreadings_of_an_existing_draft_are_listed_without_it(self):
        fake_repo.write_challenge(self.root)
        fake_repo.init_git(self.root)
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles, ['misreadings', 'setup_reviewer'])
        self.assertEqual(agents.seen, [(False,), (True,)])
        self.assertNotEqual(agents.trees[0], self.root)
        self.assertTrue((self.root / 'runs' / outcome.run_ids[0] /
                         challenge.MISREADINGS_RECORD).is_file())
        self.assertIn(_MISREADING, agents.tasks[1])

    def test_an_approval_of_an_earlier_attempt_seals_without_a_run(self):
        fake_repo.write_challenge(self.root)
        # A review run that this command started, in an earlier attempt.
        session = pipeline.Session()
        session.add(fake_repo.review(self.root, _UNIT))
        agents = ScriptedAgents([])
        outcome = self._auto_challenge(agents, session=session)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'seal')
        self.assertEqual(agents.roles, [])
        self.assertEqual(
            calibration_record(self.root)['review']['run_id'],
            session.run_ids[0])

    def test_an_approval_that_this_command_did_not_start_is_redone(self):
        fake_repo.write_challenge(self.root)
        fake_repo.write_misreadings(self.root)
        run_id = fake_repo.review(self.root, _UNIT).run_id
        # HEAD publishes the run, as a pipeline commits it: that does not
        # make it the command's either, as an agent can commit.
        fake_repo.init_git(self.root)
        logged = []
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents, log=logged.append)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertNotEqual(outcome.entry['review']['run_id'], run_id)
        self.assertIn(
            f'{_UNIT}: review run {run_id} approves, but this command did '
            'not start it: review again', logged)

    def test_a_review_changed_after_its_run_is_reviewed_again(self):
        fake_repo.write_challenge(self.root)
        fake_repo.write_misreadings(self.root)
        session = pipeline.Session()
        session.add(fake_repo.review(self.root, _UNIT))
        # The command started the review run, but its review changed since.
        review = self.root / _REVIEW
        review.write_text('Edited.\n\n' + review.read_text())
        agents = ScriptedAgents(['APPROVE'])
        outcome = self._auto_challenge(agents, session=session)
        self.assertTrue(outcome.sealed)
        self.assertEqual(outcome.resumed_from, 'prove')
        self.assertEqual(agents.roles, ['setup_reviewer'])
        self.assertNotEqual(outcome.entry['review']['run_id'],
                            session.run_ids[0])

    def test_an_unanswered_review_goes_to_the_modeler_first(self):
        fake_repo.write_challenge(self.root)
        fake_repo.write_misreadings(self.root)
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

    def test_a_sealed_challenge_without_a_calibration_is_the_owner_s(self):
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        seal.seal(self.root,
                  _UNIT,
                  fake_repo.review(self.root, _UNIT).run_id,
                  skip_build=True)
        fake_repo.init_git(self.root)
        self.assertIsNotNone(seal.uncalibrated(self.root, _UNIT))
        agents = ScriptedAgents(['APPROVE'])
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                'already at review level "agent", but it is not calibrated '
                r'\(.+\)\. auto-challenge does not calibrate a sealed '
                'challenge: the owner does, by hand, on a review of its '
                'calibration alone, with `python -m loopgt attest '
                'toy@worst_ratio --review <run>`'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, [])
        self.assertEqual(freeze.read_lock(self.root).attestations, {})

    def test_a_sealed_challenge_whose_files_changed_is_refused(self):
        self._auto_challenge(ScriptedAgents(['APPROVE']))
        lean = self.root / _LEAN
        lean.write_text(lean.read_text() + '-- changed\n')
        agents = ScriptedAgents([])
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'has a seal, but its files are not'):
            self._auto_challenge(agents)
        self.assertEqual(agents.roles, [])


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
        ],
                         sorted([
                             _JSON, _TARGETS, 'domains/toy/runs.json', _LEAN,
                             _CALIBRATION, _PROOF
                         ]))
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

    def test_the_records_and_the_unverified_sources_are_committed(self):
        folder = 'domains/toy/challenges/worst_ratio'
        lee = 'C. Lee, "Efficient Fixed Points", arXiv:1201.00001 (2012).'

        def model(root):
            fake_repo.write_challenge(root)
            (root / folder).mkdir(parents=True, exist_ok=True)
            (root / folder / 'sources.json').write_text('{"sources": []}\n')

        def review(root):
            (root / _REVIEW).write_text('Review.\n\n## Unverified sources\n\n'
                                        f'*   {lee}\n\nVERDICT: APPROVE\n')

        outcome = self._auto_challenge(ScriptedAgents([''],
                                                      modeler_action=model,
                                                      reviewer_action=review),
                                       deliver=delivery.COMMIT)
        draft, sealing = outcome.delivered.commits[
            0], outcome.delivered.commits[1]
        self.assertIn(f'{folder}/sources.json', self._files(draft))
        self.assertEqual(
            sorted(self._files(sealing)),
            sorted([_REVIEW, 'sealed.lock', f'{folder}/unverified.json']))
        self.assertEqual(
            sources.read_unverified(
                (self.root / folder / 'unverified.json').read_text()), [lee])

    def test_a_seal_that_raises_a_result_commits_the_index(self):
        # A claim may rest on a draft challenge: its seal records the
        # challenge's bytes, and is stale, so that its result counts as a
        # draft, until the challenge is sealed as it is.
        fake_repo.write_challenge(self.root)
        fake_repo.write_misreadings(self.root)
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
        self.assertIn(
            '| evidence | - | stale: toy:better\\_bound: toy@worst\\_ratio, '
            'which it imports, is not sealed or frozen |',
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


class CertificateModuleTest(_ChallengeTestCase):
    """A challenge drafted with a certificate module: the Prover proves its
    `check_sound`, and the draft's commit holds it."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)

    @staticmethod
    def _runner(command, cwd):
        """Lean, whose certificate module uses `sorry` until `sound.txt`
        exists."""
        if (list(command[:2]) == ['lake', 'build'] and
                command[2].endswith('.Certificate') and
                not (cwd / 'sound.txt').exists()):
            return 0, "warning: Certificate.lean:9:8: declaration uses 'sorry'"
        return fake_repo.lean_from_proved_file(command, cwd)

    def test_the_prover_proves_check_sound(self):

        def draft(cwd):
            fake_repo.write_challenge(cwd)
            fake_repo.write_certificate_module(cwd)

        def prove(tree, run_dir):
            del run_dir  # Unused.
            (tree / 'sound.txt').write_text('proved\n')

        agents = ScriptedAgents(['APPROVE'],
                                modeler_action=draft,
                                prover_action=prove)
        outcome = challenge.auto_challenge(
            self.root,
            'toy',
            'worst_ratio',
            challenge.ChallengeOptions(deliver=delivery.COMMIT),
            environ=fake_repo.ENVIRON,
            executor=agents,
            build_runner=self._runner,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'prover', 'setup_reviewer'])
        self.assertIn('Certificate.lean', agents.tasks[1])
        self.assertIn(
            'Prove also `LoopGT.Toy.Challenges.WorstRatio.Certificate.'
            'check_sound` in '
            f'{fake_repo.CERTIFICATE_MODULE} (now sorry)', agents.tasks[2])
        # The seal locks the content alone; the draft's commit holds the
        # module.
        self.assertEqual(sorted(outcome.entry['files']), [_JSON, _LEAN])
        draft_files = fake_repo.git(self.root, 'show', '--name-only',
                                    '--format=',
                                    outcome.delivered.commits[0]).split()
        self.assertIn(fake_repo.CERTIFICATE_MODULE, draft_files)
        self.assertIn(fake_repo.CERTIFICATE_DECLARATION, draft_files)

    def test_a_module_without_its_declaration_goes_back(self):

        def draft(cwd):
            fake_repo.write_challenge(cwd)
            fake_repo.write_certificate_module(cwd)
            (cwd / fake_repo.CERTIFICATE_DECLARATION).unlink()

        agents = ScriptedAgents([], modeler_action=draft)
        outcome = challenge.auto_challenge(
            self.root,
            'toy',
            'worst_ratio',
            challenge.ChallengeOptions(max_rounds=1),
            environ=fake_repo.ENVIRON,
            executor=agents,
            build_runner=self._runner,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)
        self.assertFalse(outcome.sealed)
        self.assertIn(
            'A certificate module has its declaration and its Lean '
            'file', outcome.last_objection)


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
                  runner=fake_repo.lean_from_proved_file)
        scaffold.new_solution(self.root,
                              'worst_ratio',
                              'lower',
                              '17/12',
                              assuming='big_conjecture')
        fake_repo.write_misreadings(self.root, self._UNIT)

    def _agents(self, verdict, modeler=None):
        agents = ScriptedAgents(
            [verdict],
            modeler_action=modeler or
            (lambda cwd: fake_repo.calibrate(cwd, 'big_conjecture')),
            review=self._REVIEW)
        return agents, agents

    def _run(self, call, deliver=delivery.NONE):
        return challenge.auto_challenge(
            self.root,
            'toy',
            'big_conjecture',
            challenge.ChallengeOptions(kind='conjecture', deliver=deliver),
            environ=fake_repo.ENVIRON,
            executor=call,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=fake_repo.git_runner,
            log=lambda message: None)

    def test_an_approved_hypothesis_is_sealed_and_registered(self):
        agents, call = self._agents('APPROVE')
        outcome = self._run(call)
        self.assertTrue(outcome.sealed)
        # The Modeler gives it a calibration, and changes nothing else.
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertIn(
            'Its statement stays as it was submitted: change '
            'nothing in', agents.tasks[0])
        for task in agents.tasks:
            self.assertIn(
                'worst_ratio_lower_17_over_12_assuming_big_conjecture', task)
        self.assertIsNone(seal.uncalibrated(self.root, self._UNIT))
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
        self.assertEqual(agents.roles, ['modeler', 'setup_reviewer'])
        self.assertEqual(seal.level(self.root, self._UNIT), seal.DRAFT)

    def test_its_misreadings_are_listed_from_its_statement(self):
        fake_repo.init_git(self.root)
        lean = 'lean/LoopGT/Domains/Toy/Challenges/BigConjecture.lean'
        agents = ScriptedAgents(
            ['APPROVE'],
            modeler_action=lambda cwd: fake_repo.calibrate(
                cwd, 'big_conjecture'),
            review=self._REVIEW,
            watched=(lean, 'domains/toy/challenges/big_conjecture.json'))
        shutil.rmtree(self.root / 'runs/20261201T000000Z-misreadings')
        outcome = self._run(agents)
        self.assertTrue(outcome.sealed)
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'setup_reviewer'])
        # Its statement is the question, so the run reads it, but not the
        # rest of the challenge.
        self.assertEqual(agents.seen[0], (True, False))
        self.assertIn(f'`stmt` in {lean}', agents.tasks[0])

    def test_a_modeler_that_changes_its_statement_stops_it(self):

        def rewrite(cwd):
            fake_repo.calibrate(cwd, 'big_conjecture')
            lean = cwd / 'lean/LoopGT/Domains/Toy/Challenges/BigConjecture.lean'
            lean.write_text(lean.read_text() + '-- changed\n')

        agents, call = self._agents('APPROVE', modeler=rewrite)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'changed more of it than its calibration'):
            self._run(call)
        self.assertEqual(agents.roles, ['modeler'])


if __name__ == '__main__':
    unittest.main()
