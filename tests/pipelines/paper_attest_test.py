"""The calibration of a sealed challenge in ``auto-paper``: its attest stage.

The incident that the attest stage answers: a challenge was sealed without
its calibration, and two verified claims import it. Calibrating it once
meant unsealing it, which made both claims fail the ledger. Now the paper
records the calibration beside the seal, and every stage's tree keeps the
claims verified.
"""

import json
import shutil
import unittest

from loopgt.core import seal
from loopgt.pipelines import attest
from loopgt.pipelines import delivery
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import seal_solutions
from loopgt.records import ledger
from loopgt.records import paper_runs
from tests import fake_repo
from tests.pipelines import attest_test
from tests.pipelines import paper_test

CLAIMS = ('first_bound', 'second_bound')
RESEARCH_RUN = '20261201T000000Z-researcher-fake-0001'


def write_verified(root, claim: str) -> None:
    """Writes a claim whose statement imports the challenge, seals it on
    its review and sets it ``verified``, as ``seal-claim`` leaves it."""
    fake_repo.write_claim(root, claim=claim, namespaced=True)
    camel = ''.join(part.capitalize() for part in claim.split('_'))
    (root / f'lean/LoopGT/Domains/Toy/Claims/{camel}.lean').write_text(
        'module\n\npublic import LoopGT.Domains.Toy.Challenges.WorstRatio\n\n'
        'def Stmt_claim : Prop := True\n')
    review = fake_repo.review(root, f'toy:{claim}', significance='INCREMENTAL')
    seal.seal(root, f'toy:{claim}', review.run_id, runner=fake_repo.lean_ok)
    record = json.loads(
        fake_repo.result_record('APPROVE',
                                RESEARCH_RUN,
                                review.run_id,
                                'INCREMENTAL',
                                status='verified'))
    record.update(id=claim,
                  claim=f'The bound {claim}.',
                  lean_theorem=fake_repo.claim_names(claim=claim,
                                                     namespaced=True)[0])
    folder = root / 'results' / claim
    (folder / 'result.json').write_text(json.dumps(record, indent=2) + '\n')
    (folder / 'claim.md').write_text(f'The bound {claim}.\n')
    fake_repo.write_sources(folder)


class Agents(attest_test.Agents):
    """The agents of the paper: only the calibration of its challenge needs
    any, and they play it as ``attest_test.Agents`` does."""

    def __call__(self, argv, cwd, env, stdin):
        assert env['LOOPGT_ROLE'] in ('modeler', 'prover', 'setup_reviewer')
        return super().__call__(argv, cwd, env, stdin)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class IncidentTest(fake_repo.TestCase):
    """A paper whose sealed challenge has no calibration, and two verified
    claims that rest on it."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        self.challenge = attest_test.write_sealed(self.root)
        # The Setup's own targets are proved, so its calibration has nothing
        # to do.
        (self.root / fake_repo.PROVED_FILE).write_text(
            'LoopGT.Toy.nonempty\n'
            'LoopGT.Toy.calibration\n')
        for claim in CLAIMS:
            write_verified(self.root, claim)
        self.assertTrue(ledger.update_index(self.root))
        self.assertEqual(self.problems(self.root), [])
        fake_repo.init_git(self.root)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def problems(self, root) -> list[str]:
        """What the ledger finds wrong with the two claims at a tree, and
        anything below ``verified`` or ``agent``."""
        results, problems = ledger.load_all(root)
        found = list(problems)
        for result in results:
            if result.result_id not in CLAIMS:
                continue
            found += ledger.validate(root, result)
            if result.status != 'verified':
                found.append(f'{result.result_id} is {result.status}')
            level = seal.result_level(root, 'toy', result.result_id)
            if level != seal.AGENT:
                found.append(f'{result.result_id} is at level {level}')
        return found

    def run_paper(self, agents, **options) -> paper.PaperOutcome:
        """Runs auto-paper on the domain, with no research."""
        return paper.auto_paper(self.root,
                                'toy',
                                paper.PaperOptions(candidates=0, **options),
                                environ=fake_repo.ENVIRON,
                                executor=fake_repo.reporting(agents),
                                build_runner=fake_repo.lean_from_proved_file,
                                git_runner=fake_repo.git_runner,
                                gate=paper_test.gate,
                                log=lambda message: None)

    def test_every_stage_keeps_the_claims_verified(self):
        agents = Agents()
        outcome = self.run_paper(agents)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn('attest toy@worst_ratio', outcome.merged)
        self.assertEqual(agents.roles,
                         ['misreadings', 'modeler', 'setup_reviewer'])
        self.assertIsNone(seal.uncalibrated(self.root, attest_test.UNIT))
        self.assertEqual(
            seal.statement_levels(self.root, 'toy',
                                  CLAIMS[0])[attest_test.UNIT], seal.AGENT)
        # The seal of the challenge is the one it had.
        self.assertEqual(
            json.loads((self.root /
                        'sealed.lock').read_text())['units'][attest_test.UNIT],
            self.challenge)
        # Every stage's tree, and every commit on the paper's branch, keeps
        # both claims verified at level agent.
        repository = delivery.Repository(self.root, fake_repo.git_runner)
        commits = fake_repo.git(self.root, 'rev-list', '--reverse',
                                f'{self.base}..{outcome.branch}').split()
        self.assertGreater(len(commits), 3)
        for commit in commits:
            with seal_solutions.fresh_tree(self.root, repository,
                                           commit) as tree:
                self.assertEqual(self.problems(tree), [], commit)
        # The whole pull request passes every check of the gate.
        self.assertEqual(
            paper_test.gate(self.root, self.base, 'HEAD', outcome.branch,
                            paper_record.GATE_MODULES), [])
        record = json.loads(
            fake_repo.git(
                self.root, 'show',
                f'{outcome.branch}:' + paper_runs.path('toy', outcome.branch)))
        stage = [
            entry for entry in record['stages']
            if entry['line'] == 'attest toy@worst_ratio'
        ]
        self.assertEqual(len(stage[0]['runs']), 3)
        # The record keeps that the paper attests, as an option of its run.
        self.assertIs(record['options']['attest'], True)
        self.assertEqual(
            paper_runs.problems(record, paper_runs.path('toy', outcome.branch)),
            [])

    def test_a_calibration_that_stops_stays_aside_and_the_paper_goes_on(self):
        agents = Agents(reviews=['REJECT'])
        outcome = self.run_paper(agents)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn('attest toy@worst_ratio', outcome.merged)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual(state.unattested, ['worst_ratio'])
        self.assertEqual(len(state.left), 1)
        left = state.left[0]
        self.assertIn('stops for a person', left['why'])
        self.assertEqual(left['unit'], attest_test.UNIT)
        # Its branch keeps the calibration, and the record of the paper
        # keeps the review that rejected it.
        self.assertIn(
            attest_test.TARGETS,
            fake_repo.git(self.root, 'show', '--name-only', '--format=',
                          left['branch']))
        aside = json.loads(
            fake_repo.git(
                self.root, 'show', f'{outcome.branch}:' +
                paper_runs.path('toy', outcome.branch)))['aside']
        self.assertIn('VERDICT: REJECT', aside[0]['review'])
        needs = outcome.report.split('## Needs a person')[1]
        self.assertIn('The challenge `worst_ratio` is not calibrated', needs)
        self.assertIn(left['branch'], needs)
        self.assertEqual(self.problems(self.root), [])
        # The next run leaves it aside.
        again = self.run_paper(Agents(reviews=[]))
        self.assertTrue(again.complete, again.stopped)
        self.assertNotIn('attest toy@worst_ratio', again.merged)

    def test_a_calibration_that_fails_keeps_its_runs_in_the_record(self):

        def modeler(tree, run_dir):
            del run_dir  # Unused.
            attest_test.write_calibration(tree, attest_test.targets())
            # The sealed JSON file is read-only: replacing it voids the run.
            path = tree / attest_test.JSON
            text = path.read_text()
            path.unlink()
            path.write_text(text.replace('"bound"', '"bound" '))

        agents = Agents(modelers=[modeler])
        outcome = self.run_paper(agents)
        self.assertTrue(outcome.complete, outcome.stopped)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertIn('it failed', state.left[0]['why'])
        self.assertIn('voided', state.left[0]['why'])
        # The misreadings and the voided Modeler ran, and the paper's state
        # notes both for the stage.
        self.assertEqual(agents.roles, ['misreadings', 'modeler'])
        self.assertEqual(len(state.runs['attest toy@worst_ratio']), 2)

    def test_without_attest_the_challenge_stays_uncalibrated(self):
        agents = Agents()
        outcome = self.run_paper(agents, attest=False)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(agents.roles, [])
        self.assertIsNotNone(seal.uncalibrated(self.root, attest_test.UNIT))
        self.assertTrue(attest.attestable(self.root, attest_test.UNIT))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class NeedsTest(fake_repo.TestCase):
    """What the report of a paper says of its challenges for a person."""

    def test_stale_and_uncalibrated_challenges_need_a_person(self):
        attest_test.write_sealed(self.root)
        # A second challenge rests on the Setup, which its owner then sealed
        # again on another text: the challenge is stale.
        fake_repo.write_question(self.root, question='other_ratio', number=2)
        fake_repo.write_challenge(self.root, question='other_ratio')
        lean = self.root / 'lean/LoopGT/Domains/Toy/Challenges/OtherRatio.lean'
        lean.write_text('module\n\npublic import LoopGT.Domains.Toy.Setup\n\n' +
                        lean.read_text())
        seal.seal(self.root,
                  'toy@other_ratio',
                  fake_repo.review(self.root, 'toy@other_ratio').run_id,
                  runner=fake_repo.lean_from_proved_file)
        seal.unseal(self.root, 'toy')
        (self.root /
         'lean/LoopGT/Domains/Toy/Setup.lean').write_text('def setup := 2\n')
        with fake_repo.at('2026-12-02T00:00:00+00:00'):
            seal.seal(self.root,
                      'toy',
                      fake_repo.review(self.root, 'toy').run_id,
                      runner=fake_repo.lean_ok)
        fake_repo.init_git(self.root)
        fake_repo.git(self.root, 'switch', '-q', '-c', 'paper/toy-1201-0000')
        state = paper_record.State('paper/toy-1201-0000',
                                   'toy',
                                   unattested=['worst_ratio'])
        needs = paper_record.report(
            self.root, delivery.Repository(self.root, fake_repo.git_runner),
            state).split('## Needs a person')[1]
        self.assertIn(
            '*   The challenge `other_ratio` is stale: '
            'lean/LoopGT/Domains/Toy/Setup.lean, which it imports, changed '
            'after its seal.', needs)
        self.assertIn(
            '*   The challenge `worst_ratio` is not calibrated: '
            'toy@worst_ratio has no calibration: domains/toy/challenges/'
            'worst_ratio/calibration.json does not exist', needs)
        self.assertIn('its calibration stays aside, below.', needs)


if __name__ == '__main__':
    unittest.main()
