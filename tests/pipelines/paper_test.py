"""Tests for loopgt.pipelines.paper: ``auto-paper`` with scripted agents.

The pipelines of the stages run for real, on a real git repository; only the
agents and Lean are stand-ins. After every merge the driver runs the checks
of the CI gate, in-process here, as the gate would read the paper's pull
request, so a paper that passes these tests passes the gate.
"""

import contextlib
import importlib
import io
import json
import pathlib
import shutil
import subprocess
import tempfile
import types
import unittest
from unittest import mock

from loopgt.core import freeze
from loopgt.core import seal
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import redelivery
from loopgt.pipelines import research
from loopgt.pipelines import research_outcome
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from ci.gate import maintainers
from tests import fake_paper
from tests import fake_repo
from tests import fake_research
from tests import fake_survey
from tests import git_fixture
from tests.pipelines import calibration_test
from tests.pipelines import challenge_test
from tests.pipelines import pipeline_test

OWNER = 'owner'
CLAIM = fake_research.CLAIM
QUESTION = fake_paper.QUESTION


def gate(root: pathlib.Path, base: str, head: str, branch: str,
         modules) -> list[str]:
    """Runs checks of gate.yml in-process, as the owner's pull request."""
    problems = []
    for name in modules:
        module = importlib.import_module(f'ci.gate.{name}')
        argv = ['--root', str(root)]
        if name == 'protected':
            argv.append('changed')
        argv += [
            '--base', base, '--head', head, '--branch', branch, '--author',
            OWNER
        ]
        output = io.StringIO()
        with contextlib.redirect_stdout(output), mock.patch.object(
                maintainers, 'load', return_value=frozenset({OWNER})):
            code = module.main(argv)
        if code:
            problems.append(f'{name}: {output.getvalue()}')
    return problems


# What starts the task of a blind review, which a second review is.
_BLIND = 'This is a blind review'
# The second Reviewer's backend, and the model it reports.
_SECOND = {**fake_repo.ENVIRON, 'LOOPGT_BACKEND_SECOND_REVIEWER': 'other'}
_SECOND_MODEL = 'gpt-6-astra'


class SecondReviewer:
    """Plays the second Reviewer of a claim graded SUBSTANTIVE.

    Attributes:
        calls: How many times it ran.
    """

    def __init__(self, *reviews):
        """Takes each run's review, a verdict or a text; the last repeats."""
        self._reviews = list(reviews) or ['APPROVE']
        self.calls = 0

    def __call__(self, argv, cwd, env, stdin):
        del argv, env, stdin  # Unused.
        review = self._reviews[min(self.calls, len(self._reviews) - 1)]
        self.calls += 1
        if '\n' not in review:
            review = ('Second.\n\nSIGNIFICANCE: SUBSTANTIVE\n'
                      f'VERDICT: {review}\n')
        (cwd / 'results' / CLAIM / 'review.md').write_text(review)
        return 0


def executor_of(agents):
    """Runs the agents of a paper, each reporting its model as Claude Code
    does; the second Reviewer reports another model."""
    usual = fake_repo.reporting(agents)
    second = fake_repo.reporting(agents, model=_SECOND_MODEL)

    def executor(argv, cwd, env, stdin):
        prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        return (second if _BLIND in prompt else usual)(argv, cwd, env, stdin)

    return executor


class Agents:
    """Plays every agent of a paper.

    The Modeler and the Setup Reviewer work for the Setup while it is a
    draft, and for the challenges afterwards. A Researcher's run is a
    survey if its task says so.

    Attributes:
        roles: The roles that ran, in order.
    """

    def __init__(self,
                 setup_verdicts=('APPROVE',),
                 challenge_verdicts=('APPROVE',),
                 prover=None,
                 researcher=None,
                 solver=None):
        self.setup = pipeline_test.ScriptedAgents(
            list(setup_verdicts), modeler_action=fake_repo.write_model_sources)
        self.challenge = challenge_test.ScriptedAgents(list(challenge_verdicts))
        self.prover = prover or calibration_test.ScriptedProver()
        self.surveyor = fake_paper.Surveyor()
        self.survey_reviewer = fake_survey.SurveyReviewer()
        self.researcher = researcher or fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'INCREMENTAL')], namespaced=True)
        self.solver = solver
        self.second_reviewer = SecondReviewer()
        self.roles = []

    def __call__(self, argv, cwd, env, stdin):
        role = env['LOOPGT_ROLE']
        self.roles.append(role)
        prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        if role == 'reviewer' and _BLIND in prompt:
            return self.second_reviewer(argv, cwd, env, stdin)
        if role in ('modeler', 'setup_reviewer'):
            agent = (self.setup if seal.level(cwd, 'toy') == seal.DRAFT else
                     self.challenge)
        elif role == 'prover':
            agent = self.prover
        elif role == 'solver':
            agent = self.solver
        elif role == 'researcher' and 'This run is a survey' in prompt:
            agent = self.surveyor
        elif role == 'reviewer' and 'This run reviews a survey' in prompt:
            agent = self.survey_reviewer
        else:
            agent = self.researcher
        return agent(argv, cwd, env, stdin)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class PaperTestCase(fake_repo.TestCase):
    """A repository on main with no domain, and the agents of a paper."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        table_file = self.root / 'agents' / 'backends.json'
        table = json.loads(table_file.read_text())
        table['backends']['other'] = table['backends']['fake']
        table_file.write_text(json.dumps(table))
        # The stand-in for Lean proves what this file lists; the claim's
        # theorem is there already, the Setup's own targets come from the
        # Prover.
        (self.root / fake_repo.PROVED_FILE
        ).write_text(f'{fake_repo.claim_names(namespaced=True)[0]}\n')
        fake_repo.init_git(self.root)
        self.base = self.git('rev-parse', 'HEAD')
        self.agents = Agents()
        self.lines = []

    def git(self, *args: str) -> str:
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def run_paper(self,
                  git_runner=fake_repo.git_runner,
                  **options) -> paper.PaperOutcome:
        """Runs auto-paper on the toy domain."""
        options.setdefault('source', 'papers/toy.pdf')
        return paper.auto_paper(self.root,
                                'toy',
                                paper.PaperOptions(**options),
                                environ=_SECOND,
                                executor=executor_of(self.agents),
                                build_runner=fake_repo.lean_from_proved_file,
                                git_runner=git_runner,
                                gate=gate,
                                log=self.lines.append)

    def paper_record(self, branch: str) -> dict:
        """Returns the record of a paper on its branch, checked."""
        name = paper_runs.path('toy', branch)
        record = json.loads(self.git('show', f'{branch}:{name}'))
        self.assertEqual(paper_runs.problems(record, name), [])
        return record

    def stages(self, branch: str) -> list[str]:
        """Lists the stages merged into a paper's branch."""
        return paper_record.merged_stages(delivery.Repository(self.root),
                                          branch)

    def status(self, result_id: str = CLAIM) -> str:
        """Returns the status of a result."""
        return json.loads((self.root / 'results' / result_id /
                           ledger.RECORD_NAME).read_text())['status']


class WholePaperTest(PaperTestCase):
    """A paper from its source to a sealed claim."""

    def test_every_stage_is_merged_as_the_gate_reads_it(self):
        outcome = self.run_paper()
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.stopped, '')
        self.assertTrue(outcome.branch.startswith('paper/toy-'))
        expected = [
            'setup toy', 'calibrate toy', 'survey toy',
            f'challenge toy@{QUESTION}', f'research toy:{CLAIM}',
            f'seal toy:{CLAIM}'
        ]
        self.assertEqual(self.stages(outcome.branch)[:6], expected)
        self.assertEqual(list(outcome.merged)[:6], expected)
        # The work is on the paper's branch, and main has none of it.
        self.assertEqual(self.git('branch', '--show-current'), outcome.branch)
        self.assertEqual(self.git('rev-parse', 'main'), self.base)
        self.assertEqual(self.status(), 'verified')
        self.assertEqual(seal.level(self.root, f'toy@{QUESTION}'), seal.AGENT)
        # Every stage's branch was merged and deleted.
        self.assertEqual(
            sorted(self.git('branch', '--format=%(refname:short)').split()),
            ['main', outcome.branch])
        # The whole pull request passes every check of the gate.
        base = self.git('merge-base', 'main', outcome.branch)
        self.assertEqual(
            gate(self.root, base, 'HEAD', outcome.branch,
                 paper_record.GATE_MODULES), [])
        self.assertIn('## Is the specification right?', outcome.report)
        self.assertIn(f'`{CLAIM}`: APPROVE, graded INCREMENTAL', outcome.report)
        self.assertIn(f'Challenges at review level `agent`: `{QUESTION}`',
                      outcome.report.split('## Needs a person')[1])
        # The pipelines' branches recorded the paper as their home, and the
        # merge commits name the stages from the first column.
        message = self.git('log', '-1', '--format=%B', f'{outcome.branch}~1')
        self.assertIn(f'\n\n{paper_record.TRAILER}: ', message)
        # The record of the paper is merged with the index, last.
        self.assertEqual(self.stages(outcome.branch)[-1], 'index')
        record = self.paper_record(outcome.branch)
        self.assertEqual(record['branch'], outcome.branch)
        self.assertEqual(record['source']['description'], 'papers/toy.pdf')
        self.assertEqual([stage['line'] for stage in record['stages']][:6],
                         expected)
        self.assertTrue(all(stage['merged'] for stage in record['stages']))
        staged = {run['stage'] for run in record['runs']}
        self.assertTrue({'setup toy', 'calibrate toy', 'survey toy'} <= staged,
                        staged)
        self.assertEqual(record['candidates'][0]['claims'][0]['grade'],
                         'INCREMENTAL')
        self.assertIsNone(record['candidates'][0]['claims'][0]['review'])
        self.assertEqual(paper_record.status(self.root), [])
        # The published files of the runs are merged with their records.
        published = self.git('ls-tree', '-r', '--name-only', outcome.branch,
                             'domains/toy/runs', f'results/{CLAIM}/runs')
        self.assertIn('-setup_reviewer-', published)
        self.assertIn('-reviewer-', published)

    def test_running_it_again_finds_nothing_to_do(self):
        first = self.run_paper()
        head = self.git('rev-parse', 'HEAD')
        roles = len(self.agents.roles)
        again = self.run_paper()
        self.assertTrue(again.complete, again.stopped)
        self.assertEqual(again.merged, ())
        self.assertEqual(again.branch, first.branch)
        self.assertEqual(self.git('rev-parse', 'HEAD'), head)
        self.assertEqual(len(self.agents.roles), roles)

    def test_a_second_paper_of_the_domain_waits_for_the_first(self):
        first = self.run_paper(until=paper.SETUP)
        self.git('switch', '-q', 'main')
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                f'the paper of toy on {first.branch} is '
                'not merged'):
            self.run_paper()

    def test_until_stops_after_a_stage(self):
        outcome = self.run_paper(until=paper.CALIBRATE)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(
            self.stages(outcome.branch)[:2], ['setup toy', 'calibrate toy'])
        self.assertNotIn('survey toy', self.stages(outcome.branch))
        # The next run goes on from there.
        outcome = self.run_paper(until=paper.SURVEY)
        self.assertIn('survey toy', outcome.merged)


def _survey_again(argv, cwd, env, stdin):
    """Plays a later survey: it finds a second source for a bound."""
    del argv, env, stdin  # Unused.
    path = cwd / frontier.path('toy')
    path.write_text(path.read_text().replace(
        'Theorem 1.', 'Theorem 1, and by B. Jones (2012), Theorem 3.'))
    fake_repo.git(cwd, 'commit', '-q', '-a', '-m', 'Survey toy again')
    return 0


class SurveyAgainTest(PaperTestCase):
    """``--survey`` on a domain that has its open questions."""

    def surveys(self, branch):
        """Counts the surveys merged into a paper's branch."""
        return self.stages(branch).count('survey toy')

    def test_a_survey_after_the_research_and_not_twice(self):
        first = self.run_paper()
        self.assertTrue(first.complete, first.stopped)
        self.agents.surveyor = _survey_again
        again = self.run_paper(source=None, survey=True)
        self.assertTrue(again.complete, again.stopped)
        self.assertIn('survey toy', again.merged)
        self.assertEqual(self.surveys(again.branch), 2)
        self.assertIn('B. Jones (2012)',
                      (self.root / frontier.path('toy')).read_text())
        record = self.paper_record(again.branch)
        self.assertTrue(record['options']['survey'])
        (stage,) = [s for s in record['stages'] if s['line'] == 'survey toy']
        # Each survey and its review.
        self.assertEqual(len(stage['runs']), 4)
        # Nothing came after that survey: it is not repeated.
        roles = len(self.agents.roles)
        third = self.run_paper(source=None, survey=True)
        self.assertTrue(third.complete, third.stopped)
        self.assertEqual(self.surveys(third.branch), 2)
        self.assertEqual(len(self.agents.roles), roles)

    def test_without_survey_a_domain_with_questions_is_not_surveyed(self):
        first = self.run_paper()
        again = self.run_paper(source=None)
        self.assertEqual(self.surveys(again.branch), 1)
        self.assertEqual(again.merged, ())
        self.assertEqual(first.branch, again.branch)

    def test_the_questions_in_the_order_of_the_survey(self):
        (self.root / 'domains' / 'toy').mkdir(parents=True)
        for number, question in enumerate(('first', 'second', 'third'), 1):
            fake_repo.write_question(self.root,
                                     question=question,
                                     number=number)
        fake_repo.write_question(self.root,
                                 question='gone',
                                 number=4,
                                 status='known')
        text = ''
        # The survey puts the third question first, and leaves the first
        # out of its file.
        for question in ('third', 'second'):
            text = frontier.with_question(
                text, f'The {question} question', {
                    'Id': f'`{question}`',
                    'Question': 'Does it hold?',
                    'Lower bound': 'None known.',
                    'Upper bound': 'None known.',
                    'Our claims': 'None.',
                    'Beyond the Setup': 'Nothing.',
                }, 'Open questions on `toy`')
        (self.root / frontier.path('toy')).write_text(text)
        self.assertEqual(paper_record.open_questions(self.root, 'toy'),
                         ['third', 'second', 'first'])

    def test_no_new_survey_while_a_stage_is_in_progress(self):
        path = self.root / frontier.path('toy')
        path.parent.mkdir(parents=True)
        path.write_text('Open questions.\n')
        lines = []
        invocation = types.SimpleNamespace(
            root=self.root,
            domain='toy',
            options=paper.PaperOptions(survey=True),
            state=types.SimpleNamespace(statement=None,
                                        in_progress={
                                            'branch': 'agent/toy-research-1',
                                            'stage': 'research toy'
                                        }),
            log=lines.append)
        # pylint: disable=protected-access
        with mock.patch.object(paper, '_survey_due', return_value=True), \
                mock.patch.object(paper.survey, 'survey') as started:
            paper._survey_stage(invocation)
        started.assert_not_called()
        self.assertIn('"research toy" is in progress', lines[0])


class ReportTest(PaperTestCase):
    """The report of a paper, the description of its pull request."""

    def test_what_the_review_of_the_survey_left_for_a_person(self):
        reason = 'A standard argument settles it.'
        self.agents.survey_reviewer = fake_survey.SurveyReviewer(
            drop={QUESTION: reason})
        outcome = self.run_paper(until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn(
            f'The review of the survey dropped `{QUESTION}`, which is not '
            f'numbered: {reason}', outcome.report)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual(state.survey_reviews[0]['dropped'],
                         [[QUESTION, reason]])
        # The stage holds the runs of the survey and of its review.
        self.assertEqual(len(state.runs['survey toy']), 2)

    def test_what_it_cost_and_what_needs_a_person(self):
        outcome = self.run_paper(until=paper.CALIBRATE)
        report = outcome.report
        self.assertIn('| Stage | Runs | Agent time | Tokens |', report)
        # Every fake run reports 3 input and 4 output tokens.
        self.assertRegex(
            report, r'\| `setup toy` \| 2 \| \d+ min \| input 6, output 8 \|')
        self.assertRegex(
            report, r'\| \*\*All\*\* \| 3 \| \d+ min \| input 9, output 12 \|')
        self.assertIn(
            '*   Calibration: 1 of the 1 results of its source that the Setup '
            'states are proved (`calibration.md`). Also proved: `nonempty` '
            '(nonempty).', report)
        needs = report.split('## Needs a person')[1]
        self.assertIn('The Setup is at review level `agent`', needs)
        self.assertIn('`domains/toy/setup_review.md`', needs)
        self.assertNotIn('Nothing.', needs)

    def test_the_checklist_that_a_person_ticks(self):
        outcome = self.run_paper(until=paper.SETUP)
        state = paper_record.State(outcome.branch, 'toy')
        checklist = self.root / 'domains' / 'toy' / ledger.SETUP_REVIEW_NAME
        path = '`domains/toy/setup_review.md`'

        def lines() -> tuple[str, str]:
            # pylint: disable=protected-access
            return (paper_record._specification(self.root, state)[0],
                    '\n'.join(paper_record._reviews(self.root, state)))

        checklist.write_text('| a | [ ] |\n| b | [ ] |\n', encoding='utf-8')
        setup, needs = lines()
        self.assertIn('No person has compared it with its source.', setup)
        self.assertIn('Compare it, definition by definition', needs)
        checklist.write_text('| a | [x] |\n| b | [ ] |\n', encoding='utf-8')
        setup, needs = lines()
        self.assertIn(f'1 of the 2 items of its checklist {path} are ticked',
                      setup)
        self.assertIn('Compare it, definition by definition', needs)
        checklist.write_text('| a | [x] |\n| b | [x] |\n', encoding='utf-8')
        setup, needs = lines()
        self.assertIn(f'Every item of its checklist {path} is ticked.', setup)
        self.assertNotIn('No person', setup)
        self.assertIn('every item of its checklist', needs)
        self.assertIn('freezing it raises it to `human`', needs)
        self.assertNotIn('Compare it', needs)
        # Once frozen, the Setup needs nobody.
        with (self.root / freeze.LIST_NAME).open('a',
                                                 encoding='utf-8') as frozen:
            frozen.write('domains/toy/domain.json\n'
                         'lean/LoopGT/Domains/Toy/Setup.lean\n'
                         'lean/LoopGT/Domains/Toy/Statements.lean\n')
        freeze.lock(self.root)
        setup, needs = lines()
        self.assertEqual(
            setup, '*   Setup: review level `human`; the agent\'s review is '
            '`domains/toy/setup_review_agent.md`. Every item of its checklist '
            f'{path} is ticked.')
        self.assertEqual(needs, '')

    def test_times_in_hours_and_minutes(self):
        state = paper_record.State('paper/toy-1', 'toy')
        record = {
            'started': '2026-12-02T06:13:01+00:00',
            'finished': '2026-12-02T07:40:00+00:00'
        }
        cost = paper_record._Cost()  # pylint: disable=protected-access
        cost.add(record, own=True)
        cost.add({'token_usage': {'output_tokens': 1200}}, own=False)
        self.assertEqual(cost.row('x'), '| x | 2 | 1 h 27 min | output 1,200 |')
        self.assertEqual(
            paper_record._cost(self.root, state),  # pylint: disable=protected-access
            ['No agent run.'])


class StopTest(PaperTestCase):
    """Where a paper stops, and how it goes on."""

    def test_a_setup_that_is_not_sealed_goes_on_from_its_branch(self):
        self.agents = Agents(setup_verdicts=('REVISE', 'APPROVE'))
        outcome = self.run_paper(max_rounds=1)
        self.assertFalse(outcome.complete)
        self.assertIn('the Setup of toy is not sealed after 1 round(s)',
                      outcome.stopped)
        side = self.git('branch', '--show-current')
        self.assertTrue(side.startswith('seal/toy-setup-'), side)
        self.assertEqual(delivery.Repository(self.root).home(), outcome.branch)
        self.assertEqual(self.stages(outcome.branch), [])
        # The same command, on the stage's branch, goes on.
        again = self.run_paper(max_rounds=1, until=paper.SETUP)
        self.assertTrue(again.complete, again.stopped)
        # Each run that does what it was asked records the paper.
        self.assertEqual(again.merged, ('setup toy', 'index'))
        self.assertEqual(self.git('branch', '--show-current'), outcome.branch)

    def test_a_setup_needs_its_source(self):
        outcome = self.run_paper(source=None)
        self.assertIn('needs --source', outcome.stopped)

    def test_an_open_calibration_target_stops_the_paper(self):
        self.agents = Agents(prover=calibration_test.ScriptedProver(
            proves=('LoopGT.Toy.nonempty',)))
        outcome = self.run_paper()
        self.assertFalse(outcome.complete)
        self.assertIn('1 of 2 targets of the Setup of toy are proved',
                      outcome.stopped)
        self.assertEqual(self.stages(outcome.branch), ['setup toy'])
        self.assertEqual(self.git('branch', '--show-current'), outcome.branch)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        side = state.in_progress['branch']
        self.assertTrue(side.startswith('agent/calibration-'), side)
        # Allowed, its branch is merged as it is and the paper goes on.
        provers = self.agents.roles.count('prover')
        outcome = self.run_paper(allow_open_calibration=True,
                                 until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.merged,
                         ('calibrate toy', 'survey toy', 'index'))
        self.assertEqual(self.agents.roles.count('prover'), provers)

    def test_a_calibration_tries_again_on_a_new_branch(self):
        self.agents = Agents(prover=calibration_test.ScriptedProver(
            proves=('LoopGT.Toy.nonempty',)))
        first = self.run_paper()
        old = paper_record.load_state(self.root, first.branch,
                                      'toy').in_progress['branch']
        self.agents.prover = calibration_test.ScriptedProver()
        outcome = self.run_paper(until=paper.CALIBRATE)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.merged, ('calibrate toy', 'index'))
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual([entry['branch'] for entry in state.left], [old])

    def test_a_challenge_that_is_not_sealed_stays_aside(self):
        self.agents = Agents(challenge_verdicts=('REVISE',))
        outcome = self.run_paper(max_rounds=1, until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn(f'challenge toy@{QUESTION}', outcome.merged)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual(state.skipped, [QUESTION])
        self.assertEqual(len(state.left), 1)
        left = state.left[0]
        self.assertIn(f'the challenge toy@{QUESTION} is not sealed',
                      left['why'])
        # Its draft is kept on its branch.
        self.assertIn(
            f'domains/toy/challenges/{QUESTION}.json',
            self.git('show', '--name-only', '--format=', left['branch']))
        self.assertIn(left['branch'], outcome.report)
        # The record of the paper keeps it, with the review on that branch.
        record = self.paper_record(outcome.branch)
        self.assertEqual(record['questions_not_sealed'], [QUESTION])
        (aside,) = record['aside']
        self.assertEqual(aside['unit'], f'toy@{QUESTION}')
        self.assertIn('VERDICT: REVISE', aside['review'])

    def test_an_interrupted_round_goes_on_from_its_branch(self):
        self.agents = Agents(researcher=fake_research.InOrder(
            fake_research.InterruptedResearcher(),
            fake_research.ScriptedResearcher(
                reviews=[('APPROVE', 'INCREMENTAL')], namespaced=True)))
        outcome = self.run_paper()
        self.assertIn('did not end', outcome.stopped)
        side = self.git('branch', '--show-current')
        self.assertTrue(side.startswith('agent/toy-research-'), side)
        self.assertTrue(
            interruption.find(self.root, delivery.Repository(self.root)))
        again = self.run_paper()
        self.assertTrue(again.complete, again.stopped)
        self.assertEqual(
            again.merged,
            (f'research toy:{CLAIM}', f'seal toy:{CLAIM}', 'index'))

    def test_a_review_run_by_hand_is_merged_by_the_next_run(self):
        self.agents = Agents(
            researcher=fake_research.ScriptedResearcher(reviews=[(
                'APPROVE', 'INCREMENTAL')],
                                                        namespaced=True,
                                                        review_exit_code=1))
        outcome = self.run_paper()
        self.assertIn('waits for its review', outcome.stopped)
        # The review, and only the review, run by hand on that branch, as
        # the message says.
        by_hand = fake_research.ScriptedResearcher(reviews=[('APPROVE',
                                                             'INCREMENTAL')],
                                                   namespaced=True)
        research.auto_research(
            self.root,
            'toy',
            research_outcome.ResearchOptions(deliver=delivery.COMMIT),
            environ=fake_repo.ENVIRON,
            executor=fake_repo.reporting(by_hand),
            git_runner=fake_repo.git_runner,
            log=self.lines.append)
        self.assertEqual(by_hand.tasks, [])
        self.assertEqual(len(by_hand.reviews), 1)
        # The next run of the paper starts no agent on that round, and merges
        # and seals its claim.
        later = fake_research.ScriptedResearcher(reviews=[('APPROVE',
                                                           'INCREMENTAL')],
                                                 namespaced=True)
        self.agents.researcher = later
        again = self.run_paper()
        self.assertTrue(again.complete, again.stopped)
        self.assertEqual(
            again.merged,
            (f'research toy:{CLAIM}', f'seal toy:{CLAIM}', 'index'))
        self.assertEqual((later.tasks, later.reviews), ([], []))

    def test_a_stage_line_in_an_agents_commit_is_not_merged(self):

        def mark(root):
            fake_repo.git(root, 'commit', '-q', '--amend', '-m',
                          f'Research.\n\n{paper_record.TRAILER}: manual')

        self.agents = Agents(
            researcher=fake_research.ScriptedResearcher(reviews=[(
                'APPROVE', 'INCREMENTAL')],
                                                        namespaced=True,
                                                        during_research=mark))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'has a LoopGT-Stage line'):
            self.run_paper()


class BudgetTest(PaperTestCase):
    """--budget stops a paper between stages, and the next run goes on."""

    def test_a_spent_budget_stops_the_paper_and_the_next_run_goes_on(self):
        outcome = self.run_paper(until='survey', budget=10)
        self.assertIn('the budget of 10 tokens is spent', outcome.stopped)
        self.assertFalse(outcome.complete)
        # The Setup is merged; the calibration did not start.
        self.assertEqual(outcome.merged, ('setup toy',))
        again = self.run_paper(until='survey')
        self.assertTrue(again.complete, again.stopped)
        self.assertIn('survey toy', again.merged)

    def test_a_budget_counts_only_the_runs_of_this_command(self):
        self.run_paper(until='setup')
        # The Setup's runs came before; this command starts none until the
        # calibration has spent what it spends.
        outcome = self.run_paper(until='survey', budget=10**6)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertTrue(
            any('of a budget of 1.0M tokens spent' in line
                for line in self.lines))


class ResearchTest(PaperTestCase):
    """Candidates, rounds and the owner's policy on grades."""

    def test_a_revised_claim_goes_round_by_round(self):
        self.agents = Agents(
            researcher=fake_research.ScriptedResearcher(reviews=[(
                'REVISE', 'SUBSTANTIVE'), ('APPROVE', 'SUBSTANTIVE')],
                                                        namespaced=True))
        outcome = self.run_paper()
        self.assertTrue(outcome.complete, outcome.stopped)
        # Two reviews of the claim; the survey's review is not one. Then a
        # second review, by another model, before the seal.
        self.assertEqual(len(self.agents.researcher.reviews), 2)
        self.assertEqual(self.agents.second_reviewer.calls, 1)
        self.assertEqual(self.status(), 'approved')
        self.assertIn('VERDICT: APPROVE', (self.root / 'results' / CLAIM /
                                           'review_second.md').read_text())

    def test_a_second_review_that_does_not_agree_leaves_the_seal_aside(self):
        self.agents = Agents(researcher=fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'SUBSTANTIVE')], namespaced=True))
        self.agents.second_reviewer = SecondReviewer('REVISE')
        outcome = self.run_paper()
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn(f'research toy:{CLAIM}', outcome.merged)
        self.assertNotIn(f'seal toy:{CLAIM}', outcome.merged)
        self.assertEqual(self.status(), 'candidate')
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertIn('nothing is sealed', state.left[-1]['why'])

    def test_a_known_claim_stays_aside_and_the_next_researcher_knows(self):
        known = fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')],
                                                 namespaced=True)
        self.agents = Agents(researcher=known)
        outcome = self.run_paper(candidates=2)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn(f'research toy:{CLAIM}', outcome.merged)
        state = paper_record.load_state(self.root, outcome.branch, 'toy')
        self.assertEqual(len(state.candidates), 2)
        first, second = state.candidates[0], state.candidates[1]
        self.assertFalse(first['merged'])
        self.assertIn('graded KNOWN', state.left[0]['why'])
        # The second Researcher was told where the first one's review is.
        self.assertIn(first['branch'], known.tasks[1])
        self.assertNotEqual(first['branch'], second['branch'])
        self.assertIn('not merged', outcome.report)
        self.assertFalse((self.root / 'results' / CLAIM).exists())
        # Not on main, but in the record of the paper: the claim and the
        # review that judged it known.
        claim = self.paper_record(outcome.branch)['candidates'][0]['claims'][0]
        self.assertEqual((claim['claim'], claim['grade']), (CLAIM, 'KNOWN'))
        self.assertTrue(claim['claim_text'])
        self.assertIn('SIGNIFICANCE: KNOWN', claim['review'])

    def test_a_round_with_problems_is_among_the_results(self):
        # The review lists a source it could not read, without its record.
        self.agents = Agents(researcher=fake_research.ScriptedResearcher(
            reviews=[('APPROVE', 'INCREMENTAL')],
            namespaced=True,
            review_body='## Unverified sources\n\n'
            '*   Q. Nobody, "An unread text" (1999).\n'))
        outcome = self.run_paper()
        self.assertFalse(outcome.complete)
        self.assertIn('has problems', outcome.stopped)
        results = outcome.report.split('## Do the results matter?')[1].split(
            '## What the machines checked')[0]
        self.assertNotIn('No research candidate yet', results)
        self.assertIn(f'`{CLAIM}`: APPROVE, graded INCREMENTAL, trust level',
                      results)
        self.assertIn('left aside on `agent/toy-research-', results)

    def test_a_round_with_no_claim_counts_as_a_candidate(self):
        self.agents = Agents(researcher=fake_research.NoClaimResearcher())
        outcome = self.run_paper()
        self.assertTrue(outcome.complete, outcome.stopped)
        candidates = paper_record.load_state(self.root, outcome.branch,
                                             'toy').candidates
        self.assertEqual(len(candidates), 1)
        entry = candidates[0]
        self.assertTrue(entry['no_claim'])
        self.assertIn('found no claim', outcome.report)
        # The record keeps the notes that say why, which notes/ does not.
        no_claim = self.paper_record(outcome.branch)['candidates'][0]
        self.assertIn('Candidate 1 is known', no_claim['no_claim'])


class _Remote:
    """A bare repository as ``origin``, and a runner that records gh."""

    def __init__(self, test: PaperTestCase):
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        test.addCleanup(temp_dir.cleanup)
        self.path = pathlib.Path(temp_dir.name) / 'origin.git'
        subprocess.run(
            ['git', 'init', '-q', '--bare', '-b', 'main',
             str(self.path)],
            check=True,
            env=git_fixture.environment())
        test.git('remote', 'add', 'origin', str(self.path))
        self._test = test
        self.gh = []

    def __call__(self, argv, cwd, env=None):
        argv = list(argv)
        if argv[0] == 'gh':
            self.gh.append(argv[1:3])
            if argv[1:3] == ['pr', 'create']:
                return 0, 'https://github.com/o/r/pull/9\n'
            return 0, ''
        if argv[:2] == ['git', 'push']:
            argv = ['git', '-c', 'user.name=Test', *argv[1:]]
            return delivery.run_subprocess(argv, cwd, git_fixture.environment())
        return fake_repo.git_runner(argv, cwd, env)

    def head(self, branch: str) -> str:
        """Returns the commit of a branch of origin."""
        return subprocess.run(['git', 'rev-parse', branch],
                              cwd=self.path,
                              check=True,
                              capture_output=True,
                              text=True,
                              env=git_fixture.environment()).stdout.strip()


class DeliveryTest(PaperTestCase):
    """The paper's branch on origin, and its pull request."""

    def setUp(self):
        super().setUp()
        self.remote = _Remote(self)
        self.push('main')

    def push(self, *refspecs: str) -> None:
        """Pushes to origin for real."""
        code, output = self.remote(['git', 'push', '-q', 'origin', *refspecs],
                                   self.root)
        self.assertEqual(code, 0, output)

    def test_a_draft_pull_request_that_is_ready_at_the_end(self):
        outcome = self.run_paper(git_runner=self.remote, deliver=delivery.PR)
        self.assertTrue(outcome.complete, outcome.stopped)
        head = self.git('rev-parse', outcome.branch)
        self.assertEqual(self.remote.head(outcome.branch), head)
        calls = self.remote.gh
        self.assertEqual(calls.count(['pr', 'create']), 1)
        self.assertGreater(calls.count(['pr', 'edit']), 3)
        self.assertEqual(calls[-1], ['pr', 'ready'])
        self.assertEqual(outcome.pull_request, 'https://github.com/o/r/pull/9')
        self.assertEqual(
            outcome.merge_command,
            f'gh pr merge 9 --merge --admin --match-head-commit {head}')

    def test_a_push_that_someone_else_made_stops_the_paper(self):
        first = self.run_paper(git_runner=self.remote,
                               deliver=delivery.PUSH,
                               until=paper.SETUP)
        self.assertTrue(first.complete, first.stopped)
        # Somebody else pushes to the paper's branch.
        self.git('switch', '-q', '-c', 'elsewhere', first.branch)
        (self.root / 'other.txt').write_text('Something.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Something else')
        self.push(f'elsewhere:{first.branch}')
        self.git('switch', '-q', first.branch)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'someone else pushed to it'):
            self.run_paper(git_runner=self.remote,
                           deliver=delivery.PUSH,
                           until=paper.CALIBRATE)

    def test_a_paper_redelivered_between_stages_goes_on(self):
        first = self.run_paper(git_runner=self.remote,
                               deliver=delivery.PUSH,
                               until=paper.SETUP)
        self.assertTrue(first.complete, first.stopped)
        self.git('switch', '-q', 'main')
        (self.root / 'other.txt').write_text('Merged elsewhere.\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Merge something else')
        self.push('main')
        redelivered = redelivery.redeliver(
            self.root,
            first.branch,
            environ=fake_repo.ENVIRON,
            build_runner=fake_repo.lean_from_proved_file,
            git_runner=self.remote,
            log=self.lines.append)
        self.assertTrue(redelivered.rebased)
        self.assertEqual(
            paper_record.read_state(self.root, first.branch).pushed,
            redelivered.head)
        # The next stage takes the push for the command's own.
        outcome = self.run_paper(git_runner=self.remote,
                                 deliver=delivery.PUSH,
                                 until=paper.CALIBRATE)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertIn('calibrate toy', outcome.merged)
        self.assertEqual(self.remote.head(outcome.branch),
                         self.git('rev-parse', outcome.branch))

    def test_a_paper_with_a_stage_in_progress_is_not_redelivered(self):
        first = self.run_paper(git_runner=self.remote,
                               deliver=delivery.PUSH,
                               until=paper.SETUP)
        state = paper_record.read_state(self.root, first.branch)
        state.in_progress = {
            'branch': 'agent/toy-calibration-1202-1000',
            'stage': 'calibrate toy'
        }
        paper_record.save_state(self.root, state)
        with self.assertRaisesRegex(delivery.DeliveryError,
                                    'stage in progress'):
            redelivery.redeliver(self.root,
                                 first.branch,
                                 environ=fake_repo.ENVIRON,
                                 git_runner=self.remote,
                                 log=self.lines.append)
        self.assertEqual(self.remote.head(first.branch),
                         self.git('rev-parse', first.branch))

    def test_main_that_moved_is_brought_in_at_the_end(self):
        first = self.run_paper(git_runner=self.remote,
                               deliver=delivery.PUSH,
                               until=paper.SETUP)
        # main gets a seal of another unit, which conflicts with the seal
        # of the paper's Setup, and a line of the Lean root file.
        self.git('switch', '-q', 'main')
        found = freeze.read_lock(self.root)
        (self.root / 'other.txt').write_text('Sealed elsewhere.\n')
        freeze.write_lock(
            self.root,
            freeze.Lock(
                found.schema, {
                    **found.units, 'other': {
                        'files': {
                            'other.txt': freeze.digest(self.root / 'other.txt')
                        },
                        'imports': {}
                    }
                }, found.attestations))
        root_file = self.root / 'lean' / 'LoopGT.lean'
        root_file.parent.mkdir(exist_ok=True)
        text = root_file.read_text() if root_file.is_file() else 'module\n\n'
        root_file.write_text(text + 'public import LoopGT.Domains.Other\n')
        self.git('add', '-A')
        self.git('commit', '-q', '-m', 'Seal another unit')
        self.push('main')
        self.git('switch', '-q', first.branch)
        outcome = self.run_paper(git_runner=self.remote,
                                 deliver=delivery.PUSH,
                                 until=paper.CALIBRATE)
        self.assertTrue(outcome.complete, outcome.stopped)
        main = self.git('rev-parse', 'origin/main')
        self.assertEqual(self.git('merge-base', main, outcome.branch), main)
        units = freeze.read_seals(self.root)
        self.assertIn('other', units)
        self.assertIn('toy', units)
        self.assertIn('LoopGT.Domains.Other', root_file.read_text())
        self.assertTrue(
            any('resolved sealed.lock' in line for line in self.lines),
            self.lines)
        self.assertEqual(self.stages(outcome.branch),
                         ['setup toy', 'index', 'calibrate toy', 'index'])
        self.assertEqual(self.remote.head(outcome.branch),
                         self.git('rev-parse', outcome.branch))


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class ChallengeNeedsTest(fake_repo.TestCase):
    """What the report of a paper says of its challenges for a person."""

    def test_stale_and_uncalibrated_challenges_need_a_person(self):
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        fake_repo.write_question(self.root)
        # A challenge sealed with no calibration, as a seal with the build
        # skipped leaves it.
        fake_repo.write_challenge(
            self.root, record=fake_repo.challenge_record(calibrated=False))
        seal.seal(self.root,
                  'toy@worst_ratio',
                  fake_repo.review(self.root, 'toy@worst_ratio').run_id,
                  skip_build=True)
        # A second challenge rests on the Setup, which its owner then sealed
        # again on another text: the challenge is stale.
        fake_repo.write_question(self.root, question='other_ratio', number=2)
        fake_repo.write_challenge(self.root, question='other_ratio')
        lean = self.root / 'lean/LoopGT/Domains/Toy/Challenges/OtherRatio.lean'
        lean.write_text('module\n\npublic import LoopGT.Domains.Toy.Setup\n\n' +
                        lean.read_text().removeprefix('module\n\n'))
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
        needs = paper_record.report(
            self.root, delivery.Repository(self.root, fake_repo.git_runner),
            paper_record.State('paper/toy-1201-0000',
                               'toy')).split('## Needs a person')[1]
        self.assertIn(
            '*   The challenge `other_ratio` is stale: '
            'lean/LoopGT/Domains/Toy/Setup.lean, which it imports, changed '
            'after its seal.', needs)
        # The owner calibrates it: no pipeline calibrates a sealed challenge.
        self.assertIn(
            '*   The challenge `worst_ratio` is not calibrated: '
            'toy@worst_ratio has no calibration: domains/toy/challenges/'
            'worst_ratio/calibration.json does not exist. The owner records '
            'its calibration with `attest` (`docs/review_modes.md`, "What '
            '`attest` requires").', needs)


if __name__ == '__main__':
    unittest.main()
