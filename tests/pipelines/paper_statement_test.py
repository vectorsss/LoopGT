"""Tests for loopgt.pipelines.paper_statement: a paper that starts from a
statement, with scripted agents."""

import hashlib
import json
import pathlib
import unittest

from loopgt.core import seal
from loopgt.pipelines import estimate
from loopgt.pipelines import literature
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import setup
from loopgt.records import frontier
from loopgt.records import questions
from loopgt.records import statement
from tests.pipelines import paper_test

QUESTION = paper_test.QUESTION
_FILE = f'notes/{QUESTION}.md'
_FOLDER = 'notes/sources/toy'
_REPORT_FILE = f'{_FOLDER}/{QUESTION}_literature.md'
_TEXT = ('# The worst ratio of the toy games\n\n## Question\n\nHow large can '
         'the ratio of a toy game be?\n\n## Definitions\n\nThe ratio of a toy '
         'game is its cost over the least cost.\n\n## Answered when\n\nA lower '
         'bound above $1$, or an upper bound below $2$.\n\n## Hints\n\nUse '
         'the potential.\n')
_LOWER = '$1$: A. Smith, *Bounds*, https://doi.org/10.1000/bounds, Theorem 1.'
_UPPER = '$2$: A. Smith, *Bounds*, https://doi.org/10.1000/bounds, Theorem 2.'
_SEARCH = 'This run is a search of the literature'


def _report(answered='no', upper=_UPPER):
    """Returns a report on the literature of the question."""
    bodies = {
        literature.ANSWERED: f'ANSWERED: {answered}\n\nSmith asks it.',
        literature.LOWER: _LOWER,
        literature.UPPER: upper,
    }
    return '\n\n'.join([f'# Literature for `{QUESTION}`'] + [
        f'## {title}\n\n{bodies.get(title, "Text.")}'
        for title in literature.SECTIONS
    ]) + '\n'


class _Agents(paper_test.Agents):
    """The agents of a paper, and the Reviewer that searches the literature.

    Attributes:
        searches: The prompt of each search, in order.
    """

    def __init__(self, **arguments):
        super().__init__(**arguments)
        # The report that the Reviewer writes; None writes none.
        self.report = _report()
        # The exit code of the Reviewer's run.
        self.exit_code = 0
        self.searches = []

    def __call__(self, argv, cwd, env, stdin):
        prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        if env['LOOPGT_ROLE'] != 'reviewer' or _SEARCH not in prompt:
            return super().__call__(argv, cwd, env, stdin)
        self.roles.append('literature')
        self.searches.append(prompt)
        if self.report is not None:
            (cwd / _REPORT_FILE).write_text(self.report)
        return self.exit_code


class _StatementTestCase(paper_test.PaperTestCase):
    """A repository with no domain, a statement file and its agents."""

    def setUp(self):
        super().setUp()
        self.agents = _Agents()
        self.file = self.root / _FILE
        self.file.parent.mkdir(parents=True, exist_ok=True)
        self.file.write_text(_TEXT)

    def run_statement(self, **options) -> paper.PaperOutcome:
        """Runs auto-paper on the statement."""
        options.setdefault('statement', str(self.file))
        return self.run_paper(source=None, **options)

    def show(self, branch: str, path: str) -> str:
        """Returns a file of a branch."""
        return self.git('show', f'{branch}:{path}')


class StatementPaperTest(_StatementTestCase):
    """From a statement to its sealed challenge."""

    def test_the_question_goes_to_its_sealed_challenge(self):
        outcome = self.run_statement(until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(
            self.stages(outcome.branch)[:4], [
                'setup toy', 'calibrate toy', 'survey toy',
                f'challenge toy@{QUESTION}'
            ])
        self.assertEqual(seal.level(self.root, f'toy@{QUESTION}'), seal.AGENT)
        # The search comes first, and no survey and no research run.
        self.assertEqual(self.agents.roles[0], 'literature')
        self.assertNotIn('researcher', self.agents.roles)
        self.assertEqual(len(self.agents.searches), 1)

    def test_the_agents_before_the_solvers_never_see_the_hints(self):
        outcome = self.run_statement(until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        search = self.agents.searches[0]
        self.assertIn('How large can the ratio of a toy game be?', search)
        self.assertNotIn('potential', search)
        tasks = self.agents.setup.tasks + self.agents.challenge.tasks
        self.assertTrue(tasks)
        for task in tasks:
            self.assertNotIn('potential', task)
            self.assertNotIn(_FILE, task)
        self.assertNotIn('potential', (self.root / _FOLDER /
                                       f'{QUESTION}_statement.md').read_text())
        self.assertNotIn('potential',
                         self.show(outcome.branch, frontier.path('toy')))

    def test_the_setup_is_made_for_the_statement(self):
        outcome = self.run_statement(until=paper.SETUP)
        self.assertTrue(outcome.complete, outcome.stopped)
        tasks = self.agents.setup.tasks
        self.assertEqual(self.agents.setup.roles, ['modeler', 'setup_reviewer'])
        modeler = tasks[0]
        for task in tasks:
            self.assertIn(f'{_FOLDER}/{QUESTION}_statement.md', task)
            self.assertIn(_REPORT_FILE, task)
            self.assertIn(setup.STATEMENT_NOTE, task)
        self.assertIn('the value of a small instance', modeler)
        record = self.paper_record(outcome.branch)
        self.assertEqual(record['source']['name'], f'{QUESTION}_statement.md')

    def test_the_question_is_listed_as_its_owner_states_it(self):
        outcome = self.run_statement(until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        listed = self.show(outcome.branch, frontier.path('toy'))
        self.assertEqual(frontier.problems(listed), [])
        self.assertEqual(frontier.ids(listed),
                         [('The worst ratio of the toy games', QUESTION)])
        part = frontier.question_part(listed, QUESTION, frontier.QUESTION_PART)
        self.assertIn('How large can the ratio of a toy game be?', part)
        self.assertIn('Answered when:\n\nA lower bound above $1$', part)
        self.assertIn(statement.OWNER_LINE, part)
        self.assertEqual(
            frontier.question_part(listed, QUESTION, 'Lower bound'), _LOWER)
        self.assertEqual(
            frontier.question_part(listed, QUESTION, 'Upper bound'), _UPPER)
        register = json.loads(self.show(outcome.branch, questions.path('toy')))
        self.assertEqual(register[QUESTION]['status'], questions.OPEN)
        # The stage is one commit of the open questions and of the record of
        # the search's run.
        state = paper_record.read_state(self.root, outcome.branch)
        (run,) = state.runs['survey toy']
        self.assertEqual(state.statement, {
            'file': _FILE,
            'question': QUESTION,
            'literature': run
        })
        self.assertIn(
            _SEARCH,
            self.show(outcome.branch, f'domains/toy/runs/{run}/prompt.md'))

    def test_the_statement_is_kept_with_its_question(self):
        before = self.run_statement(until=paper.CALIBRATE)
        self.assertTrue(before.complete, before.stopped)
        copy = f'{_FOLDER}/{QUESTION}_statement.md'
        kept = statement.path('toy', QUESTION)
        # Before the question is listed, the paper names the copy that the
        # agents read.
        self.assertIn(f'built by `auto-paper` from `{copy}`', before.report)
        outcome = self.run_paper(source=None, until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        # The commit that lists the question holds its statement, without
        # the hints, where the domain keeps it.
        public = statement.parse(_FILE, _TEXT).public()
        self.assertEqual(self.show(outcome.branch, kept), public.strip())
        self.assertNotIn('potential', public)
        (listing,) = self.git('log', outcome.branch, '--format=%H', '--grep',
                              f'^List {QUESTION} from its statement').split()
        self.assertEqual(
            sorted(
                self.git('show', '--name-only', '--format=', listing).split()),
            sorted([frontier.path('toy'),
                    questions.path('toy'), kept]))
        # From then on the record and the report name the kept file, which
        # has the name and the text of the copy.
        self.assertEqual(
            self.paper_record(outcome.branch)['source'], {
                'name': f'{QUESTION}_statement.md',
                'sha256': hashlib.sha256(public.encode()).hexdigest(),
                'description': None
            })
        self.assertEqual(
            self.paper_record(before.branch)['source'],
            self.paper_record(outcome.branch)['source'])
        self.assertIn(f'built by `auto-paper` from `{kept}`', outcome.report)

    def test_the_paper_keeps_its_statement_and_does_not_search_again(self):
        first = self.run_statement(until=paper.CALIBRATE)
        self.assertTrue(first.complete, first.stopped)
        self.assertNotIn('survey toy', self.stages(first.branch))
        outcome = self.run_paper(source=None, until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.branch, first.branch)
        self.assertIn(f'challenge toy@{QUESTION}', outcome.merged)
        self.assertEqual(len(self.agents.searches), 1)
        # Done: another run starts nothing.
        roles = list(self.agents.roles)
        again = self.run_paper(source=None, until=paper.CHALLENGES)
        self.assertTrue(again.complete, again.stopped)
        self.assertEqual(self.agents.roles, roles)

    def test_no_research_follows(self):
        outcome = self.run_statement()
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertNotIn('researcher', self.agents.roles)
        self.assertFalse([
            line for line in self.stages(outcome.branch) if 'research' in line
        ])


class StopTest(_StatementTestCase):
    """Where a paper of a statement stops."""

    def test_an_answered_question_is_not_modelled(self):
        self.agents.report = _report(answered='yes')
        outcome = self.run_statement()
        self.assertFalse(outcome.complete)
        self.assertIn(f'the literature answers the question {QUESTION}',
                      outcome.stopped)
        self.assertIn(_REPORT_FILE, outcome.stopped)
        self.assertEqual(self.agents.roles, ['literature'])
        self.assertEqual(self.stages(outcome.branch), [])
        # The next run reads the report again and stops as before.
        again = self.run_paper(source=None)
        self.assertIn('the literature answers', again.stopped)
        self.assertEqual(self.agents.roles, ['literature'])

    def test_a_report_with_problems_stops_until_it_is_corrected(self):
        self.agents.report = _report(upper='$2$: Smith, Theorem 2.')
        outcome = self.run_statement(until=paper.SURVEY)
        self.assertFalse(outcome.complete)
        self.assertIn('has problems', outcome.stopped)
        self.assertIn('"Upper bound" names no source', outcome.stopped)
        self.assertEqual(self.agents.roles, ['literature'])
        # Its owner corrects the report by hand: no second search.
        (self.root / _REPORT_FILE).write_text(_report())
        outcome = self.run_paper(source=None, until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(self.agents.roles.count('literature'), 1)
        self.assertIn('survey toy', outcome.merged)

    def test_a_deleted_report_is_searched_again(self):
        self.agents.report = _report(upper='$2$: Smith, Theorem 2.')
        self.run_statement(until=paper.SURVEY)
        (self.root / _REPORT_FILE).unlink()
        self.agents.report = _report()
        outcome = self.run_paper(source=None, until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(self.agents.roles.count('literature'), 2)

    def test_a_run_without_a_report_stops(self):
        self.agents.report = None
        outcome = self.run_statement()
        self.assertFalse(outcome.complete)
        self.assertIn(f'the run wrote no {_REPORT_FILE}', outcome.stopped)
        self.assertEqual(self.agents.roles, ['literature'])

    def test_the_report_of_a_run_that_failed_counts_for_nothing(self):
        self.agents.exit_code = 1
        outcome = self.run_statement(until=paper.SURVEY)
        self.assertFalse(outcome.complete)
        self.assertIn('ended with status', outcome.stopped)
        self.assertIn('Run auto-paper again to search again', outcome.stopped)
        self.assertEqual(self.agents.roles, ['literature'])
        # Its report, sound as it reads, is not the question's report.
        self.assertFalse((self.root / _REPORT_FILE).exists())
        state = paper_record.read_state(self.root, outcome.branch)
        self.assertIsNone(state.statement['literature'])
        (failed,) = state.runs['survey toy']
        self.assertTrue((self.root / 'runs' / failed /
                         f'{QUESTION}_literature.md').is_file())
        # So the next run searches again, and lists what that search found.
        self.agents.exit_code = 0
        outcome = self.run_paper(source=None, until=paper.SURVEY)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(self.agents.roles.count('literature'), 2)
        state = paper_record.read_state(self.root, outcome.branch)
        self.assertEqual(state.runs['survey toy'][0], failed)
        self.assertEqual(state.statement['literature'],
                         state.runs['survey toy'][-1])
        self.assertNotEqual(state.statement['literature'], failed)

    def test_the_agents_of_the_setup_get_the_statement_as_it_is_now(self):
        self.agents.report = _report(upper='$2$: Smith, Theorem 2.')
        self.run_statement(until=paper.SURVEY)
        public = self.root / _FOLDER / f'{QUESTION}_statement.md'
        self.assertIn('its cost over the least cost', public.read_text())
        # The owner corrects the report and a word of the statement.
        (self.root / _REPORT_FILE).write_text(_report())
        self.file.write_text(_TEXT.replace('least cost', 'optimal cost'))
        public.unlink()
        outcome = self.run_paper(source=None, until=paper.SETUP)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(self.agents.roles.count('literature'), 1)
        self.assertIn('its cost over the optimal cost', public.read_text())
        self.assertNotIn('potential', public.read_text())


class OptionsTest(_StatementTestCase):
    """What goes with a statement, and what does not."""

    def test_a_statement_goes_without_a_source_and_a_survey(self):
        for options in ({
                'source': 'papers/toy.pdf'
        }, {
                'survey': True
        }, {
                'questions': _FILE
        }):
            with self.assertRaisesRegex(pipeline.PipelineError,
                                        '--statement goes without'):
                self.run_paper(statement=str(self.file),
                               **{
                                   'source': None,
                                   **options
                               })
        self.assertEqual(self.git('branch', '--list', 'paper/*'), '')

    def test_a_file_that_is_no_statement_opens_no_paper(self):
        self.file.write_text(_TEXT.replace('## Answered when', '## Answer'))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'has the section "Answer"'):
            self.run_statement()
        with self.assertRaisesRegex(pipeline.PipelineError, 'cannot read'):
            self.run_statement(statement=str(self.root / 'notes' / 'none.md'))
        outside = pathlib.Path(self.root).parent / f'{QUESTION}.md'
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'outside the repository'):
            self.run_statement(statement=str(outside))
        self.assertEqual(self.git('branch', '--show-current'), 'main')
        self.assertEqual(self.git('branch', '--list', 'paper/*'), '')

    def test_a_paper_takes_one_statement(self):
        first = self.run_statement(until=paper.SETUP)
        self.assertTrue(first.complete, first.stopped)
        other = self.root / 'notes' / 'another_gap.md'
        other.write_text(_TEXT)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'a paper takes one statement'):
            self.run_statement(statement=str(other))
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'is the paper of a statement'):
            self.run_paper(source='papers/toy.pdf')

    def test_a_paper_of_a_source_takes_no_statement(self):
        self.agents = _Agents()
        first = self.run_paper(until=paper.SETUP)
        self.assertTrue(first.complete, first.stopped)
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'is the paper of a source'):
            self.run_statement()


class ExistingDomainTest(_StatementTestCase):
    """A statement about a domain that has its model."""

    def setUp(self):
        super().setUp()
        first = self.run_paper(until=paper.CALIBRATE)
        self.assertTrue(first.complete, first.stopped)
        self.git('switch', '-q', 'main')
        self.git('merge', '-q', '--ff-only', first.branch)
        self.git('branch', '-q', '-D', first.branch)
        self.agents = _Agents()

    def test_the_model_stays_and_the_question_joins_it(self):
        outcome = self.run_statement(until=paper.CHALLENGES)
        self.assertTrue(outcome.complete, outcome.stopped)
        self.assertEqual(outcome.merged, (
            'survey toy',
            f'challenge toy@{QUESTION}',
        ) + outcome.merged[2:])
        self.assertEqual(self.agents.roles[0], 'literature')
        self.assertEqual(self.agents.setup.roles, [])
        self.assertEqual(seal.level(self.root, f'toy@{QUESTION}'), seal.AGENT)

    def test_a_question_that_a_list_has_opens_no_paper(self):
        first = self.run_statement(until=paper.SURVEY)
        self.assertTrue(first.complete, first.stopped)
        self.git('switch', '-q', 'main')
        self.git('merge', '-q', '--ff-only', first.branch)
        self.git('branch', '-q', '-D', first.branch)
        roles = list(self.agents.roles)
        with self.assertRaisesRegex(
                pipeline.PipelineError,
                f'`{QUESTION}` is in domains/toy/questions.json already'):
            self.run_statement()
        self.assertEqual(self.agents.roles, roles)
        self.assertEqual(self.git('branch', '--show-current'), 'main')
        self.assertEqual(self.git('branch', '--list', 'paper/*'), '')

    def test_the_estimate_counts_one_question(self):
        options = paper.PaperOptions(statement=str(self.file),
                                     until=paper.SOLVE,
                                     auto_solve=True,
                                     solvers=2,
                                     solve_rounds=1)
        rows = {
            row.kind: row for row in estimate.plan(self.root, 'toy', options)
        }
        self.assertEqual({
            kind: row.count for kind, row in rows.items()
        }, {
            estimate.SETUP: 0,
            estimate.CALIBRATE: 0,
            estimate.SURVEY: 1,
            estimate.CHALLENGE: 1,
            estimate.SOLVE: 2,
        })
        self.assertIn('priced as a survey', rows[estimate.SURVEY].note)


if __name__ == '__main__':
    unittest.main()
