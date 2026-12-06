"""Tests for loopgt.pipelines.scout with a scripted Reviewer, and for the
owner's questions that ``auto-paper --questions`` hands to its survey."""

import pathlib
import shutil
import tempfile
import unittest

from loopgt.core import seal
from loopgt.pipelines import paper
from loopgt.pipelines import paper_record
from loopgt.pipelines import pipeline
from loopgt.pipelines import scout
from loopgt.pipelines import survey
from tests import fake_repo
from tests.pipelines import paper_test

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_FOLDER = 'notes/sources/toy'
_QUESTIONS_FILE = 'notes/questions.md'
_QUESTIONS = ('# Open questions\n\n1.  Is the price of anarchy of the toy '
              'games below 2?\n')
_SEED = 'smith_2010_bounds.pdf'
_COMMAND = (f'python -m loopgt auto-paper toy --source {_FOLDER}/{_SEED} '
            f'--questions {_QUESTIONS_FILE}')


def _report(command=_COMMAND, sections=scout.SECTIONS):
    """Returns a report with these sections and this command."""
    parts = ['# Sources for `toy`']
    for title in sections:
        body = (f'```bash\n{command}\n```'
                if title == scout.NEXT_COMMAND else 'Text.')
        parts.append(f'## {title}\n\n{body}')
    return '\n\n'.join(parts) + '\n'


class _Scout:
    """Plays the Reviewer of a scout.

    Attributes:
        prompt: Its prompt, or None if it did not start.
        env: Its environment.
    """

    def __init__(self, files=None, report=None, during=None, exit_code=0):
        """Initializes the stand-in.

        Args:
            files: The texts it fetches, by name; the seed paper if None.
            report: The report it writes; '' writes none.
            during: What it does, given the root, after it wrote them.
            exit_code: Its exit code.
        """
        self._files = {_SEED: b'%PDF-1.5\n'} if files is None else files
        self._report = _report() if report is None else report
        self._during = during
        self._exit_code = exit_code
        self.prompt = None
        self.env = None

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.prompt = (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text()
        self.env = dict(env)
        for name, content in self._files.items():
            (cwd / _FOLDER / name).write_bytes(content)
        if self._report:
            (cwd / _FOLDER / scout.REPORT_NAME).write_text(self._report)
        if self._during:
            self._during(cwd)
        return self._exit_code


def _write_questions(root):
    path = root / _QUESTIONS_FILE
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(_QUESTIONS)
    return path


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class ScoutTest(fake_repo.TestCase):
    """A scout, and what it leaves."""

    def setUp(self):
        super().setUp()
        fake_repo.init_git(self.root)
        self.questions = _write_questions(self.root)

    def git(self, *args):
        """Runs git in the repository."""
        return fake_repo.git(self.root, *args)

    def scout(self, agent, domain='toy', questions=None, **options):
        """Runs a scout."""
        return scout.scout(self.root,
                           domain,
                           str(questions or self.questions),
                           scout.ScoutOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=agent,
                           git_runner=fake_repo.git_runner,
                           log=lambda message: None)

    def test_it_leaves_the_sources_the_report_and_the_command(self):
        head = self.git('rev-parse', 'HEAD')
        outcome = self.scout(_Scout())
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.questions, _QUESTIONS_FILE)
        self.assertEqual(outcome.fetched, (f'{_FOLDER}/{_SEED}',))
        self.assertEqual((outcome.seed, outcome.seed_found),
                         (f'{_FOLDER}/{_SEED}', True))
        self.assertEqual(outcome.command, _COMMAND)
        self.assertEqual(outcome.report, f'{_FOLDER}/scout.md')
        self.assertFalse(outcome.voided)
        # The run is kept as a blind review's is: in runs/, with its report.
        self.assertEqual(outcome.kept, f'runs/{outcome.run_id}/scout.md')
        self.assertEqual((self.root / outcome.kept).read_text(), _report())
        self.assertEqual(
            pipeline.read_record(self.root, outcome.run_id)['role'], 'reviewer')
        # Nothing is committed, and git sees no change.
        self.assertEqual(self.git('rev-parse', 'HEAD'), head)
        self.assertEqual(self.git('status', '--porcelain'), '')

    def test_task_holds_the_questions_and_the_line_to_write(self):
        agent = _Scout()
        self.scout(agent)
        self.assertEqual(agent.env['LOOPGT_ROLE'], 'reviewer')
        for text in ('This run is a scout, not a review: follow '
                     'agents/prompts/scout.md in place of the procedure of '
                     'your role file', f'from {_QUESTIONS_FILE}',
                     f'Read nothing under notes/ but {_FOLDER}/',
                     'Commit nothing', 'never end your turn',
                     f'python -m loopgt auto-paper toy --source {_FOLDER}/'
                     f'<file name> --questions {_QUESTIONS_FILE}'):
            self.assertIn(text, agent.prompt)
        self.assertTrue(agent.prompt.rstrip().endswith(_QUESTIONS.strip()))
        self.assertTrue((_REPO_ROOT / scout.PROMPT).is_file())

    def test_a_seed_paper_to_fetch_by_hand(self):
        outcome = self.scout(_Scout(files={}))
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.fetched, ())
        self.assertEqual((outcome.seed, outcome.seed_found),
                         (f'{_FOLDER}/{_SEED}', False))
        self.assertEqual(outcome.command, _COMMAND)

    def test_texts_that_were_there_are_not_fetched(self):
        folder = self.root / _FOLDER
        folder.mkdir(parents=True)
        (folder / 'jones_2012_gaps.pdf').write_bytes(b'%PDF-1.4\n')
        (folder / scout.REPORT_NAME).write_text('An earlier report.\n')
        outcome = self.scout(_Scout())
        self.assertEqual(outcome.problems, ())
        self.assertEqual(outcome.fetched, (f'{_FOLDER}/{_SEED}',))

    def test_a_report_that_the_run_did_not_write(self):
        report = self.root / _FOLDER / scout.REPORT_NAME
        for earlier in ('', _report()):
            with self.subTest(earlier=earlier):
                if earlier:
                    report.write_text(earlier)
                outcome = self.scout(_Scout(report=''))
                self.assertEqual(
                    outcome.problems,
                    (f'the run wrote no {_FOLDER}/{scout.REPORT_NAME}',))
                self.assertEqual((outcome.kept, outcome.command), ('', ''))

    def test_a_report_that_does_not_fit(self):
        sections = scout.SECTIONS[1:]
        outcome = self.scout(_Scout(report=_report(sections=sections)))
        self.assertEqual(
            outcome.problems,
            (f'{_FOLDER}/scout.md: it has no section "Seed paper"',))
        self.assertEqual(outcome.command, _COMMAND)
        outcome = self.scout(
            _Scout(report=_report(_COMMAND.replace('notes/', 'other/', 1))))
        self.assertEqual(len(outcome.problems), 1)
        self.assertIn('names no file in notes/sources/toy/',
                      outcome.problems[0])
        self.assertEqual((outcome.seed, outcome.command), ('', ''))
        self.assertTrue(outcome.kept)

    def test_what_the_run_may_not_do(self):

        def outside(cwd):
            (cwd / 'other.md').write_text('Not a source.\n')

        def commit(cwd):
            (cwd / 'verifier.md').write_text('A note.\n')
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', 'A commit.')

        cases = (
            (_Scout(during=outside),
             'changed files outside notes/sources/: other.md'),
            (_Scout(during=commit), 'committed or switched branches'),
            (_Scout(exit_code=1), 'ended with status "failed"'),
        )
        for agent, problem in cases:
            with self.subTest(problem=problem):
                outcome = self.scout(agent)
                self.assertEqual(len(outcome.problems), 1, outcome.problems)
                self.assertIn(problem, outcome.problems[0])
                self.assertFalse(outcome.voided)
            self.git('clean', '-fdq')
            (self.root / _FOLDER / scout.REPORT_NAME).unlink()

    def test_a_voided_run(self):

        def touch_frozen(cwd):
            (cwd / 'verifier.py').unlink()
            (cwd / 'verifier.py').write_text('# changed\n')

        outcome = self.scout(_Scout(during=touch_frozen))
        self.assertTrue(outcome.voided)
        self.assertIn('was voided: it changed verifier.py', outcome.problems[0])

    def test_what_is_refused_before_the_run(self):
        fake_repo.write_domain(self.root, 'sealed')
        review_run = fake_repo.review(self.root, 'sealed').run_id
        seal.seal(self.root, 'sealed', review_run, skip_build=True)
        empty = self.root / 'notes' / 'empty.md'
        empty.write_text('\n')
        with tempfile.TemporaryDirectory() as elsewhere:
            outside = _write_questions(pathlib.Path(elsewhere))
            cases = (
                ('Toy', None, 'not a valid domain name'),
                ('sealed', None, 'the Setup of sealed is sealed or frozen'),
                ('toy', empty, 'holds no question'),
                ('toy', outside, 'is outside the repository'),
                ('toy', self.root / 'notes' / 'none.md', 'cannot read'),
            )
            for domain, questions, message in cases:
                with self.subTest(message=message):
                    agent = _Scout()
                    with self.assertRaisesRegex(pipeline.PipelineError,
                                                message):
                        self.scout(agent, domain, questions)
                    self.assertIsNone(agent.prompt)


class ReadReportTest(unittest.TestCase):
    """The command at the end of a report."""

    def read(self, command):
        """Returns what ``read_report`` finds for a report's command."""
        return scout.read_report(_report(command), 'toy', _QUESTIONS_FILE)

    def test_the_command_that_the_task_gives(self):
        self.assertEqual(self.read(_COMMAND),
                         (f'{_FOLDER}/{_SEED}', _COMMAND, []))
        # Spacing differs, the words do not.
        self.assertEqual(
            self.read(_COMMAND.replace(' --', '  --'))[1], _COMMAND)

    def test_commands_that_do_not_fit(self):
        cases = (
            ('', 'holds 0 lines'),
            (f'{_COMMAND}\n{_COMMAND}', 'holds 2 lines'),
            (_COMMAND + " '", 'does not parse'),
            (_COMMAND.replace(_SEED, "'a b.pdf'"), 'names no file'),
            (_COMMAND.replace(_SEED, '../x.pdf'), 'names no file'),
            (_COMMAND.replace(_QUESTIONS_FILE, 'notes/other.md'),
             'is not the one its task gives'),
            (_COMMAND + ' --deliver pr', 'is not the one its task gives'),
        )
        for command, problem in cases:
            with self.subTest(command=command):
                seed, found, problems = self.read(command)
                self.assertEqual((seed, found), ('', ''))
                self.assertEqual(len(problems), 1, problems)
                self.assertIn(problem, problems[0])


class PaperQuestionsTest(paper_test.PaperTestCase):
    """``auto-paper --questions``: the questions of every survey."""

    def test_the_survey_considers_them_and_its_review_does_not_see_them(self):
        questions = _write_questions(self.root)
        tasks = []
        surveyor = self.agents.surveyor

        def survey_run(argv, cwd, env, stdin):
            tasks.append(
                (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
            return surveyor(argv, cwd, env, stdin)

        self.agents.surveyor = survey_run
        first = self.run_paper(until=paper.CALIBRATE, questions=str(questions))
        self.assertTrue(first.complete, first.stopped)
        state = paper_record.read_state(self.root, first.branch)
        self.assertEqual(state.questions, _QUESTIONS_FILE)
        # The paper keeps the file, so a later run needs no --questions.
        outcome = self.run_paper(until=paper.SURVEY)
        self.assertIn('survey toy', outcome.merged)
        self.assertTrue(tasks[0].rstrip().endswith(_QUESTIONS.strip()))
        self.assertIn('The owner asks you to consider the questions', tasks[0])
        self.assertNotIn('price of anarchy',
                         self.agents.survey_reviewer.tasks[0])
        # The published prompt of the survey's run holds them.
        run = paper_record.read_state(self.root,
                                      outcome.branch).runs['survey toy'][0]
        self.assertIn(
            'price of anarchy',
            self.git('show',
                     f'{outcome.branch}:domains/toy/runs/{run}/prompt.md'))

    def test_a_file_that_cannot_be_read_opens_no_paper(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'cannot read'):
            self.run_paper(questions=str(self.root / 'notes' / 'none.md'))
        self.assertEqual(self.git('branch', '--show-current'), 'main')
        self.assertEqual(self.git('branch', '--list', 'paper/*'), '')


class ReadQuestionsTest(fake_repo.TestCase):
    """The file of the owner's questions."""

    def test_a_file_in_the_repository(self):
        path = _write_questions(self.root)
        self.assertEqual(survey.read_questions(self.root, str(path)),
                         (_QUESTIONS_FILE, _QUESTIONS))

    def test_a_long_file_or_one_that_is_not_text(self):
        path = self.root / _QUESTIONS_FILE
        path.parent.mkdir(parents=True)
        path.write_text('x' * (survey.MAX_QUESTIONS + 1))
        with self.assertRaisesRegex(pipeline.PipelineError, 'more than'):
            survey.read_questions(self.root, str(path))
        path.write_bytes(b'\xff\xfe\x00')
        with self.assertRaisesRegex(pipeline.PipelineError, 'cannot read'):
            survey.read_questions(self.root, str(path))


if __name__ == '__main__':
    unittest.main()
