"""Tests for loopgt.pipelines.survey with a scripted Researcher."""

import json
import pathlib
import shutil
import unittest

from loopgt.core import seal
from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import pipeline
from loopgt.pipelines import survey
from loopgt.pipelines import survey_review
from loopgt.records import frontier
from loopgt.records import questions
from tests import fake_repo
from tests import fake_survey
from tests.records import frontier_test

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
_FILE = 'domains/toy/frontier.md'
_REGISTER = 'domains/toy/questions.json'


def _record(number, title, status=questions.OPEN, **fields):
    return {
        'number': number,
        'title': title,
        'listed': '2026-11-24',
        'status': status,
        **fields
    }


# The register of frontier_test.GOOD, with a third question that it drops.
_LISTED = {
    'the_gap': _record(1, 'The gap'),
    'another_gap': _record(2, 'Another gap'),
    'dropped_gap': _record(3, 'A dropped gap'),
}


class ScriptedSurveyor:
    """Writes the open questions and commits, or misbehaves as told.

    Attributes:
        tasks: The prompt of each run.
        envs: The environment of each run.
    """

    def __init__(self,
                 text=frontier_test.GOOD,
                 contents=None,
                 commits=((_FILE,),),
                 leave=(),
                 switch=None,
                 touch_frozen=False,
                 exit_code=0):
        """Initializes the stand-in.

        Args:
            text: What it writes to every file.
            contents: What it writes to particular files instead, by name.
            commits: The files of each commit, in order. A file prefixed
                with '-' is deleted instead.
            leave: Files it writes after the last commit.
            switch: A branch it switches HEAD to at the end.
            touch_frozen: Whether it also changes a frozen file.
            exit_code: The agent's exit code.
        """
        self._text = text
        self._contents = contents or {}
        self._commits = commits
        self._leave = leave
        self._switch = switch
        self._touch_frozen = touch_frozen
        self._exit_code = exit_code
        self.tasks = []
        self.envs = []

    def _apply(self, root, name):
        if name.startswith('-'):
            (root / name[1:]).unlink()
            return
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(self._contents.get(name, self._text))

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        self.tasks.append(
            (cwd / env['LOOPGT_RUN_DIR'] / 'prompt.md').read_text())
        self.envs.append(dict(env))
        for names in self._commits:
            for name in names:
                self._apply(cwd, name)
            fake_repo.git(cwd, 'add', '-A')
            fake_repo.git(cwd, 'commit', '-q', '-m', 'Survey.')
        for name in self._leave:
            self._apply(cwd, name)
        if self._switch:
            fake_repo.git(cwd, 'switch', '-q', self._switch)
        if self._touch_frozen:
            (cwd / 'verifier.py').unlink()
            (cwd / 'verifier.py').write_text('# changed\n')
        return self._exit_code


class _SurveyTestCase(fake_repo.TestCase):
    """A repository with a sealed Setup, on main."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        review_run = fake_repo.review(self.root, 'toy').run_id
        seal.seal(self.root, 'toy', review_run, skip_build=True)
        fake_repo.init_git(self.root)
        self.recorder = fake_repo.RecordingRunner()
        self.environ = fake_repo.ENVIRON

    def _survey(self, agent, deliver=delivery.PR, bot=False):
        if not hasattr(agent, 'reviewer'):
            agent = fake_survey.with_review(agent)
        return survey.survey(self.root,
                             'toy',
                             survey.SurveyOptions(deliver=deliver, bot=bot),
                             environ=self.environ,
                             executor=agent,
                             git_runner=self.recorder,
                             log=lambda message: None)

    def _git(self, *args):
        return fake_repo.git(self.root, *args)

    def _agent_branches(self):
        return self._git('branch', '--list', '--format', '%(refname:short)',
                         'agent/*').split()


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SurveyTest(_SurveyTestCase):
    """A survey that does what it should."""

    def test_survey_commits_the_file_and_opens_its_own_pull_request(self):
        runs = len(list((self.root / 'runs').iterdir()))
        agent = ScriptedSurveyor()
        outcome = self._survey(agent)
        self.assertEqual(outcome.problems, ())
        self.assertTrue(outcome.branch.startswith('agent/toy-survey-'))
        # The Researcher's commit, then the pipeline's: the order merged with
        # the review, the numbers of the new questions and the record of the
        # runs.
        self.assertEqual(len(outcome.commits), 4)
        self.assertEqual(
            self._git('log', '-1', '--format=%s', outcome.commits[1]),
            'Order the open questions of toy by their review')
        self.assertIsNotNone(outcome.review)
        changed = self._git('diff', '--name-only',
                            f'main..{outcome.branch}').splitlines()
        self.assertEqual([name for name in changed if '/runs/' not in name], [
            _FILE, 'domains/toy/frontier_review_agent.md',
            'domains/toy/questions.json', 'domains/toy/runs.json'
        ])
        # With the published files of the survey's run and of its review's.
        self.assertEqual(
            sorted(
                name.rsplit('/', 1)[1] for name in changed if '/runs/' in name),
            ['prompt.md', 'prompt.md', 'run.json', 'run.json'])
        self.assertEqual(
            self._git('log', '-1', '--format=%s', f'{outcome.branch}^'),
            'Register the questions of the survey of toy')
        register = questions.parse(
            self._git('show', f'{outcome.branch}:{_REGISTER}'))
        self.assertEqual(
            {
                key: value['number'] for key, value in register.items()
            }, {
                'the_gap': 1,
                'another_gap': 2
            })
        self.assertEqual(
            self._git('diff', '--name-only', f'{outcome.branch}^',
                      outcome.branch).splitlines()[0], 'domains/toy/runs.json')
        self.assertTrue(
            all(
                name.startswith('domains/toy/runs/') for name in self._git(
                    'diff', '--name-only', f'{outcome.branch}^',
                    outcome.branch).splitlines()[1:]))
        self.assertEqual(self._git('log', '-1', '--format=%s', outcome.branch),
                         'Record the runs of the survey of toy')
        self.assertEqual(outcome.delivered.branch, outcome.branch)
        self.assertEqual(outcome.delivered.commits, outcome.commits)
        self.assertEqual(outcome.delivered.pull_request,
                         'https://github.com/o/r/pull/9')
        create = [
            argv for argv, _ in self.recorder.calls
            if argv[:3] == ['gh', 'pr', 'create']
        ]
        self.assertEqual(len(create), 1)
        self.assertIn('no person has: read the entries', create[0][-1])
        # One Researcher, and the Reviewer of the survey, whose run's files
        # came back from its work tree.
        self.assertEqual(len(list((self.root / 'runs').iterdir())), runs + 2)
        record = pipeline.read_record(self.root, outcome.run_id)
        self.assertEqual(record['role'], 'researcher')
        record = pipeline.read_record(self.root, outcome.review.run_id)
        self.assertEqual(record['role'], survey_review.ROLE)

    def test_task_names_the_prompt_the_file_and_no_claim(self):
        agent = ScriptedSurveyor()
        self._survey(agent, delivery.NONE)
        task = agent.tasks[0]
        self.assertIn(
            'follow agents/prompts/survey.md, not '
            'agents/prompts/research_loop.md', task)
        self.assertTrue((_REPO_ROOT / survey.PROMPT).is_file())
        self.assertIn(
            f'Commit {_FILE}, and {_REGISTER} if you retired a question, and '
            'no other file', task)
        self.assertIn('Develop no claim and start no Reviewer', task)
        # The owner's questions come with auto-paper --questions only.
        self.assertNotIn('The owner asks you to consider', task)

    def test_head_returns_to_main_and_the_branch_stays(self):
        outcome = self._survey(ScriptedSurveyor(), delivery.NONE)
        self.assertEqual(self._git('branch', '--show-current'), 'main')
        self.assertEqual(self._agent_branches(), [outcome.branch])
        self.assertFalse((self.root / _FILE).exists())
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual(self.recorder.remote_calls(), [])

    def test_survey_rewrites_an_existing_file(self):
        (self.root / _FILE).write_text('Old.\n')
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'An old survey.')
        outcome = self._survey(ScriptedSurveyor())
        self.assertEqual(outcome.problems, ())
        # The survey's file, now reviewed by an agent.
        self.assertEqual(
            self._git('show', f'{outcome.branch}:{_FILE}') + '\n',
            frontier_test.GOOD.replace(frontier.FIRST_LINE,
                                       frontier.REVIEWED_LINE))

    def test_bot_pushes_and_opens_the_pull_request(self):
        self.environ = {**fake_repo.bot_environ(self), 'GH_TOKEN': 'owner'}
        agent = ScriptedSurveyor()
        outcome = self._survey(agent, bot=True)
        self.assertEqual(outcome.problems, ())
        remote = self.recorder.remote_calls()
        self.assertEqual([argv[:3] for argv, _ in remote],
                         [['git', 'push', '-u'], ['gh', 'pr', 'list'],
                          ['gh', 'pr', 'create']])
        for argv, env in remote:
            self.assertEqual(env['GIT_AUTHOR_NAME'], 'example-bot[bot]', argv)
        self.assertEqual(agent.envs[0]['LOOPGT_BOT'], '1')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SurveyRetiresTest(_SurveyTestCase):
    """A survey that drops a question retires it."""

    def test_a_retired_question_stays_in_the_register(self):
        (self.root / _REGISTER).write_text(questions.dump(_LISTED))
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'Register three questions.')
        retired = {
            **_LISTED, 'dropped_gap':
                _record(3,
                        'A dropped gap',
                        questions.SUPERSEDED,
                        superseded_by=['the_gap'])
        }
        outcome = self._survey(
            ScriptedSurveyor(contents={_REGISTER: questions.dump(retired)},
                             commits=((_FILE, _REGISTER),)))
        self.assertEqual(outcome.problems, ())
        # Nothing new to number: the Researcher's commit, the order merged
        # with the review and the record of the runs.
        self.assertEqual(len(outcome.commits), 3)
        register = questions.parse(
            self._git('show', f'{outcome.branch}:{_REGISTER}'))
        self.assertEqual(register['dropped_gap']['status'], 'superseded')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SurveyProblemsTest(_SurveyTestCase):
    """Surveys that are not delivered."""

    def _listed(self):
        """Commits a register with a question that GOOD drops."""
        (self.root / _REGISTER).write_text(questions.dump(_LISTED))
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'Register three questions.')

    def _not_delivered(self, agent, *messages):
        """Expects a survey with problems, one for each message."""
        outcome = self._survey(agent)
        self.assertEqual(len(outcome.problems), len(messages), outcome.problems)
        for problem, message in zip(outcome.problems, messages):
            self.assertIn(message, problem)
        self.assertFalse(outcome.delivered.pushed)
        self.assertEqual(self.recorder.remote_calls(), [])
        return outcome

    def test_another_file_is_a_problem(self):
        outcome = self._not_delivered(
            ScriptedSurveyor(commits=((_FILE, 'results/r/claim.md'),)),
            'also changed results/r/claim.md')
        self.assertEqual(self._git('branch', '--show-current'), 'main')
        self.assertEqual(self._agent_branches(), [outcome.branch])

    def test_another_file_that_a_later_commit_removes_is_a_problem(self):
        self._not_delivered(
            ScriptedSurveyor(commits=((_FILE, 'x.txt'), ('-x.txt',))),
            'also changed x.txt')

    def test_commit_that_leaves_the_file_alone_is_a_problem(self):
        self._not_delivered(ScriptedSurveyor(commits=(('x.txt',),)),
                            f'no commit of the survey changes {_FILE}',
                            'also changed x.txt', 'does not exist')

    def test_uncommitted_change_is_a_problem_and_keeps_the_branch(self):
        outcome = self._not_delivered(ScriptedSurveyor(leave=('x.txt',)),
                                      'left uncommitted changes: x.txt')
        self.assertEqual(self._git('branch', '--show-current'), outcome.branch)

    def test_wrong_form_is_a_problem(self):
        self._not_delivered(ScriptedSurveyor(text='# Open questions\n'),
                            'the first line is not',
                            'the last section is not "## Proposals"')

    def test_a_dropped_question_must_be_retired(self):
        self._listed()
        self._not_delivered(ScriptedSurveyor(),
                            'question "dropped_gap" left the list but is open')

    def test_the_agent_registers_no_question(self):
        before = {
            key: value for key, value in _LISTED.items() if key != 'another_gap'
        }
        (self.root / _REGISTER).write_text(questions.dump(before))
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'Register two questions.')
        added = {
            **_LISTED, 'dropped_gap':
                _record(3, 'A dropped gap', questions.WITHDRAWN, reason='x')
        }
        self._not_delivered(
            ScriptedSurveyor(contents={_REGISTER: questions.dump(added)},
                             commits=((_FILE, _REGISTER),)),
            'question "another_gap" was added; the pipeline registers')

    def test_a_question_keeps_its_number(self):
        self._listed()
        renumbered = {
            **_LISTED, 'the_gap':
                _record(9, 'The gap'),
            'dropped_gap':
                _record(3,
                        'A dropped gap',
                        questions.WITHDRAWN,
                        reason='Misread.')
        }
        self._not_delivered(
            ScriptedSurveyor(contents={_REGISTER: questions.dump(renumbered)},
                             commits=((_FILE, _REGISTER),)),
            'question "the_gap": its number changed')

    def test_run_without_a_commit_is_an_error_and_leaves_no_branch(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'made no commit;'):
            self._survey(ScriptedSurveyor(commits=()))
        self.assertEqual(self._git('branch', '--show-current'), 'main')
        self.assertEqual(self._agent_branches(), [])

    def test_uncommitted_survey_is_an_error_not_an_interrupted_round(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    f'uncommitted changes on .*{_FILE}'):
            self._survey(ScriptedSurveyor(commits=(), leave=(_FILE,)))
        self.assertEqual(
            list((self.root / 'runs').glob(f'*/{interruption.RECORD_NAME}')),
            [])
        self.assertTrue((self.root / _FILE).is_file())

    def test_failed_run_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError, '"failed"'):
            self._survey(ScriptedSurveyor(exit_code=1))
        self.assertEqual(self._git('branch', '--show-current'), 'main')
        self.assertEqual(self.recorder.remote_calls(), [])

    def test_voided_run_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError, '"voided"'):
            self._survey(ScriptedSurveyor(touch_frozen=True))
        self.assertEqual(self.recorder.remote_calls(), [])

    def test_run_that_leaves_its_branch_is_an_error(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'left HEAD on "main"'):
            self._survey(ScriptedSurveyor(switch='main'))
        self.assertEqual(self.recorder.remote_calls(), [])

    def test_failed_push_returns_to_main(self):

        def no_push(argv, cwd, env=None):
            if list(argv[:2]) == ['git', 'push']:
                return 1, 'rejected'
            return fake_repo.git_runner(argv, cwd, env)

        self.recorder = no_push
        with self.assertRaisesRegex(delivery.DeliveryError, 'rejected'):
            self._survey(ScriptedSurveyor())
        self.assertEqual(self._git('branch', '--show-current'), 'main')


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class PaperSurveyTest(_SurveyTestCase):
    """A survey that starts on the branch of a paper."""

    def test_it_leaves_the_paper_and_returns_to_it(self):
        self._git('switch', '-q', '-c', 'paper/toy-1201-0000')
        agent = ScriptedSurveyor()
        outcome = self._survey(agent, deliver=delivery.COMMIT)
        self.assertEqual(outcome.problems, ())
        self.assertEqual(self._git('branch', '--show-current'),
                         'paper/toy-1201-0000')
        self.assertEqual(
            self._git('merge-base', 'paper/toy-1201-0000', outcome.branch),
            self._git('rev-parse', 'paper/toy-1201-0000'))
        self.assertEqual(
            self._git('config', f'branch.{outcome.branch}.loopgt-home'),
            'paper/toy-1201-0000')
        self.assertIn(
            'the results on paper/toy-1201-0000, the branch you '
            'started from', agent.tasks[0])

    def test_numbers_that_another_paper_gave_out_are_not_given_again(self):
        # Another paper's branch registered a question with number 5.
        self._git('switch', '-q', '-c', 'paper/other-1201-0000')
        (self.root / 'domains/toy/questions.json').write_text(
            json.dumps({
                'taken': {
                    'number': 5,
                    'title': 'A question',
                    'listed': '2026-12-01',
                    'status': 'open'
                }
            }))
        self._git('add', '-A')
        self._git('commit', '-q', '-m', 'Register a question elsewhere')
        self._git('switch', '-q', 'main')
        outcome = self._survey(ScriptedSurveyor(), deliver=delivery.COMMIT)
        register = questions.parse(
            self._git('show', f'{outcome.branch}:{_REGISTER}'))
        self.assertEqual(sorted(value['number'] for value in register.values()),
                         [6, 7])
        self.assertEqual(
            pipeline.numbers_elsewhere(
                delivery.Repository(self.root, fake_repo.git_runner)), 5)


class SurveyRefusalTest(_SurveyTestCase):
    """Surveys that do not start."""

    def _refused(self, error, message, **options):
        agent = ScriptedSurveyor()
        with self.assertRaisesRegex(error, message):
            self._survey(agent, **options)
        self.assertEqual(agent.tasks, [])

    def test_draft_setup_is_refused(self):
        (self.root / 'sealed.lock').unlink()
        self._refused(pipeline.PipelineError, 'draft')

    def test_branch_of_a_claim_is_refused(self):
        self._git('switch', '-q', '-c', 'agent/toy-research-1')
        self._refused(pipeline.PipelineError, 'a survey starts on main')

    def test_dirty_work_tree_is_refused(self):
        (self.root / 'stray.txt').write_text('x\n')
        self._refused(delivery.DeliveryError, 'uncommitted')

    def test_missing_bot_is_refused_before_any_branch(self):
        self.environ = {
            **fake_repo.ENVIRON, 'LOOPGT_BOT_DIR':
                str(self.root.parent / 'none')
        }
        self._refused(run_record.RunRefusedError, 'bot create', bot=True)
        self.assertEqual(self._agent_branches(), [])


if __name__ == '__main__':
    unittest.main()
