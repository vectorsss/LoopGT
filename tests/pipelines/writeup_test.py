"""Tests for loopgt.pipelines.writeup: a paper about results, as a task of
the executor.

The three runs are scripted (``Agents``), and the tools of the build are
stand-ins (``writeup_build_test.Tools``); git is real.
"""

import json
import pathlib
import shutil
import unittest
from unittest import mock

from loopgt.launcher import run_record
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import executor
from loopgt.pipelines import inbox
from loopgt.pipelines import pipeline
from loopgt.pipelines import writeup
from loopgt.pipelines import writeup_tasks
from loopgt.records import writeups
from tests import fake_repo
from tests.pipelines import writeup_build_test
from tests.records import writeups_test

RESULT = writeups_test.RESULT
NAME = writeups_test.NAME
TITLE = writeups_test.TITLE
MAIN = writeups_test.MAIN
LATEX = f'{writeups.folder(NAME)}/{writeups.LATEX_DIR}'
SELECTION = {
    'title': TITLE,
    'results': [RESULT],
    'why': 'The one result of the domain.'
}


def verdict(accepts: bool = True, faithful: bool = True, **fields) -> dict:
    """What a verifier wrote of the test's paper."""
    return {
        'verdict': writeup_tasks.ACCEPT if accepts else writeup_tasks.REVISE,
        'theorems': [{
            'result': RESULT,
            'reading': 'For every instance the ratio is at most 2.',
            'faithful': faithful,
            'note': '' if faithful else 'The text says at most 1.'
        }],
        'citations': [{
            'key': writeups_test.KEY,
            'supports': True,
            'note': ''
        }],
        'notes': [],
        **fields
    }


class Agents:
    """Plays the runs of a write-up.

    The Comparator writes the next of ``selections`` to its run directory,
    the verifier the next of ``verdicts``; the writer writes the files of
    the next of ``drafts`` into the paper's ``latex/``, by their names. A
    file whose name has a ``/`` is written from the root of the work tree.
    None is a run that fails.

    Attributes:
        tasks: The task of each run, with its role.
    """

    def __init__(self, selections=(), drafts=(), verdicts=()):
        self.selections = list(selections)
        self.drafts = list(drafts)
        self.verdicts = list(verdicts)
        self.tasks = []

    def __call__(self, argv, cwd, env, stdin):
        del argv, stdin  # Unused.
        folder = cwd / env[run_record.RUN_DIR_ENV]
        task = (folder / 'prompt.md').read_text()
        role = env['LOOPGT_ROLE']
        self.tasks.append((role, task))
        if role == writeup.VERIFIER:
            return self._write(folder / writeup_tasks.VERDICT_NAME,
                               self.verdicts)
        if writeup_tasks.COMPARE_PROMPT in task:
            return self._write(folder / writeup_tasks.SELECTION_NAME,
                               self.selections)
        draft = self.drafts.pop(0)
        if draft is None:
            return 1
        for name, text in draft.items():
            path = cwd / (name if '/' in name else f'{LATEX}/{name}')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return 0

    @staticmethod
    def _write(path: pathlib.Path, answers: list) -> int:
        answer = answers.pop(0)
        if answer is None:
            return 1
        path.write_text(
            answer if isinstance(answer, str) else json.dumps(answer))
        return 0

    def tasks_of(self, role: str) -> list[str]:
        """The tasks of the runs of a role."""
        return [task for found, task in self.tasks if found == role]


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class _Case(fake_repo.TestCase):
    """A repository on main with one result that a paper may cover."""

    def setUp(self):
        super().setUp()
        writeups_test.make_repo(self.root)
        (self.root / 'agents' / 'roles' /
         'writer.md').write_text('# Role: writer\n')
        fake_repo.init_git(self.root)
        self.tools = writeup_build_test.Tools()
        self.lines = []
        self.agents = Agents()

    def write_up(self, **options) -> writeup.WriteupOutcome:
        """Runs auto-writeup on the test's paper with the scripted runs."""
        options.setdefault('domain', 'toy')
        options.setdefault('name', NAME)
        return writeup.auto_writeup(self.root,
                                    writeup.WriteupOptions(**options),
                                    environ=fake_repo.ENVIRON,
                                    executor=self.agents,
                                    git_runner=fake_repo.git_runner,
                                    build_runner=self.tools,
                                    log=self.lines.append)

    def actions(self, outcome: writeup.WriteupOutcome) -> list[str]:
        """The actions of the steps of an outcome."""
        return [step['action'] for step in outcome.steps]

    def files(self, revision: str) -> list[str]:
        """The files of the paper's folder at a revision."""
        return fake_repo.git(self.root, 'ls-tree', '-r', '--name-only',
                             revision, writeups.folder(NAME)).split()

    def show(self, revision: str, inside: str) -> str:
        """A file of the paper's folder at a revision."""
        return fake_repo.git(self.root, 'show',
                             f'{revision}:{writeups.folder(NAME)}/{inside}')


class WriteupTest(_Case):
    """The default policy, from the choice of the results to the paper."""

    def test_a_paper_is_chosen_written_verified_and_delivered(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        outcome = self.write_up()
        self.assertEqual(self.actions(outcome),
                         ['compare', 'write', 'verify', 'deliver', 'stop'])
        self.assertEqual(
            (outcome.title, outcome.results, outcome.branch, outcome.ended),
            (TITLE, (RESULT,), 'writeup/toy_bound', 'the paper is delivered'))
        self.assertEqual(self.files(outcome.branch), [
            f'{writeups.folder(NAME)}/README.md', f'{LATEX}/main.tex',
            f'{LATEX}/references.bib', f'{LATEX}/results.tex',
            f'{writeups.folder(NAME)}/paper.pdf'
        ])
        self.assertEqual(
            fake_repo.git(self.root, 'log', '--format=%s',
                          f'main..{outcome.branch}').splitlines(),
            ['Build paper toy_bound', 'Draft paper toy_bound'])
        # The README names the verifier, the commit it read and the PDF.
        readme = self.show(outcome.branch, 'README.md')
        facts = writeups.parse_readme(NAME, readme)
        draft, = outcome.drafts
        review, = outcome.reviews
        self.assertEqual(
            (facts.verifier, facts.commit, facts.source, facts.sha256),
            (review['run_id'], draft['commit'], draft['digest'],
             outcome.delivered['sha256']))
        self.assertEqual(len(facts.runs), 3)
        self.assertEqual(facts.numbers, {RESULT: '1'})
        # The operator's work tree is as it was.
        self.assertEqual(fake_repo.git(self.root, 'status', '--short'), '')
        self.assertEqual(fake_repo.git(self.root, 'branch', '--show-current'),
                         'main')
        self.assertFalse((self.root / writeups.folder(NAME)).exists())
        entry, = (self.root / inbox.PATH).read_text().split('\n## ')[1:]
        self.assertIn('is written, on writeup/toy_bound', entry)
        self.assertIn('Everything a paper says is public text', entry)

    def test_what_is_delivered_passes_the_ledger(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        outcome = self.write_up()
        fake_repo.git(self.root, 'checkout', '-q', outcome.branch)
        self.assertEqual(writeups.problems(self.root), [])

    def test_the_operator_may_name_the_results(self):
        self.agents = Agents([], [{'main.tex': MAIN}], [verdict()])
        outcome = self.write_up(results=(RESULT,), title=TITLE)
        self.assertEqual(self.actions(outcome),
                         ['write', 'verify', 'deliver', 'stop'])
        self.assertEqual(
            self.agents.tasks_of(writeup.WRITER)[0].count(TITLE), 1)

    def test_what_each_run_is_told(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        self.write_up()
        compare, write = self.agents.tasks_of(writeup.WRITER)
        verify, = self.agents.tasks_of(writeup.VERIFIER)
        self.assertIn(f'follow `{writeup_tasks.COMPARE_PROMPT}`', compare)
        self.assertIn(f'*   `{RESULT}`:', compare)
        self.assertIn('Lean theorem `LoopGT.Toy.BetterBound.better_bound`',
                      write)
        self.assertIn('*   `smith2010`: A. Smith (2010), "A bound"', write)
        self.assertIn('The one result of the domain.', write)
        self.assertIn(f'follow `{writeup_tasks.VERIFY_PROMPT}`', verify)
        self.assertIn('*   `smith2010`', verify)

    def test_a_delivery_that_opens_a_pull_request(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        outcome = self.write_up(deliver=delivery.PR)
        self.assertEqual(outcome.delivered['pull_request'],
                         'https://github.com/o/r/pull/9')
        self.assertIn('https://github.com/o/r/pull/9',
                      (self.root / inbox.PATH).read_text())

    def test_started_again_a_paper_is_not_written_twice(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        self.write_up()
        again = self.write_up()
        self.assertEqual(self.actions(again)[-1], 'stop')
        self.assertEqual(len(self.agents.tasks), 3)


class DraftsTest(_Case):
    """Drafts that do not pass."""

    def setUp(self):
        super().setUp()
        self.options = {'results': (RESULT,), 'title': TITLE}

    def test_a_draft_out_of_form_is_written_again(self):
        bad = MAIN.replace(r'\loopgtresult{better_bound}', '')
        self.agents = Agents([], [{
            'main.tex': bad
        }, {
            'main.tex': MAIN
        }], [verdict()])
        outcome = self.write_up(**self.options)
        self.assertEqual(self.actions(outcome),
                         ['write', 'write', 'verify', 'deliver', 'stop'])
        self.assertIn('found 0 time(s)', outcome.drafts[0]['problems'][0])
        self.assertEqual(outcome.drafts[1]['problems'], [])
        # The second task says what was wrong, and its tree has the draft.
        second = self.agents.tasks_of(writeup.WRITER)[1]
        self.assertIn('It did not pass the checks that code makes:', second)
        self.assertIn('found 0 time(s)', second)
        # No verifier read the draft that did not pass.
        self.assertEqual(len(self.agents.tasks_of(writeup.VERIFIER)), 1)

    def test_a_draft_that_does_not_build_is_written_again(self):
        self.agents = Agents([], [{'main.tex': MAIN}], [])
        self.tools.fails = '! Undefined control sequence.\nl.3 \\foo\n'
        outcome = self.write_up(drafts=1, **self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('! Undefined control sequence.',
                      outcome.drafts[0]['problems'][0])
        self.assertIn('after 1 draft(s) the paper has not passed',
                      outcome.ended)
        self.assertIsNone(outcome.delivered)

    def test_a_draft_whose_pdf_lacks_the_facts_is_written_again(self):
        self.agents = Agents([], [{'main.tex': MAIN}], [])
        self.tools.text = 'A paper with words of its own.\n'
        outcome = self.write_up(drafts=1, **self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('the first page of the PDF does not hold the note',
                      outcome.drafts[0]['problems'][0])
        self.assertEqual(self.agents.tasks_of(writeup.VERIFIER), [])

    def test_the_verifier_asks_for_a_revision(self):
        better = MAIN.replace('at most $2$', 'at most $2$, and no less')
        self.agents = Agents([], [{
            'main.tex': MAIN
        }, {
            'main.tex': better
        }], [verdict(False, False, notes=['Say what stays open.']),
             verdict()])
        outcome = self.write_up(**self.options)
        self.assertEqual(
            self.actions(outcome),
            ['write', 'verify', 'write', 'verify', 'deliver', 'stop'])
        first, second = outcome.reviews
        self.assertEqual(first['verdict'], writeup_tasks.REVISE)
        self.assertEqual(
            first['notes'],
            ['better_bound: The text says at most 1.', 'Say what stays open.'])
        task = self.agents.tasks_of(writeup.WRITER)[1]
        self.assertIn('The verifier asks for a revision:', task)
        self.assertIn('*   Say what stays open.', task)
        # What is delivered is the source that the verifier accepted.
        self.assertEqual(second['digest'], outcome.drafts[1]['digest'])
        self.assertIn('and no less', self.show(outcome.branch,
                                               'latex/main.tex'))

    def test_a_revision_that_changes_nothing_is_not_verified_again(self):
        self.agents = Agents([], [{
            'main.tex': MAIN
        }, {
            'main.tex': MAIN
        }], [verdict(False, False)])
        outcome = self.write_up(drafts=2, **self.options)
        self.assertEqual(self.actions(outcome),
                         ['write', 'verify', 'write', 'stop'])
        self.assertIsNone(outcome.delivered)

    def test_only_the_writers_tex_files_are_taken(self):
        self.agents = Agents([], [{
            'main.tex': MAIN,
            'plot.png': 'a picture',
            'results.tex': 'Review level human.',
            'README.md': '# Mine\n',
            f'{writeups.folder(NAME)}/paper.pdf': '%PDF-1.5 mine',
            'results/better_bound/result.json': '{}'
        }], [verdict()])
        outcome = self.write_up(**self.options)
        self.assertIsNotNone(outcome.delivered)
        draft = outcome.drafts[0]['commit']
        self.assertEqual(
            fake_repo.git(self.root, 'diff', '--name-only', 'main',
                          draft).split(),
            [
                f'{writeups.folder(NAME)}/README.md', f'{LATEX}/main.tex',
                f'{LATEX}/references.bib', f'{LATEX}/results.tex'
            ])
        self.assertNotIn('Review level human',
                         self.show(draft, 'latex/results.tex'))

    def test_a_writer_that_fails_ends_the_invocation(self):
        self.agents = Agents([], [None, {'main.tex': MAIN}], [verdict()])
        outcome = self.write_up(**self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('of the writer ended with status', outcome.ended)
        self.assertEqual(outcome.drafts, ())
        # Started again, it goes on.
        again = self.write_up(**self.options)
        self.assertIsNotNone(again.delivered)


class ChecksTest(_Case):
    """What code refuses of the runs' files."""

    def test_a_result_that_a_paper_may_not_cover_is_not_chosen(self):
        self.agents = Agents([{**SELECTION, 'results': [RESULT, 'other']}])
        outcome = self.write_up()
        self.assertEqual(self.actions(outcome), ['compare', 'stop'])
        self.assertIn(
            'other: not a result that a paper of the domain may '
            'cover', outcome.ended)
        self.assertEqual(outcome.results, ())

    def test_the_form_of_a_selection(self):
        candidates = [RESULT]
        for found, said in (
            ('not json', 'is an object with the keys'),
            ({
                **SELECTION, 'extra': 1
            }, 'is an object with the keys'),
            ({
                **SELECTION, 'title': 'a\nb'
            }, 'a title is one line'),
            ({
                **SELECTION, 'results': []
            }, 'results is a list'),
            ({
                **SELECTION, 'results': [RESULT, RESULT]
            }, 'results is a list'),
            ({
                **SELECTION, 'why': ''
            }, 'why is a text'),
        ):
            with self.subTest(found=found):
                chosen, wrong = writeup_tasks.parse_selection(found, candidates)
                self.assertIsNone(chosen)
                self.assertIn(said, wrong[0])
        chosen, wrong = writeup_tasks.parse_selection(SELECTION, candidates)
        self.assertEqual((chosen, wrong), (SELECTION, []))

    def test_a_verdict_that_accepts_what_is_not_faithful_is_not_used(self):
        self.agents = Agents([], [{'main.tex': MAIN}], [verdict(True, False)])
        outcome = self.write_up(results=(RESULT,), title=TITLE)
        self.assertEqual(self.actions(outcome), ['write', 'verify', 'stop'])
        self.assertIn('a verdict that accepts has every theorem faithful',
                      outcome.ended)
        self.assertEqual(outcome.reviews, ())
        self.assertIsNone(outcome.delivered)

    def test_the_form_of_a_verdict(self):
        keys = [writeups_test.KEY]
        for change, said in (
            ({
                'verdict': 'fine'
            }, 'verdict is one of accept, revise'),
            ({
                'theorems': []
            }, 'theorems has one entry for each of'),
            ({
                'citations': []
            }, 'citations has one entry for each of'),
            ({
                'notes': 'none'
            }, 'notes is a list'),
            ({
                'theorems': [{
                    'result': RESULT,
                    'faithful': True
                }]
            }, 'reading is your own reading'),
            ({
                'theorems': [{
                    'result': RESULT,
                    'faithful': 'yes'
                }]
            }, 'theorems is a list of objects'),
        ):
            with self.subTest(change=change):
                found, wrong = writeup_tasks.parse_verdict(
                    {
                        **verdict(),
                        **change
                    }, [RESULT], keys)
                self.assertIsNone(found)
                self.assertIn(said, wrong[0])
        found, wrong = writeup_tasks.parse_verdict(verdict(), [RESULT], keys)
        self.assertEqual((found, wrong), ({
            'verdict': writeup_tasks.ACCEPT,
            'notes': []
        }, []))


class StartTest(_Case):
    """What keeps a write-up from starting, and what stops it."""

    def assert_refused(self,
                       said: str,
                       error=pipeline.PipelineError,
                       **options) -> None:
        """Asserts that the write-up does not start, and that no run did."""
        with self.assertRaisesRegex(error, said):
            self.write_up(**options)
        self.assertEqual(self.agents.tasks, [])

    def test_the_options_fit(self):
        self.assert_refused('the name of a paper is', name='Toy-Bound')
        self.assert_refused('a title comes with the results', title=TITLE)
        self.assert_refused('a title is one line', results=(RESULT,))
        self.assert_refused('drafts is a number from 1', drafts=0)
        self.assert_refused('a cap is above 0', cap=0.0)
        self.assert_refused('unknown delivery level', deliver='post')

    def test_a_result_that_a_paper_cannot_cover(self):
        self.assert_refused('other: no result of the domain toy',
                            results=('other',),
                            title=TITLE)
        self.assert_refused('the domain other has no result', domain='other')

    def test_a_paper_that_exists_is_not_written_again(self):
        (self.root / writeups.folder(NAME)).mkdir(parents=True)
        self.assert_refused('exists: a paper is written once')

    def test_it_starts_on_a_clean_main(self):
        (self.root / 'left.txt').write_text('an edit\n')
        self.assert_refused('uncommitted changes', delivery.DeliveryError)
        (self.root / 'left.txt').unlink()
        fake_repo.git(self.root, 'checkout', '-q', '-b', 'side')
        self.assert_refused('start auto-writeup on main')

    def test_it_does_not_start_inside_an_agents_run(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'is an agent\'s run'):
            writeup.auto_writeup(
                self.root,
                writeup.WriteupOptions('toy', NAME),
                environ={
                    **fake_repo.ENVIRON, run_record.RUN_DIR_ENV: 'runs/x'
                },
                executor=self.agents,
                git_runner=fake_repo.git_runner,
                build_runner=self.tools)

    def test_a_branch_that_the_record_does_not_know(self):
        fake_repo.git(self.root, 'branch', 'writeup/toy_bound')
        self.agents = Agents([], [{'main.tex': MAIN}])
        outcome = self.write_up(results=(RESULT,), title=TITLE)
        self.assertIn('the branch writeup/toy_bound exists', outcome.ended)
        self.assertEqual(self.agents.tasks, [])

    def test_the_switch_stops_it_between_two_steps(self):
        switch = executor.pause_file(self.root)
        switch.parent.mkdir(exist_ok=True)
        switch.write_text('')
        outcome = self.write_up()
        self.assertTrue(outcome.paused)
        self.assertEqual(self.agents.tasks, [])
        switch.unlink()
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        self.assertIsNotNone(self.write_up().delivered)

    def test_a_spent_cap_starts_no_further_run(self):
        self.agents = Agents([SELECTION], [{'main.tex': MAIN}], [verdict()])
        with mock.patch.object(budget, 'spent',
                               lambda root, runs: 10.0 * len(runs)):
            outcome = self.write_up(cap=15.0)
        self.assertEqual(self.actions(outcome), ['compare', 'write', 'stop'])
        self.assertEqual(outcome.steps[-1]['by'], executor.CAP)
        self.assertIsNone(outcome.delivered)
        # With a cap for what follows, the next start goes on.
        self.assertIsNotNone(self.write_up().delivered)


if __name__ == '__main__':
    unittest.main()
