"""Tests for loopgt.pipelines.writeup: a paper about results, as a task of
the executor.

The three runs are scripted (``Agents``), and the tools of the build are
stand-ins (``writeup_build_test.Tools``); git is real.
"""

import json
import pathlib
import shutil
import tempfile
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
BODY = writeups_test.BODY
TEXTS = writeups_test.TEXTS
LATEX = f'{writeups.folder(NAME)}/{writeups.LATEX_DIR}'
# The files of the source of a paper, by path.
SOURCE = [f'{LATEX}/{name}' for name in writeup_build_test.SOURCE]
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
    file whose name has a ``/`` is written from the root of the work tree,
    and a draft that is a function is called with the work tree. None is a
    run that fails.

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
        if callable(draft):
            draft(cwd)
            return 0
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
        self.git_runner = fake_repo.git_runner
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
                                    git_runner=self.git_runner,
                                    build_runner=self.tools,
                                    log=self.lines.append)

    def head(self, branch: str = 'writeup/toy_bound') -> str:
        """The commit of a branch."""
        return fake_repo.git(self.root, 'rev-parse', branch)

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
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        outcome = self.write_up()
        self.assertEqual(self.actions(outcome),
                         ['compare', 'write', 'verify', 'deliver', 'stop'])
        self.assertEqual(
            (outcome.title, outcome.results, outcome.branch, outcome.ended),
            (TITLE, (RESULT,), 'writeup/toy_bound', 'the paper is delivered'))
        self.assertEqual(self.files(outcome.branch), [
            f'{writeups.folder(NAME)}/README.md', *SOURCE,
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
        fake_repo.git(self.root, 'checkout', '-q', outcome.branch)
        self.assertEqual(facts.bibliography,
                         writeups.sha256(self.root / LATEX / writeups.BIB_NAME))
        fake_repo.git(self.root, 'checkout', '-q', 'main')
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
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        outcome = self.write_up()
        fake_repo.git(self.root, 'checkout', '-q', outcome.branch)
        self.assertEqual(writeups.problems(self.root), [])

    def test_the_operator_may_name_the_results(self):
        self.agents = Agents([], [TEXTS], [verdict()])
        outcome = self.write_up(results=(RESULT,), title=TITLE)
        self.assertEqual(self.actions(outcome),
                         ['write', 'verify', 'deliver', 'stop'])
        self.assertEqual(
            self.agents.tasks_of(writeup.WRITER)[0].count(TITLE), 1)

    def test_what_each_run_is_told(self):
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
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
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        outcome = self.write_up(deliver=delivery.PR)
        self.assertEqual(outcome.delivered['pull_request'],
                         'https://github.com/o/r/pull/9')
        self.assertIn('https://github.com/o/r/pull/9',
                      (self.root / inbox.PATH).read_text())

    def test_started_again_a_paper_is_not_written_twice(self):
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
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
        bad = BODY.replace(r'\label{res:better_bound}', '')
        self.agents = Agents([], [{
            **TEXTS, 'body.tex': bad
        }, TEXTS], [verdict()])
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
        self.agents = Agents([], [TEXTS], [])
        self.tools.fails = '! Undefined control sequence.\nl.3 \\foo\n'
        outcome = self.write_up(drafts=1, **self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('! Undefined control sequence.',
                      outcome.drafts[0]['problems'][0])
        self.assertIn('after 1 draft(s) the paper has not passed',
                      outcome.ended)
        self.assertIsNone(outcome.delivered)

    def test_a_draft_whose_pdf_lacks_the_footnote_is_written_again(self):
        self.agents = Agents([], [TEXTS], [])
        self.tools.text = 'A paper with words of its own.\n'
        outcome = self.write_up(drafts=1, **self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('the first page of the PDF does not hold the title',
                      outcome.drafts[0]['problems'][0])
        self.assertEqual(self.agents.tasks_of(writeup.VERIFIER), [])

    def test_the_verifier_asks_for_a_revision(self):
        better = BODY.replace('at most $2$', 'at most $2$, and no less')
        self.agents = Agents([], [TEXTS, {
            **TEXTS, 'body.tex': better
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
                                               'latex/body.tex'))

    def test_a_revision_that_changes_nothing_is_not_verified_again(self):
        self.agents = Agents([], [TEXTS, TEXTS], [verdict(False, False)])
        outcome = self.write_up(drafts=2, **self.options)
        self.assertEqual(self.actions(outcome),
                         ['write', 'verify', 'write', 'stop'])
        self.assertIsNone(outcome.delivered)

    def test_only_the_writers_tex_files_are_taken(self):
        ignore = self.root / '.gitignore'
        ignore.write_text(ignore.read_text() +
                          '*.bin\n*.png\n*.sty\nlatexmkrc\nextra.bib\n')
        fake_repo.git(self.root, 'add', '.gitignore')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Ignore some files')

        def plant(tree: pathlib.Path) -> None:
            top = tree / writeups.folder(NAME)
            latex = tree / LATEX
            for name, text in TEXTS.items():
                (latex / name).write_text(text)
            for name in ('plot.png', 'latexmkrc', 'extra.bib', 'notes.txt',
                         'main.tex'):
                (latex / name).write_text('Mine.\n')
            (latex / 'sub').mkdir()
            (latex / 'sub' / 'deep.sty').write_text('Mine.\n')
            (latex /
             'references.bib').write_text('@misc{smith2010, title={Mine}}\n')
            (top / 'README.md').write_text('# Mine\n')
            (top / 'paper.pdf').write_text('%PDF-1.5 mine')
            (tree / 'payload.bin').write_text('Mine.\n')
            (tree / 'results' / RESULT / 'result.json').write_text('{}')

        self.agents = Agents([], [plant], [verdict()])
        outcome = self.write_up(**self.options)
        self.assertIsNotNone(outcome.delivered)
        draft = outcome.drafts[0]['commit']
        self.assertEqual(
            fake_repo.git(self.root, 'diff', '--name-only', 'main',
                          draft).split(),
            [f'{writeups.folder(NAME)}/README.md', *SOURCE])
        self.assertEqual(
            fake_repo.git(self.root, 'diff', '--name-only', 'main',
                          outcome.branch).split(), [
                              f'{writeups.folder(NAME)}/README.md', *SOURCE,
                              f'{writeups.folder(NAME)}/paper.pdf'
                          ])
        for generated in ('latex/references.bib', 'latex/main.tex',
                          'README.md'):
            self.assertNotIn('Mine', self.show(draft, generated))
        # Nor did the build see anything else.
        self.assertEqual(self.tools.calls[0][3], writeup_build_test.SOURCE)

    def test_a_folder_that_is_a_link_is_not_read(self):
        with tempfile.TemporaryDirectory() as outside:
            secret = pathlib.Path(outside) / 'body.tex'
            secret.write_text(BODY.replace('at most $2$', 'a secret'))

            def link(tree: pathlib.Path) -> None:
                shutil.rmtree(tree / LATEX)
                (tree / LATEX).symlink_to(outside, target_is_directory=True)

            self.agents = Agents([], [link], [])
            outcome = self.write_up(drafts=1, **self.options)
            self.assertEqual(
                sorted(path.name for path in pathlib.Path(outside).iterdir()),
                ['body.tex'])
            self.assertIn('a secret', secret.read_text())
        draft, = outcome.drafts
        self.assertEqual(draft['problems'],
                         [f'{LATEX} is not a plain folder of the work tree'])
        # Nothing was committed, and no tool ran.
        self.assertEqual(draft['commit'], self.head('main'))
        self.assertEqual(self.tools.calls, [])

    def test_a_file_that_is_a_link_is_not_read(self):
        with tempfile.TemporaryDirectory() as outside:
            secret = pathlib.Path(outside) / 'secret.txt'
            secret.write_text('a secret\n')

            def link(tree: pathlib.Path) -> None:
                for name, text in TEXTS.items():
                    (tree / LATEX / name).write_text(text)
                (tree / LATEX / 'intro.tex').symlink_to(secret)
                (tree / LATEX / 'more.bib').symlink_to(secret)

            self.agents = Agents([], [link, TEXTS], [verdict()])
            outcome = self.write_up(**self.options)
        first, second = outcome.drafts
        self.assertEqual(first['problems'],
                         ['latex/intro.tex is not a plain file'])
        self.assertEqual(first['commit'], self.head('main'))
        self.assertIn('latex/intro.tex is not a plain file',
                      self.agents.tasks_of(writeup.WRITER)[1])
        self.assertEqual(second['problems'], [])
        self.assertIsNotNone(outcome.delivered)

    def test_a_writer_that_fails_ends_the_invocation(self):
        self.agents = Agents([], [None, TEXTS], [verdict()])
        outcome = self.write_up(**self.options)
        self.assertEqual(self.actions(outcome), ['write', 'stop'])
        self.assertIn('of the writer ended with status', outcome.ended)
        self.assertEqual(outcome.drafts, ())
        # Started again, it goes on.
        again = self.write_up(**self.options)
        self.assertIsNotNone(again.delivered)


class NotesTest(_Case):
    """What a person who read the paper asks for."""

    def setUp(self):
        super().setUp()
        self.notes = ('State Theorem 1 without its first clause.',
                      'Say what is known before the model.')
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        self.first = self.write_up(drafts=1)
        self.again = {'body.tex': TEXTS['body.tex'] + '\nMore.\n'}

    def test_a_paper_that_was_accepted_is_written_again(self):
        self.agents = Agents([], [{**TEXTS, **self.again}], [verdict()])
        outcome = self.write_up(drafts=1, notes=self.notes)
        self.assertEqual(
            self.actions(outcome)[len(self.first.steps):],
            ['write', 'verify', 'deliver', 'stop'])
        self.assertEqual([review['run_id'] for review in outcome.reviews][1],
                         writeup.OPERATOR)
        self.assertNotEqual(outcome.delivered['sha256'],
                            self.first.delivered['sha256'])
        self.assertIn('More.', self.show(outcome.branch, 'latex/body.tex'))
        self.assertEqual(
            fake_repo.git(self.root, 'log', '--format=%s',
                          f'main..{outcome.branch}').splitlines(),
            ['Build paper toy_bound', 'Draft paper toy_bound'] * 2)
        # A draft has no PDF, of the paper as it was either.
        self.assertNotIn(f'{writeups.folder(NAME)}/paper.pdf',
                         self.files(outcome.drafts[-1]['commit']))
        # The run that writes and the one that reads are told.
        told = [task for _, task in self.agents.tasks]
        self.assertEqual(len(told), 2)
        for task in told:
            self.assertIn('## What a person who read the paper asks for', task)
            for note in self.notes:
                self.assertEqual(task.count(f'*   {note}'), 1)
        self.assertNotIn('The verifier asks', told[0])

    def test_the_same_notes_are_not_taken_twice(self):
        self.agents = Agents([], [{**TEXTS, **self.again}], [verdict()])
        self.write_up(notes=self.notes)
        self.agents = Agents()
        outcome = self.write_up(notes=self.notes)
        self.assertEqual(outcome.ended, 'the paper is delivered')
        self.assertEqual(self.agents.tasks, [])

    def test_the_notes_stand_for_every_later_draft(self):
        second = {'body.tex': TEXTS['body.tex'] + '\nOnce more.\n'}
        self.agents = Agents([], [{
            **TEXTS,
            **self.again
        }, {
            **TEXTS,
            **second
        }], [verdict(False, notes=['Define the ratio.']),
             verdict()])
        outcome = self.write_up(drafts=2, notes=self.notes)
        self.assertEqual(outcome.ended, 'the paper is delivered')
        last = self.agents.tasks_of(writeup.WRITER)[-1]
        self.assertIn(f'*   {self.notes[0]}', last)
        self.assertIn('The verifier asks for a revision:', last)
        self.assertIn('*   Define the ratio.', last)

    def test_the_pull_request_is_that_of_the_new_paper(self):
        self.agents = Agents([], [{**TEXTS, **self.again}], [verdict()])
        edited = []

        def runner(argv, cwd, env=None):
            if list(argv[:3]) == ['gh', 'pr', 'edit']:
                edited.append(list(argv))
                return 0, ''
            return fake_repo.git_runner(argv, cwd, env)

        self.git_runner = runner
        outcome = self.write_up(notes=self.notes, deliver=delivery.PR)
        self.assertEqual([call[3] for call in edited], ['writeup/toy_bound'])
        self.assertIn(outcome.delivered['sha256'], edited[0][-1])
        self.assertNotIn('No person has read it', edited[0][-1])

    def test_a_paper_without_a_draft_takes_no_notes(self):
        writeup.state_path(self.root, NAME).unlink()
        with self.assertRaisesRegex(pipeline.PipelineError, 'no draft'):
            self.write_up(notes=self.notes)


STRONGER = 'stronger_bound'
# The source of the new version, which covers both results.
UPDATED = {
    **TEXTS, 'body.tex':
        BODY + '\\begin{theorem}\\label{res:stronger_bound}\n'
        'The ratio is at most $3/2$.\n\\end{theorem}\n'
}
UPDATE_SELECTION = {
    'title': TITLE,
    'results': [RESULT, STRONGER],
    'why': 'Theorem 2 adds the bound 3/2, which strengthens Theorem 1.'
}


def update_verdict() -> dict:
    """What a verifier wrote of the new version of the test's paper."""
    found = verdict()
    found['theorems'].append({
        'result': STRONGER,
        'reading': 'For every instance the ratio is at most 3/2.',
        'faithful': True,
        'note': ''
    })
    return found


class UpdateTest(_Case):
    """The new version of a published paper."""

    def setUp(self):
        super().setUp()
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        self.first = self.write_up()
        fake_repo.git(self.root, 'merge', '-q', '--ff-only',
                      'writeup/toy_bound')
        self.published = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.agents = Agents()

    def add_result(self) -> None:
        """Adds a second result that a paper may cover, on main."""
        fake_repo.write_claim(self.root, claim=STRONGER, namespaced=True)
        writeups_test.write_result(self.root,
                                   id=STRONGER,
                                   claim='A stronger bound.',
                                   lean_theorem=fake_repo.claim_names(
                                       claim=STRONGER, namespaced=True)[0])
        # write_result writes the record of better_bound: move it.
        (self.root / 'results' / STRONGER).mkdir(parents=True, exist_ok=True)
        (self.root / 'results' / RESULT / 'result.json').replace(
            self.root / 'results' / STRONGER / 'result.json')
        fake_repo.git(self.root, 'checkout', '-q', '--',
                      f'results/{RESULT}/result.json')
        fake_repo.hand_seal(self.root, f'toy:{STRONGER}')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Add a stronger bound')

    def test_a_new_result_gives_a_new_version(self):
        self.add_result()
        self.agents = Agents([UPDATE_SELECTION], [UPDATED], [update_verdict()])
        outcome = self.write_up(update=True)
        self.assertEqual(self.actions(outcome),
                         ['compare', 'write', 'verify', 'deliver', 'stop'])
        self.assertEqual(outcome.results, (RESULT, STRONGER))
        self.assertRegex(outcome.branch, r'^writeup/toy_bound-\d{4}-\d{4}$')
        self.assertEqual(
            fake_repo.git(self.root, 'log', '--format=%s',
                          f'main..{outcome.branch}').splitlines(),
            ['Build paper toy_bound', 'Draft paper toy_bound'])
        compare, write = self.agents.tasks_of(writeup.WRITER)
        self.assertIn('## The published version', compare)
        self.assertIn(f'*   `{STRONGER}`:', compare.split('came since')[1])
        self.assertIn('## What the new version changes', write)
        self.assertIn(UPDATE_SELECTION['why'], write)
        self.assertIn('Its files are your last draft', write)
        # The README names the runs of both versions; the record of the
        # first is kept beside the new one.
        facts = writeups.parse_readme(NAME,
                                      self.show(outcome.branch, 'README.md'))
        self.assertEqual(len(facts.runs), 6)
        self.assertEqual(facts.numbers, {RESULT: '1', STRONGER: '2'})
        self.assertEqual(
            len(list(writeup.state_path(self.root, NAME).parent.iterdir())), 2)
        fake_repo.git(self.root, 'checkout', '-q', outcome.branch)
        self.assertEqual(writeups.problems(self.root), [])

    def test_the_writer_starts_from_the_published_source(self):
        self.add_result()
        seen = []

        def draft(tree: pathlib.Path) -> None:
            body = tree / LATEX / 'body.tex'
            seen.append(body.read_text())
            body.write_text(UPDATED['body.tex'])

        self.agents = Agents([UPDATE_SELECTION], [draft], [update_verdict()])
        self.assertIsNotNone(self.write_up(update=True).delivered)
        self.assertEqual(seen, [BODY])

    def test_nothing_new_starts_nothing(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'nothing to update'):
            self.write_up(update=True)
        self.assertEqual(self.agents.tasks, [])

    def test_notes_alone_revise_the_published_text(self):
        notes = ('Say what is known before the model.',)
        self.agents = Agents([], [{
            **TEXTS, 'body.tex': BODY + '\nMore.\n'
        }], [verdict()])
        outcome = self.write_up(update=True, notes=notes)
        self.assertEqual(self.actions(outcome),
                         ['write', 'verify', 'deliver', 'stop'])
        self.assertEqual(outcome.results, (RESULT,))
        write, = self.agents.tasks_of(writeup.WRITER)
        self.assertIn(f'*   {notes[0]}', write)
        self.assertIn('## The published version', write)

    def test_a_comparator_may_keep_the_paper_as_it_is(self):
        self.add_result()
        self.agents = Agents([{**SELECTION, 'why': 'Another question.'}])
        outcome = self.write_up(update=True)
        self.assertEqual(self.actions(outcome), ['compare', 'stop'])
        self.assertIn('keeps the paper as it is: Another question.',
                      outcome.ended)
        self.assertIsNone(outcome.delivered)
        # Started again, it starts nothing more.
        self.agents = Agents()
        self.assertIn('keeps the paper as it is',
                      self.write_up(update=True).ended)
        self.assertEqual(self.agents.tasks, [])

    def test_started_again_it_goes_on_with_its_version(self):
        self.add_result()
        self.agents = Agents([UPDATE_SELECTION], [None])
        first = self.write_up(update=True)
        self.agents = Agents([], [UPDATED], [update_verdict()])
        outcome = self.write_up(update=True)
        self.assertEqual(outcome.results, (RESULT, STRONGER))
        self.assertEqual(
            self.agents.tasks_of(
                writeup.WRITER)[0].count('## The published version'), 1)
        self.assertIsNotNone(outcome.delivered)
        self.assertEqual(first.title, outcome.title)

    def test_an_update_needs_a_published_paper(self):
        with self.assertRaisesRegex(pipeline.PipelineError, 'does not exist'):
            self.write_up(update=True, name='other_paper')
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    'one of the domain toy, not other'):
            self.write_up(update=True, domain='other')

    def test_without_update_a_published_paper_is_refused(self):
        with self.assertRaisesRegex(pipeline.PipelineError,
                                    '--update writes its new version'):
            self.write_up()


class DeliveryTest(_Case):
    """A paper that is built, on its way out."""

    def setUp(self):
        super().setUp()
        self.options = {'results': (RESULT,), 'title': TITLE}
        self.agents = Agents([], [TEXTS], [verdict()])

    def subjects(self) -> list[str]:
        """The subjects of the commits of the paper's branch."""
        return fake_repo.git(self.root, 'log', '--format=%s',
                             'main..writeup/toy_bound').splitlines()

    def entries(self) -> list[str]:
        """The entries of the inbox."""
        return (self.root / inbox.PATH).read_text().split('\n## ')[1:]

    def test_a_delivery_that_fails_is_taken_up_again(self):
        down = [True]

        def runner(argv, cwd, env=None):
            if down[0] and list(argv[:3]) == ['gh', 'pr', 'create']:
                return 1, 'gh: the network is down'
            return fake_repo.git_runner(argv, cwd, env)

        self.git_runner = runner
        outcome = self.write_up(deliver=delivery.PR, **self.options)
        self.assertIsNone(outcome.delivered)
        self.assertIn(
            'the paper is built, on writeup/toy_bound, and was not '
            'delivered', outcome.ended)
        self.assertIn('Run the command again to deliver it', outcome.ended)
        built = self.head()
        self.assertEqual(self.subjects(),
                         ['Build paper toy_bound', 'Draft paper toy_bound'])
        down[0] = False
        again = self.write_up(deliver=delivery.PR)
        self.assertEqual(again.delivered['pull_request'],
                         'https://github.com/o/r/pull/9')
        # The paper was built once: the branch is where it was.
        self.assertEqual((self.head(), again.delivered['commit']),
                         (built, built))
        self.assertEqual(len(self.agents.tasks), 2)
        self.assertEqual(len(self.entries()), 1)

    def test_a_paper_on_its_branch_is_taken_further(self):
        outcome = self.write_up(**self.options)
        self.assertEqual(
            (outcome.delivered['level'], outcome.delivered['pull_request']),
            (delivery.COMMIT, None))
        built = self.head()
        again = self.write_up(deliver=delivery.PR)
        self.assertEqual(
            (again.delivered['level'], again.delivered['pull_request']),
            (delivery.PR, 'https://github.com/o/r/pull/9'))
        self.assertEqual((self.head(), again.delivered['commit']),
                         (built, built))
        # No run was started for it, and the inbox has its one entry.
        self.assertEqual(len(self.agents.tasks), 2)
        self.assertEqual(len(self.entries()), 1)
        # A level that it has passed changes nothing.
        third = self.write_up(deliver=delivery.PUSH)
        self.assertEqual(third.delivered, again.delivered)

    def test_the_description_of_the_pull_request(self):
        bodies = []

        def runner(argv, cwd, env=None):
            if list(argv[:3]) == ['gh', 'pr', 'create']:
                bodies.append(argv[argv.index('--body') + 1])
            return fake_repo.git_runner(argv, cwd, env)

        self.git_runner = runner
        outcome = self.write_up(deliver=delivery.PR, **self.options)
        self.assertEqual(len(bodies), 1)
        body = bodies[0]
        self.assertIn(f'The paper "{TITLE}"', body)
        self.assertIn('| 1 | `better_bound` | L1 | agent |', body)
        self.assertIn(f'sha256 `{outcome.delivered["sha256"]}`', body)
        self.assertIn('No person has read it.', body)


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
                **SELECTION, 'title': 'A | B <details>'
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
        self.agents = Agents([], [TEXTS], [verdict(True, False)])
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

    def test_a_paper_keeps_its_results_and_its_title(self):
        self.agents = Agents([], [None])
        self.write_up(results=(RESULT,), title=TITLE)
        self.agents = Agents()
        self.assert_refused('has other results or another title: "' + TITLE,
                            results=(RESULT,),
                            title='Another title')
        # With the same ones, or with none, it goes on.
        self.agents = Agents([], [TEXTS], [verdict()])
        self.assertIsNotNone(
            self.write_up(results=(RESULT,), title=TITLE).delivered)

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
        self.agents = Agents([], [TEXTS])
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
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
        self.assertIsNotNone(self.write_up().delivered)

    def test_a_spent_cap_starts_no_further_run(self):
        self.agents = Agents([SELECTION], [TEXTS], [verdict()])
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
