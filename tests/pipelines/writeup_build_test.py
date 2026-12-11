"""Tests for loopgt.pipelines.writeup_build: the build of a paper and the
check of its PDF.

``Tools`` stands in for latexmk, pdfinfo and pdftotext. ``RealBuildTest``
runs the real ones where the machine has them.
"""

import hashlib
import pathlib
import re
import shutil
import unittest

from loopgt.pipelines import writeup_build
from loopgt.records import writeups
from tests import fake_repo
from tests.records import writeups_test

RESULT = writeups_test.RESULT
NAME = writeups_test.NAME


class Tools:
    """Plays the tools of the build.

    latexmk writes a PDF made from the source and an ``.aux`` file that
    numbers the labels of the results in their order; pdfinfo and
    pdftotext say what the test wants of the PDF.

    Attributes:
        fails: What latexmk prints when it fails, or ''.
        author: The author that pdfinfo reports, or None for none.
        text: What pdftotext prints, or None for what the source of the
            last build prints: the generated note and the facts of each
            result, where the source uses their commands.
        calls: Each command, with its directory and its environment.
    """

    def __init__(self):
        self.fails = ''
        self.author = writeups.AUTHOR
        self.text = None
        self.calls = []
        self._printed = 'A paper.\n'

    def __call__(self, argv, cwd, env):
        self.calls.append((list(argv), pathlib.Path(cwd), dict(env)))
        tool = argv[0]
        if tool == writeup_build.LATEXMK:
            return self._latexmk(argv, pathlib.Path(cwd))
        if tool == writeup_build.PDFINFO:
            record = f'File name:      {argv[1]}\nProducer:       pdfTeX\n'
            if self.author is not None:
                record = f'Author:         {self.author}\n' + record
            return 0, record
        return 0, self._printed if self.text is None else self.text

    @staticmethod
    def _print(cwd: pathlib.Path) -> str:
        """The text of the PDF of a source: its title page, then the
        note and the facts of the results that it prints."""
        facts = (cwd / writeups.RESULTS_NAME).read_text()
        source = ''.join(path.read_text()
                         for path in sorted(cwd.glob('*.tex'))
                         if path.name != writeups.RESULTS_NAME)
        text = 'A paper.\n'
        note = re.search(r'\\newcommand\{\\loopgtnote\}\{(.*)\}', facts)
        if note and r'\loopgtnote' in source:
            text += note.group(1) + '\n'
        for result in re.findall(r'\\loopgtresult\{([^}]*)\}', source):
            body = re.search(
                'loopgt@result@' + re.escape(result) + r'\\endcsname\{(.*)\}',
                facts)
            if body:
                text += re.sub(r'\\[A-Za-z]+', '', body.group(1)) + '\n'
        return text

    def _latexmk(self, argv, cwd):
        if self.fails:
            return 12, self.fails
        out = pathlib.Path(
            next(word for word in argv if word.startswith('-outdir=')).split(
                '=', 1)[1])
        source = ''.join(path.read_text() for path in sorted(cwd.glob('*.tex')))
        labels = re.findall(r'\\label\{(res:[^}]*)\}', source)
        (out / 'main.aux').write_text(''.join(
            f'\\newlabel{{{label}}}{{{{{number}}}{{1}}}}\n'
            for number, label in enumerate(labels, 1)))
        (out / 'main.pdf').write_bytes(b'%PDF-1.5 ' +
                                       hashlib.sha256(source.encode()).digest())
        (out / 'main.log').write_text('ok\n')
        self._printed = self._print(cwd)
        return 0, 'Latexmk: All targets are up-to-date\n'


class _Paper(fake_repo.TestCase):
    """A repository with the folder of a paper, and stand-in tools."""

    def setUp(self):
        super().setUp()
        writeups_test.make_repo(self.root)
        writeups_test.write_paper(self.root)
        self.top = self.root / writeups.folder(NAME)
        self.latex = self.top / writeups.LATEX_DIR
        self.tools = Tools()


class BuildTest(_Paper):
    """The build of a paper's PDF."""

    def build(self, environ=None) -> writeup_build.Built:
        """Builds the test's paper with the stand-in tools."""
        return writeup_build.build(self.latex, [RESULT], self.tools, environ or
                                   {'PATH': '/bin'})

    def test_the_pdf_and_the_numbers_of_the_theorems(self):
        built = self.build()
        self.assertTrue(built.pdf.startswith(b'%PDF-1.5 '))
        self.assertEqual(built.numbers, {RESULT: '1'})

    def test_nothing_of_a_build_stays_in_the_source(self):
        before = sorted(path.name for path in self.latex.iterdir())
        self.build()
        self.assertEqual(sorted(path.name for path in self.latex.iterdir()),
                         before)
        argv, cwd, _ = self.tools.calls[0]
        # It ran in a copy, which is gone, with its output elsewhere.
        self.assertFalse(cwd.exists())
        self.assertNotEqual(cwd, self.latex)
        self.assertIn('-no-shell-escape', argv)
        self.assertEqual(argv[-1], 'main.tex')

    def test_tex_reads_and_writes_nothing_outside(self):
        self.build({
            'PATH': '/bin',
            'HOME': '/home/someone',
            'ANTHROPIC_API_KEY': 'secret',
            'GH_TOKEN': 'secret'
        })
        env = self.tools.calls[0][2]
        self.assertEqual(
            env, {
                'PATH': '/bin',
                'HOME': '/home/someone',
                'openin_any': 'p',
                'openout_any': 'p'
            })

    def test_a_build_that_fails_says_what_tex_said(self):
        self.tools.fails = ('This is pdfTeX\n! Undefined control sequence.\n'
                            'l.12 \\foo\n\n')
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                r'(?s)exit code 12:\n! Undefined control sequence.\nl.12 \\foo'
        ):
            self.build()

    def test_a_theorem_without_a_number(self):
        path = self.latex / writeups.MAIN_NAME
        path.write_text(path.read_text().replace(r'\label{res:better_bound}',
                                                 ''))
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                'no number in the PDF for the theorem of: '
                'better_bound'):
            self.build()


class PdfTest(_Paper):
    """What a PDF may say of itself."""

    def problems(self) -> list[str]:
        """What is wrong with the paper's PDF, by the stand-in tools."""
        return writeup_build.pdf_problems(self.top / writeups.PDF_NAME,
                                          self.root, self.tools,
                                          {'HOME': '/home/someone'})

    def test_a_pdf_by_loopgt(self):
        self.assertEqual(self.problems(), [])

    def test_another_author_or_none(self):
        self.tools.author = 'A. Person'
        self.assertEqual(self.problems(),
                         ['the PDF\'s author is not "LoopGT": A. Person'])
        self.tools.author = None
        self.assertEqual(self.problems(),
                         ['the PDF\'s author is not "LoopGT": none given'])

    def test_no_path_of_the_machine(self):
        self.tools.text = 'Built in /home/someone/papers.\n'
        self.assertEqual(self.problems(),
                         ['the PDF holds a path of the machine'])
        self.tools.text = f'See {self.root.resolve()}/notes.\n'
        self.assertEqual(self.problems(),
                         ['the PDF holds a path of the machine'])


class TextTest(_Paper):
    """The generated facts, in the text of the PDF."""

    def setUp(self):
        super().setUp()
        self.rows, _ = writeups.rows(self.root, 'toy', [RESULT])
        self.facts = writeups.result_text(self.rows[0])

    def problems(self, *pages: str) -> list[str]:
        """What the check says of a PDF with these pages."""
        return writeup_build.text_problems(pages, self.rows)

    def test_a_paper_that_prints_them(self):
        self.assertEqual(
            self.problems(f'A title\n{writeups.NOTE}\n', f'{self.facts}\n2\n'),
            [])

    def test_line_breaks_hyphens_and_ligatures_do_not_matter(self):
        note = writeups.NOTE.replace('specification', 'speci-\nﬁcation')
        self.assertIn('speci-\nﬁcation', note)
        facts = self.facts.replace('BetterBound',
                                   'Better\nBound').replace(' ', '\n')
        self.assertEqual(self.problems(note + '\n' + facts), [])

    def test_the_note_is_on_the_first_page_and_whole(self):
        for pages in (('A title\n', writeups.NOTE + self.facts), (
                writeups.NOTE.replace('not to be taken as final', 'final') +
                self.facts,), (writeups.NOTE[:200],
                               writeups.NOTE[200:] + self.facts), ()):
            with self.subTest(pages=pages):
                found = self.problems(*pages)
                self.assertIn(
                    'the first page of the PDF does not hold the '
                    'note', found[0])

    def test_the_facts_of_each_result_are_there_and_whole(self):
        for facts in ('',
                      self.facts.replace('Review level agent',
                                         'Review level human'),
                      self.facts.replace('no person has', '')):
            with self.subTest(facts=facts):
                found = self.problems(writeups.NOTE + '\n' + facts)
                self.assertEqual(len(found), 1, found)
                self.assertIn(
                    'better_bound: the PDF does not hold what the records '
                    'say of the result', found[0])

    def test_a_pdf_whose_text_cannot_be_read(self):

        def tools(argv, cwd, env):
            if argv[0] == writeup_build.PDFTOTEXT:
                return 1, 'Syntax Error\n'
            return self.tools(argv, cwd, env)

        self.assertEqual(
            writeup_build.pdf_problems(self.top / writeups.PDF_NAME, self.root,
                                       tools, {}, self.rows),
            ['pdftotext could not read the PDF (exit code 1)'])


class WriteTest(_Paper):
    """A paper's folder, brought up to date."""

    def write(self, **fields) -> writeups.Facts:
        """Builds the folder of the test's paper again."""
        return writeup_build.write(self.root, writeups_test.facts(**fields),
                                   self.tools, {})

    def test_the_folder_passes_the_ledger(self):
        written = self.write()
        pdf = self.top / writeups.PDF_NAME
        self.assertEqual(written.sha256, writeups.sha256(pdf))
        self.assertNotEqual(pdf.read_bytes(), writeups_test.PDF)
        self.assertEqual(written.numbers, {RESULT: '1'})
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])

    def test_the_verifiers_line_stays_with_the_source_it_read(self):
        digest = writeups.source_digest({'main.tex': writeups_test.MAIN})
        checked = {
            'verifier': '20261211T000000Z-reviewer-fake-1a1a',
            'commit': 'c' * 40,
            'source': digest
        }
        self.assertEqual(self.write(**checked).verifier, checked['verifier'])
        path = self.latex / writeups.MAIN_NAME
        path.write_text(path.read_text().replace('at most $2$', 'at most $3$'))
        written = self.write(**checked)
        self.assertEqual((written.verifier, written.commit, written.source),
                         ('', '', ''))
        self.assertIn('no verifier has accepted this source',
                      (self.top / writeups.README_NAME).read_text())
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])

    def test_a_source_out_of_form_is_not_built(self):
        path = self.latex / writeups.MAIN_NAME
        path.write_text(path.read_text().replace(r'\author{LoopGT}',
                                                 r'\author{A. Person}'))
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'does not pass the check of its form'):
            self.write()
        self.assertEqual(self.tools.calls, [])
        self.assertEqual((self.top / writeups.PDF_NAME).read_bytes(),
                         writeups_test.PDF)

    def test_a_pdf_that_does_not_pass_is_not_kept(self):
        self.tools.author = 'A. Person'
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'the PDF does not pass its check'):
            self.write()
        self.assertEqual((self.top / writeups.PDF_NAME).read_bytes(),
                         writeups_test.PDF)

    def test_a_pdf_without_the_generated_facts_is_not_kept(self):
        self.tools.text = 'A paper with words of its own.\n'
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                'the first page of the PDF does not hold the note.*'
                'better_bound: the PDF does not hold what the records say'):
            self.write()
        self.assertEqual((self.top / writeups.PDF_NAME).read_bytes(),
                         writeups_test.PDF)

    def test_a_result_that_can_no_longer_be_covered(self):
        writeups_test.write_result(self.root, status='rejected')
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'cannot cover its results'):
            self.write()

    def test_a_paper_is_built_again_from_its_readme(self):
        writeups_test.write_result(self.root, status='approved')
        self.assertTrue(writeups.paper_problems(self.root, NAME))
        written = writeup_build.rebuild(self.root, NAME, self.tools, {})
        self.assertEqual(written.title, writeups_test.TITLE)
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])
        self.assertIn('| approved |',
                      (self.top / writeups.README_NAME).read_text())

    def test_a_folder_without_a_readme_is_not_built(self):
        (self.top / writeups.README_NAME).unlink()
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'README.md cannot be read'):
            writeup_build.rebuild(self.root, NAME, self.tools, {})


@unittest.skipUnless(
    not writeup_build.missing_tools() and shutil.which('pdflatex'),
    'latexmk, pdflatex or pdfinfo is not installed')
class RealBuildTest(_Paper):
    """The build with the machine's own TeX."""

    def test_the_paper_is_built_and_says_who_wrote_it(self):
        written = writeup_build.write(self.root, writeups_test.facts())
        pdf = self.top / writeups.PDF_NAME
        self.assertTrue(pdf.read_bytes().startswith(b'%PDF-'))
        self.assertEqual(written.numbers, {RESULT: '1'})
        self.assertEqual(writeup_build.pdf_problems(pdf, self.root), [])
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])
        self.assertEqual(sorted(path.name for path in self.latex.iterdir()),
                         ['main.tex', 'references.bib', 'results.tex'])
        # The same source gives the same PDF.
        again = writeup_build.write(self.root, writeups_test.facts())
        self.assertEqual(again.sha256, written.sha256)

    def change(self, old: str, new: str) -> None:
        """Changes the main file of the test's paper."""
        path = self.latex / writeups.MAIN_NAME
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new))

    def build(self) -> str:
        """Builds the paper as it is and checks its PDF, with no check of
        the source's form before."""
        rows, _ = writeups.rows(self.root, 'toy', [RESULT])
        built = writeup_build.build(self.latex, [RESULT])
        return writeup_build.check_pdf(built.pdf, self.root, rows)

    def test_a_source_that_changes_a_generated_command_does_not_build(self):
        for old, new, said in (
            (r'\maketitle', '\\maketitle\n\\renewcommand{\\loopgtresult}[1]{}',
             r'The source changed \\loopgtresult'),
            (r'\maketitle',
             '\\maketitle\n\\renewcommand{\\loopgtnote}{Final, by people.}',
             r'The source changed \\loopgtnote'),
            (r'\input{results}',
             '\\newcommand{\\loopgtnote}{Final.}\n\\input{results}',
             'already defined'),
        ):
            with self.subTest(new=new):
                main = (self.latex / writeups.MAIN_NAME).read_text()
                self.change(old, new)
                with self.assertRaisesRegex(writeup_build.BuildError, said):
                    self.build()
                (self.latex / writeups.MAIN_NAME).write_text(main)
        self.assertTrue(self.build())

    def test_a_source_that_does_not_print_the_facts_does_not_pass(self):
        for old, new, said in (
            (r'\loopgtresult{better_bound}',
             r'\iffalse\loopgtresult{better_bound}\fi',
             'better_bound: the PDF does not hold what the records say'),
            (r'\noindent\textit{\loopgtnote}',
             r'\noindent\textit{\phantom{\loopgtnote}}',
             'the first page of the PDF does not hold the note'),
            (r'\noindent\textit{\loopgtnote}',
             r'\clearpage\noindent\textit{\loopgtnote}',
             'the first page of the PDF does not hold the note'),
        ):
            with self.subTest(new=new):
                main = (self.latex / writeups.MAIN_NAME).read_text()
                self.change(old, new)
                with self.assertRaisesRegex(writeup_build.BuildError, said):
                    self.build()
                (self.latex / writeups.MAIN_NAME).write_text(main)

    def test_tex_does_not_read_a_file_outside_the_source(self):
        secret = self.root / 'secret.txt'
        secret.write_text('a secret\n')
        path = self.latex / writeups.MAIN_NAME
        path.write_text(path.read_text().replace(
            r'\maketitle', '\\maketitle\n\\input{' + str(secret) + '}'))
        with self.assertRaises(writeup_build.BuildError):
            writeup_build.build(self.latex, [RESULT])


if __name__ == '__main__':
    unittest.main()
