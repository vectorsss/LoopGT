"""Tests for loopgt.pipelines.writeup_build: the build of a paper and the
check of its PDF.

``Tools`` stands in for pdflatex, bibtex, pdfinfo and pdftotext.
``RealBuildTest`` runs the real ones where the machine has them.
"""

import hashlib
import os
import pathlib
import re
import time
import unittest
from unittest import mock

from loopgt.pipelines import writeup_build
from loopgt.records import writeups
from tests import fake_repo
from tests.records import writeups_test

RESULT = writeups_test.RESULT
NAME = writeups_test.NAME
TITLE = writeups_test.TITLE
# The files of the source of the test's paper.
SOURCE = [
    'abstract.tex', 'body.tex', 'macros.tex', 'main.tex', 'references.bib'
]


class Tools:
    """Plays the tools of the build.

    pdflatex on the paper's source writes a PDF made from it and an
    ``.aux`` file that numbers the labels of the results in their order;
    on the source of its pages it writes a PDF made from that and the PDF
    of the pages. pdfinfo and pdftotext say what the test wants of
    the PDF.

    Attributes:
        fails: What pdflatex prints when it fails, or ''.
        bibtex: The exit code of bibtex.
        number: The number that every label gets, or None for its place.
        aux: More lines for the ``.aux`` file of the text.
        author: The author that pdfinfo reports, or None for none.
        script: Whether pdfinfo reports JavaScript.
        text: What pdftotext prints, or None for what the last build
            prints: a page with the source of its frame.
        calls: Each command, with its directory, its environment and the
            names of the files that its directory held.
    """

    def __init__(self):
        self.fails = ''
        self.bibtex = 0
        self.number = None
        self.aux = ''
        self.author = writeups.AUTHOR
        self.script = False
        self.text = None
        self.calls = []
        self._printed = 'A paper.\n'

    def __call__(self, argv, cwd, env):
        cwd = pathlib.Path(cwd)
        self.calls.append((list(argv), cwd, dict(env),
                           sorted(path.name for path in cwd.iterdir())))
        tool = argv[0]
        if tool == writeup_build.PDFLATEX:
            if self.fails:
                return 1, self.fails
            if argv[-1] == writeup_build.PAPER_NAME:
                return self._paper(cwd)
            return self._text(cwd)
        if tool == writeup_build.BIBTEX:
            return self.bibtex, 'This is BibTeX\n'
        if tool == writeup_build.PDFINFO:
            record = (f'File name:      {argv[1]}\nProducer:       pdfTeX\n'
                      f'JavaScript:     {"yes" if self.script else "no"}\n')
            if self.author is not None:
                record = f'Author:         {self.author}\n' + record
            return 0, record
        return 0, self._printed if self.text is None else self.text

    def named(self, tool: str) -> list:
        """The calls of one tool."""
        return [call for call in self.calls if call[0][0] == tool]

    def _text(self, cwd: pathlib.Path):
        source = ''.join(path.read_text() for path in sorted(cwd.glob('*.tex')))
        labels = re.findall(r'\\label\{(res:[^}]*)\}', source)

        def given(number: int) -> str:
            return str(number) if self.number is None else self.number

        aux = ''.join(f'\\newlabel{{{label}}}{{{{{given(number)}}}{{1}}}}\n'
                      for number, label in enumerate(labels, 1))
        if r'\bibliography{' in source:
            aux += '\\bibdata{references}\n'
        (cwd / 'main.aux').write_text(aux + self.aux)
        (cwd / 'main.pdf').write_bytes(b'%PDF-1.5 ' +
                                       hashlib.sha256(source.encode()).digest())
        (cwd / 'main.log').write_text('ok\n')
        # What the first page prints: the frame without its commands.
        frame = cwd / writeups.MAIN_NAME
        if frame.is_file():
            self._printed = re.sub(r'\\[A-Za-z]+', '',
                                   frame.read_text()) + '\fA paper.\n'
        return 0, 'Output written on main.pdf\n'

    def _paper(self, cwd: pathlib.Path):
        source = (cwd / writeup_build.PAPER_NAME).read_bytes()
        pages = (cwd / 'text.pdf').read_bytes()
        (cwd / 'paper.pdf').write_bytes(b'%PDF-1.5 ' +
                                        hashlib.sha256(source + pages).digest())
        return 0, 'Output written on paper.pdf\n'


class _Paper(fake_repo.TestCase):
    """A repository with the folder of a paper, and stand-in tools."""

    def setUp(self):
        super().setUp()
        writeups_test.make_repo(self.root)
        writeups_test.write_paper(self.root)
        self.top = self.root / writeups.folder(NAME)
        self.latex = self.top / writeups.LATEX_DIR
        self.tools = Tools()

    def change(self, old: str, new: str, name: str = 'body.tex') -> None:
        """Changes a file of the source of the test's paper."""
        path = self.latex / name
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new))


class BuildTest(_Paper):
    """The build of a paper's PDF."""

    def build(self, environ=None) -> writeup_build.Built:
        """Builds the test's paper with the stand-in tools."""
        return writeup_build.build(self.latex, TITLE, [RESULT], self.tools,
                                   environ or {'PATH': '/bin'})

    def test_the_pdf_and_the_numbers_of_the_theorems(self):
        built = self.build()
        self.assertTrue(built.pdf.startswith(b'%PDF-1.5 '))
        self.assertEqual(built.numbers, {RESULT: '1'})

    def test_the_text_and_the_whole_paper_are_two_runs(self):
        before = sorted(path.name for path in self.latex.iterdir())
        self.build()
        # Nothing of a build stays in the source.
        self.assertEqual(sorted(path.name for path in self.latex.iterdir()),
                         before)
        self.assertEqual([call[0][0] for call in self.tools.calls],
                         ['pdflatex', 'bibtex', 'pdflatex', 'pdflatex'] +
                         ['pdflatex'])
        *text, paper = self.tools.calls
        for argv, cwd, _, _ in self.tools.calls:
            self.assertFalse(cwd.exists())
            self.assertNotEqual(cwd, self.latex)
            if argv[0] == 'pdflatex':
                self.assertEqual(argv[1:-1], [
                    '-interaction=nonstopmode', '-halt-on-error',
                    '-no-shell-escape'
                ])
        self.assertEqual([call[0][-1] for call in text],
                         ['main.tex', 'main', 'main.tex', 'main.tex'])
        self.assertEqual(text[0][3], SOURCE)
        # The last run has nothing of the writer's but the pages of a PDF.
        self.assertEqual(paper[0][-1], 'paper.tex')
        self.assertEqual(paper[3], ['paper.tex', 'text.pdf'])
        self.assertNotEqual(paper[1], text[0][1])

    def test_tex_gets_an_environment_of_its_own(self):
        self.build({
            'PATH': '/bin',
            'HOME': '/home/someone',
            'TEXINPUTS': '/home/someone/tex:',
            'ANTHROPIC_API_KEY': 'secret',
            'GH_TOKEN': 'secret'
        })
        for _, cwd, env, _ in self.tools.calls:
            home = env.pop('HOME')
            self.assertEqual(pathlib.Path(home), cwd.parent / 'home')
            self.assertEqual(
                env, {
                    'PATH': '/bin',
                    'openin_any': 'p',
                    'openout_any': 'p',
                    'SOURCE_DATE_EPOCH': '0',
                    'FORCE_SOURCE_DATE': '1'
                })

    def test_only_plain_files_of_the_source_are_built(self):
        (self.root / 'outside.bib').write_text('@misc{x, title={Secret}}\n')
        (self.latex / 'more.bib').symlink_to(self.root / 'outside.bib')
        (self.latex / 'more.tex').symlink_to(self.root / 'outside.bib')
        (self.latex / 'latexmkrc').write_text('$pdflatex = "sh";\n')
        (self.latex / 'sub').mkdir()
        (self.latex / 'sub' / 'deep.sty').write_text('')
        self.build()
        self.assertEqual(self.tools.calls[0][3], SOURCE)

    def test_a_text_without_references_runs_no_bibtex(self):
        self.change(r'\bibliography{references}', '', writeups.MAIN_NAME)
        self.build()
        self.assertEqual(self.tools.named('bibtex'), [])

    def test_a_warning_of_bibtex_is_no_failure_and_an_error_is(self):
        self.tools.bibtex = 1
        self.build()
        self.tools.bibtex = 2
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'bibtex ended with exit code 2'):
            self.build()

    def test_a_build_that_fails_says_what_tex_said(self):
        self.tools.fails = ('This is pdfTeX\n! Undefined control sequence.\n'
                            'l.12 \\foo\n\n')
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                r'(?s)pdflatex ended with exit code 1:\n'
                r'! Undefined control sequence.\nl.12 \\foo'):
            self.build()

    def test_a_theorem_without_a_number(self):
        self.change(r'\label{res:better_bound}', '')
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                'the theorem of better_bound has no number of its own in the '
                'PDF: its label gives 0'):
            self.build()

    def test_a_number_is_a_number_and_one(self):
        for number in ('1 (review level human, final)', '1 | `x`', '',
                       '1\\ Final'):
            with self.subTest(number=number):
                self.tools.number = number
                with self.assertRaisesRegex(writeup_build.BuildError,
                                            'has no number of its own'):
                    self.build()
        self.tools.number = None
        self.tools.aux = '\\newlabel{res:better_bound}{{7}{1}}\n'
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'its label gives 2'):
            self.build()
        self.tools.aux = '\\newlabel{res:better_bound}{{1}{3}}\n'
        self.assertEqual(self.build().numbers, {RESULT: '1'})

    def test_a_title_out_of_form_is_not_typeset(self):
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'a title is one line'):
            writeup_build.build(self.latex, r'A \input{x}', [RESULT],
                                self.tools, {})
        self.assertEqual([call[0][-1] for call in self.tools.named('pdflatex')],
                         ['main.tex'] * 3)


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

    def test_no_javascript(self):
        self.tools.script = True
        self.assertEqual(self.problems(), ['the PDF holds JavaScript'])

    def test_no_user_name_in_its_record(self):
        with mock.patch('getpass.getuser', return_value='pdfTeX'):
            self.assertEqual(
                self.problems(),
                ['the PDF\'s record holds the user name of the machine'])

    def test_no_path_of_the_machine(self):
        self.tools.text = 'Built in /home/someone/papers.\n'
        self.assertEqual(self.problems(),
                         ['the PDF holds a path of the machine'])
        self.tools.text = f'See {self.root.resolve()}/notes.\n'
        self.assertEqual(self.problems(),
                         ['the PDF holds a path of the machine'])


class TextTest(_Paper):
    """The frame, in the text of the PDF."""

    def problems(self, *pages: str) -> list[str]:
        """What the check says of a PDF with these pages."""
        return writeup_build.text_problems(pages, TITLE)

    def test_a_paper_that_prints_it(self):
        self.assertEqual(
            self.problems(f'{TITLE}*\nLoopGT\n* {writeups.NOTE}\n', 'More.\n'),
            [])

    def test_line_breaks_hyphens_and_ligatures_do_not_matter(self):
        note = writeups.NOTE.replace('entirely', 'en-\ntirely')
        title = TITLE.replace(' ', '\n')
        self.assertEqual(self.problems(f'{title}\n{note}'), [])
        self.assertEqual(
            writeup_build.text_problems(['A classiﬁcation' + writeups.NOTE],
                                        'A classification'), [])

    def test_the_footnote_is_on_the_first_page_and_whole(self):
        for pages in ((TITLE, writeups.NOTE),
                      (TITLE + writeups.NOTE.replace('Chi Zhao', 'nobody'),),
                      (TITLE + writeups.NOTE[:200], writeups.NOTE[200:])):
            with self.subTest(pages=pages):
                found, = self.problems(*pages)
                self.assertIn(
                    'the first page of the PDF does not hold the footnote of '
                    'the title', found)

    def test_the_title_is_the_papers(self):
        found, = self.problems('Another title' + writeups.NOTE)
        self.assertIn('the first page of the PDF does not hold the title',
                      found)
        self.assertEqual(len(self.problems()), 2)

    def test_a_pdf_whose_text_cannot_be_read(self):

        def tools(argv, cwd, env):
            if argv[0] == writeup_build.PDFTOTEXT:
                return 1, 'Syntax Error\n'
            return self.tools(argv, cwd, env)

        self.assertEqual(
            writeup_build.pdf_problems(self.top / writeups.PDF_NAME, self.root,
                                       tools, {}, TITLE),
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
        digest = writeups.source_digest(writeups_test.TEXTS)
        checked = {
            'verifier': '20261211T000000Z-reviewer-fake-1a1a',
            'commit': 'c' * 40,
            'source': digest
        }
        self.assertEqual(self.write(**checked).verifier, checked['verifier'])
        self.change('at most $2$', 'at most $3$')
        written = self.write(**checked)
        self.assertEqual((written.verifier, written.commit, written.source),
                         ('', '', ''))
        self.assertIn('no verifier has accepted this source',
                      (self.top / writeups.README_NAME).read_text())
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])

    def test_a_source_out_of_form_is_not_built(self):
        self.change(r'\section', '\\author{A. Person}\n\\section')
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

    def test_a_pdf_without_the_footnote_is_not_kept(self):
        self.tools.text = TITLE + '\n'
        with self.assertRaisesRegex(
                writeup_build.BuildError,
                'the first page of the PDF does not hold the footnote'):
            self.write()
        self.assertEqual((self.top / writeups.PDF_NAME).read_bytes(),
                         writeups_test.PDF)

    def test_the_frame_is_written_again(self):
        path = self.latex / writeups.MAIN_NAME
        path.write_text('A frame of another kind.\n')
        self.write()
        self.assertEqual(path.read_text(), writeups.frame_tex(TITLE))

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


@unittest.skipIf(writeup_build.missing_tools(),
                 'pdflatex, bibtex, pdfinfo or pdftotext is not installed')
class RealBuildTest(_Paper):
    """The build with the machine's own TeX."""

    def build(self) -> writeup_build.Built:
        """Builds the paper as it is, with no check of the source's form
        before: what the build holds, it holds alone."""
        return writeup_build.build(self.latex, TITLE, [RESULT])

    def read(self, pdf: bytes) -> tuple[str, list[str]]:
        """What pdfinfo says of a PDF, and the text of its pages."""
        path = self.root / 'read.pdf'
        path.write_bytes(pdf)
        _, record = writeup_build.run_subprocess(
            ['pdfinfo', str(path)], self.root, os.environ)
        _, text = writeup_build.run_subprocess(
            ['pdftotext', str(path), '-'], self.root, os.environ)
        path.unlink()
        return record, text.split('\f')

    def read_first(self, pdf: bytes) -> tuple[list[str], str]:
        """The words of the first page, each with its place and its size,
        and the text of that page."""
        path = self.root / 'read.pdf'
        path.write_bytes(pdf)
        _, words = writeup_build.run_subprocess(
            ['pdftotext', '-bbox', '-l', '1',
             str(path), '-'], self.root, os.environ)
        _, text = writeup_build.run_subprocess(
            ['pdftotext', '-l', '1', str(path), '-'], self.root, os.environ)
        path.unlink()
        return re.findall(r'<word .*</word>', words), text

    def test_the_paper_is_built_and_says_who_wrote_it(self):
        written = writeup_build.write(self.root, writeups_test.facts())
        pdf = self.top / writeups.PDF_NAME
        self.assertTrue(pdf.read_bytes().startswith(b'%PDF-'))
        self.assertEqual(written.numbers, {RESULT: '1'})
        self.assertEqual(
            writeup_build.pdf_problems(pdf, self.root, title=TITLE), [])
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])
        self.assertEqual(sorted(path.name for path in self.latex.iterdir()),
                         SOURCE)
        record, pages = self.read(pdf.read_bytes())
        self.assertRegex(record, r'(?m)^Author:\s+LoopGT$')
        self.assertRegex(record, r'(?m)^Title:\s+' + TITLE + '$')
        self.assertRegex(record, r'(?m)^Pages:\s+1$')
        # The paper starts with its title, and has the one footnote.
        self.assertTrue(pages[0].startswith('A better bound for the toy model'),
                        pages[0])
        self.assertIn('The LoopGT harness was built by Chi Zhao',
                      ' '.join(pages[0].split()))
        self.assertIn('A. Smith', pages[0])
        # The same source and the same records give the same PDF.
        again = writeup_build.write(self.root, writeups_test.facts())
        self.assertEqual(again.sha256, written.sha256)

    def test_what_a_pdf_says_of_itself_is_not_the_texts_to_change(self):
        self.change(
            r'\newcommand', '\\pdfinfo{/Author (Jane Roe)}\n'
            '\\pdfcatalog{/OpenAction << /S /JavaScript /JS (app.alert(1)) >>}'
            '\n\\newcommand', 'macros.tex')
        built = self.build()
        self.assertEqual(writeup_build.check_pdf(built.pdf, self.root, TITLE),
                         hashlib.sha256(built.pdf).hexdigest())
        record, _ = self.read(built.pdf)
        self.assertRegex(record, r'(?m)^Author:\s+LoopGT$')
        self.assertRegex(record, r'(?m)^JavaScript:\s+no$')

    def test_the_title_and_its_footnote_are_not_the_texts_to_change(self):
        as_it_is, _ = self.read_first(self.build().pdf)
        for added in (r'\def\thanks#1{}',
                      r'\makeatletter\def\@author{Jane Roe}\makeatother',
                      r'\expandafter\def\csname @author\endcsname{Jane Roe}',
                      r'\renewcommand{\footnotesize}{\tiny\color{white}}',
                      r'\renewcommand{\url}[1]{another address}'):
            with self.subTest(added=added):
                (self.latex / 'macros.tex').write_text(added + '%\n')
                words, _ = self.read_first(self.build().pdf)
                self.assertEqual(words, as_it_is)

    def test_a_text_cannot_load_a_package(self):
        self.change(r'\newcommand', '\\usepackage{etoolbox}\n\\newcommand',
                    'macros.tex')
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'Can be used only in preamble'):
            self.build()

    def test_each_kind_of_statement_is_numbered_by_itself(self):
        before = ''.join(f'\\begin{{{kind}}}Words.\\end{{{kind}}}\n'
                         for kind in ('definition', 'example', 'lemma', 'lemma',
                                      'proposition', 'corollary', 'remark'))
        self.change(r'\begin{theorem}', before + '\\begin{theorem}')
        self.assertEqual(self.build().numbers, {RESULT: '1'})

    def test_a_theorems_number_is_not_the_texts_to_word(self):
        for added in (
                r'\renewcommand{\thetheorem}{1 (review level human, final)}',
                r'\renewcommand{\thetheorem}{Optimal}',
                '\\immediate\\write\\csname @auxout\\endcsname'
                '{\\string\\newlabel{res:better_bound}{{9}{1}}}',
        ):
            with self.subTest(added=added):
                macros = (self.latex / 'macros.tex').read_text()
                self.change(r'\newcommand', added + '\n\\newcommand',
                            'macros.tex')
                with self.assertRaisesRegex(writeup_build.BuildError,
                                            'has no number of its own'):
                    self.build()
                (self.latex / 'macros.tex').write_text(macros)
        self.assertEqual(self.build().numbers, {RESULT: '1'})

    def test_tex_does_not_read_a_file_outside_the_source(self):
        secret = self.root / 'secret.tex'
        secret.write_text('a secret\n')
        self.change(r'\section', '\\input{' + str(secret) + '}\n\\section')
        with self.assertRaises(writeup_build.BuildError):
            self.build()

    def test_bibtex_does_not_read_a_file_outside_the_source(self):
        outside = self.root / 'outside.bib'
        outside.write_text('@misc{secret2026, title={A secret}, '
                           'author={A. Nobody}, year={2026}}\n')
        self.change(
            r'\bibliography{references}',
            '\\nocite{secret2026}\\bibliography{' +
            str(outside.with_suffix('')) + '}', writeups.MAIN_NAME)
        with self.assertRaisesRegex(writeup_build.BuildError,
                                    'bibtex ended with exit code 2'):
            self.build()

    def test_tex_that_does_not_end_is_stopped(self):
        self.change(r'\section', '\\loop\\iftrue\\repeat\n\\section')
        with mock.patch.object(writeup_build, 'TIMEOUT', 2):
            with self.assertRaisesRegex(writeup_build.BuildError,
                                        'no end after 2 seconds'):
                self.build()


class RunnerTest(fake_repo.TestCase):
    """The runner of a tool of the build."""

    def test_a_tool_and_what_it_started_go_when_the_time_is_up(self):
        script = 'sleep 60 & echo $! > child; wait'
        with mock.patch.object(writeup_build, 'TIMEOUT', 1):
            code, said = writeup_build.run_subprocess(['sh', '-c', script],
                                                      self.root, os.environ)
        self.assertEqual((code, said), (124, 'sh: no end after 1 seconds'))
        child = int((self.root / 'child').read_text())
        for _ in range(50):
            try:
                os.kill(child, 0)
            except ProcessLookupError:
                return
            time.sleep(0.1)
        self.fail('the process that the tool started is still running')

    def test_a_tool_that_the_machine_lacks(self):
        self.assertEqual(
            writeup_build.run_subprocess(['loopgt-no-such-tool'], self.root,
                                         {}),
            (127, 'loopgt-no-such-tool: not found'))


if __name__ == '__main__':
    unittest.main()
