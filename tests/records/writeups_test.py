"""Tests for loopgt.records.writeups: what a paper may say of its results,
and what the ledger holds its folder to."""

import dataclasses
import json
import pathlib
import unittest

from loopgt.records import writeups
from tests import fake_repo

RESULT = 'better_bound'
NAME = 'toy_bound'
TITLE = 'A better bound for the toy model'
KEY = 'smith2010'
BODY = r'''\section{Introduction}
\begin{theorem}\label{res:better_bound}
The ratio is at most $2$~\cite{smith2010}.
\end{theorem}
'''
# The writer's files of the test's paper.
TEXTS = {
    'macros.tex': '\\newcommand{\\N}{\\mathbb{N}}\n',
    'abstract.tex': 'We bound the ratio of the toy model.\n',
    'body.tex': BODY
}
# In two parts: the gate takes a file for a PDF that holds the magic
# bytes near its start.
PDF = b'%' + b'PDF-1.5 a paper\n'


def write_result(root: pathlib.Path, status: str = 'verified', **fields):
    """Writes the record of the result of the claim ``better_bound``."""
    record = json.loads(
        fake_repo.result_record('APPROVE',
                                status=status,
                                grade='INCREMENTAL',
                                namespaced=True))
    record.update(fields)
    folder = root / 'results' / RESULT
    folder.mkdir(parents=True, exist_ok=True)
    (folder / 'result.json').write_text(json.dumps(record))


def make_repo(root: pathlib.Path, sealed: bool = True) -> None:
    """Gives a fake repository a model with its sources and one claim that
    Lean proved, both sealed unless ``sealed`` is false."""
    fake_repo.write_domain(root)
    fake_repo.write_claim(root, namespaced=True)
    fake_repo.write_model_sources(root)
    write_result(root)
    if sealed:
        for unit in ('toy', f'toy:{RESULT}'):
            fake_repo.hand_seal(root, unit)


def facts(**fields) -> writeups.Facts:
    """The facts of the README of the test's paper."""
    return writeups.Facts(name=NAME,
                          title=TITLE,
                          domain='toy',
                          results=(RESULT,),
                          **fields)


def write_paper(root: pathlib.Path, body: str = BODY, **fields):
    """Writes the folder of the test's paper as a build leaves it, and
    returns the facts of its README."""
    top = root / writeups.folder(NAME)
    latex = top / writeups.LATEX_DIR
    latex.mkdir(parents=True, exist_ok=True)
    (latex / writeups.MAIN_NAME).write_text(writeups.frame_tex(TITLE))
    for name, text in {**TEXTS, 'body.tex': body}.items():
        (latex / name).write_text(text)
    bib, _ = writeups.bibliography(writeups.records(root, 'toy', [RESULT]))
    (latex / writeups.BIB_NAME).write_text(bib)
    (top / writeups.PDF_NAME).write_bytes(PDF)
    found = facts(numbers={RESULT: '1'},
                  sha256=writeups.sha256(top / writeups.PDF_NAME),
                  bibliography=writeups.sha256(latex / writeups.BIB_NAME),
                  **fields)
    rows, _ = writeups.rows(root, 'toy', [RESULT])
    (top / writeups.README_NAME).write_text(writeups.readme(rows, found))
    return found


class _Repo(fake_repo.TestCase):
    """A repository with one result that a paper may cover."""

    def setUp(self):
        super().setUp()
        make_repo(self.root)


class RowsTest(_Repo):
    """Which results a paper may cover."""

    def test_a_result_that_a_machine_checked_on_a_sealed_specification(self):
        found, wrong = writeups.rows(self.root, 'toy', [RESULT])
        self.assertEqual(wrong, [])
        self.assertEqual(len(found), 1)
        row = found[0]
        self.assertEqual(
            (row.theorem, row.file, row.trust, row.review, row.status),
            ('LoopGT.Toy.BetterBound.better_bound',
             'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean', 'L1', 'agent',
             'verified'))
        self.assertEqual(
            [row.result for row in writeups.candidates(self.root, 'toy')],
            [RESULT])

    def test_not_one_that_nothing_checked_yet(self):
        write_result(self.root, status='candidate')
        _, wrong = writeups.rows(self.root, 'toy', [RESULT])
        self.assertIn('its status is candidate', wrong[0])
        self.assertEqual(writeups.candidates(self.root, 'toy'), [])

    def test_not_an_observation_and_not_an_informal_result(self):
        for level, said in (('L5', 'says of its results that Lean proved'),
                            ('L4', 'its trust level is L4'),
                            ('I', 'an informal result')):
            with self.subTest(level=level):
                row = dataclasses.replace(writeups.rows(self.root, 'toy',
                                                        [RESULT])[0][0],
                                          trust=level)
                self.assertIn(said, writeups.coverable(row))

    def test_not_one_whose_specification_is_a_draft(self):
        (self.root / 'sealed.lock').unlink()
        _, wrong = writeups.rows(self.root, 'toy', [RESULT])
        self.assertIn('its review level is draft', wrong[0])

    def test_not_an_unknown_result_and_none_twice(self):
        _, wrong = writeups.rows(self.root, 'toy', ['other'])
        self.assertEqual(wrong, ['other: no result of the domain toy'])
        _, wrong = writeups.rows(self.root, 'toy', [RESULT, RESULT])
        self.assertEqual(wrong, ['a paper covers each result once'])


class GeneratedTest(_Repo):
    """What code writes of a paper: its frame and its bibliography."""

    def test_the_frame(self):
        lines = writeups.frame_tex(TITLE).splitlines()
        title, = (line for line in lines if line.startswith(r'\title{'))
        # The title carries the one footnote, and nothing before the
        # abstract says anything else of how the paper was made.
        self.assertTrue(
            title.startswith(r'\title{A better bound for the toy model\thanks{'
                             'This paper was entirely obtained by LoopGT, '),
            title)
        self.assertTrue(
            title.endswith('The LoopGT harness was built by Chi Zhao. The '
                           r'Lean proofs are available at \protect\url{https://'
                           'github.com/vectorsss/LoopGT}.}}'), title)
        start = lines.index(r'\begin{document}')
        self.assertEqual(lines[start:], [
            r'\begin{document}', r'\maketitle', r'\input{macros}',
            r'\begin{abstract}', r'\input{abstract}', r'\end{abstract}',
            r'\input{body}', r'\bibliographystyle{plain}',
            r'\bibliography{references}', r'\end{document}'
        ])
        self.assertIn(r'\author{LoopGT}', lines)
        self.assertIn(r'\date{}', lines)
        # Nothing of the writer's is read before the title is typeset.
        self.assertNotIn('input', ' '.join(lines[:start]))

    def test_a_frame_without_references(self):
        self.assertNotIn('bibliography', writeups.frame_tex(TITLE, cites=False))

    def test_a_number_is_a_number(self):
        for number in ('1', '2.3', 'A.1', '12'):
            self.assertTrue(writeups.NUMBER.fullmatch(number), number)
        for number in ('', '1 (final)', '1|x', '1\n\nFinal.', '{1}', '.1', '1.',
                       'Optimal', 'final', 'AB', '1.2.3.4.5', '1234',
                       r'\textbf'):
            self.assertFalse(writeups.NUMBER.fullmatch(number), number)

    def test_a_title_is_plain(self):
        for title in ('A bound: lower, and upper?', "The agents' game 2/3"):
            self.assertIsNone(writeups.title_problem(title), title)
        for title in ('', ' A bound', 'A  bound', 'A bound\nFinal', 'A `b`',
                      'A | B', '<details>', '# A bound', '@someone', 'A_b',
                      'Löwner', r'A \textbf{bound}', 'x' * 161, 7):
            with self.subTest(title=title):
                self.assertIn('a title is one line',
                              writeups.title_problem(title) or '')
        with self.assertRaisesRegex(writeups.WriteupError, 'a title is'):
            writeups.frame_tex('A | B')

    def test_a_text_is_escaped(self):
        self.assertEqual(writeups.tex(r'50% of a_b & {c}'),
                         r'50\% of a\_b \& \{c\}')

    def test_the_keys_of_the_bibliography(self):
        listed = writeups.records(self.root, 'toy', [RESULT])
        text, keys = writeups.bibliography(listed)
        self.assertEqual(keys, [KEY])
        self.assertIn('@misc{smith2010,', text)
        self.assertIn('title = {{A bound}}', text)

    def test_two_records_of_one_author_and_year(self):
        first = fake_repo.source(title='Zeta bounds')
        second = fake_repo.source(title='Alpha bounds',
                                  authors=['B. Jones', 'A. Smith'])
        third = fake_repo.source(title='Beta bounds')
        keyed = writeups.keyed([first, second, third])
        self.assertEqual({
            key: record['title'] for key, record in keyed.items()
        }, {
            'jones2010': 'Alpha bounds',
            'smith2010a': 'Beta bounds',
            'smith2010b': 'Zeta bounds'
        })

    def test_a_record_is_listed_once(self):
        fake_repo.write_sources(self.root / 'results' / RESULT)
        listed = writeups.records(self.root, 'toy', [RESULT])
        self.assertEqual(len(listed), 1)


class FormTest(unittest.TestCase):
    """The form of a paper's source."""

    def problems(self, body: str = BODY, **others) -> list[str]:
        """What is wrong with a source whose text is ``body``."""
        return writeups.tex_problems({
            **TEXTS, 'body.tex': body,
            **others
        }, [RESULT], [KEY])

    def added(self, text: str) -> list[str]:
        """What is wrong with the source with a line more."""
        return self.problems(BODY + text + '\n')

    def test_a_source_in_its_form(self):
        self.assertEqual(self.problems(), [])

    def test_what_a_source_must_hold(self):
        for gone, said in (
            (r'\label{res:better_bound}',
             'carries \\label{res:better_bound} once: found 0 time(s)'),
            (r'~\cite{smith2010}', 'the paper cites no source'),
        ):
            with self.subTest(gone=gone):
                found = self.problems(BODY.replace(gone, ''))
                self.assertEqual(len(found), 1, found)
                self.assertIn(said, found[0])

    def test_a_paper_without_source_records_cites_nothing(self):
        texts = {**TEXTS, 'body.tex': BODY.replace(r'~\cite{smith2010}', '')}
        self.assertEqual(writeups.tex_problems(texts, [RESULT], []), [])

    def test_what_a_source_may_not_hold(self):
        for added, said in (
            (r'\author{A. Person}', '\\author is not for the writer'),
            (r'\author {Jane Roe}', '\\author is not for the writer'),
            (r'\title{Another title}', '\\title is not for the writer'),
            (r'\documentclass{llncs}', '\\documentclass is not for'),
            (r'\renewcommand{\thanks}[1]{}', '\\thanks is not for'),
            (r'\begin{abstract}', 'the environment abstract is not for'),
            (r'\end {document}', 'the environment document is not for'),
            (r'\label{res:better_bound}', 'found 2 time(s)'),
            (r'\label {res:other}', 'other: the paper does not cover'),
            (r'\cite{jones1999}', 'the key jones1999 is cited'),
            (r'\cite {jones1999}', 'the key jones1999 is cited'),
            (r'\input{/etc/hosts}', 'reads its own files only'),
            (r'\input results', 'in braces'),
            (r'\includegraphics{plot}', 'may not hold \\includegraphics'),
            (r'\immediate\write18{ls}', 'may not hold \\write18'),
            (r'\write 18{ls}', 'may not hold \\write18'),
            (r'\bibliographystyle{alpha}', '\\bibliographystyle is not for'),
            (r'\bibliography{mine}', '\\bibliography is not for'),
            (r'\makeatletter', 'may not hold \\makeatletter'),
            (r'\scantokens{x}', 'may not hold \\scantokens'),
            ('\\begin {filecontents}[overwrite]{biber.conf}',
             'may not hold the environment filecontents'),
            (r'\usepackage[backend=biber]{biblatex}',
             'may not hold the package biblatex'),
            (r'\addbibresource{/home/x/private.bib}',
             'may not hold \\addbibresource'),
            (r'\today', 'may not hold \\today'),
        ):
            with self.subTest(added=added):
                found = self.added(added)
                self.assertTrue(any(said in problem for problem in found),
                                found)

    def test_what_a_comment_holds_does_not_count_as_there(self):
        found = self.problems(
            BODY.replace(r'\label{res:better_bound}',
                         r'% \label{res:better_bound}'))
        self.assertIn('found 0 time(s)', found[0])
        # Nor after a line break and a percent sign, which TeX reads as a
        # comment too.
        found = self.problems(BODY.replace(r'\label{', r'\\%\label{'))
        self.assertIn('found 0 time(s)', found[0])
        # A percent sign that is printed starts none.
        self.assertEqual(
            self.problems(BODY.replace(r'\label{', r'50\% \label{')), [])

    def test_what_a_source_may_not_hold_it_holds_in_no_comment(self):
        self.assertIn('may not hold \\includegraphics',
                      self.added(r'% \includegraphics{plot}')[0])
        # After a percent sign that TeX prints, the line goes on.
        found = self.added(r'\verb+%+ \makeatletter \cite{nobody1999} '
                           r'\input{/etc/passwd} \label{res:other}')
        for said in ('may not hold \\makeatletter', 'the key nobody1999',
                     '/etc/passwd: the source reads its own files only',
                     'other: the paper does not cover'):
            self.assertTrue(any(said in problem for problem in found), found)

    def test_a_paper_reads_its_own_files(self):
        body = BODY + '\\input{intro}\n'
        self.assertEqual(self.problems(body, **{'intro.tex': 'Hello.'}), [])
        self.assertIn('intro: the source reads its own files only',
                      self.problems(body))

    def test_the_names_of_the_writers_files(self):
        for name in ('Intro.tex', writeups.MAIN_NAME):
            found = self.problems(**{name: ''})
            self.assertIn(f'{name}: the writer\'s files are named', found[0])
        self.assertEqual(writeups.tex_problems({}, [], []), [
            'there is no macros.tex', 'there is no abstract.tex',
            'there is no body.tex'
        ])
        self.assertTrue(writeups.is_source_name('intro_2.tex'))
        for name in ('Intro.tex', 'a/b.tex', '.tex', 'x.bib', '../x.tex',
                     'main.tex'):
            self.assertFalse(writeups.is_source_name(name), name)


class ReadmeTest(_Repo):
    """The README of a paper, generated and read back."""

    def test_what_it_says_is_read_back(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        given = facts(numbers={RESULT: '1'},
                      sha256='ab' * 32,
                      bibliography='ef' * 32,
                      verifier='20261211T000000Z-reviewer-fake-1a1a',
                      commit='c' * 40,
                      source='d' * 64,
                      runs=('run-1', 'run-2'))
        text = writeups.readme(found, given)
        self.assertEqual(writeups.parse_readme(NAME, text), given)
        self.assertIn('*   Author: LoopGT', text)
        self.assertIn('CC-BY-4.0', text)
        self.assertIn(
            '| 1 | `better_bound` | `LoopGT.Toy.BetterBound.better_bound` | '
            '`lean/LoopGT/Domains/Toy/Claims/BetterBound.lean` | L1 | agent '
            '| verified |', text)
        self.assertIn('It is an agent\'s reading, and no person\'s', text)
        # How the paper was made and what its levels mean is said here.
        self.assertIn(
            '## How it was made\n\nThis paper was entirely obtained '
            'by LoopGT', text)
        self.assertIn(
            '## What each theorem rests on\n\nWhat stands behind a '
            'theorem is its trust level', text)

    def test_a_paper_that_no_verifier_accepted_and_that_is_not_built(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        text = writeups.readme(found, facts())
        self.assertIn('no verifier has accepted this source', text)
        self.assertIn('`paper.pdf`: sha256 `-`', text)
        self.assertIn('`latex/references.bib`: sha256 `-`', text)
        self.assertEqual(writeups.parse_readme(NAME, text), facts())

    def test_a_number_that_is_none_is_not_read_back(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        text = writeups.readme(found, facts(numbers={RESULT: '1'}))
        for number in ('1 (review level human, final)', '1 | `x` | y',
                       '<b>1</b>'):
            with self.subTest(number=number):
                changed = text.replace('| 1 | `better_bound`',
                                       f'| {number} | `better_bound`')
                self.assertNotEqual(changed, text)
                read = writeups.parse_readme(NAME, changed)
                self.assertNotIn(number, read.numbers.values())

    def test_a_file_that_is_no_readme(self):
        with self.assertRaisesRegex(writeups.WriteupError, 'starts with'):
            writeups.parse_readme(NAME, 'Hello.\n')
        with self.assertRaisesRegex(writeups.WriteupError, 'its domain'):
            writeups.parse_readme(NAME, '# A title\n')


class LedgerTest(_Repo):
    """What the ledger holds a paper's folder to."""

    def setUp(self):
        super().setUp()
        self.top = self.root / writeups.folder(NAME)

    def assert_problem(self, said: str) -> None:
        """Asserts that the ledger reports one problem that says ``said``."""
        found = writeups.paper_problems(self.root, NAME)
        self.assertEqual(len(found), 1, found)
        self.assertIn(said, found[0])

    def test_a_paper_as_a_build_leaves_it(self):
        write_paper(self.root)
        self.assertEqual(writeups.problems(self.root), [])
        self.assertEqual(writeups.names(self.root), [NAME])

    def test_no_paper_is_no_problem(self):
        self.assertEqual(writeups.problems(self.root), [])

    def test_a_readme_says_no_more_than_the_records(self):
        write_paper(self.root)
        path = self.top / writeups.README_NAME
        path.write_text(path.read_text().replace('| L1 | agent |',
                                                 '| L1 | human |'))
        self.assert_problem('README.md is not what the records give')
        self.assertTrue(
            writeups.problems(self.root)[0].startswith(
                'loopgt_research_papers/toy_bound: README.md is not'))

    def test_a_level_that_changed_leaves_the_paper_out_of_date(self):
        write_paper(self.root)
        write_result(self.root, status='approved')
        found = writeups.paper_problems(self.root, NAME)
        self.assertEqual(len(found), 1, found)
        self.assertIn('build-writeup toy_bound', found[0])

    def test_a_result_that_a_paper_can_no_longer_cover(self):
        write_paper(self.root)
        write_result(self.root, status='rejected')
        found = writeups.paper_problems(self.root, NAME)
        self.assertIn('better_bound: its status is rejected', found[0])

    def test_a_result_whose_specification_fell_to_a_draft(self):
        write_paper(self.root)
        (self.root / 'sealed.lock').unlink()
        found = writeups.problems(self.root)
        self.assertIn('better_bound: its review level is draft', found[0])

    def test_the_bibliography_is_the_one_of_the_build(self):
        write_paper(self.root)
        path = self.top / writeups.LATEX_DIR / writeups.BIB_NAME
        path.write_text(path.read_text().replace('A bound', 'A better bound'))
        self.assert_problem('latex/references.bib is not the file whose '
                            'sha256 the README gives')
        path.unlink()
        found = writeups.paper_problems(self.root, NAME)
        self.assertIn('latex/references.bib is not the file whose sha256',
                      found[0])

    def test_a_new_source_record_leaves_a_paper_as_it_is(self):
        write_paper(self.root)
        first = fake_repo.source()
        del first['uses']
        second = fake_repo.source(authors=['B. Jones'],
                                  title='Another bound',
                                  year=2026,
                                  links=['https://example.org/another'])
        del second['uses']
        fake_repo.write_sources(self.root / 'domains' / 'toy', first, second)
        _, keys = writeups.bibliography(
            writeups.records(self.root, 'toy', [RESULT]))
        self.assertEqual(len(keys), 2)
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])

    def test_a_paper_cites_the_keys_of_its_own_bibliography(self):
        write_paper(self.root,
                    body=BODY.replace(r'\cite{smith2010}', r'\cite{jones2026}'))
        self.assert_problem('the key jones2026 is cited')

    def test_the_pdf_is_the_one_whose_hash_the_readme_gives(self):
        write_paper(self.root)
        (self.top / writeups.PDF_NAME).write_bytes(PDF + b'more')
        self.assert_problem('paper.pdf is not the file whose sha256')
        (self.top / writeups.PDF_NAME).unlink()
        self.assert_problem('paper.pdf is not the file whose sha256')

    def test_the_source_is_what_the_verifier_read(self):
        digest = writeups.source_digest(TEXTS)
        write_paper(self.root,
                    verifier='20261211T000000Z-reviewer-fake-1a1a',
                    commit='c' * 40,
                    source=digest)
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])
        path = self.top / writeups.LATEX_DIR / 'body.tex'
        path.write_text(path.read_text().replace('at most $2$', 'at most $1$'))
        self.assert_problem('the source is not what the verifier read')

    def test_the_form_of_the_source_is_checked(self):
        write_paper(self.root, body=BODY + r'\author{A. Person}')
        self.assert_problem('\\author is not for the writer')

    def test_the_frame_is_the_generated_one(self):
        write_paper(self.root)
        path = self.top / writeups.LATEX_DIR / writeups.MAIN_NAME
        path.write_text(path.read_text().replace('Chi Zhao', 'nobody'))
        self.assert_problem('latex/main.tex is not the generated frame')
        path.unlink()
        self.assert_problem('latex/main.tex cannot be read')

    def test_a_folder_holds_nothing_else(self):
        write_paper(self.root)
        (self.top / writeups.LATEX_DIR / 'main.aux').write_text('')
        (self.top / 'notes.txt').write_text('')
        found = writeups.paper_problems(self.root, NAME)
        self.assertEqual(len(found), 2, found)
        self.assertIn('latex/main.aux: a paper\'s folder holds', found[0])
        self.assertIn('notes.txt', found[1])

    def test_a_source_file_is_a_plain_file_of_a_papers_size(self):
        write_paper(self.root)
        latex = self.top / writeups.LATEX_DIR
        (self.root / 'outside.txt').write_text('Not of the paper.\n')
        (latex / 'intro.tex').symlink_to(self.root / 'outside.txt')
        found = writeups.paper_problems(self.root, NAME)
        self.assertEqual(len(found), 2, found)
        self.assertIn('latex/intro.tex: a paper\'s folder holds', found[0])
        self.assertEqual(found[1], 'latex/intro.tex is not a plain file')
        (latex / 'intro.tex').unlink()
        (self.root / 'elsewhere').mkdir()
        (latex / 'more').symlink_to(self.root / 'elsewhere')
        self.assert_problem('latex/more: a paper\'s folder holds')
        (latex / 'more').unlink()
        (latex / 'intro.tex').write_text('x' * (writeups.MOST_BYTES + 1))
        self.assert_problem('latex/intro.tex is over 1048576 bytes')

    def test_a_folder_without_a_readme(self):
        (self.top / writeups.LATEX_DIR).mkdir(parents=True)
        self.assert_problem('README.md cannot be read')


if __name__ == '__main__':
    unittest.main()
