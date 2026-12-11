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
MAIN = r'''\documentclass{article}
\usepackage{amsthm}
\newtheorem{theorem}{Theorem}
\input{results}
\title{A better bound for the toy model}
\author{LoopGT}
\begin{document}
\maketitle
\noindent\textit{\loopgtnote}
\begin{theorem}\label{res:better_bound}
The ratio is at most $2$~\cite{smith2010}.
\end{theorem}
\loopgtresult{better_bound}
\bibliographystyle{plain}
\bibliography{references}
\end{document}
'''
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


def write_paper(root: pathlib.Path, main: str = MAIN, **fields):
    """Writes the folder of the test's paper as a build leaves it, and
    returns the facts of its README."""
    top = root / writeups.folder(NAME)
    (top / writeups.LATEX_DIR).mkdir(parents=True, exist_ok=True)
    (top / writeups.LATEX_DIR / writeups.MAIN_NAME).write_text(main)
    (top / writeups.PDF_NAME).write_bytes(PDF)
    found = facts(numbers={RESULT: '1'},
                  sha256=writeups.sha256(top / writeups.PDF_NAME),
                  **fields)
    files, _ = writeups.generated(root, found)
    for inside, content in files.items():
        (top / inside).write_text(content)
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
        for level, said in (('L5', 'which no machine stands for'),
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
    """The two generated files of a paper's source."""

    def test_the_facts_of_each_result(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        text = writeups.results_tex(found)
        line, = (line for line in text.splitlines()
                 if 'loopgt@result@better_bound' in line)
        self.assertIn('Trust level L1: the Lean kernel checked its proof', line)
        self.assertIn(
            'Review level agent: an agent compared its specification with '
            'the source, and no person has', line)
        # The names are in typewriter type, escaped, and may break.
        self.assertIn(r'better\_bound', line)
        self.assertIn(r'\allowbreak{}', line)
        # A source that defines one of the two commands does not build.
        self.assertIn(r'\newcommand{\loopgtnote}{This paper was written', text)
        self.assertIn(r'\newcommand{\loopgtresult}[1]{', text)
        self.assertIn(r'\errmessage{The source changed \string\loopgtresult}',
                      text)
        self.assertIn(r'\pdfinfo{/Author (LoopGT)}', text)

    def test_the_facts_of_a_result_as_plain_text(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        self.assertEqual(
            writeups.result_text(found[0]),
            'Lean theorem LoopGT.Toy.BetterBound.better_bound, stated in '
            'lean/LoopGT/Domains/Toy/Claims/BetterBound.lean. Trust level '
            'L1: the Lean kernel checked its proof, with the standard axioms '
            'only. Review level agent: an agent compared its specification '
            'with the source, and no person has.')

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

    def problems(self, main: str = MAIN, **others) -> list[str]:
        """What is wrong with a source whose main file is ``main``."""
        return writeups.tex_problems({
            'main.tex': main,
            **others
        }, [RESULT], [KEY])

    def test_a_source_in_its_form(self):
        self.assertEqual(self.problems(), [])

    def test_what_a_source_must_hold(self):
        for gone, said in (
            (r'\documentclass{article}', 'has one \\documentclass'),
            (r'\author{LoopGT}', 'the author is \\author{LoopGT}'),
            (r'\input{results}', 'reads the generated facts'),
            (r'\noindent\textit{\loopgtnote}', 'the first page carries'),
            (r'\label{res:better_bound}',
             'carries \\label{res:better_bound} once: found 0 time(s)'),
            (r'\loopgtresult{better_bound}',
             'carries \\loopgtresult{better_bound} once: found 0 time(s)'),
            (r'\bibliography{references}', 'a paper that cites ends with'),
        ):
            with self.subTest(gone=gone):
                found = self.problems(MAIN.replace(gone, ''))
                self.assertEqual(len(found), 1, found)
                self.assertIn(said, found[0])

    def test_what_a_source_may_not_hold(self):
        for added, said in (
            (r'\author{A. Person}', 'the paper has one \\author'),
            (r'\loopgtresult{better_bound}', 'found 2 time(s)'),
            (r'\loopgtresult{other}', 'other: the paper does not cover'),
            (r'\cite{jones1999}', 'the key jones1999 is cited'),
            (r'\input{/etc/hosts}', 'reads its own files only'),
            (r'\includegraphics{plot}', 'may not hold \\includegraphics'),
            (r'\immediate\write18{ls}', 'may not hold \\write18'),
            (r'\bibliographystyle{alpha}', 'may not hold \\bibliographystyle{'),
            (r'\makeatletter\let\loopgt@made@note\relax',
             'may not hold \\loopgt@made@note: of the commands of the '
             'generated facts it uses \\loopgtnote and \\loopgtresult'),
            (r'\makeatletter', 'may not hold \\makeatletter'),
            (r'\scantokens{x}', 'may not hold \\scantokens'),
            ('\\begin{filecontents}{results.tex}\n\\end{filecontents}',
             'may not hold \\begin{filecontents'),
            (r'\loopgtfacts', 'may not hold \\loopgtfacts'),
        ):
            with self.subTest(added=added):
                found = self.problems(
                    MAIN.replace(r'\maketitle', '\\maketitle\n' + added))
                self.assertTrue(any(said in problem for problem in found),
                                found)

    def test_another_class_is_refused(self):
        found = self.problems(
            MAIN.replace(r'\documentclass{article}', r'\documentclass{llncs}'))
        self.assertIn('one of article, amsart', found[0])

    def test_a_comment_does_not_count(self):
        self.assertEqual(
            self.problems(
                MAIN.replace(r'\maketitle',
                             '\\maketitle\n% \\includegraphics{plot}')), [])
        # Nor does it supply what the source must hold.
        found = self.problems(
            MAIN.replace(r'\loopgtresult{better_bound}',
                         r'% \loopgtresult{better_bound}'))
        self.assertIn('found 0 time(s)', found[0])

    def test_a_paper_reads_its_own_files(self):
        main = MAIN.replace(r'\maketitle', '\\maketitle\n\\input{intro}')
        self.assertEqual(self.problems(main, **{'intro.tex': 'Hello.'}), [])
        self.assertIn('intro: the source reads its own files only',
                      self.problems(main))

    def test_the_names_of_the_writers_files(self):
        found = writeups.tex_problems({
            'main.tex': MAIN,
            'results.tex': ''
        }, [RESULT], [KEY])
        self.assertIn('results.tex: the writer\'s files are named', found[0])
        self.assertEqual(
            writeups.tex_problems({'Intro.tex': ''}, [], [])[-1],
            'there is no main.tex')


class ReadmeTest(_Repo):
    """The README of a paper, generated and read back."""

    def test_what_it_says_is_read_back(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        given = facts(numbers={RESULT: '1'},
                      sha256='ab' * 32,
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

    def test_a_paper_that_no_verifier_accepted_and_that_is_not_built(self):
        found, _ = writeups.rows(self.root, 'toy', [RESULT])
        text = writeups.readme(found, facts())
        self.assertIn('no verifier has accepted this source', text)
        self.assertIn('`paper.pdf`: sha256 `-`', text)
        self.assertEqual(writeups.parse_readme(NAME, text), facts())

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

    def test_the_generated_facts_are_not_edited(self):
        write_paper(self.root)
        path = self.top / writeups.LATEX_DIR / writeups.RESULTS_NAME
        path.write_text(path.read_text().replace('Review level agent',
                                                 'Review level human'))
        self.assert_problem('latex/results.tex is not what the records give')

    def test_the_pdf_is_the_one_whose_hash_the_readme_gives(self):
        write_paper(self.root)
        (self.top / writeups.PDF_NAME).write_bytes(PDF + b'more')
        self.assert_problem('paper.pdf is not the file whose sha256')
        (self.top / writeups.PDF_NAME).unlink()
        self.assert_problem('paper.pdf is not the file whose sha256')

    def test_the_source_is_what_the_verifier_read(self):
        digest = writeups.source_digest({'main.tex': MAIN})
        write_paper(self.root,
                    verifier='20261211T000000Z-reviewer-fake-1a1a',
                    commit='c' * 40,
                    source=digest)
        self.assertEqual(writeups.paper_problems(self.root, NAME), [])
        path = self.top / writeups.LATEX_DIR / writeups.MAIN_NAME
        path.write_text(path.read_text().replace('at most $2$', 'at most $1$'))
        self.assert_problem('the source is not what the verifier read')

    def test_the_form_of_the_source_is_checked(self):
        write_paper(self.root, main=MAIN.replace(r'\author{LoopGT}', ''))
        self.assert_problem('the author is \\author{LoopGT}')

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
        (latex / 'intro.tex').write_text('x' * (writeups.MOST_BYTES + 1))
        self.assert_problem('latex/intro.tex is over 1048576 bytes')

    def test_a_folder_without_a_readme(self):
        (self.top / writeups.LATEX_DIR).mkdir(parents=True)
        self.assert_problem('README.md cannot be read')


if __name__ == '__main__':
    unittest.main()
