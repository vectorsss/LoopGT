"""The build of a write-up: its PDF from its source and the records, and
what the PDF says of itself.

A paper's folder (``loopgt.records.writeups``) holds its source, and the
PDF that this module builds. Nothing in CI builds a PDF: the README gives
the hash of the one that was built, and that it comes from the source
beside it is the word of this module.

The build
=========

Two runs of TeX that share nothing but a PDF:

1.  ``build_text`` copies the plain ``.tex`` and ``.bib`` files of
    ``latex/`` into a temporary directory and typesets the paper there:
    ``pdflatex``, ``bibtex`` if it has a list of references, then
    ``pdflatex`` twice. It returns the PDF and the number of each result's
    theorem, which the labels of the source give
    (``writeups.LABEL_PREFIX``): a number, or the build fails.
2.  ``assemble`` typesets, in another temporary directory, a source that
    code alone wrote: the pages of that PDF, taken in as pages. The
    writer's TeX does not run here, so it cannot change the PDF's author
    or what the PDF does when it is opened.

The source was written by an agent. So TeX runs without the shell
(``-no-shell-escape``), may read and write no file outside its directory
and the TeX installation (``openin_any`` and ``openout_any`` set to
``p``, which ``bibtex`` obeys too), and gets an environment of its own:
the search path, an empty home directory, so that no file of the user's
configures it, and a fixed clock. No other program runs: no ``latexmk``,
whose configuration files are code, and no ``biber``, which reads and
writes where it is told. No by-product of a build is ever in ``latex/``.
The same source and the same records give the same PDF with the same
TeX.

The check
=========

``pdf_problems`` reads what the PDF says of itself with ``pdfinfo``: the
author is "LoopGT" (``writeups.AUTHOR``), it holds no JavaScript, and
that record does not hold the user name of the machine; and neither the
record nor the text of the paper, which ``pdftotext`` gives, holds a path
of the machine: its home directory, the repository's path or its
directory of temporary files. A user name alone is not looked for in the
text, where it may be a word of the paper. ``text_problems`` reads the
first page back: it holds the title and the footnote of the frame. The
comparison is of letters and digits alone, so line breaks, hyphens and
ligatures do not matter.

A paper's folder
================

``write`` brings a paper's folder up to date from the records: the
generated files of ``latex/``, the PDF, and the README with the two hashes
and the numbers of the theorems. ``rebuild`` does that for a paper in the
work tree, as ``python -m loopgt build-writeup`` does: after a level of a
result changed, or after a correction of the source by hand. A source that
is no longer what the verifier read loses the verifier's line.
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import getpass
import hashlib
import os
import pathlib
import re
import shutil
import signal
import subprocess
import tempfile
import unicodedata

from loopgt.records import writeups

PDFLATEX = 'pdflatex'
BIBTEX = 'bibtex'
PDFINFO = 'pdfinfo'
PDFTOTEXT = 'pdftotext'
# The source of the whole paper in its build, and its PDF.
PAPER_NAME = 'paper.tex'
# The file of the paper's pages in that build.
_TEXT_NAME = 'text.pdf'
# The source of the whole paper: its pages, and in the PDF's own record the
# author and the title, and nothing of the machine or of the time of the
# build, so that the same source gives the same PDF.
_PAGES = r"""\documentclass{article}
\usepackage{pdfpages}
\pdfinfo{/Author (LoopGT) /Title (TITLE)}
\pdfinfoomitdate=1 \pdfsuppressptexinfo=-1 \pdftrailerid{}
\begin{document}
\includepdf[pages=-,fitpaper]{text.pdf}
\end{document}
"""
# How TeX runs: it asks nothing, stops at the first error, starts no
# program.
_TEX = ('-interaction=nonstopmode', '-halt-on-error', '-no-shell-escape')
# The exit code from which bibtex reports an error, not a warning.
_BIBTEX_ERROR = 2
# How long one build may take, in seconds.
TIMEOUT = 600
# The lines of TeX's output that a failed build reports.
MOST_LINES = 40
_KEPT_ENV = ('PATH', 'TMPDIR', 'LANG')
_LABEL = re.compile(r'\\newlabel\{' + re.escape(writeups.LABEL_PREFIX) +
                    r'([^}]*)\}\{\{([^{}]*)\}')
_AUTHOR = re.compile(r'^Author:\s*(.*)$', re.M)
_SCRIPT = re.compile(r'^JavaScript:\s*yes', re.M)

# A runner executes argv in a directory with an environment and returns
# (exit code, output).
Runner = Callable[[Sequence[str], pathlib.Path, Mapping[str, str]], tuple[int,
                                                                          str]]


class BuildError(RuntimeError):
    """A paper could not be built, or its PDF does not pass the check."""


@dataclasses.dataclass(frozen=True)
class Built:
    """What a build gave.

    Attributes:
        pdf: The PDF.
        numbers: The number of each result's theorem, by result.
    """
    pdf: bytes
    numbers: dict[str, str]


def run_subprocess(argv: Sequence[str], cwd: pathlib.Path,
                   env: Mapping[str, str]) -> tuple[int, str]:
    """Runs a tool of the build and returns its exit code and its output.

    The tool runs in a process group of its own, which goes as a whole
    when the time is up: TeX in a loop does not outlive its build.
    """
    try:
        # pylint: disable-next=consider-using-with
        process = subprocess.Popen(list(argv),
                                   cwd=cwd,
                                   env=dict(env),
                                   stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT,
                                   stdin=subprocess.DEVNULL,
                                   start_new_session=True)
    except FileNotFoundError:
        return 127, f'{argv[0]}: not found'
    try:
        output, _ = process.communicate(timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate()
        return 124, f'{argv[0]}: no end after {TIMEOUT} seconds'
    return process.returncode, output.decode('utf-8', errors='replace')


def missing_tools() -> list[str]:
    """Returns the tools of the build that the machine lacks."""
    return [
        tool for tool in (PDFLATEX, BIBTEX, PDFINFO, PDFTOTEXT)
        if shutil.which(tool) is None
    ]


def _environment(environ: Mapping[str, str],
                 home: pathlib.Path) -> dict[str, str]:
    """The environment of a build (module docstring, "The build")."""
    env = {key: environ[key] for key in _KEPT_ENV if key in environ}
    return {
        **env, 'HOME': str(home),
        'openin_any': 'p',
        'openout_any': 'p',
        'SOURCE_DATE_EPOCH': '0',
        'FORCE_SOURCE_DATE': '1'
    }


def _errors(output: str) -> str:
    """The lines of TeX's output that say what failed: each error with the
    lines after it, or the end of the output if TeX named none."""
    lines = output.splitlines()
    kept: list[str] = []
    for index, line in enumerate(lines):
        if line.startswith('!'):
            kept += lines[index:index + 4]
    return '\n'.join((kept or lines[-MOST_LINES:])[:MOST_LINES])


@dataclasses.dataclass(frozen=True)
class _Scratch:
    """A directory of one build, with the home directory and the
    environment that its tools get."""
    top: pathlib.Path
    work: pathlib.Path
    env: dict[str, str]
    runner: Runner

    @classmethod
    def make(cls, top: str, runner: Runner,
             environ: Mapping[str, str] | None) -> '_Scratch':
        """Makes the directories of a build inside ``top``."""
        environ = os.environ if environ is None else environ
        work = pathlib.Path(top) / 'work'
        home = pathlib.Path(top) / 'home'
        work.mkdir()
        home.mkdir()
        return cls(pathlib.Path(top), work, _environment(environ, home), runner)

    def run(self, tool: str, *arguments: str, fails_from: int = 1) -> None:
        """Runs a tool on the source.

        Raises:
            BuildError: If its exit code is ``fails_from`` or more.
        """
        code, output = self.runner([tool, *arguments], self.work, self.env)
        if code >= fails_from:
            raise BuildError(f'{tool} ended with exit code {code}:\n' +
                             _errors(output).replace(str(self.top), '<build>'))


def _numbers(work: pathlib.Path, results: Sequence[str]) -> dict[str, str]:
    """The number of each result's theorem, from the labels that TeX
    wrote.

    Raises:
        BuildError: If a result has no number, two, or one that is none.
    """
    found: dict[str, set[str]] = {}
    for aux in sorted(work.glob('*.aux')):
        text = aux.read_text(encoding='utf-8', errors='replace')
        for result, number in _LABEL.findall(text):
            found.setdefault(result, set()).add(number.strip())
    numbers = {}
    for result in results:
        given = sorted(found.get(result, ()))
        if len(given) != 1 or not writeups.NUMBER.fullmatch(given[0]):
            raise BuildError(
                f'the theorem of {result} has no number of its own in the '
                f'PDF: its label gives {len(given)}, and a number is digits '
                'with dots, as 2, 1.3 or A.1')
        numbers[result] = given[0]
    return numbers


def build_text(latex: pathlib.Path,
               results: Sequence[str],
               runner: Runner = run_subprocess,
               environ: Mapping[str, str] | None = None) -> Built:
    """Typesets the paper's source (module docstring, "The build", 1).

    Args:
        latex: The paper's ``latex/``, with its generated files.
        results: The results that the paper covers.
        runner: Runs ``pdflatex`` and ``bibtex``; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        Its PDF and the numbers of the theorems.

    Raises:
        BuildError: If a run fails, with the lines of its output that say
            why, or a result's theorem has no number.
    """
    stem = pathlib.Path(writeups.MAIN_NAME).stem
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as top:
        scratch = _Scratch.make(top, runner, environ)
        for path in sorted(latex.iterdir()):
            if (path.suffix in ('.tex', '.bib') and path.is_file() and
                    not path.is_symlink()):
                shutil.copyfile(path, scratch.work / path.name)
        scratch.run(PDFLATEX, *_TEX, writeups.MAIN_NAME)
        aux = scratch.work / f'{stem}.aux'
        if aux.is_file() and r'\bibdata' in aux.read_text(encoding='utf-8',
                                                          errors='replace'):
            scratch.run(BIBTEX, stem, fails_from=_BIBTEX_ERROR)
        scratch.run(PDFLATEX, *_TEX, writeups.MAIN_NAME)
        scratch.run(PDFLATEX, *_TEX, writeups.MAIN_NAME)
        pdf = scratch.work / f'{stem}.pdf'
        if not pdf.is_file():
            raise BuildError(f'{PDFLATEX} wrote no PDF')
        return Built(pdf.read_bytes(), _numbers(scratch.work, results))


def assemble(text: bytes,
             title: str,
             runner: Runner = run_subprocess,
             environ: Mapping[str, str] | None = None) -> bytes:
    """Typesets the pages of a paper in a source of code's own (module
    docstring, "The build", 2).

    Args:
        text: The PDF of the paper's source.
        title: The paper's title, in its form (``writeups.title_problem``).
        runner: Runs ``pdflatex``; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Raises:
        BuildError: If the title is not in its form, or the run fails.
    """
    why = writeups.title_problem(title)
    if why:
        raise BuildError(why)
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as top:
        scratch = _Scratch.make(top, runner, environ)
        (scratch.work / _TEXT_NAME).write_bytes(text)
        (scratch.work / PAPER_NAME).write_text(_PAGES.replace('TITLE', title),
                                               encoding='utf-8')
        scratch.run(PDFLATEX, *_TEX, PAPER_NAME)
        pdf = scratch.work / (pathlib.Path(PAPER_NAME).stem + '.pdf')
        if not pdf.is_file():
            raise BuildError(f'{PDFLATEX} wrote no PDF')
        return pdf.read_bytes()


def build(latex: pathlib.Path,
          title: str,
          results: Sequence[str],
          runner: Runner = run_subprocess,
          environ: Mapping[str, str] | None = None) -> Built:
    """Builds the PDF of a paper from its source (module docstring, "The
    build").

    Args:
        latex: The paper's ``latex/``, with its generated files.
        title: The paper's title.
        results: The results that the paper covers.
        runner: Runs the tools of the build; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        The PDF and the numbers of the theorems.

    Raises:
        BuildError: If a run fails, or a result's theorem has no number.
    """
    text = build_text(latex, results, runner, environ)
    return Built(assemble(text.pdf, title, runner, environ), text.numbers)


def _private(root: pathlib.Path, environ: Mapping[str, str]) -> list[str]:
    """What of the machine a PDF may not hold: its paths."""
    found = {
        str(root.resolve()),
        environ.get('HOME', ''),
        tempfile.gettempdir()
    }
    return sorted(text for text in found if len(text) > 3)


def _letters(text: str) -> str:
    """The letters and digits of a text, in lower case and with its
    ligatures apart: what a line break or a hyphen does not change."""
    plain = unicodedata.normalize('NFKD', text)
    return ''.join(
        char for char in plain if char.isascii() and char.isalnum()).lower()


def text_problems(pages: Sequence[str], title: str) -> list[str]:
    """Checks that the first page of a PDF is the frame's (module
    docstring, "The check").

    Args:
        pages: The text of each page.
        title: The paper's title.
    """
    first = _letters(pages[0]) if pages else ''
    return [
        f'the first page of the PDF does not hold the {what}, whole and as '
        'generated'
        for what, text in (('title', title), ('footnote of the title',
                                              writeups.NOTE))
        if _letters(text) not in first
    ]


def pdf_problems(pdf: pathlib.Path,
                 root: pathlib.Path,
                 runner: Runner = run_subprocess,
                 environ: Mapping[str, str] | None = None,
                 title: str | None = None) -> list[str]:
    """Checks what a PDF says of itself and, for a paper, its first page
    (module docstring, "The check").

    Args:
        pdf: The PDF.
        root: Repository root, whose path the PDF may not hold.
        runner: Runs ``pdfinfo`` and ``pdftotext``; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.
        title: The paper's title. None checks what the PDF says of itself
            alone.

    Returns:
        One message per violation.
    """
    environ = os.environ if environ is None else environ
    env = {key: environ[key] for key in _KEPT_ENV if key in environ}
    code, record = runner([PDFINFO, str(pdf)], pdf.parent, env)
    if code != 0:
        return [f'{PDFINFO} could not read the PDF (exit code {code})']
    wrong = []
    author = _AUTHOR.search(record)
    if author is None or author.group(1).strip() != writeups.AUTHOR:
        wrong.append('the PDF\'s author is not "' + writeups.AUTHOR + '": ' +
                     (author.group(1).strip() if author else 'none given'))
    if _SCRIPT.search(record):
        wrong.append('the PDF holds JavaScript')
    code, text = runner([PDFTOTEXT, str(pdf), '-'], pdf.parent, env)
    if code != 0:
        return [
            *wrong, f'{PDFTOTEXT} could not read the PDF (exit code {code})'
        ]
    # The line of pdfinfo that names the file is the launcher's own.
    said = '\n'.join(line for line in record.splitlines()
                     if not line.startswith('File name:'))
    try:
        user = getpass.getuser()
    except (KeyError, OSError):
        user = ''
    if user and re.search(r'\b' + re.escape(user) + r'\b', said):
        wrong.append('the PDF\'s record holds the user name of the machine')
    for path in _private(root, environ):
        if path in said or path in text:
            wrong.append('the PDF holds a path of the machine')
            break
    if title is not None:
        # pdftotext ends every page with a form feed.
        wrong += text_problems(text.split('\f'), title)
    return wrong


def prepare(top: pathlib.Path, root: pathlib.Path, title: str, domain: str,
            results: Sequence[str]) -> tuple[str, list[str]]:
    """Writes the generated files of a paper's ``latex/``: the frame and the
    bibliography.

    Args:
        top: The paper's folder, made if it is not there.
        root: Repository root, whose records they come from.
        title: The paper's title.
        domain: The paper's domain.
        results: The results that the paper covers.

    Returns:
        The bibliography and its keys.

    Raises:
        writeups.WriteupError: If the title is not in its form.
    """
    bib, keys = writeups.bibliography(writeups.records(root, domain, results))
    frame = writeups.frame_tex(title, bool(keys))
    latex = top / writeups.LATEX_DIR
    latex.mkdir(parents=True, exist_ok=True)
    (latex / writeups.BIB_NAME).write_text(bib, encoding='utf-8')
    (latex / writeups.MAIN_NAME).write_text(frame, encoding='utf-8')
    return bib, keys


def _source(
        root: pathlib.Path, facts: writeups.Facts
) -> tuple[list[writeups.Row], dict[str, str], str]:
    """Writes the generated files of a paper's ``latex/`` and checks its
    source.

    Returns:
        What the records say of the paper's results, the writer's files,
        and the bibliography.

    Raises:
        BuildError: If the paper covers a result that it cannot cover, or
            its source does not pass the check of its form.
    """
    top = root / writeups.folder(facts.name)
    found, wrong = writeups.rows(root, facts.domain, facts.results)
    if wrong or not found:
        raise BuildError('the paper cannot cover its results: ' +
                         '; '.join(wrong or ['it names none']))
    try:
        texts = writeups.writer_files(top / writeups.LATEX_DIR)
        bib, keys = prepare(top, root, facts.title, facts.domain, facts.results)
    except writeups.WriteupError as error:
        raise BuildError(str(error)) from error
    wrong = writeups.tex_problems(texts, facts.results, keys)
    if wrong:
        raise BuildError('the source does not pass the check of its form: ' +
                         '; '.join(wrong))
    return found, texts, bib


def check_pdf(pdf: bytes,
              root: pathlib.Path,
              title: str,
              runner: Runner = run_subprocess,
              environ: Mapping[str, str] | None = None) -> str:
    """Checks the PDF of a paper that was built (``pdf_problems``) and
    returns its sha256.

    Raises:
        BuildError: If it does not pass.
    """
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as scratch:
        path = pathlib.Path(scratch) / writeups.PDF_NAME
        path.write_bytes(pdf)
        wrong = pdf_problems(path, root, runner, environ, title)
        if wrong:
            raise BuildError('the PDF does not pass its check: ' +
                             '; '.join(wrong))
        return writeups.sha256(path)


def write(root: pathlib.Path,
          facts: writeups.Facts,
          runner: Runner = run_subprocess,
          environ: Mapping[str, str] | None = None) -> writeups.Facts:
    """Brings a paper's folder up to date (module docstring, "A paper's
    folder").

    Args:
        root: Repository root, whose records the generated parts come from
            and which holds the paper's folder.
        facts: What the README holds that the records do not; the hash and
            the numbers are replaced by those of this build.
        runner: Runs the tools of the build; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        The facts of the README that was written.

    Raises:
        BuildError: If the paper covers a result that it cannot cover, its
            source does not pass the check of its form, the build fails, or
            the PDF does not pass its check. The folder then holds the
            generated files of this call in ``latex/``, and its PDF and
            README are as they were.
    """
    top = root / writeups.folder(facts.name)
    found, texts, bib = _source(root, facts)
    built = build(top / writeups.LATEX_DIR, facts.title, facts.results, runner,
                  environ)
    digest = check_pdf(built.pdf, root, facts.title, runner, environ)
    checked = bool(facts.verifier) and (writeups.source_digest(texts)
                                        == facts.source)
    facts = dataclasses.replace(facts,
                                numbers=built.numbers,
                                sha256=digest,
                                bibliography=hashlib.sha256(
                                    bib.encode('utf-8')).hexdigest(),
                                verifier=facts.verifier if checked else '',
                                commit=facts.commit if checked else '',
                                source=facts.source if checked else '')
    (top / writeups.PDF_NAME).write_bytes(built.pdf)
    (top / writeups.README_NAME).write_text(writeups.readme(found, facts),
                                            encoding='utf-8')
    return facts


def rebuild(root: pathlib.Path,
            name: str,
            runner: Runner = run_subprocess,
            environ: Mapping[str, str] | None = None) -> writeups.Facts:
    """Builds a paper of the work tree again from its source and the
    records: ``python -m loopgt build-writeup``.

    Args:
        root: Repository root.
        name: The name of the paper's folder.
        runner: Runs the tools of the build; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        The facts of the README that was written.

    Raises:
        BuildError: If the paper's README cannot be read, or ``write``
            fails.
    """
    path = root / writeups.folder(name) / writeups.README_NAME
    try:
        facts = writeups.parse_readme(name, path.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError, writeups.WriteupError) as error:
        raise BuildError(
            f'{writeups.folder(name)}/{writeups.README_NAME} cannot be read: '
            f'{error}') from error
    return write(root, facts, runner, environ)
