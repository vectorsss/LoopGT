"""The build of a write-up: its PDF from its source, and what the PDF says
of itself.

A paper's folder (``loopgt.records.writeups``) holds its source, and the
PDF that this module builds from it. Nothing in CI builds a PDF: the README
gives the hash of the one that was built, and that it comes from the source
beside it is the word of this module.

The build
=========

``build`` copies the ``.tex`` and ``.bib`` files of ``latex/`` into a
temporary directory and runs ``latexmk`` there, with its output in a second
one. So no by-product of a build is ever in ``latex/``, on the disk as in
git. The source was written by an agent, so TeX runs without the shell
(``-no-shell-escape``) and may read and write no file outside its
directory and the TeX installation (``openin_any`` and ``openout_any`` set
to ``p``), in an environment that holds the search path and the home
directory and nothing else of the launcher's.

It returns the PDF and the number of each result's theorem, which the
labels of the source give (``writeups.LABEL_PREFIX``). The facts file that
the source reads (``writeups.results_tex``) sets the PDF's author and
leaves the time of the build out of the file, so the same source gives the
same PDF with the same TeX.

The check
=========

``pdf_problems`` reads what the PDF says of itself with ``pdfinfo``: the
author is "LoopGT" (``writeups.AUTHOR``), and neither that record nor the
text of the paper, which ``pdftotext`` gives, holds the home directory, the
repository's path or the user name of the machine.

The generated facts are checked where a reader meets them, in that text
(``text_problems``): the first page holds the note on how the paper was
made, whole, and some page holds what the records say of each result,
whole. TeX is a programming language, and the form check of a source
cannot rule out every way to change a command or to print nothing; what
the PDF holds can be read. The comparison is of letters and digits alone,
so line breaks, hyphens and ligatures do not matter. It does not see how a
text is drawn: one in white on white passes.

A paper's folder
================

``write`` brings a paper's folder up to date from the records: the two
generated files of ``latex/``, the PDF, and the README with the PDF's hash
and the numbers of the theorems. ``rebuild`` does that for a paper in the
work tree, as ``python -m loopgt build-writeup`` does: after a level of a
result changed, or after a correction of the source by hand. A source that
is no longer what the verifier read loses the verifier's line.
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import getpass
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unicodedata

from loopgt.records import writeups

LATEXMK = 'latexmk'
PDFINFO = 'pdfinfo'
PDFTOTEXT = 'pdftotext'
# How long one build may take, in seconds.
TIMEOUT = 600
# The lines of TeX's output that a failed build reports.
MOST_LINES = 40
_KEPT_ENV = ('PATH', 'HOME', 'TMPDIR', 'LANG')
_LABEL = re.compile(r'\\newlabel\{' + re.escape(writeups.LABEL_PREFIX) +
                    r'([^}]*)\}\{\{([^{}]*)\}')
_AUTHOR = re.compile(r'^Author:\s*(.*)$', re.M)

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
    """Runs a tool of the build and returns its exit code and its output."""
    try:
        done = subprocess.run(list(argv),
                              cwd=cwd,
                              env=dict(env),
                              stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,
                              stdin=subprocess.DEVNULL,
                              timeout=TIMEOUT,
                              check=False)
    except FileNotFoundError:
        return 127, f'{argv[0]}: not found'
    except subprocess.TimeoutExpired:
        return 124, f'{argv[0]}: no end after {TIMEOUT} seconds'
    return done.returncode, done.stdout.decode('utf-8', errors='replace')


def missing_tools() -> list[str]:
    """Returns the tools of the build that the machine lacks."""
    return [
        tool for tool in (LATEXMK, PDFINFO, PDFTOTEXT)
        if shutil.which(tool) is None
    ]


def _environment(environ: Mapping[str, str]) -> dict[str, str]:
    """The environment of a build (module docstring, "The build")."""
    env = {key: environ[key] for key in _KEPT_ENV if key in environ}
    return {**env, 'openin_any': 'p', 'openout_any': 'p'}


def _errors(output: str) -> str:
    """The lines of TeX's output that say what failed: each error with the
    lines after it, or the end of the output if TeX named none."""
    lines = output.splitlines()
    kept: list[str] = []
    for index, line in enumerate(lines):
        if line.startswith('!'):
            kept += lines[index:index + 4]
    return '\n'.join((kept or lines[-MOST_LINES:])[:MOST_LINES])


def build(latex: pathlib.Path,
          results: Sequence[str],
          runner: Runner = run_subprocess,
          environ: Mapping[str, str] | None = None) -> Built:
    """Builds the PDF of a paper from its source (module docstring).

    Args:
        latex: The paper's ``latex/``, with its generated files.
        results: The results that the paper covers.
        runner: Runs ``latexmk``; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        The PDF and the numbers of the theorems.

    Raises:
        BuildError: If the build fails, with the lines of TeX's output that
            say why, or a result's theorem has no number.
    """
    environ = os.environ if environ is None else environ
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as scratch:
        source = pathlib.Path(scratch) / 'source'
        out = pathlib.Path(scratch) / 'out'
        source.mkdir()
        out.mkdir()
        for path in sorted(latex.iterdir()):
            if path.suffix in ('.tex', '.bib') and path.is_file():
                shutil.copyfile(path, source / path.name)
        code, output = runner([
            LATEXMK, '-pdf', '-interaction=nonstopmode', '-halt-on-error',
            '-no-shell-escape', f'-outdir={out}', writeups.MAIN_NAME
        ], source, _environment(environ))
        pdf = out / (pathlib.Path(writeups.MAIN_NAME).stem + '.pdf')
        if code != 0 or not pdf.is_file():
            raise BuildError(f'{LATEXMK} ended with exit code {code}:\n' +
                             _errors(output).replace(scratch, '<build>'))
        numbers: dict[str, str] = {}
        for aux in sorted(out.glob('*.aux')):
            numbers.update(
                _LABEL.findall(aux.read_text(encoding='utf-8',
                                             errors='replace')))
        without = [result for result in results if not numbers.get(result)]
        if without:
            raise BuildError('no number in the PDF for the theorem of: ' +
                             ', '.join(without))
        return Built(pdf.read_bytes(),
                     {result: numbers[result] for result in results})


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


def text_problems(pages: Sequence[str],
                  rows: Sequence[writeups.Row]) -> list[str]:
    """Checks that the text of a PDF holds the generated facts (module
    docstring, "The check").

    Args:
        pages: The text of each page.
        rows: What the records say of the paper's results.

    Returns:
        One message for a note that the first page does not hold, and one
        for each result whose facts no page holds.
    """
    found = [_letters(page) for page in pages]
    wrong = []
    if not found or _letters(writeups.NOTE) not in found[0]:
        wrong.append(
            'the first page of the PDF does not hold the note on how the '
            'paper was made, whole and as generated: \\loopgtnote goes on '
            'the first page, as plain text')
    for row in rows:
        wanted = _letters(writeups.result_text(row))
        if not any(wanted in page for page in found):
            wrong.append(
                f'{row.result}: the PDF does not hold what the records say '
                'of the result, whole and as generated: '
                f'\\loopgtresult{{{row.result}}} goes below its theorem, as '
                'plain text')
    return wrong


def pdf_problems(pdf: pathlib.Path,
                 root: pathlib.Path,
                 runner: Runner = run_subprocess,
                 environ: Mapping[str, str] | None = None,
                 rows: Sequence[writeups.Row] | None = None) -> list[str]:
    """Checks what a PDF says of itself and, for a paper, that it holds
    the generated facts (module docstring, "The check").

    Args:
        pdf: The PDF.
        root: Repository root, whose path the PDF may not hold.
        runner: Runs ``pdfinfo`` and ``pdftotext``; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.
        rows: What the records say of the paper's results. None checks
            what the PDF says of itself alone.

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
    try:
        user = getpass.getuser()
    except (KeyError, OSError):
        user = ''
    # The line of pdfinfo that names the file is the launcher's own.
    said = '\n'.join(line for line in record.splitlines()
                     if not line.startswith('File name:'))
    if user and re.search(r'\b' + re.escape(user) + r'\b', said):
        wrong.append('the PDF\'s record holds the user name of the machine')
    code, text = runner([PDFTOTEXT, str(pdf), '-'], pdf.parent, env)
    if code != 0:
        return [
            *wrong, f'{PDFTOTEXT} could not read the PDF (exit code {code})'
        ]
    for path in _private(root, environ):
        if path in said or path in text:
            wrong.append('the PDF holds a path of the machine')
            break
    if rows is not None:
        # pdftotext ends every page with a form feed.
        wrong += text_problems(text.split('\f'), rows)
    return wrong


def _source(root: pathlib.Path,
            facts: writeups.Facts) -> tuple[list[writeups.Row], dict[str, str]]:
    """Writes the two generated files of a paper's ``latex/`` and checks
    its source.

    Returns:
        What the records say of the paper's results, and the writer's
        files.

    Raises:
        BuildError: If the paper covers a result that it cannot cover, or
            its source does not pass the check of its form.
    """
    top = root / writeups.folder(facts.name)
    found, wrong = writeups.rows(root, facts.domain, facts.results)
    if wrong or not found:
        raise BuildError('the paper cannot cover its results: ' +
                         '; '.join(wrong or ['it names none']))
    files, keys = writeups.generated(root, facts)
    (top / writeups.LATEX_DIR).mkdir(parents=True, exist_ok=True)
    for inside, content in files.items():
        if inside != writeups.README_NAME:
            (top / inside).write_text(content, encoding='utf-8')
    try:
        texts = writeups.writer_files(top / writeups.LATEX_DIR)
    except writeups.WriteupError as error:
        raise BuildError(str(error)) from error
    wrong = writeups.tex_problems(texts, facts.results, keys)
    if wrong:
        raise BuildError('the source does not pass the check of its form: ' +
                         '; '.join(wrong))
    return found, texts


def check_pdf(pdf: bytes,
              root: pathlib.Path,
              rows: Sequence[writeups.Row],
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
        wrong = pdf_problems(path, root, runner, environ, rows)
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
        root: Repository root, whose records the generated files come from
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
            the PDF does not pass its check. The folder then holds the two
            generated files of this call, and its PDF and README are as
            they were.
    """
    top = root / writeups.folder(facts.name)
    found, texts = _source(root, facts)
    built = build(top / writeups.LATEX_DIR, facts.results, runner, environ)
    digest = check_pdf(built.pdf, root, found, runner, environ)
    checked = bool(facts.verifier) and (writeups.source_digest(texts)
                                        == facts.source)
    facts = dataclasses.replace(facts,
                                numbers=built.numbers,
                                sha256=digest,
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
