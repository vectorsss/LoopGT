"""Write-ups: the papers that the project writes about its own results.

A write-up is a paper about results that the ledger holds. It lives in
``loopgt_research_papers/<name>/`` (``DIR``), one folder for each paper:

*   ``latex/``: its source, ``.tex`` and ``.bib`` files and nothing else.
    ``main.tex`` and the files it reads are the writer's. Two files are
    generated here from the records and never written by hand:
    ``results.tex`` (``results_tex``) and ``references.bib``
    (``bibliography``).
*   ``paper.pdf``: the paper, built from that source
    (``loopgt.pipelines.writeup_build``).
*   ``README.md``: what the paper covers and what checked it, generated
    (``readme``).

Facts by code, prose by the writer
==================================

What a reader must be able to rely on does not come from the run that
writes the text:

*   For each result that the paper covers, ``results.tex`` defines what
    ``\\loopgtresult{<result id>}`` prints, as a paragraph of its own: the
    Lean theorem and its file, the trust level with what checked the proof,
    and the review level with who compared the specification with its
    source. The text prints it right after the theorem of that result,
    which carries ``\\label{res:<result id>}``.
    ``\\loopgtnote``, on the first page, says how the paper was made. So a
    paper cannot call a result more than its levels say (``AGENTS.md``,
    rule 3), and when a level changes the ledger reports the paper as out
    of date until it is built again.
*   ``references.bib`` holds one entry for each source record of the
    paper's domain, results and challenges (``loopgt.records.sources``),
    and the text cites no other key.

A paper covers a result only if a machine checked it and its specification
is sealed or frozen (``coverable``): the status ``verified``, ``approved``
or ``accepted``, a trust level other than L5 and I, and a review level
above ``draft``.

The README
==========

The README is generated from the records and from a few facts that it
holds itself (``Facts``): the title, the domain, the results in the order
of the paper with the number of each one's theorem, the sha256 of
``paper.pdf``, the run of the verifier with the commit that it read, and
the runs that made the paper. ``problems`` reads those facts back
(``parse_readme``), generates the README again from them and the records,
and compares: a README says no more than the ledger does. It also compares
the two generated files of ``latex/`` and the hash of the PDF, and checks
the form of the source (``tex_problems``). Nothing here builds a PDF.
"""

from collections.abc import Mapping, Sequence
import dataclasses
import hashlib
import json
import pathlib
import re
import unicodedata

from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import units
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import sources

DIR = 'loopgt_research_papers'
README_NAME = 'README.md'
PDF_NAME = 'paper.pdf'
LATEX_DIR = 'latex'
MAIN_NAME = 'main.tex'
RESULTS_NAME = 'results.tex'
BIB_NAME = 'references.bib'
AUTHOR = 'LoopGT'
LICENCE = 'CC-BY-4.0'
# The label of the theorem of a result, before the result's id.
LABEL_PREFIX = 'res:'
# The document classes that a paper may use: no class file is committed.
CLASSES = ('article', 'amsart')
NOT_BUILT = '-'

_NAME = re.compile(r'[a-z][a-z0-9_]{0,59}')
_TEX_NAME = re.compile(r'[a-z][a-z0-9_]{0,59}\.tex')
_LONGEST_TITLE = 160
_GENERATED = (RESULTS_NAME, BIB_NAME)
# The most bytes of one file of a paper's source.
MOST_BYTES = 1 << 20
# What checked a proof, by trust level (docs/trust_levels.md).
_TRUST = {
    'L1': 'the Lean kernel checked its proof, with the standard axioms only',
    'L2': 'the kernel of another proof assistant checked its proof',
    'L3': 'the Lean kernel checked its proof from a published theorem that a '
          'person approved as an axiom',
    'L4': 'a frozen checker with exact arithmetic checked its certificate',
}
# Who compared a specification with its source, by review level
# (docs/review_modes.md).
_REVIEW = {
    seal.AGENT:
        'an agent compared its specification with the source, and no person '
        'has',
    seal.HUMAN: 'a person compared its specification with the source',
}
# The note on how a paper was made, which its first page carries.
NOTE = (
    'This paper was written by LoopGT, an automated loop for research in '
    'game theory. Agents, which are large language models, proposed its '
    'results, proved them and wrote this text, and another agent compared '
    'each theorem of the text with its formal statement. What stands behind '
    'a theorem is named with it: the Lean theorem that states it, its trust '
    'level, which says what checked the proof, and its review level, which '
    'says who compared the formal specification with the mathematics that '
    'it is meant to say. A theorem whose review level is below human is a '
    'checked proof about a specification that no person has read, and it '
    'is not to be taken as final.')
# The author in the PDF's own record, and nothing of the machine or of the
# time of the build in the file: the same source gives the same PDF.
_METADATA = (
    r'\makeatletter',
    r'\AtBeginDocument{\@ifpackageloaded{hyperref}{\hypersetup{pdfauthor={' +
    AUTHOR + r'}}}{\ifdefined\pdfinfo\pdfinfo{/Author (' + AUTHOR + r')}\fi}}',
    # A source that changes one of the two commands does not build.
    r'\let\loopgt@made@note\loopgtnote',
    r'\let\loopgt@made@result\loopgtresult',
    r'\AtEndDocument{\ifx\loopgtnote\loopgt@made@note\else\errmessage{The '
    r'source changed \string\loopgtnote}\fi\ifx\loopgtresult'
    r'\loopgt@made@result\else\errmessage{The source changed '
    r'\string\loopgtresult}\fi}',
    r'\makeatother',
    r'\ifdefined\pdfinfoomitdate\pdfinfoomitdate=1\fi',
    r'\ifdefined\pdfsuppressptexinfo\pdfsuppressptexinfo=-1\fi',
    r'\ifdefined\pdftrailerid\pdftrailerid{}\fi',
)
_TEX_SPECIAL = {
    '\\': r'\textbackslash{}',
    '&': r'\&',
    '%': r'\%',
    '$': r'\$',
    '#': r'\#',
    '_': r'\_',
    '{': r'\{',
    '}': r'\}',
    '~': r'\textasciitilde{}',
    '^': r'\textasciicircum{}',
}
_COMMENT = re.compile(r'(?<!\\)%.*')
_CLASS = re.compile(r'\\documentclass(?:\[[^\]]*\])?\{([^}]*)\}')
_CITE = re.compile(r'\\[A-Za-z]*cite[A-Za-z]*\*?(?:\[[^\]]*\])*\{([^}]*)\}')
_RESULT_USE = re.compile(r'\\loopgtresult\{([^}]*)\}')
_LABEL = re.compile(r'\\label\{' + re.escape(LABEL_PREFIX) + r'([^}]*)\}')
_INPUT = re.compile(r'\\(?:input|include|subfile)\s*\{([^}]*)\}')
# What a source may not hold: a picture from a file, since a figure is
# TikZ, and what reads or runs something outside the source.
_FORBIDDEN = (r'\includegraphics', r'\write18', r'\openin', r'\openout',
              r'\immediate', r'\catcode', r'\csname', r'\usepackage{shellesc}',
              r'\bibliographystyle{', r'\directlua', r'\verbatiminput',
              r'\lstinputlisting', r'\scantokens', r'\makeatletter',
              r'\ExplSyntaxOn', r'\begin{filecontents')
# The two commands of the generated facts, the only ones of that name that
# a source uses.
_OWN_COMMAND = re.compile(r'\\loopgt[A-Za-z@]*')
_OWN_COMMANDS = (r'\loopgtnote', r'\loopgtresult')
_STYLE = r'\bibliographystyle{plain}'


class WriteupError(ValueError):
    """A write-up cannot be read."""


@dataclasses.dataclass(frozen=True)
class Row:
    """What the records say of one result that a paper covers.

    Attributes:
        result: The result's id.
        heading: Its title.
        theorem: Its Lean theorem.
        file: The file of its Lean statement, from the root, or '-'.
        trust: Its trust level.
        review: Its review level.
        status: Its status.
    """
    result: str
    heading: str
    theorem: str
    file: str
    trust: str
    review: str
    status: str


@dataclasses.dataclass(frozen=True)
class Facts:
    """What a README holds that the records do not (module docstring).

    Attributes:
        name: The name of the paper's folder.
        title: The paper's title.
        domain: Its domain.
        results: The results it covers, in the order of the paper.
        numbers: The number of each result's theorem in the paper, by
            result; empty before the first build.
        sha256: The sha256 of ``paper.pdf``, or '' before the first build.
        verifier: The run of the verifier that accepted the paper, or ''.
        commit: The commit whose source that run read, or ''.
        source: The digest of the writer's files that it read
            (``source_digest``), or ''.
        runs: The runs that made the paper, in order.
    """
    name: str
    title: str
    domain: str
    results: tuple[str, ...]
    numbers: Mapping[str, str] = dataclasses.field(default_factory=dict)
    sha256: str = ''
    verifier: str = ''
    commit: str = ''
    source: str = ''
    runs: tuple[str, ...] = ()


def name_problem(name: object) -> str | None:
    """Says what is wrong with the name of a paper's folder, if anything."""
    if not isinstance(name, str) or not _NAME.fullmatch(name):
        return ('the name of a paper is at most 60 lower-case letters, '
                'digits and "_", and starts with a letter')
    return None


def title_problem(title: object) -> str | None:
    """Says what is wrong with a paper's title, if anything."""
    if (not isinstance(title, str) or not title or
            title != ' '.join(title.split()) or len(title) > _LONGEST_TITLE or
            '`' in title):
        return (f'a title is one line of at most {_LONGEST_TITLE} characters, '
                'without a backquote')
    return None


def folder(name: str) -> str:
    """Returns the folder of a paper, from the repository root."""
    return f'{DIR}/{name}'


def names(root: pathlib.Path) -> list[str]:
    """Returns the names of the papers in the work tree, sorted."""
    top = root / DIR
    if not top.is_dir():
        return []
    return sorted(entry.name for entry in top.iterdir() if entry.is_dir())


def _statement_file(root: pathlib.Path, domain: str, result: str) -> str:
    """The file of a claim's Lean statement, or '-' for a result that is no
    claim of the domain."""
    try:
        pack = domains.load(root, domain)
    except domains.DomainError:
        return '-'
    if result not in domains.claim_ids(root / paths.DOMAINS_DIR / domain):
        return '-'
    return f'{pack.lean_dir}/Claims/{units.camel_case(result)}.lean'


def rows(root: pathlib.Path, domain: str,
         results: Sequence[str]) -> tuple[list[Row], list[str]]:
    """Reads what the records say of the results that a paper covers.

    Args:
        root: Repository root.
        domain: The paper's domain.
        results: The ids of the results.

    Returns:
        The rows of the results that the ledger has, in the order given,
        and one message for each result that a paper cannot cover
        (module docstring).
    """
    found, wrong = [], []
    known = {result.result_id: result for result in ledger.load_all(root)[0]}
    if len(set(results)) != len(results):
        wrong.append('a paper covers each result once')
    for result_id in dict.fromkeys(results):
        result = known.get(result_id)
        if result is None or result.domain != domain:
            wrong.append(f'{result_id}: no result of the domain {domain}')
            continue
        review = seal.result_level(root, domain, result_id)
        row = Row(result=result_id,
                  heading=result.heading,
                  theorem=result.lean_theorem or '-',
                  file=_statement_file(root, domain, result_id),
                  trust=result.trust_level,
                  review=review,
                  status=result.status)
        found.append(row)
        why = coverable(row)
        if why:
            wrong.append(f'{result_id}: {why}')
    return found, wrong


def coverable(row: Row) -> str | None:
    """Says why a paper cannot cover a result, if it cannot (module
    docstring)."""
    if row.trust == informal.TRUST_LEVEL:
        return ('it is an informal result: no machine read its proof, and a '
                'paper covers none yet')
    if row.trust not in _TRUST:
        return f'its trust level is {row.trust}, which no machine stands for'
    if row.status not in ledger.CHECKED_STATUSES:
        return f'its status is {row.status}, so nothing has checked it yet'
    if row.review not in _REVIEW:
        return (f'its review level is {row.review}: its specification is '
                'neither sealed nor frozen, or it is stale')
    if row.theorem == '-':
        return 'its record names no Lean theorem'
    return None


def candidates(root: pathlib.Path, domain: str) -> list[Row]:
    """Returns the results of a domain that a paper may cover, by id."""
    ids = sorted(result.result_id
                 for result in ledger.load_all(root)[0]
                 if result.domain == domain)
    found, _ = rows(root, domain, ids)
    return [row for row in found if coverable(row) is None]


def tex(text: str) -> str:
    """Returns a text with what TeX reads as a command escaped."""
    return ''.join(_TEX_SPECIAL.get(char, char) for char in text)


_BREAK = re.compile(r'(?<=[./])(?=.)|(?<=[a-z0-9])(?=[A-Z])')


def _breakable(text: str) -> str:
    """A long name, in typewriter type, that a line may break in: after a
    dot or a slash, and before a capital letter inside a word."""
    return r'\texttt{' + r'\allowbreak{}'.join(
        tex(part) for part in _BREAK.split(text)) + '}'


def results_tex(found: Sequence[Row]) -> str:
    """Returns the content of ``latex/results.tex`` (module docstring)."""
    lines = [
        '% Generated from the records of the results by `python -m loopgt',
        '% build-writeup`. Do not edit: the ledger compares this file with',
        '% the records.',
        r'\newcommand{\loopgtnote}{' + tex(NOTE) + '}',
        # In a box of its own, so that no page break parts it.
        r'\newcommand{\loopgtresult}[1]{\par\smallskip\noindent'
        r'\begin{minipage}{\linewidth}\small\emergencystretch=8em \csname '
        r'loopgt@result@#1\endcsname\end{minipage}\par\smallskip}',
        *_METADATA,
    ]
    for row in found:
        where = ('' if row.file == '-' else ', stated in ' +
                 _breakable(row.file))
        lines.append(r'\expandafter\def\csname loopgt@result@' + row.result +
                     r'\endcsname{Lean theorem ' + _breakable(row.theorem) +
                     where + '. ' + tex(_levels(row)) + '}')
    return '\n'.join(lines) + '\n'


def _levels(row: Row) -> str:
    return (f'Trust level {row.trust}: {_TRUST[row.trust]}. '
            f'Review level {row.review}: {_REVIEW[row.review]}.')


def result_text(row: Row) -> str:
    """Returns what a paper prints of a result with ``\\loopgtresult``, as
    plain text: the PDF holds it, whole (``writeup_build.text_problems``).
    """
    where = '' if row.file == '-' else f', stated in {row.file}'
    return f'Lean theorem {row.theorem}{where}. {_levels(row)}'


def _ascii(text: str) -> str:
    """A text without accents, in ASCII letters and digits."""
    plain = unicodedata.normalize('NFKD', text)
    return ''.join(char for char in plain if char.isascii() and char.isalnum())


def _surname(author: str) -> str:
    return _ascii(author.split()[-1]).lower() if author.split() else ''


def records(root: pathlib.Path, domain: str,
            results: Sequence[str]) -> list[sources.Record]:
    """Returns the source records that a paper may cite: those of its
    domain's model, of its results and of the challenges that they solve,
    each once."""
    files = [sources.model_path(domain)]
    for result in results:
        files.append(sources.result_path(result))
        record = root / paths.RESULTS_DIR / result / ledger.RECORD_NAME
        try:
            solves = json.loads(
                record.read_text(encoding='utf-8')).get('solves')
        except (OSError, ValueError, AttributeError):
            solves = None
        challenge = solves.get('challenge') if isinstance(solves, dict) else ''
        if isinstance(challenge, str) and '@' in challenge:
            files.append(sources.challenge_path(*challenge.split('@', 1)))
    found: dict[tuple, sources.Record] = {}
    for file in dict.fromkeys(files):
        try:
            listed = sources.parse((root / file).read_text(encoding='utf-8'))
        except (OSError, sources.SourcesError):
            continue
        for record in listed:
            title, authors = record.get('title'), record.get('authors')
            if (isinstance(title, str) and isinstance(authors, list) and
                    authors and all(isinstance(a, str) for a in authors)):
                found.setdefault((title.lower(), record.get('year')), record)
    return list(found.values())


def keyed(listed: Sequence[sources.Record]) -> dict[str, sources.Record]:
    """Gives each source record its key, in the order of the keys.

    A key is the surname of the first author and the year, with a letter
    where two records share them, in the order of their titles.

    Args:
        listed: The source records (``records``).
    """
    by_stem: dict[str, list[sources.Record]] = {}
    for record in listed:
        stem = (_surname(record['authors'][0]) or 'source') + _ascii(
            str(record.get('year')))
        by_stem.setdefault(stem, []).append(record)
    entries = {}
    for stem, group in by_stem.items():
        group.sort(key=lambda record: record['title'].lower())
        for index, record in enumerate(group):
            key = stem if len(group) == 1 else stem + chr(ord('a') + index)
            entries[key] = record
    return dict(sorted(entries.items()))


def bibliography(listed: Sequence[sources.Record]) -> tuple[str, list[str]]:
    """Returns the content of ``latex/references.bib`` and its keys
    (``keyed``).

    Args:
        listed: The source records (``records``).
    """
    entries = keyed(listed)
    lines = [
        '% Generated from the source records by `python -m loopgt',
        '% build-writeup`. Do not edit: the ledger compares this file with',
        '% the records.',
    ]
    for key, record in entries.items():
        people = record.get(sources.FULL_NAMES) or record['authors']
        fields = [('author', ' and '.join(tex(str(name)) for name in people)),
                  ('title', '{' + tex(record['title']) + '}'),
                  ('year', tex(str(record.get('year'))))]
        if isinstance(record.get('venue'), str) and record['venue']:
            fields.append(('howpublished', tex(record['venue'])))
        if isinstance(record.get('doi'), str) and record['doi']:
            fields.append(('note', 'doi: ' + tex(record['doi'])))
        elif isinstance(record.get('arxiv'), str) and record['arxiv']:
            fields.append(('note', 'arXiv:' + tex(record['arxiv'])))
        lines += ['', f'@misc{{{key},']
        lines += [f'  {name} = {{{value}}},' for name, value in fields]
        lines.append('}')
    return '\n'.join(lines) + '\n', list(entries)


def _uncommented(text: str) -> str:
    return '\n'.join(_COMMENT.sub('', line) for line in text.splitlines())


def _main_problems(main: str) -> list[str]:
    """What is wrong with the frame of ``main.tex``, without comments."""
    wrong = []
    classes = _CLASS.findall(main)
    if len(classes) != 1 or classes[0].strip() not in CLASSES:
        wrong.append(f'{MAIN_NAME} has one \\documentclass, one of ' +
                     ', '.join(CLASSES))
    if r'\author{' + AUTHOR + '}' not in main:
        wrong.append(f'the author is \\author{{{AUTHOR}}} and nobody else')
    if main.count(r'\author{') > 1:
        wrong.append('the paper has one \\author')
    if r'\input{results}' not in main:
        wrong.append(f'{MAIN_NAME} reads the generated facts with '
                     r'\input{results}, before \begin{document}')
    return wrong


def _result_problems(whole: str, results: Sequence[str]) -> list[str]:
    """Each covered result has its facts and its label once, and no other
    result has either."""
    wrong = []
    used, labelled = _RESULT_USE.findall(whole), _LABEL.findall(whole)
    for result in results:
        for what, found in ((r'\loopgtresult{%s}', used),
                            (r'\label{' + LABEL_PREFIX + '%s}', labelled)):
            if found.count(result) != 1:
                wrong.append(f'the theorem of {result} carries '
                             f'{what % result} once: found '
                             f'{found.count(result)} time(s)')
    for other in sorted(set(used + labelled) - set(results)):
        wrong.append(f'{other}: the paper does not cover this result')
    return wrong


def cited(texts: Mapping[str, str]) -> list[str]:
    """Returns the keys that a source cites, sorted."""
    whole = '\n'.join(_uncommented(texts[name]) for name in sorted(texts))
    return sorted({
        key.strip()
        for group in _CITE.findall(whole)
        for key in group.split(',')
        if key.strip()
    })


def _citation_problems(whole: str, keys: Sequence[str],
                       found: Sequence[str]) -> list[str]:
    """Every key is one of the records', and a paper that cites has its
    list of references."""
    wrong = [
        f'the key {key} is cited, and {BIB_NAME} has no such entry: every '
        'citation comes from a source record'
        for key in found
        if key not in keys
    ]
    if found and (r'\bibliography{references}' not in whole or
                  _STYLE not in whole):
        wrong.append(r'a paper that cites ends with ' + _STYLE +
                     r' and \bibliography{references}')
    return wrong


def tex_problems(texts: Mapping[str, str], results: Sequence[str],
                 keys: Sequence[str]) -> list[str]:
    """Checks the form of a paper's source, as its writer gave it.

    Args:
        texts: The content of each ``.tex`` file of the writer, by its
            name; the two generated files are not among them.
        results: The results that the paper covers.
        keys: The keys of ``references.bib``.

    Returns:
        One message per violation: a file name that is none, no
        ``main.tex``, a class outside ``CLASSES``, another author, no
        ``\\input{results}`` or ``\\loopgtnote``, a result without its
        ``\\loopgtresult`` and its label or with one of them twice, a
        result that the paper does not cover, a key that the records do
        not have, a file read that is not the paper's own, or a command
        that the source may not hold.
    """
    wrong = [
        f'{name}: the writer\'s files are named like {MAIN_NAME}, in lower '
        f'case, and none is {RESULTS_NAME}'
        for name in sorted(texts)
        if not _TEX_NAME.fullmatch(name) or name in _GENERATED
    ]
    if MAIN_NAME not in texts:
        return [*wrong, f'there is no {MAIN_NAME}']
    whole = '\n'.join(_uncommented(texts[name]) for name in sorted(texts))
    wrong += _main_problems(_uncommented(texts[MAIN_NAME]))
    if r'\loopgtnote' not in whole:
        wrong.append(r'the first page carries \loopgtnote, which says how '
                     'the paper was made')
    wrong += _result_problems(whole, results)
    wrong += _citation_problems(whole, keys, cited(texts))
    own = {name[:-len('.tex')] for name in texts} | {'results'}
    wrong += [
        f'{target}: the source reads its own files only'
        for target in _INPUT.findall(whole)
        if target.strip().removesuffix('.tex') not in own
    ]
    rest = whole.replace(_STYLE, '')
    wrong += [
        f'the source may not hold {command}' for command in _FORBIDDEN
        if command in rest
    ]
    wrong += [
        f'the source may not hold {command}: of the commands of the '
        'generated facts it uses ' + ' and '.join(_OWN_COMMANDS)
        for command in sorted(set(_OWN_COMMAND.findall(whole)))
        if command not in _OWN_COMMANDS
    ]
    return wrong


def _cell(text: str) -> str:
    return text.replace('|', '\\|')


def readme(found: Sequence[Row], facts: Facts) -> str:
    """Returns the content of a paper's README (module docstring).

    Args:
        found: The rows of the results (``rows``), in the paper's order.
        facts: What the README holds that the records do not.
    """
    if facts.verifier:
        checked = (f'run `{facts.verifier}` read the source at commit '
                   f'`{facts.commit}` (sha256 of the writer\'s files '
                   f'`{facts.source}`), compared each theorem with its Lean '
                   'statement, and accepted the paper. It is an agent\'s '
                   'reading, and no person\'s')
    else:
        checked = 'no verifier has accepted this source'
    lines = [
        f'# {facts.title}', '',
        '<!-- Generated by `python -m loopgt build-writeup` from the '
        'records. Do not edit. -->', '', f'*   Author: {AUTHOR}',
        f'*   Domain: `{facts.domain}`',
        f'*   Licence of this folder: {LICENCE}. The code of the repository '
        'is Apache-2.0.',
        f'*   `{PDF_NAME}`: sha256 `{facts.sha256 or NOT_BUILT}`',
        f'*   Checked: {checked}.', '*   Made by the runs: ' +
        (', '.join(f'`{run}`' for run in facts.runs) or NOT_BUILT) +
        '. Their records are on the machine that ran them, not in the '
        'repository.', '', '## How it was made', '', NOTE, '',
        '## What each theorem rests on', '',
        '| Theorem | Result | Lean theorem | File | Trust level | Review '
        'level | Status |', '|---|---|---|---|---|---|---|'
    ]
    for row in found:
        lines.append(
            f'| {facts.numbers.get(row.result) or NOT_BUILT} | `{row.result}` '
            f'| `{_cell(row.theorem)}` | `{_cell(row.file)}` | {row.trust} | '
            f'{row.review} | {row.status} |')
    lines += [
        '', 'The levels are those of `docs/trust_levels.md` and '
        '`docs/review_modes.md`, as the ledger gives them for this commit. '
        'Below the review level `human`, no result is final.', '',
        '## Checking a theorem again', '', '```bash',
        f'python -m loopgt audit {facts.domain}', 'python -m loopgt status',
        '```', '', 'The first builds the Lean proofs of the domain and audits '
        'them; the second compares this file, `latex/results.tex` and '
        '`latex/references.bib` with the records, and the hash above with '
        f'`{PDF_NAME}`.'
    ]
    return '\n'.join(lines) + '\n'


_FACT_LINES = {
    'domain': re.compile(r'^\*   Domain: `([^`]*)`$', re.M),
    'sha256': re.compile(r'^\*   `paper\.pdf`: sha256 `([^`]*)`$', re.M),
    'runs': re.compile(r'^\*   Made by the runs: (.*)$', re.M),
}
_CHECKED = re.compile(
    r'^\*   Checked: run `([^`]*)` read the source at commit `([^`]*)` '
    r'\(sha256 of the writer\'s files `([^`]*)`\)', re.M)
_ROW = re.compile(r'^\| ([^|]*) \| `([^`|]*)` \|', re.M)


def parse_readme(name: str, text: str) -> Facts:
    """Reads back the facts that a README holds.

    Args:
        name: The name of the paper's folder.
        text: The README.

    Raises:
        WriteupError: If a fact cannot be found.
    """
    first = text.split('\n', 1)[0]
    if not first.startswith('# '):
        raise WriteupError('the README starts with the title')
    found = {}
    for key, pattern in _FACT_LINES.items():
        match = pattern.search(text)
        if match is None:
            raise WriteupError(f'the README does not give its {key}')
        found[key] = match.group(1)
    checked = _CHECKED.search(text)
    table = [(number.strip(), result) for number, result in _ROW.findall(text)]
    return Facts(
        name=name,
        title=first[2:],
        domain=found['domain'],
        results=tuple(result for _, result in table),
        numbers={
            result: number for number, result in table if number != NOT_BUILT
        },
        sha256='' if found['sha256'] == NOT_BUILT else found['sha256'],
        verifier=checked.group(1) if checked else '',
        commit=checked.group(2) if checked else '',
        source=checked.group(3) if checked else '',
        runs=tuple(re.findall(r'`([^`]*)`', found['runs'])))


def sha256(path: pathlib.Path) -> str:
    """Returns the sha256 of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_digest(texts: Mapping[str, str]) -> str:
    """Returns the digest of the writer's files: what a verifier read.

    Args:
        texts: The content of each file of the writer, by its name
            (``writer_files``).
    """
    digest = hashlib.sha256()
    for name in sorted(texts):
        for part in (name, texts[name]):
            data = part.encode('utf-8')
            digest.update(len(data).to_bytes(8, 'big') + data)
    return digest.hexdigest()


def writer_files(latex: pathlib.Path) -> dict[str, str]:
    """Reads the writer's files of a paper: every ``.tex`` file of its
    ``latex/`` but the generated one.

    Raises:
        WriteupError: If one is no plain file, is longer than a source
            file of a paper is, or cannot be read as text.
    """
    texts = {}
    for path in sorted(latex.glob('*.tex')):
        if path.name in _GENERATED:
            continue
        if path.is_symlink() or not path.is_file():
            raise WriteupError(f'{LATEX_DIR}/{path.name} is not a plain file')
        if path.stat().st_size > MOST_BYTES:
            raise WriteupError(
                f'{LATEX_DIR}/{path.name} is over {MOST_BYTES} bytes')
        try:
            texts[path.name] = path.read_text(encoding='utf-8')
        except (OSError, UnicodeDecodeError) as error:
            raise WriteupError(
                f'{LATEX_DIR}/{path.name} cannot be read') from error
    return texts


def generated(root: pathlib.Path,
              facts: Facts) -> tuple[dict[str, str], list[str]]:
    """Returns the generated files of a paper, by their path from its
    folder, and the keys of its bibliography; what the records say of
    results that cannot be covered is not checked here (``rows``)."""
    found, _ = rows(root, facts.domain, facts.results)
    bib, keys = bibliography(records(root, facts.domain, facts.results))
    return {
        README_NAME: readme(found, facts),
        f'{LATEX_DIR}/{RESULTS_NAME}': results_tex(found),
        f'{LATEX_DIR}/{BIB_NAME}': bib,
    }, keys


def _file_problems(top: pathlib.Path) -> list[str]:
    """A paper's folder holds its README, its PDF and its source only."""
    wrong = []
    for path in sorted(top.rglob('*')):
        if path.is_dir():
            continue
        inside = path.relative_to(top).as_posix()
        if inside in (README_NAME, PDF_NAME):
            continue
        if (path.parent == top / LATEX_DIR and
                path.suffix in ('.tex', '.bib') and not path.is_symlink()):
            continue
        wrong.append(f'{inside}: a paper\'s folder holds {README_NAME}, '
                     f'{PDF_NAME} and the .tex and .bib files of '
                     f'{LATEX_DIR}/, and nothing else')
    return wrong


def _kept_problems(top: pathlib.Path, name: str, facts: Facts,
                   files: Mapping[str, str], keys: Sequence[str]) -> list[str]:
    """Compares what a paper's folder holds with what the records give."""
    wrong = []
    for inside, content in files.items():
        try:
            same = (top / inside).read_text(encoding='utf-8') == content
        except (OSError, UnicodeDecodeError):
            same = False
        if not same:
            wrong.append(
                f'{inside} is not what the records give: build the paper '
                f'again with `python -m loopgt build-writeup {name}`')
    try:
        texts = writer_files(top / LATEX_DIR)
    except WriteupError as error:
        return [*wrong, str(error)]
    wrong += tex_problems(texts, facts.results, keys)
    if facts.verifier and source_digest(texts) != facts.source:
        wrong.append('the source is not what the verifier read: have it '
                     'verified again, or build the paper again, which takes '
                     'the verifier\'s line out')
    pdf = top / PDF_NAME
    if facts.sha256:
        if not pdf.is_file() or sha256(pdf) != facts.sha256:
            wrong.append(f'{PDF_NAME} is not the file whose sha256 the README '
                         'gives')
    elif pdf.exists():
        wrong.append(f'{PDF_NAME} is there, and the README gives no sha256 '
                     'of it')
    return wrong


def paper_problems(root: pathlib.Path, name: str) -> list[str]:
    """Checks one paper against the records (module docstring, "The
    README").

    Returns:
        One message per violation, without the paper's name.
    """
    top = root / DIR / name
    wrong = _file_problems(top)
    if name_problem(name):
        wrong.append(name_problem(name))
    try:
        text = (top / README_NAME).read_text(encoding='utf-8')
        facts = parse_readme(name, text)
    except (OSError, UnicodeDecodeError, WriteupError) as error:
        return [*wrong, f'{README_NAME} cannot be read: {error}']
    found, uncovered = rows(root, facts.domain, facts.results)
    wrong += uncovered
    if not facts.results:
        wrong.append('the paper covers no result')
    if len(found) != len(facts.results):
        return wrong
    files, keys = generated(root, facts)
    return wrong + _kept_problems(top, name, facts, files, keys)


def problems(root: pathlib.Path) -> list[str]:
    """Checks every paper in the work tree (``paper_problems``)."""
    return [
        f'{folder(name)}: {problem}' for name in names(root)
        for problem in paper_problems(root, name)
    ]
