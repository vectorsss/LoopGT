"""Write-ups: the papers that the project writes about its own results.

A write-up is a paper about results that the ledger holds. It lives in
``loopgt_research_papers/<name>/`` (``DIR``), one folder for each paper:

*   ``latex/``: its source. ``main.tex``, the frame, and
    ``references.bib`` are generated (``frame_tex``, ``bibliography``); the
    other ``.tex`` files are the writer's: ``macros.tex``,
    ``abstract.tex``, ``body.tex`` (``WRITTEN``) and any that these read.
*   ``paper.pdf``: the paper as built (``loopgt.pipelines.writeup_build``).
*   ``README.md``: what the paper covers and what checked it, generated
    (``readme``).

The paper and its README
========================

The PDF is an article for the readers of its field, such as a referee who
has never seen this repository. It says what is proved and how, and one
footnote of its title says that LoopGT made it (``NOTE``). It names no
trust level and no review level.

What a reader of the repository relies on is in the README, which code
writes from the records: for each result that the paper covers, the number
of its theorem in the text, its Lean theorem and file, its trust level and
its review level (``AGENTS.md``, rule 3). Nothing of it passes through the
run that writes the text, and when a level changes the ledger reports the
README as out of date until the paper is built again.

So the writer's files hold prose alone:

*   The frame sets the title, the author "LoopGT", the footnote, the
    packages and the theorem environments, the same for every paper. It
    reads the writer's files only once the title is typeset, its footnote
    included, so that none of their commands says how.
*   The text gives each covered result a theorem with
    ``\\label{res:<result id>}``: the number in the README is that label's.
*   ``references.bib`` holds one entry for each source record of the
    paper's domain, results and challenges (``loopgt.records.sources``),
    as they were when the paper was built, and the text cites no other
    key.

No code can keep the writer's text from saying something false in prose.
The check of its form (``tex_problems``) is a check of what a paper has
no use for and of what a build needs; what holds a text to its Lean
statements is the verifier's reading and then a person's.

A paper covers a result only if a machine checked it and its specification
is sealed or frozen (``coverable``): the status ``verified``, ``approved``
or ``accepted``, the trust level L1, since the footnote of every paper says
that Lean proved its results, and a review level above ``draft``.

The README
==========

The README is generated from the records and from a few facts that it
holds itself (``Facts``): the title, the domain, the results in the order
of the paper with the number of each one's theorem, the sha256 of
``paper.pdf`` and of ``references.bib``, the run of the verifier with the
commit that it read, and the runs that made the paper. ``problems`` reads
those facts back (``parse_readme``), generates the README again from them
and the records, and compares: a README says no more than the ledger
does. It also compares the two hashes with the files and checks the form
of the source (``tex_problems``). Nothing here builds a PDF.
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
# The frame of a paper, which code writes, and the files that its writer
# writes in every paper: the commands of its own, the abstract, the text.
MAIN_NAME = 'main.tex'
WRITTEN = ('macros.tex', 'abstract.tex', 'body.tex')
BIB_NAME = 'references.bib'
AUTHOR = 'LoopGT'
LICENCE = 'CC-BY-4.0'
# The label of the theorem of a result, before the result's id.
LABEL_PREFIX = 'res:'
NOT_BUILT = '-'

_NAME = re.compile(r'[a-z][a-z0-9_]{0,59}')
_TEX_NAME = re.compile(r'[a-z][a-z0-9_]{0,59}\.tex')
_LONGEST_TITLE = 160
# The number of a theorem, as the README gives it: 2, 1.3, or A.1 in an
# appendix. The writer's text sets it, so it is no word.
NUMBER = re.compile(r'(?:[0-9]{1,3}|[A-Z])(?:\.[0-9]{1,3}){0,3}')
# The characters of a title: it goes into TeX, Markdown and a pull request
# as it is.
_TITLE = re.compile(r"[A-Za-z0-9 ,.:;'/+?!-]+")
# The most bytes of one file of a paper's source.
MOST_BYTES = 1 << 20
# The trust level of what a paper may cover (docs/trust_levels.md): the Lean
# kernel checked its proof, as the footnote says. And the review levels
# (docs/review_modes.md): those at which the specification was compared
# with its source.
_TRUST = 'L1'
_REVIEW = (seal.AGENT, seal.HUMAN)
REPOSITORY_URL = 'https://github.com/vectorsss/LoopGT'
# The footnote of every paper's title, before the address of the proofs.
NOTE = ('This paper was entirely obtained by LoopGT, an automated discovery '
        'loop for research in game theory, whose agents are large language '
        'models: they found the results, proved them in the Lean proof '
        'assistant and wrote the text. The LoopGT harness was built by Chi '
        'Zhao. The Lean proofs are available at')
# The frame of a paper (``frame_tex``): what comes before its title, its
# text, after the title is typeset, and its list of references.
_PREAMBLE = (
    '% Generated by `python -m loopgt build-writeup`. Do not edit: the text',
    '% is in abstract.tex and body.tex, and its commands are in macros.tex.',
    r'\documentclass[11pt]{article}',
    r'\usepackage[T1]{fontenc}',
    r'\usepackage{lmodern}',
    r'\usepackage[margin=1in]{geometry}',
    r'\usepackage{microtype}',
    r'\usepackage{amsmath,amssymb,amsthm,mathtools,bm}',
    r'\usepackage{array,booktabs,multirow,caption,enumitem}',
    r'\usepackage{tikz,pgfplots}',
    r'\pgfplotsset{compat=1.16}',
    r'\usepackage{needspace,url}',
    r'\newtheorem{theorem}{Theorem}',
    r'\newtheorem{lemma}[theorem]{Lemma}',
    r'\newtheorem{proposition}[theorem]{Proposition}',
    r'\newtheorem{corollary}[theorem]{Corollary}',
    r'\theoremstyle{definition}',
    r'\newtheorem{definition}[theorem]{Definition}',
    r'\newtheorem{example}[theorem]{Example}',
    r'\theoremstyle{remark}',
    r'\newtheorem{remark}[theorem]{Remark}',
)
_TEXT = (
    r'\begin{document}',
    r'\maketitle',
    r'\input{macros}',
    r'\begin{abstract}',
    r'\input{abstract}',
    r'\end{abstract}',
    r'\input{body}',
)
_REFERENCES = (r'\bibliographystyle{plain}', r'\bibliography{references}')
# How a paper was made, as its README says it.
HOW = ('This paper was entirely obtained by LoopGT, an automated discovery '
       'loop for research in game theory. Its agents, which are large language '
       'models, proposed the results, proved them in Lean and wrote the text, '
       'and another agent compared each theorem of the text with its Lean '
       'statement. The LoopGT harness was built by Chi Zhao.')
LEVELS = (
    'What stands behind a theorem is its trust level, which says what '
    'checked the proof, and its review level, which says who compared the '
    'formal specification with the mathematics that it is meant to say. A '
    'theorem whose review level is below `human` is a checked proof about a '
    'specification that no person has read, and it is not to be taken as '
    'final.')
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
# A comment: a percent sign that an even number of backslashes precedes.
_COMMENT = re.compile(r'(?<!\\)((?:\\\\)*)%.*')
_CITE = re.compile(
    r'\\[A-Za-z]*cite[A-Za-z]*\*?\s*(?:\[[^\]]*\]\s*)*\{([^}]*)\}')
_LABEL = re.compile(r'\\label\s*\{\s*' + re.escape(LABEL_PREFIX) + r'([^}]*)\}')
_INPUT = re.compile(
    r'\\(?:input|include|subfile|InputIfFileExists)\s*\{([^}]*)\}')
_BARE_INPUT = re.compile(r'\\input\s+[^\s{\\]')
_BIB_KEY = re.compile(r'^@[A-Za-z]+\{([^,\s]+),', re.M)


def _command(name: str) -> tuple[str, re.Pattern]:
    return '\\' + name, re.compile(r'\\' + name + r'(?![A-Za-z])')


def _environment(name: str) -> tuple[str, re.Pattern]:
    return (f'the environment {name}',
            re.compile(r'\\(?:begin|end)\s*\{\s*' + name + r'\s*\}'))


# What the frame holds, so the writer's files do not.
_FRAME = (*(_command(name)
            for name in ('documentclass', 'title', 'author', 'date', 'thanks',
                         'maketitle', 'bibliography', 'bibliographystyle')),
          *(_environment(name) for name in ('document', 'abstract')))
# What a paper has no use for, comments included: a picture from a file,
# since a figure is TikZ; what reads, writes or runs something; what builds
# the name of a command; another bibliography than the generated one; and
# the day of the build, which a build does not know. The build is what
# keeps a source from the machine (``writeup_build``), not this list.
_FORBIDDEN = (
    *(_command(name)
      for name in ('includegraphics', 'openin', 'openout', 'immediate',
                   'catcode', 'csname', 'directlua', 'verbatiminput',
                   'lstinputlisting', 'scantokens', 'makeatletter',
                   'ExplSyntaxOn', 'addbibresource', 'pdfcatalog', 'today')),
    ('\\write18', re.compile(r'\\write\s*18')),
    ('the package shellesc', re.compile(r'shellesc')),
    ('the environment filecontents', re.compile(r'filecontents')),
    ('the package biblatex', re.compile(r'biblatex')),
)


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
        bibliography: The sha256 of ``references.bib`` as the build that
            made the PDF generated it, or '' before the first build.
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
    bibliography: str = ''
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
    if (not isinstance(title, str) or not _TITLE.fullmatch(title) or
            title != ' '.join(title.split()) or len(title) > _LONGEST_TITLE):
        return (f'a title is one line of at most {_LONGEST_TITLE} characters: '
                'letters without accents, digits, spaces and , . : ; \' / + '
                '? ! -')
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
    if row.trust != _TRUST:
        return (f'its trust level is {row.trust}, and a paper says of its '
                'results that Lean proved them')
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


def frame_tex(title: str, cites: bool = True) -> str:
    """Returns ``latex/main.tex``, the frame of a paper (module docstring).

    Args:
        title: The paper's title.
        cites: Whether the paper has a list of references: the records hold
            a source that it may cite.

    Raises:
        WriteupError: If the title is not in its form.
    """
    why = title_problem(title)
    if why:
        raise WriteupError(why)
    note = tex(NOTE) + r' \protect\url{' + REPOSITORY_URL + '}.'
    return '\n'.join([
        *_PREAMBLE, r'\title{' + tex(title) + r'\thanks{' + note + '}}',
        r'\author{' + AUTHOR + '}', r'\date{}', *_TEXT,
        *(_REFERENCES if cites else ()), r'\end{document}'
    ]) + '\n'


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
    return '\n'.join(_COMMENT.sub(r'\1', line) for line in text.splitlines())


def _result_problems(live: str, raw: str, results: Sequence[str]) -> list[str]:
    """Each covered result has its label once, and no other result has
    one, in a comment either."""
    labelled = [label.strip() for label in _LABEL.findall(live)]
    wrong = [
        f'the theorem of {result} carries \\label{{{LABEL_PREFIX}{result}}} '
        f'once: found {labelled.count(result)} time(s)'
        for result in results
        if labelled.count(result) != 1
    ]
    named = {label.strip() for label in _LABEL.findall(raw)}
    for other in sorted(named - set(results)):
        wrong.append(f'{other}: the paper does not cover this result')
    return wrong


def _keys(text: str) -> list[str]:
    return sorted({
        key.strip()
        for group in _CITE.findall(text)
        for key in group.split(',')
        if key.strip()
    })


def cited(texts: Mapping[str, str]) -> list[str]:
    """Returns the keys that a source cites, sorted, with those of its
    comments."""
    return _keys('\n'.join(texts[name] for name in sorted(texts)))


def _citation_problems(live: str, raw: str, keys: Sequence[str]) -> list[str]:
    """Every key is one of the records', and a paper that can cite does."""
    wrong = [
        f'the key {key} is cited, and {BIB_NAME} has no such entry: every '
        'citation comes from a source record'
        for key in _keys(raw)
        if key not in keys
    ]
    if keys and not _keys(live):
        wrong.append('the paper cites no source: it says where its model and '
                     'what was known come from')
    return wrong


def tex_problems(texts: Mapping[str, str], results: Sequence[str],
                 keys: Sequence[str]) -> list[str]:
    """Checks the form of a paper's source, as its writer gave it.

    What a source must hold is looked for outside its comments, and what
    it may not hold in its comments too: a percent sign that TeX prints
    hides the rest of its line from the first reading and not from the
    second.

    Args:
        texts: The content of each ``.tex`` file of the writer, by its
            name; the generated files are not among them.
        results: The results that the paper covers.
        keys: The keys of ``references.bib``.

    Returns:
        One message per violation: a file name that is none, a file that
        every paper has and this one does not, a part of the frame, a
        result without its label or with it twice, a result that the paper
        does not cover, a key that the records do not have, no citation
        at all, a file read that is not the writer's own, or a command
        that a paper has no use for.
    """
    wrong = [
        f'{name}: the writer\'s files are named like {WRITTEN[0]}, in lower '
        'case' for name in sorted(texts) if not is_source_name(name)
    ]
    wrong += [f'there is no {name}' for name in WRITTEN if name not in texts]
    raw = '\n'.join(texts[name] for name in sorted(texts))
    live = _uncommented(raw)
    for what, pattern in _FRAME:
        if pattern.search(live):
            wrong.append(f'{what} is not for the writer\'s files: code writes '
                         f'the frame, {MAIN_NAME}')
    wrong += _result_problems(live, raw, results)
    wrong += _citation_problems(live, raw, keys)
    own = {name[:-len('.tex')] for name in texts}
    wrong += [
        f'{target.strip()}: the source reads its own files only'
        for target in _INPUT.findall(raw)
        if target.strip().removesuffix('.tex') not in own
    ]
    if _BARE_INPUT.search(raw):
        wrong.append(r'a file is read with \input{<file>}, in braces')
    wrong += [
        f'the source may not hold {what}' for what, pattern in _FORBIDDEN
        if pattern.search(raw)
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
        f'*   `{PDF_NAME}`: sha256 `{facts.sha256 or NOT_BUILT}`. It is '
        f'built from `{LATEX_DIR}/`.', f'*   `{LATEX_DIR}/{BIB_NAME}`: sha256 '
        f'`{facts.bibliography or NOT_BUILT}`, generated from the source '
        'records as they were at that build.', f'*   Checked: {checked}.',
        '*   Made by the runs: ' +
        (', '.join(f'`{run}`' for run in facts.runs) or NOT_BUILT) +
        '. Their records are on the machine that ran them, not in the '
        'repository.', '', '## How it was made', '', HOW, '',
        '## What each theorem rests on', '', LEVELS, '',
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
        'them; the second compares this file with the records, and the two '
        'hashes above with the files. `python -m loopgt build-writeup '
        f'{facts.name}` builds `{PDF_NAME}` again.'
    ]
    return '\n'.join(lines) + '\n'


_FACT_LINES = {
    'domain':
        re.compile(r'^\*   Domain: `([^`]*)`$', re.M),
    'sha256':
        re.compile(r'^\*   `paper\.pdf`: sha256 `([^`]*)`\.', re.M),
    'bibliography':
        re.compile(r'^\*   `latex/references\.bib`: sha256 `([^`]*)`,', re.M),
    'runs':
        re.compile(r'^\*   Made by the runs: (.*)$', re.M),
}
_CHECKED = re.compile(
    r'^\*   Checked: run `([^`]*)` read the source at commit `([^`]*)` '
    r'\(sha256 of the writer\'s files `([^`]*)`\)', re.M)
_ROW = re.compile(r'^\| (' + NUMBER.pattern + r'|-) \| `([^`|\n]*)` \|', re.M)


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
        bibliography=('' if found['bibliography'] == NOT_BUILT else
                      found['bibliography']),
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
    """Reads the writer's files of a paper: the ``.tex`` files of its
    ``latex/`` but the frame.

    Raises:
        WriteupError: If ``latex/`` is no plain folder, or one of the files
            is no plain file, is longer than a source file of a paper is,
            or cannot be read as text.
    """
    if latex.is_symlink() or not latex.is_dir():
        raise WriteupError(f'{LATEX_DIR}/ is not a plain folder')
    texts = {}
    for path in sorted(latex.glob('*.tex')):
        if path.name == MAIN_NAME:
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


def is_source_name(name: str) -> bool:
    """Whether a file name is one that a writer's file may have."""
    return bool(_TEX_NAME.fullmatch(name)) and name != MAIN_NAME


def bib_keys(text: str) -> list[str]:
    """Returns the keys of a generated ``references.bib``."""
    return _BIB_KEY.findall(text)


def _file_problems(top: pathlib.Path) -> list[str]:
    """A paper's folder holds its README, its PDF and its source only, as
    plain files."""
    wrong = []
    for path in sorted(top.rglob('*')):
        inside = path.relative_to(top).as_posix()
        if path.is_dir() and not path.is_symlink():
            continue
        plain = path.is_file() and not path.is_symlink()
        if plain and inside in (README_NAME, PDF_NAME,
                                f'{LATEX_DIR}/{BIB_NAME}'):
            continue
        if (plain and path.parent == top / LATEX_DIR and path.suffix == '.tex'):
            continue
        wrong.append(f'{inside}: a paper\'s folder holds {README_NAME}, '
                     f'{PDF_NAME}, the .tex files of {LATEX_DIR}/ and '
                     f'{LATEX_DIR}/{BIB_NAME}, as plain files, and nothing '
                     'else')
    return wrong


def _hash_problems(top: pathlib.Path, facts: Facts) -> list[str]:
    """The PDF and the bibliography are the files whose hashes the README
    gives."""
    wrong = []
    for inside, digest in ((PDF_NAME, facts.sha256), (f'{LATEX_DIR}/{BIB_NAME}',
                                                      facts.bibliography)):
        path = top / inside
        plain = path.is_file() and not path.is_symlink()
        if digest:
            if not plain or sha256(path) != digest:
                wrong.append(f'{inside} is not the file whose sha256 the '
                             'README gives')
        elif path.exists():
            wrong.append(f'{inside} is there, and the README gives no sha256 '
                         'of it')
    return wrong


def _source_problems(top: pathlib.Path, facts: Facts) -> list[str]:
    """The frame is the generated one, and the writer's files are in their
    form and are what the verifier read."""
    try:
        texts = writer_files(top / LATEX_DIR)
        keys = bib_keys(
            (top / LATEX_DIR / BIB_NAME).read_text(encoding='utf-8'))
        frame = (top / LATEX_DIR / MAIN_NAME).read_text(encoding='utf-8')
        generated = frame_tex(facts.title, bool(keys))
    except (OSError, UnicodeDecodeError, WriteupError) as error:
        return [
            str(error) if isinstance(error, WriteupError) else
            f'{LATEX_DIR}/{BIB_NAME} or {LATEX_DIR}/{MAIN_NAME} cannot be read'
        ]
    wrong = tex_problems(texts, facts.results, keys)
    if frame != generated:
        wrong.append(f'{LATEX_DIR}/{MAIN_NAME} is not the generated frame: '
                     'build the paper again')
    if facts.verifier and source_digest(texts) != facts.source:
        wrong.append('the source is not what the verifier read: have it '
                     'verified again, or build the paper again, which takes '
                     'the verifier\'s line out')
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
    if text != readme(found, facts):
        wrong.append(
            f'{README_NAME} is not what the records give: build the paper '
            f'again with `python -m loopgt build-writeup {name}`')
    return wrong + _hash_problems(top, facts) + _source_problems(top, facts)


def problems(root: pathlib.Path) -> list[str]:
    """Checks every paper in the work tree (``paper_problems``)."""
    return [
        f'{folder(name)}: {problem}' for name in names(root)
        for problem in paper_problems(root, name)
    ]
