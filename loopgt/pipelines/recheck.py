"""Rechecking results and models against the full texts of their sources.

An agent that cannot read a source in full goes on with what it can read,
and says so: a Reviewer lists it in the result's ``unverified_sources``, a
Modeler gives it a record whose ``read`` is not ``full``
(``docs/source_records.md``). Once a person has the texts, ``recheck``
has them read and every statement that rests on them checked:

```bash
python -m loopgt recheck <d>                        # the list, and a recheck
python -m loopgt recheck <d> --papers ~/Downloads   # files found by content
```

1.  **What is wanted** (``wanted``): for each result of the domain, the
    records of its ``sources.json`` that an entry of its
    ``unverified_sources`` names (``sources.matches``); for the model, the
    records of ``domains/<d>/sources.json`` whose ``read`` is not ``full``.
    Each gets a file name in ``notes/sources/<d>/`` (``file_name``), from
    its first authors and year, which the command prints.
2.  **The files** (``place``): with ``--papers <dir>``, each PDF there is
    read with ``pdftotext`` (Poppler), its first pages only, and copied to
    the name of the one wanted source whose DOI, arXiv id, or title and an
    author's surname it shows (``identifies``). A PDF that shows none, or
    more than one, is listed and left alone. Without ``--papers`` the files
    are taken where the list puts them.
3.  **The recheck** (``recheck``): each unit with a wanted file is read by
    its reviewing role, the Reviewer for a result and the Setup Reviewer
    for the model, in place, told which sources it now has. It writes one
    file, ``results/<id>/review_recheck.md`` or
    ``domains/<d>/setup_recheck_agent.md``: what the unit says of each
    source and what the text says, a section "Read in full" that lists the
    sources it read in full, one citation per line, and as its last line
    ``RECHECK: CONSISTENT`` or ``RECHECK: INCONSISTENT``. A run that
    changes another file, or leaves no such file, is refused.
4.  **What changes** (``_record``): a result's ``unverified_sources`` loses
    the entries of the sources read in full, whatever the verdict, since
    they were read; the run joins the unit's record of runs. Nothing else:
    no seal, no unit file, and not ``read``, which is what the record's
    writer read. ``INCONSISTENT`` is for a person, who decides whether the
    unit is unsealed and corrected.
5.  **Delivery**: one commit on a ``recheck/<d>-<stamp>`` branch, when HEAD
    is on ``main``, pushed and opened as a pull request as asked.

The sources of challenges and surveys have no records yet, so they are not
rechecked.
"""

import dataclasses
import json
import pathlib
import re
import shutil
import subprocess
import unicodedata
from collections.abc import Callable, Mapping, Sequence

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import seal
from loopgt.launcher import runner
from loopgt.pipelines import claim_review
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.records import citations
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.records import unit_runs

# Where a person leaves the texts of a domain's sources (``scout``).
SOURCES_DIR = 'notes/sources'
# The kinds of unit that a recheck reads.
RESULT, MODEL, CHALLENGE = 'result', 'model', 'challenge'
# The recheck of a result, of a model, and of a challenge (in
# ``challenges/<question>/``).
RESULT_FILE = 'review_recheck.md'
MODEL_FILE = 'setup_recheck_agent.md'
CHALLENGE_FILE = 'recheck_review_agent.md'
# The last line of a recheck, and the section of the sources read in full.
PREFIX = 'RECHECK:'
CONSISTENT = 'CONSISTENT'
INCONSISTENT = 'INCONSISTENT'
READ_HEADING = 'Read in full'
# The tool that reads a PDF, and how many of its first pages.
PDF_TOOL = 'pdftotext'
PDF_PAGES = 2
BRANCH_PREFIX = 'recheck/'

_DOI_ANYWHERE = re.compile(r'10\.\d{4,9}(?:\.\d+)*/[^\s"<>\[\]]+')
_ARXIV_ANYWHERE = re.compile(r'(\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})',
                             re.IGNORECASE)
_LINE = re.compile(r'^RECHECK:\s*(\S+)\s*$')

# Reads the text of a PDF's first pages; tests replace it.
Reader = Callable[[pathlib.Path], str]


class RecheckError(pipeline.PipelineError):
    """A recheck cannot be made."""


@dataclasses.dataclass(frozen=True)
class Wanted:
    """A source whose full text a unit wants.

    Attributes:
        unit: The result's id, the domain for its model, or
            ``<domain>@<question>`` for a challenge.
        kind: ``RESULT``, ``MODEL`` or ``CHALLENGE``.
        record: The source's record.
        entry: The entry of ``unverified_sources`` that names it, for a
            result.
        file: Where its text goes, from the repository root.
    """
    unit: str
    kind: str
    record: Mapping[str, object]
    entry: str | None
    file: str


@dataclasses.dataclass(frozen=True)
class Placement:
    """What ``place`` did with the PDFs of a folder.

    Attributes:
        placed: Each PDF copied, with the file it became.
        unmatched: The PDFs that show no wanted source.
        ambiguous: The PDFs that show more than one, with their files.
    """
    placed: tuple[tuple[str, str], ...] = ()
    unmatched: tuple[str, ...] = ()
    ambiguous: tuple[tuple[str, tuple[str, ...]], ...] = ()


@dataclasses.dataclass(frozen=True)
class Checked:
    """One unit rechecked.

    Attributes:
        unit: The result's id, the domain for its model, or
            ``<domain>@<question>`` for a challenge.
        kind: ``RESULT``, ``MODEL`` or ``CHALLENGE``.
        run_id: The reviewing run.
        verdict: ``CONSISTENT`` or ``INCONSISTENT``.
        file: The recheck, from the repository root.
        read: The entries of ``unverified_sources`` that it read in full.
    """
    unit: str
    kind: str
    run_id: str
    verdict: str
    file: str
    read: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class RecheckOutcome:
    """What ``recheck`` did.

    Attributes:
        wanted: Every source that a unit wants, found or not.
        placement: What ``--papers`` did, if it was given.
        checked: The units rechecked.
        delivered: What delivery did: the results, then the model and the
            challenges, each with a pull request of its own.
    """
    wanted: tuple[Wanted, ...]
    placement: Placement | None
    checked: tuple[Checked, ...]
    delivered: tuple[delivery.Delivered, ...] = ()


@dataclasses.dataclass(frozen=True)
class RecheckOptions:
    """Options of a recheck.

    Attributes:
        papers: A folder of PDFs to identify (``place``), or None.
        units: Recheck only these units: results by id, the model by the
            domain's name, challenges as ``<domain>@<question>``; all if
            empty.
        permission: Permission level of the reviewers, or None for the
            environment's.
        allow_unlocked: Start runs even if ``freeze.check`` fails.
        bot: The reviewers act on GitHub as the bot.
        deliver: One of ``delivery.LEVELS``.
    """
    papers: str | None = None
    units: tuple[str, ...] = ()
    permission: str | None = None
    allow_unlocked: bool = False
    bot: bool = False
    deliver: str = delivery.NONE


def directory(domain: str) -> str:
    """The folder of a domain's texts, from the repository root."""
    return f'{SOURCES_DIR}/{domain}'


def _plain(text: str) -> str:
    """A text without accents and with ligatures spelt out, as ``fi`` for
    the one letter that a PDF may hold."""
    return ''.join(char for char in unicodedata.normalize('NFKD', text)
                   if not unicodedata.combining(char))


def _ascii(text: str) -> str:
    """Lower-case ASCII letters and digits of a text, words joined by -."""
    return '-'.join(citations.normalise(_plain(text)).split())


def file_name(record: Mapping[str, object], taken: set[str]) -> str:
    """A file name for a source's text: the surnames of its first two
    authors and its year, ``benchekroun-taherkhani-2014.pdf``, with a word
    of its title, then a number, if another source took that name."""
    authors = record.get('authors')
    names = [
        '-'.join(sources.surname_words(str(author)))
        for author in (authors if isinstance(authors, list) else [])[:2]
    ]
    year = record.get('year')
    parts = [name for name in names if name] + ([str(year)] if year else [])
    base = _ascii(' '.join(parts)) or 'source'
    title = _ascii(str(record.get('title') or '')).split('-')
    candidates = [base] + [f'{base}-{word}' for word in title[:1] if word]
    for name in candidates:
        if name not in taken:
            return f'{name}.pdf'
    number = 2
    while f'{base}-{number}' in taken:
        number += 1
    return f'{base}-{number}.pdf'


def _records(root: pathlib.Path, path: str) -> list[dict]:
    """The records of a ``sources.json``, or none if it does not exist."""
    file = root / path
    if not file.is_file():
        return []
    return [
        dict(record)
        for record in sources.parse(file.read_text(encoding='utf-8'))
    ]


def _named(root: pathlib.Path,
           domain: str) -> list[tuple[str, str, dict, str | None]]:
    """The unit, its kind, the record and the entry of each source that a
    unit of the domain wants (``wanted``)."""
    results, problems = ledger.load_all(root)
    if problems:
        raise RecheckError('the ledger has problems; run `python -m loopgt '
                           'status` first: ' + '; '.join(problems))
    found: list[tuple[str, str, dict, str | None]] = [
        (domain, MODEL, record, None)
        for record in _records(root, sources.model_path(domain))
        if record.get('read') != 'full'
    ]
    lists = [(result.result_id, RESULT, result.unverified_sources,
              sources.result_path(result.result_id))
             for result in sorted(results, key=lambda found: found.result_id)
             if result.domain == domain]
    for question in challenges.ids(root / paths.DOMAINS_DIR / domain):
        listed = root / sources.unverified_path(domain, question)
        if listed.is_file():
            lists.append((f'{domain}@{question}', CHALLENGE,
                          tuple(
                              sources.read_unverified(
                                  listed.read_text(encoding='utf-8'))),
                          sources.challenge_path(domain, question)))
    for unit, kind, entries, path in lists:
        records = _records(root, path)
        for entry in entries:
            named = [
                record for record in records if sources.matches(entry, record)
            ]
            if named:
                found.append((unit, kind, named[0], entry))
    return found


def wanted(root: pathlib.Path, domain: str) -> list[Wanted]:
    """Lists the sources whose full texts the units of a domain want
    (module docstring, step 1). A source that two units want has one file.

    Raises:
        RecheckError: If the ledger has problems.
        sources.SourcesError: If a record of sources cannot be read.
    """
    names: dict[tuple[str, ...], str] = {}
    listed = []
    for unit, kind, record, entry in _named(root, domain):
        key = tuple(sources.identifiers(record)) or (str(record.get('title')),)
        if key not in names:
            names[key] = file_name(
                record, {name.removesuffix('.pdf') for name in names.values()})
        listed.append(
            Wanted(unit=unit,
                   kind=kind,
                   record=record,
                   entry=entry,
                   file=f'{directory(domain)}/{names[key]}'))
    return listed


def pdf_text(path: pathlib.Path) -> str:
    """Reads the text of a PDF's first pages with ``pdftotext``.

    Raises:
        RecheckError: If the tool is not installed, or fails.
    """
    tool = shutil.which(PDF_TOOL)
    if tool is None:
        raise RecheckError(
            f'--papers reads PDFs with {PDF_TOOL}, from Poppler, which is not '
            'installed: `brew install poppler` on macOS, `apt install '
            'poppler-utils` on Debian or Ubuntu. Or put each text where the '
            'list says, without --papers')
    try:
        completed = subprocess.run(
            [tool, '-l', str(PDF_PAGES), '-q',
             str(path), '-'],
            capture_output=True,
            check=False,
            timeout=60)
    except subprocess.TimeoutExpired as error:
        raise RecheckError(f'{PDF_TOOL} took too long on {path}') from error
    if completed.returncode != 0:
        return ''
    return completed.stdout.decode('utf-8', errors='replace')


def identifies(text: str, record: Mapping[str, object]) -> bool:
    """Whether the first pages of a text show a source: its DOI, its arXiv
    id, or its title with the surname of one of its authors."""
    own = record.get('doi')
    if isinstance(own, str) and own:
        found = {
            citations.doi(match.group())
            for match in _DOI_ANYWHERE.finditer(text)
        }
        if own.lower() in found:
            return True
    arxiv = record.get('arxiv')
    if isinstance(arxiv, str) and arxiv:
        bare = re.sub(r'v\d+$', '', arxiv).lower()
        if any(
                match.group(1).lower() == bare
                for match in _ARXIV_ANYWHERE.finditer(text)):
            return True
    title = record.get('title')
    if not isinstance(title, str) or not title.strip():
        return False
    words = citations.normalise(_plain(text))
    flat = words.replace(' ', '')
    if citations.normalise(_plain(title)).replace(' ', '') not in flat:
        return False
    authors = record.get('authors')
    return any(
        '-'.join(sources.surname_words(str(author))).replace('-', '') in flat
        for author in (authors if isinstance(authors, list) else []))


def place(root: pathlib.Path,
          wanting: Sequence[Wanted],
          papers: pathlib.Path,
          reader: Reader = pdf_text) -> Placement:
    """Copies each PDF of a folder that shows exactly one wanted source to
    that source's file (module docstring, step 2).

    Raises:
        RecheckError: If the folder does not exist, or ``reader`` fails.
    """
    if not papers.is_dir():
        raise RecheckError(f'{papers} is not a folder')
    files = sorted({item.file: item for item in wanting}.items())
    placed, unmatched, ambiguous = [], [], []
    for pdf in sorted(papers.rglob('*')):
        if not pdf.is_file() or pdf.suffix.lower() != '.pdf':
            continue
        text = reader(pdf)
        shown = [file for file, item in files if identifies(text, item.record)]
        if not shown:
            unmatched.append(str(pdf))
        elif len(shown) > 1:
            ambiguous.append((str(pdf), tuple(shown)))
        else:
            target = root / shown[0]
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(pdf, target)
            placed.append((str(pdf), shown[0]))
    return Placement(tuple(placed), tuple(unmatched), tuple(ambiguous))


def verdict(path: pathlib.Path) -> str | None:
    """The verdict on a recheck's last line, or None."""
    if not path.is_file():
        return None
    lines = path.read_text(encoding='utf-8').strip().splitlines()
    found = _LINE.match(lines[-1].strip()) if lines else None
    word = found.group(1) if found else None
    return word if word in (CONSISTENT, INCONSISTENT) else None


def read_in_full(path: pathlib.Path) -> list[str]:
    """The items of a recheck's section "Read in full": one per list item,
    with the lines that continue it, or one per line outside a list."""
    found: list[str] = []
    inside = False
    for line in path.read_text(encoding='utf-8').splitlines():
        if line.startswith('#'):
            inside = line.lstrip('#').strip() == READ_HEADING
            continue
        text = line.strip()
        if not inside or not text:
            continue
        if text.startswith(('*', '-')) or not line[:1].isspace() or not found:
            found.append(text.lstrip('*-').strip())
        else:
            found[-1] += ' ' + text
    return found


def citation(item: Wanted) -> str:
    """How the task names a source: the entry of the list of unverified
    sources that names it, which matches its record by construction, or
    its authors, title, venue, year and identifier."""
    if item.entry:
        return item.entry
    record = item.record
    authors = record.get('authors')
    parts = [
        ', '.join(str(author) for author in authors) if isinstance(
            authors, list) else '',
        sources.label(dict(record)),
        str(record.get('venue') or ''),
        str(record.get('year') or ''), *sources.identifiers(dict(record))
    ]
    return ', '.join(part for part in parts if part)


def _out(kind: str, unit: str) -> str:
    """Where the recheck of a unit goes, from the repository root."""
    if kind == MODEL:
        return f'{paths.DOMAINS_DIR}/{unit}/{MODEL_FILE}'
    if kind == CHALLENGE:
        domain, question = unit.split('@', 1)
        return (f'{paths.DOMAINS_DIR}/{domain}/{challenges.DIR}/{question}/'
                f'{CHALLENGE_FILE}')
    return f'{paths.RESULTS_DIR}/{unit}/{RESULT_FILE}'


def _home(kind: str, unit: str) -> str:
    """The directory of a unit's record of runs, from the repository root."""
    if kind == RESULT:
        return f'{paths.RESULTS_DIR}/{unit}'
    return f'{paths.DOMAINS_DIR}/{unit.split("@", 1)[0]}'


def task(unit: str, kind: str, items: Sequence[Wanted]) -> str:
    """The reviewing role's task for one unit."""
    if kind == MODEL:
        where = (f'the model of {unit} (domains/{unit}/, its Setup and its '
                 'calibration)')
    elif kind == CHALLENGE:
        domain, question = unit.split('@', 1)
        where = (f'the challenge {unit} '
                 f'({challenges.json_file(domain, question)}, its Lean file '
                 'and its calibration: its baselines, its citations and what '
                 'its targets take from the literature)')
    else:
        where = f'{paths.RESULTS_DIR}/{unit}'
    out = _out(kind, unit)
    listed = '\n'.join(
        f'*   {citation(item)}\n    Its text: {item.file}' for item in items)
    return '\n\n'.join([
        f'This run rechecks {where} against full texts that its '
        'review could not read. They are now here:', listed,
        'Read each, and check every statement of the unit that rests on it: '
        'what it says the source proves, assumes, defines or leaves open, '
        'its bounds and its citations. Search for nothing else and judge '
        'nothing else: the rest of the unit was reviewed.',
        f'Write {out} and no other file. For each source, what the unit says '
        f'of it and what the text says, and, if the unit says anything that '
        'a text contradicts, what is wrong. Then a section '
        f'"## {READ_HEADING}" with one line per source you read in full, its '
        'citation as above, on one line. The last line of the file, with '
        f'nothing after it, is "{PREFIX} {CONSISTENT}" if the unit says '
        'nothing that the '
        f'texts contradict, else "{PREFIX} {INCONSISTENT}".',
        'Nobody is watching this run, so do not ask questions. Commit '
        f'nothing and switch to no other branch. {pipeline.FOREGROUND}'
    ])


def _changed(repository: delivery.Repository) -> list[str]:
    """The paths that differ from HEAD, untracked ones included."""
    output = repository.git('status', '--porcelain', '--untracked-files=all')
    return sorted(line[3:] for line in output.splitlines() if line)


def _drop(path: pathlib.Path, read: Sequence[str], challenge: bool) -> bool:
    """Takes the entries read in full out of a list of unverified sources:
    a result's ``result.json``, or a challenge's list. Returns whether it
    changed."""
    text = path.read_text(encoding='utf-8')
    if challenge:
        before = sources.read_unverified(text)
        kept = [entry for entry in before if entry not in read]
        if kept != before:
            path.write_text(sources.render_unverified(kept), encoding='utf-8')
        return kept != before
    data = json.loads(text)
    before = list(data.get('unverified_sources') or [])
    kept = [entry for entry in before if entry not in read]
    if kept != before:
        data['unverified_sources'] = kept
        path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n',
                        encoding='utf-8')
    return kept != before


def _record(root: pathlib.Path, item: Checked) -> list[str]:
    """Updates a unit after its recheck (module docstring, step 4) and
    returns the paths to commit."""
    changed = [item.file]
    if item.kind == RESULT:
        listed = f'{paths.RESULTS_DIR}/{item.unit}/{ledger.RECORD_NAME}'
    elif item.kind == CHALLENGE:
        listed = sources.unverified_path(*item.unit.split('@', 1))
    else:
        listed = ''
    if listed and item.read and _drop(root / listed, item.read, item.kind
                                      == CHALLENGE):
        changed.append(listed)
    home = _home(item.kind, item.unit)
    if unit_runs.record_runs(root, home, [(item.run_id, None)]):
        changed += unit_runs.committed_paths(home)
    return changed


def _check_unit(context: pipeline.Context, repository: delivery.Repository,
                unit: str, items: Sequence[Wanted]) -> Checked:
    """Has one unit rechecked, in place, and checks what the run left."""
    root, kind = context.root, items[0].kind
    out = _out(kind, unit)
    role = (claim_review.REVIEWER_ROLE
            if kind == RESULT else seal.SETUP_REVIEWER_ROLE)
    before = set(_changed(repository))
    record = pipeline.run_in_place(context, repository, role,
                                   task(unit, kind, items))
    extra = sorted(set(_changed(repository)) - before - {out})
    found = verdict(root / out)
    if extra or found is None or record.status != 'completed':
        raise RecheckError(
            f'{unit}: the {role} run {record.run_id} did not leave a recheck '
            f'that ends with "{PREFIX} {CONSISTENT}" or "{INCONSISTENT}" in '
            f'{out} alone' +
            (f'; it changed {", ".join(extra)}' if extra else '') +
            f'. Its files are in {paths.RUNS_DIR}/{record.run_id}/')
    lines = read_in_full(root / out)
    read = tuple(item.entry for item in items if item.entry and any(
        sources.matches(line, dict(item.record)) for line in lines))
    context.log(f'{unit}: {found}, by {record.run_id}')
    return Checked(unit, kind, record.run_id, found, out, read)


def _available(root: pathlib.Path, wanting: Sequence[Wanted],
               log: pipeline.Log) -> dict[str, list[Wanted]]:
    """Lists every wanted source, and returns those whose text is here, by
    unit."""
    by_unit: dict[str, list[Wanted]] = {}
    for item in wanting:
        here = (root / item.file).is_file()
        log(f'{item.unit}: {sources.label(dict(item.record))}: '
            f'{item.file}' + ('' if here else ' (missing)'))
        if here:
            by_unit.setdefault(item.unit, []).append(item)
    return by_unit


def recheck(root: pathlib.Path,
            domain: str,
            options: RecheckOptions = RecheckOptions(),
            environ: Mapping[str, str] | None = None,
            executor: runner.Executor = runner.run_subprocess,
            git_runner: delivery.Runner = delivery.run_subprocess,
            reader: Reader = pdf_text,
            log: pipeline.Log = pipeline.log_to_stderr) -> RecheckOutcome:
    """Rechecks the units of a domain whose sources' texts are here
    (module docstring).

    Returns:
        The outcome. Units whose texts are missing are listed, not checked.

    Raises:
        RecheckError: If a run leaves no recheck or changes another file,
            ``--papers`` cannot be read, or the ledger has problems.
        domains.DomainError: If the domain does not load.
        delivery.DeliveryError: If the work tree is not clean, or a git or
            gh command fails.
    """
    domains.load(root, domain)
    pipeline.require_idle(root)
    repository = delivery.Repository(root, git_runner)
    if delivery.at_least(options.deliver,
                         delivery.COMMIT) and (not repository.is_clean()):
        raise delivery.DeliveryError(
            'the work tree has uncommitted changes; commit or stash them')
    wanting = [
        item for item in wanted(root, domain)
        if not options.units or item.unit in options.units
    ]
    placement = (place(root, wanting,
                       pathlib.Path(options.papers).expanduser(), reader)
                 if options.papers else None)
    by_unit = _available(root, wanting, log)
    if not by_unit:
        return RecheckOutcome(tuple(wanting), placement, ())
    context = pipeline.make_context(root,
                                    options.permission,
                                    options.allow_unlocked,
                                    environ,
                                    executor,
                                    log,
                                    bot=options.bot,
                                    roles=(claim_review.REVIEWER_ROLE,
                                           seal.SETUP_REVIEWER_ROLE))
    checked = [
        _check_unit(context, repository, unit, items)
        for unit, items in sorted(by_unit.items())
    ]
    files = [path for item in checked for path in _record(root, item)]
    return RecheckOutcome(
        tuple(wanting), placement, tuple(checked),
        _deliver(root, domain, checked, files, options.deliver, git_runner))


def _deliver(root: pathlib.Path, domain: str, checked: Sequence[Checked],
             files: Sequence[str], level: str,
             git_runner: delivery.Runner) -> tuple[delivery.Delivered, ...]:
    """Commits the rechecks and pushes as asked: those of results in one
    commit, those of the model and the challenges in another, on a branch
    of its own, since a pull request that touches a result changes no
    challenge (``ci/gate/review_gate.py``)."""
    if level == delivery.NONE:
        return ()
    repository = delivery.Repository(root, git_runner)
    start = repository.git('rev-parse', 'HEAD')
    first = repository.branch() == delivery.DEFAULT_BRANCH
    delivered = []
    for name, prefix in _PARTS:
        part = sorted({path for path in files if path.startswith(prefix)})
        if not part:
            continue
        if delivered:
            repository.git('switch', '-q', '-c', _branch(domain, name), start)
        elif first:
            repository.switch_new(_branch(domain, name))
        message = f'Recheck the {name} of {domain} against full texts'
        commit = repository.commit(f'{message}.', part)
        delivered.append(
            delivery.publish(
                repository, level, repository.branch(),
                [commit] if commit else [], message,
                _body([
                    item for item in checked
                    if (item.kind == RESULT) == (name == _PARTS[0][0])
                ])))
    return tuple(delivered)


# The parts of a recheck that go into pull requests of their own: a pull
# request that touches a result changes no challenge.
_PARTS = (('results', f'{paths.RESULTS_DIR}/'), ('model and challenges',
                                                 f'{paths.DOMAINS_DIR}/'))


def _branch(domain: str, part: str) -> str:
    """The branch of one part of the rechecks."""
    suffix = '' if part == _PARTS[0][0] else '-challenges'
    return (f'{BRANCH_PREFIX}{delivery.slug(domain)}{suffix}-'
            f'{delivery.stamp()}')


def _body(checked: Sequence[Checked]) -> str:
    """The description of a pull request of rechecks."""
    return '\n'.join([
        'Rechecks against texts that their reviews could not read '
        '(`docs/source_records.md`, "Rechecking"):', ''
    ] + [
        f'*   `{item.unit}`: **{item.verdict}**, by run `{item.run_id}`, in '
        f'`{item.file}`' +
        (f'; read in full: {len(item.read)}' if item.read else '')
        for item in checked
    ] + ([
        '', 'An `INCONSISTENT` recheck is for the owner: the unit stays as '
        'it is until it is unsealed and corrected.'
    ] if any(item.verdict == INCONSISTENT for item in checked) else [])) + '\n'
