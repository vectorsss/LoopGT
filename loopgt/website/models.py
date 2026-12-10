"""The models: the domain packs, as the site shows them.

A model is a pack's manifest, its source records, and what agents wrote about
it: ``calibration.md``, ``findings.md`` and ``frontier.md``. Each file is read
by its fixed form:

*   ``calibration.md`` has a section ``## `<theorem>` (<kind>)`` per target.
    As in the index of the results, a target counts as proved if it has one
    (``ledger``); the audit is what certifies a proof.
*   ``findings.md`` has a section per kind of finding and a subsection per
    finding.
*   ``frontier.md`` has a section per question with the parts
    ``frontier.PARTS``, and a last section that is none. The register,
    ``questions.json``, gives each question its number and keeps the
    questions that left the list (``questions``).

A question's review level is that of its challenge, the question stated in
Lean (``challenges``), and ``draft`` while it has none. A challenge's history
of bounds lists its baselines, then each solution of it that is verified
(``solutions``), with the day of its seal.

A challenge also lists what Solvers said they searched without success
(``loopgt.records.searched``): the entries that its solutions brought along,
``results/<id>/searched.json``, and those of the records of papers. They are
reported, never verified, and the site says so.

A challenge's calibration is what its effective record of evidence says
(``attestations.effective``): the theorems that the audit proved, and the
day it was recorded, at its seal or after it. A unit whose seal rests on
files that changed is stale (``seal.stale``): it keeps its level, and the
site says why it is stale beside it.

A model and a challenge show their last recheck against the full texts of
their sources (``loopgt.pipelines.recheck``), if they have one: its verdict,
its finding and how many texts it read in full, from the end of its file,
and the day of the commit that last changed the file.
"""

from collections.abc import Callable, Iterable
import dataclasses
import json
import pathlib
import re

from loopgt.core import attestations
from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import settled as settled_lib
from loopgt.pipelines import recheck as recheck_lib
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import questions as register_lib
from loopgt.records import run_files
from loopgt.records import searched as searched_lib
from loopgt.records import sources
from loopgt.records import statement
from loopgt.records import unit_runs
from loopgt.website import papers
from loopgt.website import text

_TARGET = re.compile(r'^## `([^`\n]+)`[^\n]*\n(.*?)(?=^## |\Z)', re.M | re.S)
_SECTION = re.compile(r'^## +(.+?) *$', re.M)
_SUBSECTION = re.compile(r'^### +(.+?) *$', re.M)
_PART = re.compile(r'^\*   \*\*([^*\n]+)\.\*\*', re.M)
_PARAGRAPH = re.compile(r'\n[ \t]*\n')


@dataclasses.dataclass(frozen=True)
class Target:
    """A statement that the model's manifest asks to prove.

    Attributes:
        name: The theorem's last name.
        theorem: Its full name.
        is_calibration: Whether it is a known result of the source.
        is_proved: Whether ``calibration.md`` records its proof.
        text: The first paragraph of its section there, as Markdown.
    """
    name: str
    theorem: str
    is_calibration: bool
    is_proved: bool
    text: str


@dataclasses.dataclass(frozen=True)
class Finding:
    """A finding.

    Attributes:
        title: Its heading, as Markdown.
        anchor: Its id on the model's page.
        body: Its text, as Markdown.
    """
    title: str
    anchor: str
    body: str


@dataclasses.dataclass(frozen=True)
class FindingKind:
    """The findings of one kind.

    Attributes:
        title: The kind, as Markdown.
        findings: The findings.
    """
    title: str
    findings: tuple[Finding, ...]


# The statuses of a solution that the history of bounds shows.
_SHOWN = frozenset({'verified', 'approved', 'accepted'})


@dataclasses.dataclass(frozen=True)
class Bound:
    """A step of a challenge's history of bounds.

    A baseline has a citation; a solution has a result.

    Attributes:
        side: ``lower`` or ``upper``, or for a solution of a conjecture
            ``proof`` or ``refutation``.
        value: A solution's value, as written; '' otherwise.
        citation: A baseline's citation; '' for a solution.
        result_id: A solution's result; '' for a baseline.
        day: The day a solution was sealed, ``YYYY-MM-DD``; '' otherwise.
        trust_level: A solution's trust level.
        author: Who added a solution's record, as git says.
        agent: The agent its contributor declares.
        model: The model its contributor declares.
        assuming: For a reduction, the conjecture challenge it assumes; ''
            otherwise.
        runs: How many runs a solution's record of runs has: what its
            contributor reports of how it was made, which nothing checks.
    """
    side: str
    value: str = ''
    citation: str = ''
    result_id: str = ''
    day: str = ''
    trust_level: str = ''
    author: str = ''
    agent: str = ''
    model: str = ''
    assuming: str = ''
    runs: int = 0


@dataclasses.dataclass(frozen=True)
class Recheck:
    """The last recheck of a model or a challenge (module docstring).

    Attributes:
        file: Its file, from the root.
        verdict: ``CONSISTENT`` or ``INCONSISTENT``; None if it has none.
        finding: What a text contradicts; None if it does not say.
        read: How many sources it read in full.
        on: The day of the last commit that changed it, ``YYYY-MM-DD``; ''
            if the history does not change it.
    """
    file: str
    verdict: str | None
    finding: str | None
    read: int = 0
    on: str = ''


@dataclasses.dataclass(frozen=True)
class Challenge:
    """The challenge of a question: the question stated in Lean.

    Attributes:
        unit: Its unit, ``<domain>@<question>``.
        level: Its review level.
        lean_file: Its Lean file, from the root.
        namespace: The Lean namespace of its definitions.
        kind: ``bound`` or ``conjecture``; '' if its JSON file does not
            have its form.
        sides: For a bound, each side's predicate, value type and baseline.
        definitions: The full names of what a solution proves.
        history: Its baselines, then its verified solutions, oldest first.
        calibration: The theorems of its calibration that the audit proved,
            in the order of its targets, as its effective record says
            (module docstring); empty if it is not calibrated
            (``seal.uncalibrated``).
        uncalibrated: Why it is not calibrated, or '' if it is.
        calibrated_on: The day its calibration was recorded,
            ``YYYY-MM-DD``; '' if it is not calibrated or the day is not
            known.
        stale: Why its seal is stale, each reason once (``ledger.stale``);
            empty if it is not.
        searched: What Solvers said they searched without success, each an
            entry of ``loopgt.records.searched`` with where it is kept:
            ``result``, the solution that brought it, or ``paper``, the
            branch of the paper whose record keeps it.
        recheck: Its last recheck, or None if it has none.
        baselines: The value of each side's baseline as its Lean file
            defines it, ``<side>Baseline``, on one line; a side whose
            value spans more lines is left out.
        entries: Its source records (``sources.challenge_path``): what its
            baselines, its citations and its calibration cite. Empty for a
            challenge sealed before challenges had records, until
            ``challenge-sources`` writes them.
        closing: The sealed solutions that settle it, by the rule that
            retires its question (``loopgt.core.settled``); empty if none
            does.
    """
    unit: str
    level: str
    lean_file: str
    namespace: str
    kind: str = ''
    sides: dict[str, challenges.Side] = dataclasses.field(default_factory=dict)
    definitions: tuple[str, ...] = ()
    history: tuple[Bound, ...] = ()
    calibration: tuple[str, ...] = ()
    uncalibrated: str = ''
    calibrated_on: str = ''
    stale: tuple[str, ...] = ()
    searched: tuple[dict, ...] = ()
    recheck: Recheck | None = None
    baselines: dict[str, str] = dataclasses.field(default_factory=dict)
    entries: tuple[papers.Entry, ...] = ()
    closing: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class Question:
    """A question that a survey listed.

    Attributes:
        title: Its heading, as Markdown.
        anchor: Its id on the page of the questions: its own id, or else one
            from the heading. Never its place: a survey rewrites the file,
            and a link should still lead to the same question.
        parts: The text of each of ``frontier.PARTS``, as Markdown. For a
            question that left the list, the text that ``frontier.md`` last
            held (``last_listed``); none if the history has none.
        number: Its number in the register, as in ``Q13``; 0 if it has none.
        question_id: Its id; '' if it has none.
        status: ``register_lib.OPEN``, or why it left the list.
        record: Its record in the register; empty if it has none.
        challenge: Its challenge, or None if it has none.
        left: For a question that left the list, when the commit that took
            its section out of ``frontier.md`` was made; '' if not known.
    """
    title: str
    anchor: str
    parts: dict[str, str]
    number: int = 0
    question_id: str = ''
    status: str = register_lib.OPEN
    record: dict = dataclasses.field(default_factory=dict)
    challenge: Challenge | None = None
    left: str = ''

    @property
    def label(self) -> str:
        """Its number as it is written, ``Q13``, or '' if it has none."""
        return register_lib.label(self.number) if self.number else ''

    @property
    def level(self) -> str:
        """Its review level: its challenge's, or ``draft`` without one."""
        return self.challenge.level if self.challenge else seal.DRAFT


@dataclasses.dataclass(frozen=True)
class Model:
    """A model.

    Attributes:
        name: The domain's name.
        title: Its one-line description.
        level: The review level of its Setup.
        lean_dir: The directory of its Lean files.
        targets: The statements of its manifest.
        kinds: Its findings, by kind.
        questions: Its open questions.
        about: What ``frontier.md`` says about the model, as Markdown.
        retired: The questions that left the list, from the register.
        entries: Its source records.
        runs: The entries of its record of runs (``unit_runs``).
        published: The published files of each run (``run_files``), by
            run.
        papers: The records of the papers that ``auto-paper`` built on it
            (``paper_runs``) that have their form, the newest first.
        statements: The statements that it keeps (``statement.path``): the
            question of each and the digest of its file.
        stale: Why the seal of its Setup is stale, each reason once
            (``ledger.stale``); empty if it is not.
        recheck: Its last recheck, or None if it has none.
    """
    name: str
    title: str
    level: str
    lean_dir: str
    targets: tuple[Target, ...]
    kinds: tuple[FindingKind, ...]
    questions: tuple[Question, ...]
    about: str
    entries: tuple[papers.Entry, ...]
    runs: tuple[dict, ...] = ()
    retired: tuple[Question, ...] = ()
    published: tuple[tuple[str, tuple[str, ...]], ...] = ()
    papers: tuple[dict, ...] = ()
    statements: tuple[tuple[str, str], ...] = ()
    stale: tuple[str, ...] = ()
    recheck: Recheck | None = None

    def statement_of(self, question: str) -> str | None:
        """Returns the digest of the statement that the model keeps for a
        question, or None if it keeps none."""
        return dict(self.statements).get(question)

    @property
    def calibration(self) -> tuple[Target, ...]:
        """The known results of the source."""
        return tuple(t for t in self.targets if t.is_calibration)

    @property
    def proved(self) -> int:
        """How many known results of the source are proved."""
        return sum(target.is_proved for target in self.calibration)

    @property
    def findings(self) -> int:
        """How many findings there are."""
        return sum(len(kind.findings) for kind in self.kinds)


def path(name: str, file: str) -> str:
    """Returns the path of a file of a domain pack."""
    return f'{paths.DOMAINS_DIR}/{name}/{file}'


def recorded(calibration: str) -> dict[str, str]:
    """Returns the targets that a ``calibration.md`` records.

    Args:
        calibration: The file's text.

    Returns:
        By the last name of the theorem, the first paragraph of its section.
    """
    return {
        match[1]: _PARAGRAPH.split(match[2].strip(), maxsplit=1)[0]
        for match in _TARGET.finditer(calibration)
    }


def progress(manifest: domains.Domain, calibration: str) -> tuple[int, int]:
    """Returns how many known results are recorded as proved, of how many."""
    names = [
        target.theorem.rsplit('.', 1)[-1]
        for target in manifest.targets
        if target.unit == manifest.name and target.kind == domains.CALIBRATION
    ]
    found = recorded(calibration)
    return sum(name in found for name in names), len(names)


def _anchor(title: str, taken: set[str], prefix: str) -> str:
    """Returns an id for a heading that no other heading has."""
    base = f'{prefix}-{text.slug(title)}'
    anchor, number = base, 2
    while anchor in taken:
        anchor, number = f'{base}-{number}', number + 1
    taken.add(anchor)
    return anchor


def parse_findings(content: str) -> tuple[FindingKind, ...]:
    """Reads a ``findings.md``; a kind without a finding is left out."""
    taken: set[str] = set()
    kinds = []
    pieces = _SECTION.split(content)
    for title, body in zip(pieces[1::2], pieces[2::2]):
        parts = _SUBSECTION.split(body)
        findings = tuple(
            Finding(heading, _anchor(heading, taken, 'finding'), found.strip())
            for heading, found in zip(parts[1::2], parts[2::2]))
        if findings:
            kinds.append(FindingKind(title, findings))
    return tuple(kinds)


def parse_questions(
        content: str,
        name: str,
        register: dict[str, dict] | None = None) -> tuple[str, tuple]:
    """Reads a ``frontier.md``.

    Args:
        content: The file's text.
        name: The model's name, for the anchors of questions without an id.
        register: The register of the questions, for their numbers.

    Returns:
        What it says about the model, and the questions.
    """
    register = register or {}
    taken: set[str] = set()
    pieces = _SECTION.split(content)
    about = pieces[0].split('\n# ', 1)[-1].partition('\n')[2].strip()
    questions = []
    for title, body in zip(pieces[1::2], pieces[2::2]):
        if title == frontier.PROPOSALS:
            continue
        found = _PART.split(body)
        parts = {
            label: _dedent(content).strip()
            for label, content in zip(found[1::2], found[2::2])
            if label in frontier.PARTS
        }
        question_id = _id(parts.get(frontier.ID_PART, ''))
        record = register.get(question_id, {}) if question_id else {}
        if question_id:
            taken.add(question_id)
        questions.append(
            Question(title,
                     question_id or _anchor(title, taken, name),
                     parts,
                     _number(record),
                     question_id,
                     record=record))
    return about, tuple(questions)


def _id(value: str) -> str:
    """Returns the id that an ``Id`` part holds, or ''."""
    inner = value.strip()[1:-1] if value.strip()[:1] == '`' else ''
    return inner if frontier.ID.fullmatch(inner) else ''


def _number(record: dict) -> int:
    number = record.get('number')
    return number if isinstance(number, int) and number > 0 else 0


def retired(register: dict[str, dict]) -> tuple[Question, ...]:
    """Returns the questions of a register that left the list."""
    return tuple(
        Question(str(record.get('title', question_id)),
                 question_id, {},
                 _number(record),
                 question_id,
                 str(record.get('status')),
                 record=record)
        for question_id, record in register.items()
        if record.get('status') != register_lib.OPEN)


def last_listed(found: tuple[Question, ...], versions: Iterable[tuple[str,
                                                                      str]],
                name: str) -> tuple[Question, ...]:
    """Gives questions that left the list the text that ``frontier.md``
    last held for them: a survey or a seal takes a question's section out
    of the file, and its page should still say what was asked.

    Args:
        found: The questions that left the list.
        versions: The texts of ``frontier.md``, newest first, each with when
            the commit that wrote it was made (``gitlog.Repository.versions``).
        name: The model's name.

    Returns:
        The questions, each with its last text and when it left, where the
        history has its section.
    """
    wanted = {q.question_id for q in found if q.question_id and not q.parts}
    texts: dict[str, tuple[dict[str, str], str]] = {}
    newer = ''
    for when, content in versions:
        if not wanted:
            break
        for question in parse_questions(content, name)[1]:
            if question.question_id in wanted:
                wanted.discard(question.question_id)
                texts[question.question_id] = (question.parts, newer)
        newer = when
    return tuple(
        dataclasses.replace(question,
                            parts=texts[question.question_id][0],
                            left=texts[question.question_id][1]) if question.
        question_id in texts else question for question in found)


def _solved(root: pathlib.Path, unit: str,
            author: Callable[[str], str]) -> list[Bound]:
    """Returns the verified solutions of a challenge, oldest first."""
    try:
        seals = freeze.read_seals(root)
    except ValueError:
        seals = {}
    found = []
    for file in sorted((root / paths.RESULTS_DIR).glob('*/result.json')):
        try:
            record = json.loads(file.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        solves = record.get('solves') if isinstance(record, dict) else None
        if (not isinstance(solves, dict) or solves.get('challenge') != unit or
                record.get('status') not in _SHOWN):
            continue
        reported = unit_runs.readable(file.parent / unit_runs.FILE_NAME)
        declared = record.get('declared')
        declared = declared if isinstance(declared, dict) else {}
        entry = seals.get(f'{record.get("domain")}:{record.get("id")}') or {}
        found.append(
            Bound(side=str(solves.get('side')),
                  value=str(solves.get('value') or ''),
                  result_id=str(record.get('id')),
                  day=str(entry.get('sealed_at', ''))[:10],
                  trust_level=str(record.get('trust_level', '')),
                  author=author(file.relative_to(root).as_posix()),
                  agent=str(declared.get('agent', '')),
                  model=str(declared.get('model', '')),
                  assuming=str(solves.get('assuming') or ''),
                  runs=len(reported)))
    return sorted(found, key=lambda bound: (bound.day, bound.result_id))


def _searched(root: pathlib.Path, domain: str, unit: str) -> tuple[dict, ...]:
    """Returns what Solvers said they searched without success on a
    challenge (module docstring), each entry once."""
    found = []
    for file in sorted(
        (root / paths.RESULTS_DIR).glob(f'*/{searched_lib.FILE_NAME}')):
        try:
            record = json.loads(
                (file.parent / ledger.RECORD_NAME).read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        solves = record.get('solves') if isinstance(record, dict) else None
        if isinstance(solves, dict) and solves.get('challenge') == unit:
            found += [{
                **entry, 'result': file.parent.name,
                'paper': ''
            } for entry in searched_lib.load(file)]
    for record in paper_records(root, domain):
        found += [{
            **entry, 'result': '',
            'paper': record['branch']
        } for entry in record.get('searched', [])]
    kept, seen = [], set()
    for entry in found:
        key = (entry['run_id'], entry['side'], entry['text'])
        if entry['challenge'] == unit and key not in seen:
            seen.add(key)
            kept.append(entry)
    return tuple(kept)


def _no_author(file: str) -> str:
    """Names nobody: the author of files when no history is at hand."""
    del file  # Unused.
    return ''


def _no_history(file: str) -> str:
    """Knows no commit: when a file last changed, with no history at hand."""
    del file  # Unused.
    return ''


def _no_versions(file: str) -> Iterable[tuple[str, str]]:
    """Knows no earlier text of a file, with no history at hand."""
    del file  # Unused.
    return ()


def recheck_outcome(
        content: str) -> tuple[str | None, str | None, tuple[int, ...]]:
    """Returns the verdict, the finding and the numbers of the sources read in
    full at the end of a recheck (``recheck_lib.ending``). A recheck made
    before rechecks had all three lines ends with its verdict alone."""
    verdict = finding = None
    read: tuple[int, ...] = ()
    lines = [line.strip() for line in content.splitlines() if line.strip()]
    for line in lines[-3:]:
        if line.startswith(recheck_lib.PREFIX):
            verdict = line[len(recheck_lib.PREFIX):].strip() or None
        elif line.startswith(recheck_lib.FINDING):
            finding = line[len(recheck_lib.FINDING):].strip() or None
        elif line.startswith(recheck_lib.READ):
            read = tuple(
                int(number)
                for number in re.findall(r'\d+', line[len(recheck_lib.READ):]))
    return verdict, finding, read


def _recheck(root: pathlib.Path, kind: str, unit: str,
             changed: Callable[[str], str]) -> Recheck | None:
    """Reads the last recheck of a model or a challenge, if it has one."""
    file = recheck_lib.out_file(kind, unit)
    found = root / file
    if not found.is_file():
        return None
    verdict, finding, read = recheck_outcome(found.read_text(encoding='utf-8'))
    return Recheck(file=file,
                   verdict=verdict,
                   finding=finding,
                   read=len(read),
                   on=changed(file)[:10])


def _calibration(root: pathlib.Path,
                 parsed: challenges.Challenge) -> tuple[tuple[str, ...], str]:
    """Returns what a calibrated challenge's calibration says (module
    docstring): the theorems that the audit proved, in the order of its
    targets, and the day it was recorded, or ''."""
    unit = parsed.unit
    targets = [target.theorem for target in parsed.calibration or ()]
    try:
        lock = freeze.read_lock(root)
    except ValueError:
        return (), ''
    counted = attestations.effective(root, lock, unit, attestations.CALIBRATION,
                                     attestations.published_reader(root, unit))
    if counted is None:
        return (), ''
    proved = counted[1]['audit']['proved']
    return (tuple(name for name in targets if name in proved),
            counted[1]['recorded_at'][:10])


_BASELINE = re.compile(
    r'^(?:noncomputable +)?def +(lower|upper)Baseline *: *\S+ *:= *(\S.*?) *$',
    re.M)


def _baselines(root: pathlib.Path, lean_file: str) -> dict[str, str]:
    """Returns the value of each side's baseline that a challenge's Lean
    file defines on one line."""
    try:
        content = (root / lean_file).read_text(encoding='utf-8')
    except OSError:
        return {}
    return dict(_BASELINE.findall(content))


def _challenge(root: pathlib.Path,
               domain: domains.Domain,
               question: str,
               author: Callable[[str], str] = _no_author,
               changed: Callable[[str], str] = _no_history) -> Challenge:
    """Reads the challenge of a question, which has its JSON file."""
    unit = f'{domain.name}@{question}'
    reason = seal.uncalibrated(root, unit)
    try:
        records = (root /
                   sources.challenge_path(domain.name, question)).read_text(
                       encoding='utf-8')
    except OSError:
        records = ''
    entries = tuple(
        papers.Entry(record, unit, False, position)
        for position, record in enumerate(
            sources.parse(records) if records else ()))
    found = Challenge(unit=unit,
                      entries=entries,
                      level=seal.level(root, unit),
                      lean_file=challenges.lean_file(domain, question),
                      namespace=challenges.namespace(domain.name, question),
                      uncalibrated=reason or '',
                      stale=tuple(ledger.stale(root, unit)),
                      searched=_searched(root, domain.name, unit),
                      recheck=_recheck(root, recheck_lib.CHALLENGE, unit,
                                       changed))
    try:
        parsed = challenges.load(root, domain.name, question)
    except challenges.ChallengeError:
        return found
    if reason is None:
        theorems, day = _calibration(root, parsed)
        found = dataclasses.replace(found,
                                    calibration=theorems,
                                    calibrated_on=day)
    baselines = [
        Bound(side=side, citation=side_found.baseline)
        for side, side_found in parsed.sides.items()
    ]
    return dataclasses.replace(
        found,
        kind=parsed.kind,
        sides=parsed.sides,
        definitions=tuple(f'{found.namespace}.{name}'
                          for name in challenges.definitions(parsed)),
        history=tuple(baselines + _solved(root, unit, author)),
        baselines=_baselines(root, found.lean_file),
        closing=next((settles.closing for settles in settled_lib.settled(
            root, domain.name, only=(question,))), ()))


def with_challenges(
        root: pathlib.Path,
        domain: domains.Domain,
        found: tuple[Question, ...],
        author: Callable[[str], str] = _no_author,
        changed: Callable[[str], str] = _no_history) -> tuple[Question, ...]:
    """Gives each question with a challenge its challenge.

    Args:
        root: The repository root.
        domain: The questions' domain.
        found: The questions.
        author: Returns who added a file of the repository, or ''.
        changed: Returns when the last commit that changed a file of the
            repository was written, ``YYYY-MM-DDTHH:MM:SSZ``, or ''.

    Returns:
        The questions, each with the challenge of its id if the domain has
        one.
    """
    ids = set(challenges.ids(domain.path))
    return tuple(
        dataclasses.replace(question,
                            challenge=_challenge(root, domain, question.
                                                 question_id, author, changed)
                           ) if question.question_id in ids else question
        for question in found)


def _dedent(content: str) -> str:
    """Removes the indentation of a list item."""
    return '\n'.join(line[4:] if line.startswith('    ') else line
                     for line in content.split('\n'))


def _read(root: pathlib.Path, name: str, file: str) -> str:
    found = root / path(name, file)
    return found.read_text(encoding='utf-8') if found.is_file() else ''


def paper_records(root: pathlib.Path, name: str) -> tuple[dict, ...]:
    """The records of a model's papers that have their form, newest first."""
    found = []
    for file in sorted(
        (root / paths.DOMAINS_DIR / name / paper_runs.DIR_NAME).glob('*.json')):
        record = paper_runs.load(file)
        if record and not paper_runs.problems(record):
            found.append(record)
    return tuple(
        sorted(found, key=lambda record: record['recorded'], reverse=True))


def kept_statements(root: pathlib.Path,
                    name: str) -> tuple[tuple[str, str], ...]:
    """The statements that a model keeps: the question of each and the
    digest of its file, by question."""
    folder = root / paths.DOMAINS_DIR / name / statement.DIR_NAME
    found = []
    for file in sorted(folder.glob('*')):
        kept = statement.kept(file.relative_to(root).as_posix())
        if kept is not None and file.is_file():
            found.append((kept[1], freeze.digest(file)))
    return tuple(found)


def load(
    root: pathlib.Path,
    name: str,
    author: Callable[[str], str] = _no_author,
    changed: Callable[[str], str] = _no_history,
    versions: Callable[[str], Iterable[tuple[str,
                                             str]]] = _no_versions) -> Model:
    """Reads a model.

    Args:
        root: The repository root.
        name: The domain's name.
        author: Returns who added a file of the repository, or ''; the
            history of a challenge's bounds names who added each solution.
        changed: Returns when the last commit that changed a file of the
            repository was written, ``YYYY-MM-DDTHH:MM:SSZ``, or ''; a
            recheck is dated by it.
        versions: Returns the earlier texts of a file of the repository,
            newest first, as ``gitlog.Repository.versions`` does; a question
            that left the list keeps the text they last give it.

    Returns:
        The model. Its entries have no age yet.

    Raises:
        domains.DomainError: If the pack cannot be loaded.
        sources.SourcesError: If its source records cannot be read.
        register_lib.QuestionsError: If its register cannot be read.
    """
    domain = domains.load(root, name)
    found = recorded(_read(root, name, ledger.CALIBRATION_NAME))
    targets = []
    for target in domain.targets:
        if target.unit != name:
            continue
        last = target.theorem.rsplit('.', 1)[-1]
        targets.append(
            Target(name=last,
                   theorem=target.theorem,
                   is_calibration=target.kind == domains.CALIBRATION,
                   is_proved=last in found,
                   text=found.get(last, '')))
    register = register_lib.load(root, name)
    about, questions = parse_questions(_read(root, name, frontier.NAME), name,
                                       register)
    records = _read(root, name, sources.FILE_NAME)
    entries = [
        papers.Entry(record, name, False, position)
        for position, record in enumerate(
            sources.parse(records) if records else ())
    ]
    return Model(name=name,
                 title=domain.title,
                 level=seal.level(root, name),
                 stale=tuple(ledger.stale(root, name)),
                 lean_dir=domain.lean_dir,
                 targets=tuple(targets),
                 kinds=parse_findings(_read(root, name, ledger.FINDINGS_NAME)),
                 questions=with_challenges(root, domain, questions, author,
                                           changed),
                 about=about,
                 entries=tuple(entries),
                 runs=unit_runs.readable(
                     unit_runs.path(root, f'{paths.DOMAINS_DIR}/{name}')),
                 retired=with_challenges(
                     root, domain,
                     last_listed(retired(register),
                                 versions(path(name, frontier.NAME)), name),
                     author, changed),
                 published=tuple(
                     (run_id, tuple(names))
                     for run_id, names in run_files.published(
                         root, f'{paths.DOMAINS_DIR}/{name}').items()),
                 papers=paper_records(root, name),
                 statements=kept_statements(root, name),
                 recheck=_recheck(root, recheck_lib.MODEL, name, changed))
