"""Stages: the pull request of a whole paper, checked stage by stage.

A paper can go from its Setup to its results on one branch,
``paper/<domain>-<stamp>``, and reach ``main`` as one pull request
(``docs/ci.md``, "Stages of a paper"). That branch is a small ``main``: every
stage is made on a branch of its own and merged into it by a merge commit,
never by a fast-forward (``git merge --no-ff``). The message of the merge
names the stage on a line of its own, from the first column::

    LoopGT-Stage: <kind> <unit>

The gate reads such a pull request as the pull requests that its stages
would have been, one after the other, and gives each the rules it would have
got. So no rule that the gate applies to a stage is weaker for a paper than
for the stage delivered alone.

A pull request is *staged* if it gets the owner's rules (``maintainers``)
and its branch starts with ``paper/``. Every other pull request is one
segment, as it always was, and a stage line in it names nothing.

A staged pull request is read along the first parents of its head, which
are the commits made on the branch itself:

*   A merge commit is a stage. Its message has one stage line, of a kind in
    ``KINDS`` or ``manual``, with the units that the kind takes. Its second
    parent is the stage's branch, which starts at the first parent, holds no
    merge commit and no commit with a stage line. The merge changes nothing:
    its files are those of the second parent. The stage's segment runs from
    the first parent to the second, as that of a merged pull request would.
*   Any other commit gets the strict rules and names nothing: a stage line
    in its message is a problem. That is also what becomes of a stage whose
    branch reached the paper's branch without a merge commit: by a
    fast-forward, a cherry-pick, a squash, or a rebase that drops the merges.
*   A merge commit that names no stage, for example one of ``main``, is a
    problem, and what it brings gets the strict rules. A paper's branch
    takes ``main`` by a rebase that keeps its merge commits.

Which rules a stage gets:

*   ``calibrate``, ``survey``, ``research`` and ``solve`` hold what agents
    committed, so they get the strict rules, as the bot's pull request would.
*   ``setup``, ``challenge``, ``seal`` and ``index`` hold what a pipeline
    committed as the owner. They get the owner's rules, and a shape
    (``shape_problems``): they change only the paths that their pipeline
    writes, add no seal but that of the units they name, and leave every
    other seal as it is. Their Lean files are those of the layout, the
    unit they name shares them with no other pack or question, and a
    challenge that registers its question adds that question to the list
    and to the register, and nothing else. A stage of seals names claims
    that ``seal-claim`` sealed or solutions that ``seal-solutions`` sealed,
    not both. What such a stage appends to ``sealed.lock``, and which files
    it may protect, are rules of their own (``lock_rules``).
*   ``manual`` holds the owner's own work, merged like any stage. It gets
    the owner's rules and has no shape; the report lists it.

Who can name a stage: only a merge commit on the branch itself. An agent that
works on a stage's branch cannot, as long as that branch arrives by a merge
commit: nothing the agent commits is then a first parent of the head, and a
stage line or a merge commit inside its branch is a problem. But the gate
cannot see who made a commit. If a stage's branch is fast-forwarded onto the
paper's branch, a merge commit that an agent made on it reads as a stage, of
any kind, ``manual`` too. And git copies the message of an annotated tag into
the merge commit that brings the tag in, with a stage line if it has one. So
the paper's branch advances only by ``git merge --no-ff`` of a branch, with a
message of whoever owns it, and the report gives every stage's merge commit
with the names of its author and its committer, which nothing checks.

This module imports nothing but ``ci`` and the frozen core
(``loopgt.core``), because the checks of protected files import it. What
runs at that import beside them is ``loopgt/__init__.py``, a protected path
for that reason (``protected.FIXED``).
"""

from collections.abc import Callable, Iterator
import contextlib
import dataclasses
import json
import pathlib
import re

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from ci.gate import locks
from ci.gate import maintainers
from ci import git

TRAILER = 'LoopGT-Stage'
BRANCH_PREFIX = 'paper/'

SETUP = 'setup'
CALIBRATE = 'calibrate'
SURVEY = 'survey'
CHALLENGE = 'challenge'
SOLVE = 'solve'
RESEARCH = 'research'
SEAL = 'seal'
INDEX = 'index'
# Stages whose commits agents made, and stages that a pipeline committed.
AGENT_KINDS = (CALIBRATE, SURVEY, RESEARCH, SOLVE)
PIPELINE_KINDS = (SETUP, CHALLENGE, SEAL, INDEX)
KINDS = (SETUP, CALIBRATE, SURVEY, CHALLENGE, SOLVE, RESEARCH, SEAL, INDEX)
# The owner's own work, merged like a stage, and commits that nothing names.
MANUAL = 'manual'
UNMARKED = 'unmarked'

# What the records modules call these paths (``loopgt.records``: ``ledger``,
# ``unit_runs``, ``frontier``, ``questions``). They are repeated here, and a
# test compares them, so that this module stays within ``ci`` and the frozen
# core (module docstring).
INDEX_PATH = f'{paths.RESULTS_DIR}/README.md'
RECORD_NAME = 'result.json'
RUNS_NAME = 'runs.json'
# A challenge's records of its sources and of those its review could not
# read in full (``sources.FILE_NAME``, ``sources.UNVERIFIED_NAME``).
SOURCES_NAME = 'sources.json'
UNVERIFIED_NAME = 'unverified.json'
# The second review of a claim graded SUBSTANTIVE
# (``ledger.SECOND_REVIEW_NAME``).
SECOND_REVIEW_NAME = 'review_second.md'
# A unit's published files of runs (``run_files.DIR_NAME``), and a model's
# records of the papers that auto-paper built (``paper_runs.DIR_NAME``).
RUN_FILES_NAME = 'runs'
PAPER_RUNS_NAME = 'paper_runs'
# A challenge's certificate module and its declaration
# (``lean_certificates.MODULE`` and ``DECLARATION``).
CERTIFICATE_MODULE = 'Certificate'
CERTIFICATE_DECLARATION = 'certificate.json'
FRONTIER_NAME = 'frontier.md'
REGISTER_NAME = 'questions.json'
# The heading of the last section of a list of open questions, which holds
# no question (``frontier.PROPOSALS``).
PROPOSALS = 'Proposals'

# The kinds of unit (``seal.Unit.kind``) that a stage names, and how many.
_ONE = 'one'
_SOME = 'some'
_UNITS = {
    SETUP: (seal.SETUP, _ONE),
    CALIBRATE: (seal.SETUP, _ONE),
    SURVEY: (seal.SETUP, _ONE),
    CHALLENGE: (seal.CHALLENGE, _ONE),
    SOLVE: (seal.CLAIM, _ONE),
    RESEARCH: (seal.CLAIM, _ONE),
    SEAL: (seal.CLAIM, _SOME),
}
# From the first column: a line that git quotes, and so indents, names nothing.
_LINE = re.compile(rf'^{re.escape(TRAILER)}[ \t]*:(.*)$', re.I | re.M)
_LEAN_ROOT_FILE = f'{paths.LEAN_DIR}/LoopGT.lean'
# The heading of a section in a list of open questions, with its title, as
# ``loopgt.records.frontier`` reads it.
_SECTION = re.compile(r'## +(.+?) *')
_SHORT_HASH = 12


@dataclasses.dataclass(frozen=True)
class Stage:
    """What a stage line says.

    Attributes:
        kind: One of ``KINDS``, or ``MANUAL``.
        units: The units it names: none for ``index`` and ``manual``.
    """
    kind: str
    units: tuple[str, ...] = ()


@dataclasses.dataclass(frozen=True)
class Segment:
    """A part of a pull request that is checked as a pull request of its own.

    Attributes:
        base: The commit it starts from.
        head: Its last commit.
        rules: The rules it gets.
        kind: For a staged pull request, the kind of its stage, ``MANUAL``
            or ``UNMARKED``; '' for a pull request that is not staged.
        units: The units that its stage names.
        commit: The merge commit that names the stage, or, for an
            ``UNMARKED`` segment, the merge commit that is no stage and
            whose changes the segment is; '' for commits on the branch
            itself.
    """
    base: str
    head: str
    rules: maintainers.Rules
    kind: str = ''
    units: tuple[str, ...] = ()
    commit: str = ''

    @property
    def name(self) -> str:
        """The stage as its line gives it, such as ``research toy:claim``."""
        return ' '.join((self.kind, *self.units))

    @property
    def label(self) -> str:
        """What the segment is, for a message: a stage, or plain commits."""
        if not self.kind:
            return 'the pull request'
        if self.kind == UNMARKED and self.commit:
            return (f'what the merge commit {self.commit[:_SHORT_HASH]} '
                    'brings, which is no stage,')
        if self.kind == UNMARKED:
            return (f'the commits {self.base[:_SHORT_HASH]}..'
                    f'{self.head[:_SHORT_HASH]} on the branch itself, which '
                    'no stage names,')
        return f'the stage "{self.name}"'

    @property
    def heading(self) -> str:
        """A line to print above a staged segment's report; '' otherwise."""
        if not self.kind:
            return ''
        if self.kind == UNMARKED and self.commit:
            return (f'What the merge commit {self.commit[:_SHORT_HASH]} '
                    'brings, which is no stage:\n')
        if self.kind == UNMARKED:
            return (f'Commits {self.base[:_SHORT_HASH]}..'
                    f'{self.head[:_SHORT_HASH]} on the branch itself, which '
                    'no stage names:\n')
        return (f'Stage "{self.name}" ({self.base[:_SHORT_HASH]}..'
                f'{self.head[:_SHORT_HASH]}):\n')


@dataclasses.dataclass(frozen=True)
class Plan:
    """How a pull request is checked.

    Attributes:
        staged: Whether it is read stage by stage.
        segments: Its segments, oldest first: one for a pull request that
            is not staged.
        problems: What is wrong with its stages; always empty for a pull
            request that is not staged.
    """
    staged: bool
    segments: tuple[Segment, ...]
    problems: tuple[str, ...] = ()


def is_staged(rules: maintainers.Rules) -> bool:
    """Returns whether a pull request with these rules is read by stages."""
    return not rules.strict and rules.branch.startswith(BRANCH_PREFIX)


def stage_lines(message: str) -> list[str]:
    """Returns what follows ``LoopGT-Stage:`` on each such line of a message.

    A line counts only if it starts with the key, in any case, in the first
    column.
    """
    return [match.group(1).strip() for match in _LINE.finditer(message)]


def read_stage(message: str) -> tuple[Stage | None, str]:
    """Reads the stage that a commit message names.

    Args:
        message: The commit message.

    Returns:
        The stage and '', or None and what is wrong with the message's
        stage lines; None and '' if it has none.
    """
    lines = stage_lines(message)
    if not lines:
        return None, ''
    kinds = f'the kinds are {", ".join(KINDS)} and {MANUAL}'
    if len(lines) > 1:
        return None, f'it has {len(lines)} {TRAILER} lines, not one'
    words = lines[0].split()
    if not words:
        return None, f'its {TRAILER} line names no kind of stage: {kinds}'
    kind, *units = words
    if kind == MANUAL:
        return Stage(MANUAL), ''
    if kind == INDEX:
        if units:
            return None, (f'the stage "{INDEX}" names no unit, but '
                          f'"{" ".join(units)}" follows it')
        return Stage(INDEX), ''
    if kind not in _UNITS:
        return None, f'"{kind}" is no kind of stage: {kinds}'
    wanted, count = _UNITS[kind]
    try:
        found = [seal.parse_unit(unit) for unit in units]
    except seal.SealError as error:
        return None, str(error)
    if (not found or (count == _ONE and len(found) > 1) or
            any(unit.kind != wanted for unit in found)):
        number = (f'one {wanted} unit'
                  if count == _ONE else f'one or more {wanted} units')
        return None, (f'the stage "{kind}" names {number}, ' +
                      (f'which "{" ".join(units)}" is not'
                       if units else 'but its line names none'))
    return Stage(kind, tuple(units)), ''


def _rules(rules: maintainers.Rules, kind: str) -> maintainers.Rules:
    """Returns the rules of a segment of a staged pull request."""
    if kind in AGENT_KINDS:
        strict, reason = True, f'its stage "{kind}" holds what agents committed'
    elif kind in PIPELINE_KINDS:
        strict, reason = False, (f'its stage "{kind}" is what a pipeline '
                                 'committed as the owner')
    elif kind == MANUAL:
        strict, reason = False, 'its stage is the owner\'s own work'
    else:
        strict, reason = True, 'no stage names it on the branch of a paper'
    return maintainers.Rules(strict, reason, rules.branch, rules.author)


def _json(root: pathlib.Path, revision: str, path: str) -> object:
    """Returns the JSON value of a file at a revision; None if it has none.

    None for a file that is absent, that is no JSON, or that is not a regular
    file: git stores the text of a symbolic link, which is not what the file
    system reads there.
    """
    if git.mode(root, revision, path) not in git.REGULAR:
        return None
    try:
        return json.loads(git.show(root, revision, path) or b'')
    except ValueError:
        return None


def _packs(root: pathlib.Path, revision: str) -> list[str]:
    """Lists the domain packs at a revision: those that have a manifest."""
    found = []
    for path in git.files_at(root, revision, paths.DOMAINS_DIR):
        parts = path.split('/')
        if len(parts) == 3 and parts[2] == domains.MANIFEST_NAME:
            found.append(parts[1])
    return found


def _module(root: pathlib.Path, revision: str, domain: str) -> object:
    """Returns what a pack's manifest gives as its Lean module, or None."""
    manifest = _json(root, revision,
                     f'{paths.DOMAINS_DIR}/{domain}/{domains.MANIFEST_NAME}')
    return manifest.get('lean_module') if isinstance(manifest, dict) else None


def _lean_dir(root: pathlib.Path, segment: Segment,
              domain: str) -> tuple[str | None, str]:
    """Returns the Lean directory that a stage of a pack may change.

    It is the directory of the layout, ``LoopGT/Domains/<Domain>``
    (``docs/domain_packs.md``), and the stage has it only if the pack's
    manifest at the stage's last commit names that module. So a stage does
    not choose which Lean files are its own.

    Returns:
        The directory and '', or None and why the stage has none.
    """
    module = f'LoopGT.Domains.{seal.camel_case(domain)}'
    named = _module(root, segment.head, domain)
    if named != module:
        return None, (f'the manifest of {domain} names the Lean module '
                      f'{json.dumps(named)}, not {module}')
    return f'{paths.LEAN_DIR}/{module.replace(".", "/")}', ''


def _overlap(named: object, module: str) -> bool:
    """Returns whether a manifest's module is a module, or lies in it or
    around it, so that the Lean files of the two are in one directory."""
    return isinstance(
        named, str) and (named == module or named.startswith(f'{module}.') or
                         module.startswith(f'{named}.'))


def _sharers(root: pathlib.Path, segment: Segment,
             unit: seal.Unit) -> list[str]:
    """Lists the other units that have the Lean files of a stage's unit.

    The layout names a pack's Lean directory and a challenge's Lean file by
    the unit's name in CamelCase, which ``toy_1`` and ``toy1`` share, and a
    manifest may name the directory of another pack, or one inside it or
    around it. Both are looked for at the stage's base and at its last
    commit.

    Returns:
        What each such unit is, for a message, sorted.
    """
    camel = seal.camel_case(unit.domain)
    folder = f'{paths.DOMAINS_DIR}/{unit.domain}/{challenges.DIR}/'
    found = set()
    for revision in (segment.base, segment.head):
        found.update(
            f'the pack {other}' for other in _packs(root, revision)
            if other != unit.domain and
            (seal.camel_case(other) == camel or _overlap(
                _module(root, revision, other), f'LoopGT.Domains.{camel}')))
        if unit.question is None:
            continue
        for path in git.files_at(root, revision, folder):
            other = path[len(folder):].removesuffix('.json')
            if (path.endswith('.json') and other != unit.question and
                    seal.camel_case(other) == seal.camel_case(unit.question)):
                found.add(f'the challenge {unit.domain}@{other}')
    return sorted(found)


def _sealed(root: pathlib.Path, revision: str) -> dict[str, dict]:
    """Returns the entries of ``sealed.lock`` at a revision, by unit, read
    as the core reads them (``locks.lock_at``).

    Raises:
        locks.LockError: If the lock does not read there.
    """
    return locks.lock_at(root, revision).units


def _register(root: pathlib.Path, revision: str,
              domain: str) -> dict[str, dict] | None:
    """Reads a domain's register of questions at a revision.

    Returns:
        Its entries by question; {} for a register that is absent or an
        empty file; None for one that cannot be read, as
        ``loopgt.records.questions`` would refuse it.
    """
    path = f'{paths.DOMAINS_DIR}/{domain}/{REGISTER_NAME}'
    if not git.show(root, revision, path):
        return {}
    found = _json(root, revision, path)
    if not isinstance(found, dict) or not all(
            isinstance(entry, dict) for entry in found.values()):
        return None
    return found


def _assumed(root: pathlib.Path, revision: str, unit: seal.Unit) -> bool:
    """Returns whether a reduction of the domain assumes a question.

    As ``challenge.assumed_by`` finds one: a claim that is a solution under
    the hypothesis of the question's challenge.
    """
    folder = f'{paths.DOMAINS_DIR}/{unit.domain}/{domains.CLAIMS_DIR}/'
    for path in git.files_at(root, revision, folder):
        name = path[len(folder):]
        if '/' in name or not name.endswith('.json'):
            continue
        try:
            solution = solutions.parse_claim(_json(root, revision, path),
                                             unit.domain,
                                             name.removesuffix('.json'))
        except solutions.SolutionError:
            continue
        if solution is not None and solution.assuming == unit.question:
            return True
    return False


def _registers(root: pathlib.Path, segment: Segment, unit: seal.Unit) -> bool:
    """Returns whether a challenge's stage may register its question.

    That is what ``auto-challenge`` does for the hypothesis of a reduction
    (``challenge._register``): a question that no register has yet and that
    a reduction of the domain assumes, both at the stage's base.
    """
    before = _register(root, segment.base, unit.domain)
    return (before is not None and unit.question not in before and
            _assumed(root, segment.base, unit))


def _adds_section(before: str, after: str) -> bool:
    """Returns whether a list of questions is another with one more section.

    The text is the other one with one block of lines put in, which starts
    with the heading of a section, holds no second one, and ends where the
    next section starts, or the text. So no line of a section that was there
    is changed, and none is put into one. White space at the end of a line,
    the kind of line end and blank lines at the end of either text do not
    count: the pipeline reads and writes the list as text. A list that was
    empty gets its first lines with its one section, and a list without the
    section ``PROPOSALS`` gets that one too, as ``frontier.with_question``
    writes them.
    """
    old, new = _lines(before), _lines(after)
    kept = 0
    while kept < min(len(old), len(new)) and old[kept] == new[kept]:
        kept += 1
    rest = len(old) - kept
    if len(new) - rest < kept or (rest and new[len(new) - rest:] != old[kept:]):
        return False
    block = [line for line in new[kept:len(new) - rest] if line.strip()]
    if not block:
        return True
    titles = [_title(line) for line in block]
    added = [title for title in titles if title not in (None, PROPOSALS)]
    between = titles[0] is not None and (not rest or _title(
        new[len(new) - rest]) is not None)
    return len(added) == 1 and (not old or between)


def _lines(text: str) -> list[str]:
    """Returns the lines of a text without the white space at their ends
    and without the blank lines at its end."""
    lines = [line.rstrip() for line in text.replace('\r\n', '\n').split('\n')]
    while lines and not lines[-1]:
        lines.pop()
    return lines


def _title(line: str) -> str | None:
    """Returns the title of a section's heading, or None for another line."""
    found = _SECTION.fullmatch(line)
    return found[1] if found else None


def _untitled(entry: dict) -> dict:
    """Returns a question's record without its title."""
    return {key: value for key, value in entry.items() if key != 'title'}


def _registration_problems(root: pathlib.Path, segment: Segment,
                           unit: seal.Unit) -> list[str]:
    """Checks that a stage which registers its question does only that.

    ``challenge._register`` puts one section into the list of open
    questions and has ``questions.update`` add the question's record, which
    also takes every title from the list.
    """
    pack = f'{paths.DOMAINS_DIR}/{unit.domain}/'
    problems = []
    before = _register(root, segment.base, unit.domain) or {}
    after = _register(root, segment.head, unit.domain)
    if after is None or set(after) - set(before) - {unit.question} or any(
            name not in after or _untitled(after[name]) != _untitled(entry)
            for name, entry in before.items()):
        problems.append(
            f'{segment.label} changes {pack}{REGISTER_NAME}: a stage that '
            f'registers its question, {unit.question}, adds the record of '
            'that question and changes no other but for its title')
    texts = [(git.show(root, revision, f'{pack}{FRONTIER_NAME}') or
              b'').decode('utf-8', 'replace')
             for revision in (segment.base, segment.head)]
    if not _adds_section(*texts):
        problems.append(
            f'{segment.label} changes {pack}{FRONTIER_NAME}: a stage that '
            f'registers its question, {unit.question}, puts one section into '
            'the list and changes no line of another')
    return problems


def _setup_paths(root: pathlib.Path, segment: Segment,
                 domain: str) -> tuple[Callable[[str], bool], str]:
    """What the stage of a Setup may change (``setup._deliver``).

    Returns:
        The test of a path, and why the stage has no Lean directory, or ''.
    """
    pack = f'{paths.DOMAINS_DIR}/{domain}/'
    lean_dir, why = _lean_dir(root, segment, domain)
    others = (f'{pack}{FRONTIER_NAME}', f'{pack}{REGISTER_NAME}',
              f'{pack}{challenges.DIR}/', f'{pack}{domains.CLAIMS_DIR}/')
    lean_others = () if lean_dir is None else (
        f'{lean_dir}/{challenges.LEAN_DIR}/', f'{lean_dir}/Claims/')

    def allowed(path: str) -> bool:
        if path in (_LEAN_ROOT_FILE, freeze.SEAL_NAME, INDEX_PATH):
            return True
        if path.startswith(pack):
            return not path.startswith(others)
        if lean_dir is None:
            return False
        return path == f'{lean_dir}.lean' or (path.startswith(f'{lean_dir}/')
                                              and
                                              not path.startswith(lean_others))

    return allowed, why


def _challenge_paths(root: pathlib.Path, segment: Segment, unit: seal.Unit,
                     registers: bool) -> tuple[Callable[[str], bool], str]:
    """What the stage of a challenge may change (``challenge._deliver``).

    Args:
        root: Any directory inside the repository.
        segment: The stage.
        unit: The challenge it names.
        registers: Whether it may register its question (``_registers``).

    Returns:
        The test of a path, and why the stage has no Lean file, or ''.
    """
    pack = f'{paths.DOMAINS_DIR}/{unit.domain}/'
    lean_dir, why = _lean_dir(root, segment, unit.domain)
    files = {
        challenges.json_file(unit.domain, unit.question),
        challenges.calibration_json(unit.domain, unit.question),
        f'{pack}{challenges.DIR}/{unit.question}/{CERTIFICATE_DECLARATION}',
        # The records of its sources, and those its review could not read.
        f'{pack}{challenges.DIR}/{unit.question}/{SOURCES_NAME}',
        f'{pack}{challenges.DIR}/{unit.question}/{UNVERIFIED_NAME}',
        seal.review_file(unit),
        f'{pack}{RUNS_NAME}',
        freeze.SEAL_NAME,
        INDEX_PATH,
    }
    if registers:
        files.update((f'{pack}{FRONTIER_NAME}', f'{pack}{REGISTER_NAME}'))
    folders = [f'{pack}{RUN_FILES_NAME}/']
    if lean_dir is not None:
        own = (f'{lean_dir}/{challenges.LEAN_DIR}/'
               f'{seal.camel_case(unit.question)}')
        # The challenge, its calibration's statements and their proofs, and
        # its certificate module.
        files.update(
            (f'{own}.lean', f'{own}/{challenges.CALIBRATION_LEAN}.lean',
             f'{own}/{CERTIFICATE_MODULE}.lean'))
        folders.append(f'{own}/{challenges.CALIBRATION_LEAN}/')

    def allowed(path: str) -> bool:
        return path in files or path.startswith(tuple(folders))

    return allowed, why


def _is_paper_record(path: str) -> bool:
    """Whether a path is a model's record of a paper (``paper_runs``)."""
    parts = path.split('/')
    return (len(parts) == 4 and parts[0] == paths.DOMAINS_DIR and
            parts[2] == PAPER_RUNS_NAME and parts[3].endswith('.json') and
            '..' not in parts)


def _seal_paths(units: tuple[str, ...]) -> Callable[[str], bool]:
    """What a stage of seals may change (``seal_claim``, ``seal_solutions``):
    besides the seals, the index and each claim's ``result.json``, the
    second review of a claim graded ``SUBSTANTIVE``, with its run in the
    claim's record of runs and its published files, and the register and
    the list of questions of its domain, where ``seal_solutions`` retires
    what a solution settles, and the result review checks how
    (``retirements``)."""
    files = {freeze.SEAL_NAME, INDEX_PATH}
    folders = []
    for unit in units:
        parsed = seal.parse_unit(unit)
        home = f'{paths.RESULTS_DIR}/{parsed.claim}'
        pack = f'{paths.DOMAINS_DIR}/{parsed.domain}'
        files.update((f'{home}/{RECORD_NAME}', f'{home}/{SECOND_REVIEW_NAME}',
                      f'{home}/{RUNS_NAME}', f'{pack}/{REGISTER_NAME}',
                      f'{pack}/{FRONTIER_NAME}'))
        folders.append(f'{home}/{RUN_FILES_NAME}/')

    def allowed(path: str) -> bool:
        return path in files or path.startswith(tuple(folders))

    return allowed


def _seal_problems(root: pathlib.Path, segment: Segment) -> list[str]:
    """Checks which seals a pipeline's stage adds, and that it changes none."""
    try:
        before = _sealed(root, segment.base)
        after = _sealed(root, segment.head)
    except locks.LockError as error:
        return [f'{segment.label}: {error}']
    problems = [
        f'{segment.label} changes or removes the seal of {name}: a stage '
        'only adds seals'
        for name, entry in sorted(before.items())
        if after.get(name) != entry
    ]
    added = set(after) - set(before)
    named = set(segment.units)
    wrong = added ^ named if segment.kind == SEAL else added - named
    if wrong:
        may = ('exactly the units that its line names' if segment.kind == SEAL
               else 'no unit but the one that its line names'
               if segment.units else 'no unit, since its line names none')
        problems.append(
            f'{segment.label} seals '
            f'{", ".join(sorted(added)) or "no unit"}: a stage seals {may}')
    return problems


def _is_solution(root: pathlib.Path, revision: str, unit: str) -> bool:
    """Returns whether a claim unit is a solution of a challenge."""
    parsed = seal.parse_unit(unit)
    claim = _json(root, revision,
                  solutions.json_file(parsed.domain, parsed.claim))
    return isinstance(claim, dict) and 'challenge' in claim


def _mixed_seals(root: pathlib.Path, segment: Segment) -> list[str]:
    """Checks that a stage of seals holds claims or solutions, not both.

    ``seal-claim`` seals a claim on its review and ``seal-solutions`` a
    solution on its audit, each in a commit of its own, and the result
    review reads the two by different rules (``review_gate``): a pull
    request that touches a solution touches no other result.
    """
    solved = sorted(unit for unit in segment.units
                    if _is_solution(root, segment.head, unit))
    if not solved or len(solved) == len(segment.units):
        return []
    return [
        f'{segment.label} names solutions ({", ".join(solved)}) and other '
        'claims: what seal-claim sealed and what seal-solutions sealed are '
        'two stages, each merged with its own line'
    ]


def shape_problems(root: pathlib.Path, segment: Segment) -> list[str]:
    """Checks that a pipeline's stage changes only what its pipeline writes.

    Args:
        root: Any directory inside the repository.
        segment: A segment of a staged pull request.

    Returns:
        One message per path that the stage may not change, one per seal
        that it changes or removes, one if the seals it adds are not those
        of the units it names, one per other unit that has the Lean files of
        the unit it names, and for a challenge that registers its question
        one per file in which it does more; nothing for a stage of another
        kind. What the stage appends to ``sealed.lock`` and what it protects
        are ``lock_rules``'s.
    """
    if segment.kind not in PIPELINE_KINDS:
        return []
    why, more = '', []
    if segment.kind in (SETUP, CHALLENGE):
        unit = seal.parse_unit(segment.units[0])
        more = [
            f'{segment.label} names a unit whose Lean files are also those '
            f'of {other}: the layout names them alike, or a manifest names '
            'the directory of another pack. Rename the unit, or merge the '
            f'change as the owner\'s own, with the line "{TRAILER}: {MANUAL}"'
            for other in _sharers(root, segment, unit)
        ]
    if segment.kind == SETUP:
        allowed, why = _setup_paths(root, segment, unit.domain)
    elif segment.kind == CHALLENGE:
        registers = _registers(root, segment, unit)
        allowed, why = _challenge_paths(root, segment, unit, registers)
        if registers:
            more += _registration_problems(root, segment, unit)
    elif segment.kind == SEAL:
        allowed = _seal_paths(segment.units)
        more = _mixed_seals(root, segment)
    else:

        def allowed(path: str) -> bool:
            return path == INDEX_PATH or _is_paper_record(path)

    problems = []
    for path in git.changed_between(root, segment.base, segment.head):
        if allowed(path):
            continue
        lean = why and path.startswith(f'{paths.LEAN_DIR}/')
        problems.append(
            f'{segment.label} changes {path}, which its pipeline does not '
            'write' + (f': {why}' if lean else '') +
            '. The owner\'s own change is a branch merged with the line '
            f'"{TRAILER}: {MANUAL}"')
    return problems + more + _seal_problems(root, segment)


def _unnamed(first: str, commit: str, rules: maintainers.Rules) -> Segment:
    """The segment of a merge commit that is no stage: all it brings, strict."""
    return Segment(first,
                   commit,
                   _rules(rules, UNMARKED),
                   UNMARKED,
                   commit=commit)


def _merge_segment(root: pathlib.Path, commit: str, parents: list[str],
                   rules: maintainers.Rules, problems: list[str]) -> Segment:
    """Reads a merge commit on the branch as a stage."""
    short = commit[:_SHORT_HASH]
    first, second = parents[0], parents[1]
    stage, problem = read_stage(git.message(root, commit))
    if len(parents) > 2:
        stage, problem = None, 'it merges more than one branch'
    if stage is None:
        problems.append(
            (f'the merge commit {short} is not a stage: {problem}'
             if problem else f'the merge commit {short} names no stage') +
            '. The branch of a paper takes main by a rebase that keeps its '
            'merge commits (git rebase --rebase-merges), and a stage by a '
            f'merge commit (git merge --no-ff) whose message has a {TRAILER} '
            'line')
        return _unnamed(first, commit, rules)
    try:
        start = git.merge_base(root, first, second)
    except git.GitError:
        problems.append(
            f'the stage "{stage.kind}" of {short} does not start at the '
            f'commit it was merged into ({first[:_SHORT_HASH]}): the two '
            'share no history')
        return _unnamed(first, commit, rules)
    if start != first:
        problems.append(
            f'the stage "{stage.kind}" of {short} does not start at the '
            f'commit it was merged into ({first[:_SHORT_HASH]}), but at '
            f'{start[:_SHORT_HASH]}. Rebase its branch onto the tip of the '
            'paper\'s branch and merge it again')
    elif git.tree_of(root, commit) != git.tree_of(root, second):
        problems.append(
            f'the merge commit {short} of the stage "{stage.kind}" changes '
            'files itself: a stage is merged as it is')
    for inner in git.commits(root, start, second):
        if git.is_merge(root, inner):
            problems.append(f'the stage "{stage.kind}" of {short} holds the '
                            f'merge commit {inner[:_SHORT_HASH]}')
        elif stage_lines(git.message(root, inner)):
            problems.append(
                f'the commit {inner[:_SHORT_HASH]} inside the stage '
                f'"{stage.kind}" of {short} has a {TRAILER} line: only a '
                'merge commit on the branch itself names a stage')
    return Segment(start, second, _rules(rules, stage.kind), stage.kind,
                   stage.units, commit)


def _read(root: pathlib.Path, base: str, head: str,
          rules: maintainers.Rules) -> Plan:
    """Cuts a pull request into its segments (``plan``), without the shapes
    of its stages."""
    if not is_staged(rules):
        return Plan(False, (Segment(base, head, rules),))
    segments: list[Segment] = []
    problems: list[str] = []
    previous = git.resolve(root, base)
    for commit in git.first_parents(root, base, head):
        parents = git.parents(root, commit)
        if len(parents) > 1:
            segments.append(
                _merge_segment(root, commit, parents, rules, problems))
            previous = commit
            continue
        if stage_lines(git.message(root, commit)):
            problems.append(
                f'the commit {commit[:_SHORT_HASH]} has a {TRAILER} line, but '
                'only a merge commit names a stage. The owner\'s own work is '
                f'a branch merged with the line "{TRAILER}: {MANUAL}" '
                '(git merge --no-ff)')
        last = segments[-1] if segments else None
        if (last is not None and last.kind == UNMARKED and not last.commit and
                last.head == previous):
            segments[-1] = dataclasses.replace(last, head=commit)
        else:
            segments.append(
                Segment(previous, commit, _rules(rules, UNMARKED), UNMARKED))
        previous = commit
    return Plan(True, tuple(segments), tuple(problems))


def plan(root: pathlib.Path, base: str, head: str,
         rules: maintainers.Rules) -> Plan:
    """Says how a pull request is checked (module docstring).

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        rules: The rules that the pull request gets as a whole.

    Returns:
        The plan. A pull request that is not staged has one segment, from
        ``base`` to ``head``, with ``rules``.

    Raises:
        git.GitError: If a git command fails.
    """
    found = _read(root, base, head, rules)
    shapes = [
        problem for segment in found.segments
        for problem in shape_problems(root, segment)
    ]
    return dataclasses.replace(found, problems=(*found.problems, *shapes))


def split(root: pathlib.Path, base: str, head: str,
          rules: maintainers.Rules) -> tuple[Segment, ...]:
    """Returns the segments of a pull request (``plan``), without reading
    the shapes of its stages, which only the check of protected files
    reports."""
    return _read(root, base, head, rules).segments


def _who(root: pathlib.Path, commit: str) -> str:
    """Names who a commit says made it: its author and, if another, its
    committer."""
    author, committer = git.author(root, commit), git.committer(root, commit)
    return author if author == committer else (
        f'{author} (committed by {committer})')


def table(found: Plan, root: pathlib.Path) -> list[str]:
    """Returns the stages of a staged pull request, one line each.

    A stage's line gives its merge commit and who that commit says made it:
    its author, whom a rebase with ``--rebase-merges`` keeps, and its
    committer if that is another name. The gate checks neither, and a merge
    that the owner did not make is for the owner to notice.
    """
    lines = []
    for segment in found.segments:
        count = len(git.commits(root, segment.base, segment.head))
        rules = 'the strict rules' if segment.rules.strict else (
            'the owner\'s rules')
        if segment.kind == UNMARKED:
            what = (f'what the merge commit {segment.commit[:_SHORT_HASH]} '
                    'brings, which is no stage' if segment.commit else
                    f'commits {segment.base[:_SHORT_HASH]}..'
                    f'{segment.head[:_SHORT_HASH]} on the branch itself, '
                    'which no stage names')
            lines.append(f'    {what}: {count} commit(s), {rules}')
            continue
        lines.append(f'    {segment.name}: {count} commit(s), {rules}' +
                     (', the owner\'s own work, which no stage\'s rules check'
                      if segment.kind == MANUAL else '') +
                     f'; merged in {segment.commit[:_SHORT_HASH]} by '
                     f'{_who(root, segment.commit)}')
    return lines


@contextlib.contextmanager
def tree(root: pathlib.Path, segment: Segment,
         head: str) -> Iterator[pathlib.Path]:
    """Yields a directory that holds the files of a segment's head.

    Args:
        root: A work tree of the pull request's head commit.
        segment: The segment.
        head: The pull request's head commit, as the check was given it.

    Yields:
        ``root`` for the segment that ends at the pull request's head,
        otherwise a temporary work tree of the segment's head.
    """
    if segment.head == head or (git.resolve(root, segment.head) == git.resolve(
            root, head)):
        yield root
    else:
        with git.work_tree(root, segment.head) as found:
            yield found
