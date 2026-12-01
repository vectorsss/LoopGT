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
got. So no rule of the gate is weaker for a paper than for its stages
delivered one by one.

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
    other seal as it is.
*   ``manual`` holds the owner's own work, merged like any stage. It gets
    the owner's rules and has no shape; the report lists it.

Who can name a stage: only a merge commit on the branch itself. An agent that
works on a stage's branch cannot, as long as that branch arrives by a merge
commit: nothing the agent commits is then a first parent of the head, and a
stage line or a merge commit inside its branch is a problem. But the gate
cannot see who made a commit. If a stage's branch is fast-forwarded onto the
paper's branch, a merge commit that an agent made on it reads as a stage. So
the paper's branch advances only by ``git merge --no-ff``, made by whoever
owns it, and the report gives every stage's merge commit and the name of
who committed it.

This module imports nothing but ``ci`` and the frozen core
(``loopgt.core``), because the checks of protected files import it.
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
FRONTIER_NAME = 'frontier.md'
REGISTER_NAME = 'questions.json'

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
        commit: The merge commit that names the stage, if one does.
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
        return None, (f'the stage "{kind}" names {number}, which '
                      f'"{" ".join(units)}" is not')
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


def _lean_dir(root: pathlib.Path, revision: str, domain: str) -> str | None:
    """Returns a domain's Lean directory at a revision, or None.

    None also if the manifest names another module than the one of the
    layout, ``LoopGT.Domains.<Domain>`` (``docs/domain_packs.md``): a stage
    does not choose which Lean files are its own.
    """
    manifest = git.show(
        root, revision, f'{paths.DOMAINS_DIR}/{domain}/{domains.MANIFEST_NAME}')
    try:
        module = json.loads(manifest or b'')['lean_module']
    except (ValueError, KeyError, TypeError):
        return None
    if module != f'LoopGT.Domains.{seal.camel_case(domain)}':
        return None
    return f'{paths.LEAN_DIR}/{module.replace(".", "/")}'


def _sealed(root: pathlib.Path, revision: str) -> dict[str, object]:
    """Returns the entries of ``sealed.lock`` at a revision, by unit."""
    try:
        units = json.loads(git.show(root, revision, freeze.SEAL_NAME) or
                           b'{}')['units']
    except (ValueError, KeyError, TypeError):
        return {}
    return units if isinstance(units, dict) else {}


def _registered(root: pathlib.Path, revision: str, unit: seal.Unit) -> bool:
    """Returns whether a challenge's question is in its register.

    True also for a register that cannot be read, so that a stage gets no
    path from one.
    """
    register = git.show(root, revision,
                        f'{paths.DOMAINS_DIR}/{unit.domain}/{REGISTER_NAME}')
    if register is None:
        return False
    try:
        found = json.loads(register)
    except ValueError:
        return True
    return not isinstance(found, dict) or unit.question in found


def _setup_paths(root: pathlib.Path, segment: Segment,
                 domain: str) -> Callable[[str], bool]:
    """What the stage of a Setup may change (``setup._deliver``)."""
    pack = f'{paths.DOMAINS_DIR}/{domain}/'
    lean_dir = _lean_dir(root, segment.head, domain)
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

    return allowed


def _challenge_paths(root: pathlib.Path, segment: Segment,
                     unit: seal.Unit) -> Callable[[str], bool]:
    """What the stage of a challenge may change (``challenge._deliver``)."""
    pack = f'{paths.DOMAINS_DIR}/{unit.domain}/'
    lean_dir = _lean_dir(root, segment.head, unit.domain)
    files = {
        challenges.json_file(unit.domain, unit.question),
        seal.review_file(unit),
        f'{pack}{RUNS_NAME}',
        freeze.SEAL_NAME,
        INDEX_PATH,
    }
    # The pipeline writes the open questions only when it registers the
    # question of a hypothesis, which no register has (``challenge._register``).
    if not _registered(root, segment.base, unit):
        files.update((f'{pack}{FRONTIER_NAME}', f'{pack}{REGISTER_NAME}'))
    if lean_dir is not None:
        files.add(f'{lean_dir}/{challenges.LEAN_DIR}/'
                  f'{seal.camel_case(unit.question)}.lean')
    return files.__contains__


def _seal_paths(units: tuple[str, ...]) -> Callable[[str], bool]:
    """What a stage of seals may change (``seal_claim``, ``seal_solutions``)."""
    files = {freeze.SEAL_NAME, INDEX_PATH}
    files.update(f'{paths.RESULTS_DIR}/{seal.parse_unit(unit).claim}/'
                 f'{RECORD_NAME}' for unit in units)
    return files.__contains__


def _seal_problems(root: pathlib.Path, segment: Segment) -> list[str]:
    """Checks which seals a pipeline's stage adds, and that it changes none."""
    before = _sealed(root, segment.base)
    after = _sealed(root, segment.head)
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
        problems.append(
            f'{segment.label} seals '
            f'{", ".join(sorted(added)) or "no unit"}: a stage seals ' +
            ('exactly the units' if segment.kind ==
             SEAL else 'no unit but the one') + ' that its line names')
    return problems


def shape_problems(root: pathlib.Path, segment: Segment) -> list[str]:
    """Checks that a pipeline's stage changes only what its pipeline writes.

    Args:
        root: Any directory inside the repository.
        segment: A segment of a staged pull request.

    Returns:
        One message per path that the stage may not change, one per seal
        that it changes or removes, and one if the seals it adds are not
        those of the units it names; nothing for a stage of another kind.
    """
    if segment.kind not in PIPELINE_KINDS:
        return []
    if segment.kind == SETUP:
        allowed = _setup_paths(root, segment, segment.units[0])
    elif segment.kind == CHALLENGE:
        allowed = _challenge_paths(root, segment,
                                   seal.parse_unit(segment.units[0]))
    elif segment.kind == SEAL:
        allowed = _seal_paths(segment.units)
    else:
        allowed = {INDEX_PATH}.__contains__
    problems = [
        f'{segment.label} changes {path}, which its pipeline does not write. '
        'The owner\'s own change is a branch merged with the line '
        f'"{TRAILER}: {MANUAL}"'
        for path in git.changed_between(root, segment.base, segment.head)
        if not allowed(path)
    ]
    return problems + _seal_problems(root, segment)


def _unnamed(first: str, commit: str, rules: maintainers.Rules) -> Segment:
    """The segment of a merge commit that is no stage: all it brings, strict."""
    return Segment(first, commit, _rules(rules, UNMARKED), UNMARKED)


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
            f'commit it was merged into ({first[:_SHORT_HASH]})')
    if git.tree_of(root, commit) != git.tree_of(root, second):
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
    for segment in segments:
        problems.extend(shape_problems(root, segment))
    return Plan(True, tuple(segments), tuple(problems))


def split(root: pathlib.Path, base: str, head: str,
          rules: maintainers.Rules) -> tuple[Segment, ...]:
    """Returns the segments of a pull request (``plan``)."""
    return plan(root, base, head, rules).segments


def table(found: Plan, root: pathlib.Path) -> list[str]:
    """Returns the stages of a staged pull request, one line each.

    A stage's line gives its merge commit and the name of who committed it,
    as that commit says: the gate checks neither, and a merge that the owner
    did not make is for the owner to notice.
    """
    lines = []
    for segment in found.segments:
        count = len(git.commits(root, segment.base, segment.head))
        rules = 'the strict rules' if segment.rules.strict else (
            'the owner\'s rules')
        if segment.kind == UNMARKED:
            lines.append(
                f'    commits {segment.base[:_SHORT_HASH]}..'
                f'{segment.head[:_SHORT_HASH]} on the branch itself, which no '
                f'stage names: {count} commit(s), {rules}')
            continue
        lines.append(f'    {segment.name}: {count} commit(s), {rules}' +
                     (', the owner\'s own work, which no stage\'s rules check'
                      if segment.kind == MANUAL else '') +
                     f'; merged in {segment.commit[:_SHORT_HASH]} by '
                     f'{git.committer(root, segment.commit)}')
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
