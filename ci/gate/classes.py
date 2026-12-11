"""Classes: what a pull request changes, and whether a person must merge it.

The checks say whether a pull request is acceptable. This module says what
it is made of, and reads from the policy, ``ci/policy.json``, whether its
merge is the owner's to decide or needs no person once the required checks
pass (``docs/ci.md``, "The class of a pull request"). It decides nothing by
judgment: only by the paths that changed, the rules each part of the pull
request was checked by, and its author.

Parts
=====

Every path that a pull request changes belongs to one part, the first of
this list that takes it:

*   ``seals``: ``sealed.lock``.
*   ``protected``: a path that was protected before the pull request
    (``protected``): the CI, the agent rules, the Lean configuration, what
    ``FROZEN`` lists and what a seal protects at the base. A file that the
    pull request itself adds and seals is not: it is new content.
*   ``public_text``: what the project says of itself to a reader
    (``PUBLIC_TEXT``): the README, the site, a paper, the licence.
*   ``index``: the index of the results.
*   ``records``: a record of runs, the published files of a run, the record
    of a paper.
*   ``solution``: a file of a result that is a solution of a challenge
    (``solution_rules``).
*   ``result``: a file of any other result: a claim or an informal result.
*   ``model``: any other file of a domain pack or of the Lean sources.
*   ``code``: the rest: code, tests, documents, prompts.

Who merges
==========

The policy names ``auto`` or ``owner`` for each part. The owner merges a
pull request if one of these holds:

1.  The policy gives one of its parts to the owner. ``protected`` is always
    the owner's: a policy that says otherwise does not read.
2.  It changes ``seals``, ``result`` or ``model`` where no check holds the
    change to a review. The strict rules do, and so do the shapes of the
    stages that a pipeline commits in the pull request of a paper
    (``stages.PIPELINE_KINDS``). Under the owner's rules, and in a
    ``manual`` stage, nothing does: there the owner's merge is the review.
    A solution needs none: its rules are the same for everybody.
3.  Its author is neither a maintainer (``maintainers``) nor a bot that the
    policy names. Agents act as a bot, so it is never a maintainer, its
    pull requests get the strict rules, and one needs no person only if

    *   it changes nothing but parts that the policy gives to the bots:
        records, a solution, which machines decide, or a result;
    *   it adds files and neither changes nor deletes one that ``main``
        has, since nothing but a seal holds an old result, and they are the
        files that a result has (``_BOT_FILE``); and
    *   a claim that it holds is a candidate, which counts only once the
        owner has sealed it, and no informal result, which counts as soon
        as it is merged.
4.  It is the pull request of a whole paper (``stages.is_staged``) and the
    policy gives papers to the owner.
5.  It changes a claim or an informal result that was rejected, or that its
    review or its record grades ``KNOWN``, or whose record is gone or does
    not read: whether such a result enters ``main`` is the owner's to say
    (``docs/review_modes.md``, "Claims graded KNOWN").
6.  Something that this module reads does not read, such as ``sealed.lock``.

Otherwise it needs no person. This module only says so: what merges such a
pull request, and when, is not its business.

The policy is read next to this module, as the list of maintainers is: in
the gate that is ``main``, never the pull request. A policy that does not
read fails the check for everybody, so ``change_problems`` refuses a pull
request that would leave one.

Usage::

    python -m ci.gate.classes --base B --head H --branch x --author a
"""

import argparse
from collections.abc import Callable, Mapping, Sequence
import dataclasses
import json
import pathlib
import re
import sys

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.records import informal
from loopgt.records import ledger
from loopgt.records import paper_runs
from ci.gate import lock_rules
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import solution_rules
from ci.gate import stages
from ci import git

POLICY_PATH = 'ci/policy.json'

SEALS = 'seals'
PROTECTED = 'protected'
PUBLIC_TEXT = 'public_text'
INDEX = 'index'
RECORDS = 'records'
SOLUTION = 'solution'
RESULT = 'result'
MODEL = 'model'
CODE = 'code'
PARTS = (SEALS, PROTECTED, PUBLIC_TEXT, INDEX, RECORDS, SOLUTION, RESULT, MODEL,
         CODE)
# The parts that only a review makes acceptable (module docstring, "Who
# merges", 2).
REVIEWED = (SEALS, RESULT, MODEL)

AUTO = 'auto'
OWNER = 'owner'

# What the project says of itself to a reader. A directory ends with "/".
PUBLIC_TEXT_PATHS = ('README.md', 'CITATION.cff', 'LICENSE', 'NOTICE',
                     'loopgt/website/', 'loopgt_research_papers/')
# The parts that a policy may give to a bot.
BOT_PARTS = (RECORDS, SOLUTION, RESULT)

# Where the files of the domain packs and the Lean sources are.
_MODEL_DIRS = (f'{paths.DOMAINS_DIR}/', f'{paths.LEAN_DIR}/', 'registry/')

# The policy next to this module's package (module docstring).
_POLICY_FILE = pathlib.Path(__file__).resolve().parents[1] / 'policy.json'
_MERGE_KEY = 'merge'
_PAPER_KEY = 'paper'
_BOTS_KEY = 'bots'
_LOGINS_KEY = 'logins'
_AUTO_KEY = 'auto'
# The login of a GitHub App's bot, as GitHub gives the author of a pull
# request. No person can have one: a login holds no bracket.
_BOT_LOGIN = re.compile(r'[A-Za-z0-9](?:-?[A-Za-z0-9])*\[bot\]')
# The status of a claim that nothing has sealed yet.
_CANDIDATE = 'candidate'
# What a result of a bot consists of, beside records of runs: the documents
# and the data of the result, its claim, and Lean files.
_BOT_FILE = re.compile(r'results/[a-z0-9_]+/[a-z0-9_]+\.(?:json|md)|'
                       r'domains/[a-z0-9_]+/claims/[a-z0-9_]+\.json|'
                       r'lean/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean')
# How many paths of a part a report names.
_SHOWN = 5


class PolicyError(ValueError):
    """The policy cannot be read."""


@dataclasses.dataclass(frozen=True)
class Policy:
    """Who merges what (``ci/policy.json``).

    Attributes:
        merge: ``AUTO`` or ``OWNER`` for every part.
        paper: ``AUTO`` or ``OWNER`` for the pull request of a whole paper,
            whatever its parts say.
        bots: The bots whose pull requests may need no person, by their
            logins in lower case.
        bot_parts: The parts that need no person in a pull request of one
            of the bots; the others are the owner's there.
    """
    merge: Mapping[str, str]
    paper: str = OWNER
    bots: frozenset[str] = frozenset()
    bot_parts: frozenset[str] = frozenset()


@dataclasses.dataclass(frozen=True)
class Decision:
    """Whether a person must merge a pull request.

    Attributes:
        parts: The paths it changes, by part, sorted; a part that it does
            not change is missing.
        reasons: Why the owner merges it, one clause each; empty if it
            needs no person.
    """
    parts: Mapping[str, tuple[str, ...]]
    reasons: tuple[str, ...]

    @property
    def who(self) -> str:
        """``OWNER`` or ``AUTO``."""
        return OWNER if self.reasons else AUTO


def _parse_bots(found: object) -> tuple[frozenset[str], frozenset[str]]:
    """Reads what a policy gives to bots: their logins and the parts."""
    if not isinstance(found, dict) or set(found) != {_LOGINS_KEY, _AUTO_KEY}:
        raise PolicyError(
            f'"{_BOTS_KEY}" in {POLICY_PATH} is not an object with the keys '
            f'"{_LOGINS_KEY}" and "{_AUTO_KEY}"')
    for key, given in found.items():
        if (not isinstance(given, list) or
                not all(isinstance(name, str) for name in given) or
                len(set(given)) != len(given)):
            raise PolicyError(f'"{_BOTS_KEY}.{key}" in {POLICY_PATH} is no '
                              'list of different names')
    for login in found[_LOGINS_KEY]:
        if not _BOT_LOGIN.fullmatch(login):
            raise PolicyError(
                f'{POLICY_PATH} names "{login}" as a bot, which is not the '
                'login of one, such as "name[bot]"')
    for part in found[_AUTO_KEY]:
        if part not in BOT_PARTS:
            raise PolicyError(
                f'{POLICY_PATH} gives "{part}" to the bots: of the parts '
                'only these may be, since agents act as a bot: ' +
                ', '.join(BOT_PARTS))
    return (frozenset(login.lower() for login in found[_LOGINS_KEY]),
            frozenset(found[_AUTO_KEY]))


def parse_policy(text: str) -> Policy:
    """Reads a policy.

    Args:
        text: The content of a ``ci/policy.json``.

    Returns:
        The policy.

    Raises:
        PolicyError: If the text is not an object with the key ``merge``,
            which names ``auto`` or ``owner`` for every part and for
            nothing else, and perhaps the keys ``paper``, which is one of
            the two, and ``bots`` (``_parse_bots``); or if it gives
            ``protected`` away. Without ``paper`` a paper is the owner's,
            without ``bots`` every pull request of a bot is.
    """
    try:
        found = json.loads(text)
    except ValueError as error:
        raise PolicyError(f'{POLICY_PATH} is not JSON: {error}') from error
    if (not isinstance(found, dict) or _MERGE_KEY not in found or
            set(found) - {_MERGE_KEY, _PAPER_KEY, _BOTS_KEY}):
        raise PolicyError(
            f'{POLICY_PATH} is not an object with the key "{_MERGE_KEY}" and '
            f'perhaps "{_PAPER_KEY}" and "{_BOTS_KEY}", and no other')
    merge = found[_MERGE_KEY]
    if not isinstance(merge, dict) or set(merge) != set(PARTS):
        raise PolicyError(f'"{_MERGE_KEY}" in {POLICY_PATH} does not name '
                          'exactly these parts: ' + ', '.join(PARTS))
    paper = found.get(_PAPER_KEY, OWNER)
    for name, given in (*((part, merge[part]) for part in PARTS), (_PAPER_KEY,
                                                                   paper)):
        if given not in (AUTO, OWNER):
            raise PolicyError(
                f'{POLICY_PATH} gives "{name}" neither "{AUTO}" nor "{OWNER}"')
    if merge[PROTECTED] != OWNER:
        raise PolicyError(
            f'{POLICY_PATH} gives "{PROTECTED}" away: the paths that decide '
            'what the checks mean, this policy among them, are always the '
            'owner\'s')
    bots, bot_parts = _parse_bots(
        found.get(_BOTS_KEY, {
            _LOGINS_KEY: [],
            _AUTO_KEY: []
        }))
    return Policy({part: merge[part] for part in PARTS}, paper, bots, bot_parts)


def load_policy() -> Policy:
    """Reads the policy from the tree this code comes from.

    Raises:
        PolicyError: If the file cannot be read or ``parse_policy`` refuses
            it.
    """
    try:
        return parse_policy(_POLICY_FILE.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError) as error:
        raise PolicyError(f'cannot read {POLICY_PATH}: {error}') from error


def change_problems(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Checks the policy of a pull request that changes it.

    Args:
        root: Any directory inside the repository.
        base: The revision the pull request started from.
        head: The pull request's last commit.

    Returns:
        One message per problem; empty if the policy is unchanged or reads.
    """
    if POLICY_PATH not in git.changed_between(root, base, head):
        return []
    content = git.show(root, head, POLICY_PATH)
    try:
        if content is None:
            raise PolicyError(f'{POLICY_PATH} is missing')
        parse_policy(content.decode('utf-8', 'replace'))
    except PolicyError as error:
        return [
            f'{error}. Once merged, it would fail this check for everybody, '
            'also for the pull request that repairs it'
        ]
    return []


def _under(path: str, entries: Sequence[str]) -> bool:
    return any(
        path.startswith(entry) if entry.endswith('/') else path == entry
        for entry in entries)


def part_of(path: str, guarded: frozenset[str] | set[str],
            claim_lean: Mapping[str,
                                str], solved: frozenset[str] | set[str]) -> str:
    """Returns the part that a changed path belongs to (module docstring).

    Args:
        path: A POSIX path relative to the repository root.
        guarded: The changed paths that were protected at the base.
        claim_lean: The statement file of every claim, with the claim's id
            (``review_gate.claim_lean_files``).
        solved: The results that are solutions.
    """
    if path == freeze.SEAL_NAME:
        return SEALS
    if path in guarded:
        return PROTECTED
    if _under(path, PUBLIC_TEXT_PATHS):
        return PUBLIC_TEXT
    if path == stages.INDEX_PATH:
        return INDEX
    if (run_records.unit_of(path) or run_records.published_unit(path) or
            paper_runs.is_record(path)):
        return RECORDS
    result_id = review_gate.result_of(path, claim_lean)
    if result_id is not None:
        return SOLUTION if result_id in solved else RESULT
    if _under(path, _MODEL_DIRS):
        return MODEL
    return CODE


@dataclasses.dataclass(frozen=True)
class _Placed:
    """Where the changed paths of a pull request belong.

    Attributes:
        part: Gives a changed path its part.
        reviewed: The results of which it changes more than records, and
            that are no solutions.
        reasons: Why the owner merges if what was protected does not read.
    """
    part: Callable[[str], str]
    reviewed: tuple[str, ...]
    reasons: tuple[str, ...]


def _place(root: pathlib.Path, base: str, head: str,
           changed: Sequence[str]) -> _Placed:
    """Places the changed paths of a pull request."""
    reasons = []
    try:
        guarded = protected.protected_paths(root, base, changed)
    except lock_rules.LockError as error:
        # What cannot be read is treated as protected, all of it.
        guarded = set(changed)
        reasons.append('what was protected at its base cannot be read: '
                       f'{error}')
    claim_lean = review_gate.claim_lean_files(root, (base, head))
    touched = {
        result_id for result_id in (
            review_gate.result_of(path, claim_lean) for path in changed)
        if result_id is not None
    }
    # One without a record is no less in need of a person than a claim is.
    solved = {
        result_id for result_id in touched
        if solution_rules.solution_at(root, head, result_id) and
        _record_at(root, head, result_id) is not None
    }

    def part(path: str) -> str:
        return part_of(path, guarded, claim_lean, solved)

    reviewed = {
        review_gate.result_of(path, claim_lean)
        for path in changed
        if part(path) not in (RECORDS, INDEX)
    }
    return _Placed(part, tuple(sorted(reviewed - solved - {None})),
                   tuple(reasons))


def _record_at(root: pathlib.Path, head: str, result_id: str) -> dict | None:
    """Returns the record of a result, or None if it is gone or does not
    read."""
    content = git.show(
        root, head, f'{paths.RESULTS_DIR}/{result_id}/'
        f'{review_gate.RECORD_FILE}')
    try:
        record = json.loads(content or b'')
    except ValueError:
        return None
    return record if isinstance(record, dict) else None


def _left_out(root: pathlib.Path, head: str,
              results: Sequence[str]) -> list[str]:
    """Returns why the owner decides whether some results enter ``main``
    (module docstring, "Who merges", 5)."""
    reasons = []
    for result_id in results:
        record = _record_at(root, head, result_id)
        review = git.show(
            root, head,
            f'{paths.RESULTS_DIR}/{result_id}/{review_gate.REVIEW_FILE}')
        if record is None:
            reasons.append(f'the record of its result "{result_id}" is gone '
                           'or does not read')
        elif record.get('status') == review_gate.REJECTED:
            reasons.append(f'its result "{result_id}" is rejected')
        elif ledger.KNOWN in (record.get('review_significance'),
                              ledger.significance_in(
                                  (review or b'').decode('utf-8', 'replace'))):
            reasons.append(f'its result "{result_id}" is graded '
                           f'{ledger.KNOWN}')
    return reasons


def _unheld(root: pathlib.Path, base: str, head: str, rules: maintainers.Rules,
            part: Callable[[str], str]) -> list[str]:
    """Returns, for each segment that no check holds to a review, why the
    owner merges the content that it changes."""
    reasons = []
    for segment in stages.split(root, base, head, rules):
        if segment.rules.strict or segment.kind in stages.PIPELINE_KINDS:
            continue
        found = sorted(
            path
            for path in git.changed_between(root, segment.base, segment.head)
            if part(path) in REVIEWED)
        if found:
            reasons.append(
                f'{segment.label} changes content under the owner\'s rules, '
                'where no check holds it to a review: ' + _some(found))
    return reasons


def _authored(root: pathlib.Path, base: str, head: str,
              rules: maintainers.Rules, logins: frozenset[str] | set[str],
              policy: Policy, found: Mapping[str, Sequence[str]],
              reviewed: Sequence[str]) -> list[str]:
    """Returns why the owner merges what its author sends (module
    docstring, "Who merges", 3).

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        rules: The rules that the pull request gets as a whole.
        logins: The maintainers, in lower case.
        policy: The policy.
        found: The changed paths of each part.
        reviewed: The results that it changes and that are no solutions.
    """
    author = rules.author.lower()
    if author in logins:
        return []
    if author not in policy.bots:
        return [f'its author "{rules.author}" is no maintainer']
    of_bot = f'in the pull request of the bot "{rules.author}"'
    reasons = [
        f'its part "{name}" is the owner\'s {of_bot}: ' + _some(found[name])
        for name in PARTS
        if name in found and name not in policy.bot_parts and
        policy.merge[name] != OWNER
    ]
    there = [
        path for path in sorted(
            path for paths_ in found.values() for path in paths_)
        if git.mode(root, base, path) is not None
    ]
    if there:
        reasons.append('what it changes or deletes of "main" is the owner\'s '
                       f'{of_bot}: ' + _some(there))
    odd = [
        path for part in (SOLUTION, RESULT) for path in found.get(part, ())
        if not _BOT_FILE.fullmatch(path)
    ]
    if odd:
        reasons.append('what is no file of a result is the owner\'s '
                       f'{of_bot}: ' + _some(sorted(odd)))
    for result_id in reviewed:
        record = _record_at(root, head, result_id) or {}
        if informal.KEY in record:
            reasons.append(f'its informal result "{result_id}" is the '
                           f'owner\'s {of_bot}, since it counts once merged')
        elif record and record.get('status') != _CANDIDATE:
            reasons.append(f'its result "{result_id}" is the owner\'s '
                           f'{of_bot}, since its status is no "{_CANDIDATE}"')
    return reasons


def decide(root: pathlib.Path, base: str, head: str, rules: maintainers.Rules,
           logins: frozenset[str] | set[str], policy: Policy) -> Decision:
    """Says what a pull request changes and whether the owner merges it.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.
        rules: The rules that the pull request gets as a whole.
        logins: The maintainers, in lower case (``maintainers.load``).
        policy: The policy (``load_policy``).

    Returns:
        The decision (module docstring, "Who merges").

    Raises:
        git.GitError: If a git command fails.
    """
    changed = git.changed_between(root, base, head)
    placed = _place(root, base, head, changed)
    reasons = list(placed.reasons)
    found: dict[str, list[str]] = {}
    for path in sorted(changed):
        found.setdefault(placed.part(path), []).append(path)
    if not changed:
        reasons.append('it changes no file, so there is nothing to place')
    reasons.extend(f'its part "{name}" is the owner\'s by the policy: ' +
                   _some(found[name])
                   for name in PARTS
                   if name in found and policy.merge[name] == OWNER)
    reasons.extend(_unheld(root, base, head, rules, placed.part))
    reasons.extend(
        _authored(root, base, head, rules, logins, policy, found,
                  placed.reviewed))
    if stages.is_staged(rules) and policy.paper == OWNER:
        reasons.append('it is the pull request of a whole paper, which is the '
                       'owner\'s by the policy')
    reasons.extend(_left_out(root, head, placed.reviewed))
    return Decision(
        {name: tuple(found[name]) for name in PARTS if name in found},
        tuple(reasons))


def _some(names: Sequence[str]) -> str:
    """A few of some paths, and how many more there are."""
    shown = ', '.join(names[:_SHOWN])
    return shown if len(names) <= _SHOWN else (
        f'{shown} and {len(names) - _SHOWN} more')


def render(decision: Decision, rules: maintainers.Rules) -> str:
    """Returns the report of a decision."""
    lines = [f'Class of a pull request under {rules}.']
    lines.extend(f'    {name}: {len(found)} path(s)'
                 for name, found in decision.parts.items())
    if decision.reasons:
        lines.append(f'By {POLICY_PATH} the owner merges it, because')
        lines.extend(f'    {reason}' for reason in decision.reasons)
    else:
        lines.append(f'By {POLICY_PATH} it needs no person to merge it once '
                     'its required checks pass: the policy gives nothing of '
                     'it to the owner, and its author is a maintainer or a '
                     'bot that the policy names.')
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.classes')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', default='', help='file to append to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    try:
        logins = maintainers.load()
        rules = maintainers.rules(args.branch, args.author, logins)
        decision = decide(root, args.base, args.head, rules, logins,
                          load_policy())
        problems = change_problems(root, args.base, args.head)
    except (git.GitError, maintainers.MaintainersError, PolicyError) as error:
        print(f'error: {error}')
        return 2
    report = render(decision, rules) + ''.join(
        f'FAIL: {problem}\n' for problem in problems)
    print(report, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Class\n\n```\n' + report + '```\n')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
