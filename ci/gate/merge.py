"""Merge: whether the workflow that merges takes a pull request now.

``classes`` says whether a pull request needs a person to merge it once its
required checks pass. This module adds what must hold at the moment of a
merge, for ``.github/workflows/merge.yml`` (``docs/ci.md``, "Merging
without a person"). It reads the pull request as GitHub describes it and
the check runs of its head commit, and says that the workflow merges it or
names why it waits. It judges nothing of the pull request and executes
nothing of it.

The workflow merges a pull request only if all of these hold:

1.  It is open, it is no draft, its base is the default branch, and its
    head branch is in the same repository.
2.  It does not carry the label ``hold``, in any case of the letters.
    Whoever delivers a pull request sets that label to keep it for a
    person. A label can only hold back what the policy lets through: none
    makes the workflow merge.
3.  Every check that the ruleset of the default branch requires
    (``.github/rulesets/main-checks.json``) has completed with success on
    its head commit, as a check run of the app that the ruleset names.
4.  Its head contains the head of its base branch.
5.  Only maintainers pushed to its head branch, from the last creation
    of the branch to its head, as far as GitHub lists the branch's
    activity; for the pull request of a bot that the policy names, that
    bot or maintainers. ``classes.decide`` goes by who opened the pull
    request, and whoever may write to the repository may push to a branch
    that a maintainer opened one from. A name that a branch had before,
    and that was deleted since, starts anew: what GitHub lists of the
    earlier branch, its deletion included, says nothing of this one.
6.  ``classes.decide`` gives it to no person.
7.  The checks of the gate that go by who opened a pull request and by the
    name of its branch pass on this one. They passed on its head commit, by
    3, but GitHub counts a check run by the commit: one that ran for a pull
    request of somebody else from the same commit, under the owner's rules,
    satisfies 3 for this one. So they run again here.

GitHub enforces 3 and 4 again when the merge is asked for, since the
ruleset of the required checks has no bypass. They are read here so that
the workflow approves nothing that could not merge.

The policy, the maintainers and the ruleset are read next to this module:
in the workflow that is the default branch, never the pull request.

Usage::

    python -m ci.gate.merge --pull pull.json --checks checks.json \
        --pushes pushes.json --root TREE --target refs/remotes/origin/main
"""

import argparse
from collections.abc import Callable, Sequence
import contextlib
import dataclasses
import datetime
import io
import json
import pathlib
import re
import sys

from ci.gate import classes
from ci.gate import commit_messages
from ci.gate import lean_lint
from ci.gate import maintainers
from ci.gate import protected
from ci.gate import results_index
from ci.gate import review_gate
from ci.gate import run_records
from ci.gate import source_records
from ci import git

RULESET_PATH = '.github/rulesets/main-checks.json'
# The label that keeps a pull request for a person.
HOLD = 'hold'

# The ruleset in the tree this code comes from (module docstring).
_RULESET_FILE = pathlib.Path(__file__).resolve().parents[2] / RULESET_PATH
_REQUIRED_RULE = 'required_status_checks'
_COMMIT = re.compile(r'[0-9a-f]{40}')
_OPEN = 'open'
# The activity that starts the list of a branch.
_CREATION = 'branch_creation'
_COMPLETED = 'completed'
_SUCCESS = 'success'

# The checks of the gate that go by the author and the branch (module
# docstring, 7): what each is called in ``gate.yml``, its command and the
# arguments that come before the others. A test holds them to that file.
GATE: tuple[tuple[str, Callable[[Sequence[str]], int], tuple[str, ...]],
            ...] = (
                ('Protected paths', protected.main, ('changed',)),
                ('Commit messages', commit_messages.main, ()),
                ('Lean lint', lean_lint.main, ()),
                ('Reviews of the results this pull request touches',
                 review_gate.main, ()),
                ('Source records', source_records.main, ()),
                ('Records of runs', run_records.main, ()),
                ('Results index', results_index.main, ()),
            )


class MergeError(ValueError):
    """What the workflow gave this module cannot be read."""


@dataclasses.dataclass(frozen=True)
class Pull:
    """A pull request, as far as a merge depends on it.

    Attributes:
        number: Its number.
        state: ``open`` or ``closed``.
        draft: Whether it is a draft.
        base: Its base branch.
        default: The default branch of the repository.
        repository: The repository of its base, as ``owner/name``.
        source: The repository of its head branch; empty if it is gone.
        branch: Its head branch.
        head: Its head commit, 40 hexadecimal digits.
        author: The login of its author.
        labels: The names of its labels.
    """
    number: int
    state: str
    draft: bool
    base: str
    default: str
    repository: str
    source: str
    branch: str
    head: str
    author: str
    labels: frozenset[str]


@dataclasses.dataclass(frozen=True)
class Push:
    """One entry of the activity that GitHub lists for a branch.

    Attributes:
        kind: What happened, such as ``push`` or ``branch_creation``.
        actor: The login of who did it; empty if GitHub names nobody.
        after: The commit that the branch pointed to afterwards.
        when: When it happened.
    """
    kind: str
    actor: str
    after: str
    when: datetime.datetime


@dataclasses.dataclass(frozen=True)
class Check:
    """A check that the ruleset requires.

    Attributes:
        context: The name of the check run.
        app: The id of the app that must have made it.
    """
    context: str
    app: int


@dataclasses.dataclass(frozen=True)
class Run:
    """A check run of a commit.

    Attributes:
        name: Its name.
        app: The id of the app that made it.
        number: Its id: of two runs of one check, the later has the larger.
        status: ``completed`` once it has ended.
        conclusion: How it ended; empty until then.
    """
    name: str
    app: int
    number: int
    status: str
    conclusion: str


def _loads(text: str, what: str) -> object:
    try:
        return json.loads(text)
    except ValueError as error:
        raise MergeError(f'{what} is not JSON: {error}') from error


def _field(found: object, what: str, kind: type, *keys: str) -> object:
    """Returns ``found[keys[0]][keys[1]]...``, which must be a ``kind``."""
    for key in keys:
        if not isinstance(found, dict) or key not in found:
            raise MergeError(f'{what} has no "{".".join(keys)}"')
        found = found[key]
    # A boolean is an integer in Python, and none of these numbers is one.
    if not isinstance(found, kind) or (kind is int and isinstance(found, bool)):
        raise MergeError(
            f'"{".".join(keys)}" of {what} is no {kind.__name__}: {found!r}')
    return found


def parse_pull(text: str) -> Pull:
    """Reads a pull request.

    Args:
        text: The answer of ``GET /repos/{owner}/{repo}/pulls/{number}``.

    Raises:
        MergeError: If a field that a merge depends on is missing or is not
            what GitHub documents.
    """
    what = 'the pull request'
    found = _loads(text, what)
    labels = _field(found, what, list, 'labels')
    head = _field(found, what, str, 'head', 'sha')
    if not _COMMIT.fullmatch(head):
        raise MergeError(f'"head.sha" of {what} is no commit: {head!r}')
    source = _field(found, what, object, 'head', 'repo')
    return Pull(number=_field(found, what, int, 'number'),
                state=_field(found, what, str, 'state'),
                draft=_field(found, what, bool, 'draft'),
                base=_field(found, what, str, 'base', 'ref'),
                default=_field(found, what, str, 'base', 'repo',
                               'default_branch'),
                repository=_field(found, what, str, 'base', 'repo',
                                  'full_name'),
                source='' if source is None else _field(
                    found, what, str, 'head', 'repo', 'full_name'),
                branch=_field(found, what, str, 'head', 'ref'),
                head=head,
                author=_field(found, what, str, 'user', 'login'),
                labels=frozenset(
                    _field(label, 'a label of ' + what, str, 'name')
                    for label in labels))


def parse_runs(text: str) -> tuple[Run, ...]:
    """Reads the check runs of a commit.

    Args:
        text: A JSON list of the check runs, each as
            ``GET /repos/{owner}/{repo}/commits/{ref}/check-runs`` gives it.

    Raises:
        MergeError: If it is no such list.
    """
    what = 'a check run'
    found = _loads(text, 'the list of check runs')
    if not isinstance(found, list):
        raise MergeError('the list of check runs is no list')
    runs = []
    for run in found:
        conclusion = _field(run, what, object, 'conclusion')
        if conclusion is not None and not isinstance(conclusion, str):
            raise MergeError(f'"conclusion" of {what} is no text')
        runs.append(
            Run(name=_field(run, what, str, 'name'),
                app=_field(run, what, int, 'app', 'id'),
                number=_field(run, what, int, 'id'),
                status=_field(run, what, str, 'status'),
                conclusion=conclusion or ''))
    return tuple(runs)


def parse_pushes(text: str) -> tuple[Push, ...]:
    """Reads the activity of a branch.

    Args:
        text: A JSON list of the entries that
            ``GET /repos/{owner}/{repo}/activity`` gives for the branch.

    Raises:
        MergeError: If it is no such list.
    """
    what = 'an entry of the activity'
    found = _loads(text, 'the activity of the branch')
    if not isinstance(found, list):
        raise MergeError('the activity of the branch is no list')
    pushes = []
    for entry in found:
        actor = _field(entry, what, object, 'actor')
        stamp = _field(entry, what, str, 'timestamp')
        try:
            # Python 3.10 does not read the "Z" that GitHub writes.
            when = datetime.datetime.fromisoformat(stamp.replace('Z', '+00:00'))
        except ValueError as error:
            raise MergeError(
                f'"timestamp" of {what} is no time: {stamp!r}') from error
        if when.tzinfo is None:
            raise MergeError(f'"timestamp" of {what} has no zone: {stamp!r}')
        pushes.append(
            Push(kind=_field(entry, what, str, 'activity_type'),
                 actor='' if actor is None else _field(entry, what, str,
                                                       'actor', 'login'),
                 after=_field(entry, what, str, 'after'),
                 when=when))
    return tuple(pushes)


def parse_required(text: str) -> tuple[Check, ...]:
    """Reads the checks that a ruleset requires.

    Args:
        text: The content of a ruleset file such as ``RULESET_PATH``.

    Returns:
        The required checks, in the file's order.

    Raises:
        MergeError: If the ruleset does not read, or requires no check: a
            ruleset that requires nothing would let everything through.
    """
    found = _loads(text, RULESET_PATH)
    rules = _field(found, RULESET_PATH, list, 'rules')
    checks = []
    for rule in rules:
        if _field(rule, 'a rule of ' + RULESET_PATH, str,
                  'type') != _REQUIRED_RULE:
            continue
        what = f'the rule "{_REQUIRED_RULE}" of {RULESET_PATH}'
        for check in _field(rule, what, list, 'parameters', _REQUIRED_RULE):
            checks.append(
                Check(_field(check, what, str, 'context'),
                      _field(check, what, int, 'integration_id')))
    if not checks:
        raise MergeError(f'{RULESET_PATH} requires no check')
    return tuple(checks)


def load_required() -> tuple[Check, ...]:
    """Reads the required checks from the tree this code comes from.

    Raises:
        MergeError: If the file cannot be read or ``parse_required``
            refuses it.
    """
    try:
        return parse_required(_RULESET_FILE.read_text(encoding='utf-8'))
    except (OSError, UnicodeDecodeError) as error:
        raise MergeError(f'cannot read {RULESET_PATH}: {error}') from error


def held(pull: Pull) -> list[str]:
    """Says why a pull request is not one that the workflow takes, whatever
    it holds (module docstring, 1 and 2). Empty if nothing says so."""
    reasons = []
    if pull.state != _OPEN:
        reasons.append(f'it is not open: its state is "{pull.state}"')
    if pull.draft:
        reasons.append('it is a draft')
    if pull.base != pull.default:
        reasons.append(f'its base is "{pull.base}", not the default branch '
                       f'"{pull.default}"')
    if pull.source != pull.repository:
        reasons.append('its head branch is in another repository: ' +
                       (f'"{pull.source}"' if pull.source else 'one that is '
                        'gone'))
    if any(label.lower() == HOLD for label in pull.labels):
        reasons.append(f'it carries the label "{HOLD}"')
    return reasons


def pushed_by_others(pull: Pull, pushes: Sequence[Push],
                     logins: frozenset[str] | set[str]) -> list[str]:
    """Says why the head of a pull request is not known to come from those
    who may push to it alone (module docstring, 5).

    Args:
        pull: The pull request.
        pushes: The activity that GitHub lists for its head branch, the
            newest entry first, as GitHub gives it.
        logins: Who may push to it, in lower case: the maintainers
            (``maintainers.load``), and its author if that is a bot that
            the policy names.

    Returns:
        One clause per reason; empty if the list holds a creation of the
        branch, ends at the head, and names nobody else from the last
        creation on.
    """
    # The oldest first. Of two entries of one moment the one that GitHub
    # lists later is the older.
    ordered = [
        push for _, push in sorted(enumerate(pushes),
                                   key=lambda item: (item[1].when, -item[0]))
    ]
    starts = [
        index for index, push in enumerate(ordered) if push.kind == _CREATION
    ]
    if not starts:
        return [
            'GitHub does not list the creation of its head branch, so not '
            'everybody who pushed to it is known'
        ]
    life = ordered[starts[-1]:]
    reasons = []
    if life[-1].after != pull.head:
        reasons.append('the last push that GitHub lists did not leave its '
                       'head branch at its head')
    others = sorted({
        push.actor or 'somebody without a login'
        for push in life
        if push.actor.lower() not in logins
    })
    reasons.extend(
        f'"{other}" pushed to its head branch, who may not' for other in others)
    return reasons


def unmet(required: Sequence[Check], runs: Sequence[Run]) -> list[str]:
    """Says which required checks have not passed on a commit.

    Args:
        required: The checks that the ruleset requires.
        runs: The check runs of the commit.

    Returns:
        One clause per check whose last run by the required app is
        missing, has not ended or did not succeed; empty if all passed.
    """
    reasons = []
    for check in required:
        found = [
            run for run in runs
            if run.name == check.context and run.app == check.app
        ]
        if not found:
            reasons.append(f'its required check "{check.context}" has not '
                           'run on its head')
            continue
        last = max(found, key=lambda run: run.number)
        if last.status != _COMPLETED:
            reasons.append(f'its required check "{check.context}" has not '
                           f'ended: its status is "{last.status}"')
        elif last.conclusion != _SUCCESS:
            reasons.append(f'its required check "{check.context}" ended with '
                           f'"{last.conclusion}"')
    return reasons


def refused(root: pathlib.Path, base: str, pull: Pull) -> list[str]:
    """Runs the gate's own checks on a pull request again.

    Args:
        root: The pull request's tree.
        base: The commit the pull request started from.
        pull: The pull request.

    Returns:
        One clause per check that fails (module docstring, 7).
    """
    reasons = []
    for name, check, words in GATE:
        # What a check prints is in the log of the gate.
        with contextlib.redirect_stdout(io.StringIO()):
            code = check([
                f'--root={root}', *words, f'--base={base}',
                f'--head={pull.head}', f'--branch={pull.branch}',
                f'--author={pull.author}'
            ])
        if code:
            reasons.append(f'the gate\'s check "{name}" fails for it, by its '
                           'author and its branch')
    return reasons


def render(pull: Pull, class_report: str, reasons: Sequence[str]) -> str:
    """Returns the report on a pull request."""
    lines = [f'Pull request {pull.number} at {pull.head}.']
    if reasons:
        lines.append('The workflow leaves it, because')
        lines.extend(f'    {reason}' for reason in reasons)
    else:
        lines.append('The workflow merges it: it is open and no draft, '
                     'nothing holds it, its required checks passed on its '
                     f'head, its head contains "{pull.base}", and nobody '
                     'pushed to its branch who may not.')
    return class_report + '\n'.join(lines) + '\n'


def _read(path: str) -> str:
    return pathlib.Path(path).read_text(encoding='utf-8', errors='replace')


def decide(root: pathlib.Path, target: str, pull: Pull, runs: Sequence[Run],
           pushes: Sequence[Push]) -> tuple[str, list[str]]:
    """Says whether the workflow merges a pull request (module docstring).

    Args:
        root: The pull request's tree, or any directory of a repository
            that holds its head commit.
        target: The revision of the head of its base branch.
        pull: The pull request.
        runs: The check runs of its head commit.
        pushes: The activity that GitHub lists for its head branch.

    Returns:
        The report of its class, and one clause per reason why the
        workflow leaves it; no reason if the workflow merges it.

    Raises:
        git.GitError: If a git command fails.
        MergeError: If the ruleset does not read.
        maintainers.MaintainersError: If the list of maintainers does not.
        classes.PolicyError: If the policy does not.
    """
    reasons = held(pull) + unmet(load_required(), runs)
    base = git.merge_base(root, target, pull.head)
    if base != git.resolve(root, target):
        reasons.append(f'its head does not contain "{pull.base}": the '
                       'branch moved on, and a merge needs it rebased')
    logins = maintainers.load()
    policy = classes.load_policy()
    # A bot that the policy names may push to its own pull request, and to
    # no other: what a maintainer opened goes by the maintainer's name.
    own = {pull.author.lower()} & policy.bots
    reasons.extend(pushed_by_others(pull, pushes, logins | own))
    rules = maintainers.rules(pull.branch, pull.author, logins)
    decision = classes.decide(root, base, pull.head, rules, logins, policy)
    if decision.reasons:
        reasons.append(f'by {classes.POLICY_PATH} the owner merges it')
    # Last, since what is left anyway needs no check.
    if not reasons:
        reasons.extend(refused(root, base, pull))
    return classes.render(decision, rules), reasons


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.merge')
    parser.add_argument('--pull', required=True, help='the pull request, JSON')
    parser.add_argument('--checks',
                        required=True,
                        help='the check runs of its head, a JSON list')
    parser.add_argument('--pushes',
                        required=True,
                        help='the activity of its head branch, a JSON list')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--target',
                        required=True,
                        help='revision of the head of its base branch')
    parser.add_argument('--output', default='', help='file to append to')
    parser.add_argument('--summary', default='', help='file to append to')
    args = parser.parse_args(argv)
    try:
        pull = parse_pull(_read(args.pull))
        found, reasons = decide(pathlib.Path(args.root), args.target, pull,
                                parse_runs(_read(args.checks)),
                                parse_pushes(_read(args.pushes)))
    except (OSError, git.GitError, maintainers.MaintainersError,
            classes.PolicyError, MergeError) as error:
        print(f'error: {error}')
        return 2
    report = render(pull, found, reasons)
    print(report, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Merge\n\n```\n' + report + '```\n')
    if args.output:
        with open(args.output, 'a', encoding='utf-8') as output:
            output.write(f'merge={"false" if reasons else "true"}\n'
                         f'number={pull.number}\nhead={pull.head}\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
