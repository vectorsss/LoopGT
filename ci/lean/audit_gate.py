"""Audit gate: decides whether the Lean audit of a revision is acceptable.

The input is one file per domain, ``<domain>.json``, holding the output of
``python -m loopgt audit <domain>``, for the revision under test
and optionally for its base. The gate fails on:

*   an output that is not an audit report, for example because the audit
    aborted on changed frozen files;
*   a theorem that a report lists more than once: two targets name it, for
    example a claim and a second claim that names the theorem of the first,
    and the status of one would stand for both;
*   a target with status ``forbidden_axioms``, ``statement_mismatch``,
    ``vacuous`` (a claim's statement that could hold vacuously:
    ``loopgt.core.lean_audit``) or ``build_failed``, or with an unknown
    status;
*   a target that is ``proved`` at the base and is not ``proved``, or is no
    longer audited at all, in the revision under test; but a theorem that
    is no longer audited is no failure when every record of
    ``sealed.lock`` that says the audit proved it is out of force or
    revoked at the revision under test (``loopgt.core.freeze``): a
    calibration withdrawn and made again may drop a target;
*   a solution (``loopgt.core.solutions``) that the revision touches, as
    the diff from ``--base`` to ``--head`` in the repository at ``--root``
    says, whose theorem is not ``proved``: a solution is checked by the
    audit alone, so it is complete when it is submitted;
*   a theorem of the calibration of such a solution's challenge, or of the
    conjecture that it assumes, that is not ``proved``: the calibration
    tests the definitions that a solution proves something of
    (``loopgt.core.challenges``). The targets are those that the audit
    reads (``challenges.calibration_targets``): the challenge's
    ``calibration.json``, or the list in its JSON file of the layout before
    it;
*   a theorem that a record appended to ``sealed.lock`` between ``--base``
    and ``--head`` says the audit proved (``loopgt.core.attestations``),
    which is not ``proved``: the record holds what this build shows;
*   a result that the revision touches and whose record says that a check
    passed, with the status ``verified``, ``approved`` or ``accepted``,
    whose theorem is not ``proved``: a status says what this build shows.
    Its theorem is the one that its claim names
    (``domains/<d>/claims/<id>.json``), and the one that its record names
    (``lean_theorem``), if they do; the record alone, which the agent
    writes, does not choose which theorem is checked, nor that none is:
    the rule holds at every trust level. A claim that a certificate alone
    decides says so in its own file, which names a ``certificate`` and no
    theorem (``loopgt.core.domains``). The rule on the base does not see
    this in the pull request of a whole paper (``ci.gate.stages``), whose
    targets are not on the base: there a later stage could leave a ``sorry``
    under a claim that an earlier stage sealed and verified;
*   a touched result whose record or claim is in the tree but is not a
    regular file that holds a JSON object: the tools would read another
    file than this check.

``sorry`` is accepted otherwise: open targets are expected. So two gaps stay
in the pull request of a paper. A target with no checked result, such as one
of the Setup's own or the theorem of a claim that is still a ``candidate``,
that one stage proved and a later stage leaves at ``sorry``, passes, where
the later stage alone would fail the rule on the base. And a result whose
claim names no theorem, because a certificate decides it, is not this
check's to decide: the workflow verifies the certificates named
``results/<id>/certificate.json`` and no other file that a record lists
(``docs/ci.md``, "What CI does not check").

Usage::

    python -m ci.lean.audit_gate --head-dir H [--base-dir B] [--summary FILE]
      [--root R --base B --head H]

``R`` is a work tree of ``H``: the targets of a calibration and the records
in force are read from its files.
"""

import argparse
from collections.abc import Sequence
import json
import pathlib
import sys

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import freeze
from loopgt.core import lean_audit
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.records import ledger
from ci import git
from ci.gate import lock_rules
from ci.gate import review_gate
from ci.gate import solution_rules

FAILING = frozenset({
    lean_audit.FORBIDDEN_AXIOMS,
    lean_audit.STATEMENT_MISMATCH,
    lean_audit.VACUOUS,
    lean_audit.BUILD_FAILED,
})
KNOWN = FAILING | {lean_audit.PROVED, lean_audit.SORRY}

# How the message of an output that is no report starts, after its domain.
_NO_REPORT = 'the audit produced no report'

# Status by theorem, by domain. A failed build is reported under ''.
Statuses = dict[str, dict[str, str]]


def load(directory: pathlib.Path) -> tuple[Statuses, list[str]]:
    """Reads every ``<domain>.json`` audit output in a directory.

    Args:
        directory: The directory; may be missing.

    Returns:
        The statuses, and one message per unreadable output and per
        theorem that an output lists more than once.
    """
    statuses: Statuses = {}
    problems = []
    if not directory.is_dir():
        return statuses, problems
    for path in sorted(directory.glob('*.json')):
        try:
            report = json.loads(path.read_text(encoding='utf-8'))
            found = [(target['theorem'], target['status'])
                     for target in report['targets']]
            statuses[path.stem] = dict(found)
        except (ValueError, KeyError, TypeError) as error:
            problems.append(f'{path.stem}: {_NO_REPORT} '
                            f'({type(error).__name__}); see its log')
            continue
        names = [theorem for theorem, _ in found]
        problems.extend(
            f'{path.stem}: {theorem}: {names.count(theorem)} targets name '
            'this theorem, and the status of one would stand for all'
            for theorem in sorted(set(names))
            if names.count(theorem) > 1)
    return statuses, problems


def solutions_touched(root: pathlib.Path, base: str,
                      head: str) -> dict[str, set[str]]:
    """Returns the theorems of the solutions that a diff touches, by domain.

    A solution is touched if the diff changes its claim, its records or a
    file of its proof's folder. A solution that gives a certificate names no
    theorem, and a checker decides it (``docs/ci.md``).

    Args:
        root: A work tree of the repository; git reads the revisions.
        base: The revision the diff starts from.
        head: The revision under test.
    """
    found: dict[str, set[str]] = {}
    for result_id in _touched(root, base, head):
        solution = solution_rules.solution_at(root, head, result_id)
        if solution is not None and 'theorem' in solution[1]:
            domain, claim = solution
            found.setdefault(domain, set()).add(str(claim.get('theorem')))
    return found


def _touched(root: pathlib.Path, base: str, head: str) -> list[str]:
    """Returns the results that a diff touches, sorted."""
    claim_lean = review_gate.claim_lean_files(root, (base, head))
    touched = {
        review_gate.result_of(path, claim_lean)
        for path in git.changed_between(root, base, head)
    }
    return sorted(touched - {None})


def _object_at(root: pathlib.Path, revision: str,
               path: str) -> tuple[dict | None, str]:
    """Reads a file that holds a JSON object at a revision.

    Returns:
        The object and ''. None and '' for a file that the revision does not
        have. None and what is wrong for one that is no regular file or
        holds no JSON object: git stores the target of a symbolic link, and
        the tools read the file that the link leads to.
    """
    mode = git.mode(root, revision, path)
    if mode is None:
        return None, ''
    if mode not in git.REGULAR:
        return None, f'{path} is not a regular file (git mode {mode})'
    try:
        found = json.loads(git.show(root, revision, path) or b'')
    except ValueError:
        return None, f'{path} is not JSON'
    if not isinstance(found, dict):
        return None, f'{path} is not a JSON object'
    return found, ''


def results_checked(root: pathlib.Path, base: str,
                    head: str) -> tuple[dict[str, dict[str, str]], list[str]]:
    """Returns the theorems of the touched results that say they are checked.

    A result is touched as for ``solutions_touched``. Its record at ``head``
    counts if its status is one of ``ledger.CHECKED_STATUSES``. Its theorems
    are the one that its claim names and the one that its record names,
    where they name one. The ledger asks that the two are one name
    (``ledger.validate``); a record without a claim may name its theorem by
    the end of its name, as ``seal-claim`` reads it (``_matching``). The
    trust level that the record gives changes nothing.

    Args:
        root: A work tree of the repository; git reads the revisions.
        base: The revision the diff starts from.
        head: The revision under test.

    Returns:
        By domain, each such theorem with what its record says, as words for
        a message: "the result <id> is <status>". Then one message per
        record or claim of a touched result that cannot be read.
    """
    found: dict[str, dict[str, str]] = {}
    problems = []
    for result_id in _touched(root, base, head):
        record, problem = _object_at(
            root, head, f'{paths.RESULTS_DIR}/{result_id}/{ledger.RECORD_NAME}')
        if problem:
            problems.append(problem)
        if record is None:
            continue
        domain = record.get('domain')
        if not isinstance(domain, str) or not domains.is_valid_name(domain):
            continue
        claim, problem = _object_at(root, head,
                                    solutions.json_file(domain, result_id))
        if problem:
            problems.append(problem)
        status = record.get('status')
        if not isinstance(status, str) or status not in ledger.CHECKED_STATUSES:
            continue
        words = f'the result {result_id} is {status}'
        named = [record.get('lean_theorem'), (claim or {}).get('theorem')]
        for theorem in named:
            if isinstance(theorem, str) and theorem:
                found.setdefault(domain, {})[theorem] = words
    return found, problems


def _calibration(root: pathlib.Path, domain_name: str,
                 question: str) -> list[str]:
    """Returns the theorems of a challenge's calibration, as the audit reads
    them (``challenges.calibration_targets``) in the tree ``root``; none if
    the domain does not load or the challenge cannot be read."""
    try:
        domain = domains.load(root, domain_name)
    except domains.DomainError:
        return []
    targets, _ = challenges.calibration_targets(root, domain)
    return [
        target.theorem
        for target in targets
        if target.unit == f'{domain_name}@{question}'
    ]


def calibrations_touched(root: pathlib.Path, base: str,
                         head: str) -> dict[str, dict[str, str]]:
    """Returns the calibration theorems of the challenges that the touched
    solutions answer or assume, by domain, each with words for a message.

    A solution is touched as for ``solutions_touched``. A challenge that
    cannot be read, or has no calibration, adds nothing: the rules of
    solutions refuse it (``solution_rules``).

    Args:
        root: A work tree of ``head``, whose files give the targets.
        base: The revision the diff starts from.
        head: The revision under test.
    """
    found: dict[str, dict[str, str]] = {}
    for result_id in _touched(root, base, head):
        solution = solution_rules.solution_at(root, head, result_id)
        if solution is None:
            continue
        domain, claim = solution
        for question in (claim.get('challenge'), claim.get('assuming')):
            if not isinstance(question, str) or not (
                    challenges.is_valid_question(question)):
                continue
            words = (f'the solution {result_id} counts only if '
                     f'{domain}@{question} is calibrated')
            for theorem in _calibration(root, domain, question):
                found.setdefault(domain, {})[theorem] = words
    return found


def _proved(record: object) -> list[str]:
    """The theorems that a record says the audit proved."""
    audit = record.get('audit') if isinstance(record, dict) else None
    proved = audit.get('proved') if isinstance(audit, dict) else None
    return sorted(proved) if isinstance(proved, dict) else []


def _domain_of(record: dict) -> str:
    """The domain of the unit that a record is about."""
    return str(record.get('unit')).partition('@')[0].partition(':')[0]


def records_appended(root: pathlib.Path, base: str,
                     head: str) -> dict[str, dict[str, str]]:
    """Returns the theorems that the records appended to ``sealed.lock``
    between two revisions say the audit proved, by domain, each with words
    for a message.

    Raises:
        lock_rules.LockError: If ``sealed.lock`` does not read at either
            revision.
    """
    found: dict[str, dict[str, str]] = {}
    added = lock_rules.appended(lock_rules.lock_at(root, base),
                                lock_rules.lock_at(root, head))
    for key, record in added.items():
        words = f'the record {key} says the audit proved it'
        for theorem in _proved(record):
            found.setdefault(_domain_of(record), {})[theorem] = words
    return found


def retired(root: pathlib.Path, head: str) -> dict[str, set[str]]:
    """Returns the theorems that may stop being audited at a revision.

    They are the theorems that a record of ``sealed.lock`` says the audit
    proved, when every such record is out of force or revoked
    (``freeze.in_force``), by domain.

    Args:
        root: A work tree of ``head``.
        head: The revision under test.

    Raises:
        lock_rules.LockError: If ``sealed.lock`` does not read there.
    """
    lock = lock_rules.lock_at(root, head)
    in_force = freeze.in_force(root, lock)
    named: dict[tuple[str, str], bool] = {}
    for key, record in lock.attestations.items():
        if record.get('kind') == freeze.REVOKE:
            continue
        for theorem in _proved(record):
            place = (_domain_of(record), theorem)
            named[place] = named.get(place, False) or key in in_force
    found: dict[str, set[str]] = {}
    for (domain, theorem), counts in named.items():
        if not counts:
            found.setdefault(domain, set()).add(theorem)
    return found


def _matching(audited: dict[str, str], name: str) -> list[str]:
    """Returns the audited theorems that a name stands for.

    The theorem of that name, or those whose name ends with it after a dot:
    ``better_bound`` stands for ``LoopGT.Toy.BetterBound.better_bound``.
    """
    return sorted(theorem for theorem in audited
                  if theorem == name or theorem.endswith(f'.{name}'))


def _unproved(head: Statuses, required: dict[str, set[str]],
              checked: dict[str, dict[str, str]]) -> list[str]:
    """Lists what the touched solutions and checked results lack."""
    problems = []
    for domain, theorems in sorted(required.items()):
        for theorem in sorted(theorems):
            status = head.get(domain, {}).get(theorem, 'not audited')
            if status != lean_audit.PROVED:
                problems.append(f'{domain}: {theorem}: a solution is proved '
                                f'when it is submitted, but it is {status}')
    for domain, names in sorted(checked.items()):
        audited = head.get(domain, {})
        for name, record in sorted(names.items()):
            found = _matching(audited, name)
            if not found:
                problems.append(f'{domain}: {name}: {record}, but its theorem '
                                'is not audited')
            problems.extend(
                f'{domain}: {theorem}: {record}, but its theorem is '
                f'{audited[theorem]}'
                for theorem in found
                if audited[theorem] != lean_audit.PROVED and
                theorem not in required.get(domain, ()))
    return problems


def compare(head: Statuses,
            base: Statuses,
            required: dict[str, set[str]] | None = None,
            checked: dict[str, dict[str, str]] | None = None,
            dropped: dict[str, set[str]] | None = None) -> list[str]:
    """Applies the rules of the module docstring.

    Args:
        head: Statuses of the revision under test.
        base: Statuses of its base; empty if there is none.
        required: The theorems of the touched solutions, by domain, which
            must be ``proved``.
        checked: The theorems of the touched results that say they are
            checked, by domain (the first value of ``results_checked``),
            and of the appended records, which must be ``proved`` too.
        dropped: The theorems, by domain, that may be proved at the base
            and no longer audited (``retired``).

    Returns:
        One message per violation.
    """
    dropped = dropped or {}
    problems = _unproved(head, required or {}, checked or {})
    for domain, targets in sorted(head.items()):
        for theorem, status in sorted(targets.items()):
            name = f'{domain}: {theorem or "(build)"}'
            if status in FAILING:
                problems.append(f'{name}: {status}')
            elif status not in KNOWN:
                problems.append(f'{name}: unknown status "{status}"')
    for domain, targets in sorted(base.items()):
        for theorem, status in sorted(targets.items()):
            if status != lean_audit.PROVED:
                continue
            if (theorem not in head.get(domain, {}) and
                    theorem in dropped.get(domain, ())):
                continue
            now = head.get(domain, {}).get(theorem, 'not audited')
            if now != lean_audit.PROVED:
                problems.append(f'{domain}: {theorem}: proved on the base, '
                                f'now {now}')
    return problems


def render(head: Statuses, base: Statuses) -> str:
    """Renders the statuses as a Markdown table."""
    lines = [
        '## Lean audit', '', '| Domain | Target | Status | Base |',
        '|---|---|---|---|'
    ]
    for domain, targets in sorted(head.items()):
        for theorem, status in sorted(targets.items()):
            before = base.get(domain, {}).get(theorem, '')
            short = theorem.rsplit('.', 1)[-1] or '(build)'
            lines.append(f'| {domain} | `{short}` | {status} | {before} |')
    return '\n'.join(lines) + '\n'


def _touched_targets(
    root: pathlib.Path, base: str, head: str
) -> tuple[dict[str, set[str]], dict[str, dict[str, str]], list[str]]:
    """What the touched results ask the audit to prove: the theorems of the
    solutions, those of the results that say they are checked, of the
    calibrations of the solutions' challenges and of the appended records,
    and problems."""
    try:
        required = solutions_touched(root, base, head)
        checked, problems = results_checked(root, base, head)
        for found in (calibrations_touched(root, base, head),
                      records_appended(root, base, head)):
            for domain, theorems in found.items():
                checked.setdefault(domain, {}).update(theorems)
    except git.GitError as error:
        return {}, {}, [f'the touched results cannot be found: {error}']
    except lock_rules.LockError as error:
        return {}, {}, [f'the records cannot be read: {error}']
    return required, checked, problems


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.lean.audit_gate')
    parser.add_argument('--head-dir', required=True)
    parser.add_argument('--base-dir')
    parser.add_argument('--summary',
                        help='Markdown file to append the table to')
    parser.add_argument('--root', help='the tree under test, a git work tree')
    parser.add_argument('--base', help='with --root: the base revision')
    parser.add_argument('--head', help='with --root: the revision under test')
    args = parser.parse_args(argv)
    if bool(args.root) != bool(args.base and args.head):
        parser.error('--root, --base and --head go together')
    head, problems = load(pathlib.Path(args.head_dir))
    base: Statuses = {}
    if args.base_dir:
        base, base_problems = load(pathlib.Path(args.base_dir))
        for problem in base_problems:
            print(f'warning: base revision: {problem}' +
                  ('; regressions in that domain are not checked'
                   if _NO_REPORT in problem else ''))
    if not head and not problems:
        problems.append('no audit output found')
    required, checked, dropped = {}, {}, {}
    if args.root:
        required, checked, found = _touched_targets(pathlib.Path(args.root),
                                                    args.base, args.head)
        problems += found
        try:
            dropped = retired(pathlib.Path(args.root), args.head)
        except (git.GitError, lock_rules.LockError) as error:
            problems.append(f'the records cannot be read: {error}')
    problems += compare(head, base, required, checked, dropped)
    table = render(head, base)
    print(table)
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write(table)
    for problem in problems:
        print(f'FAIL: {problem}')
    print(f'{len(problems)} problem(s)' if problems else 'audit gate OK')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
