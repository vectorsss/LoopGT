"""Audit gate: decides whether the Lean audit of a revision is acceptable.

The input is one file per domain, ``<domain>.json``, holding the output of
``python -m loopgt audit <domain>``, for the revision under test
and optionally for its base. The gate fails on:

*   an output that is not an audit report, for example because the audit
    aborted on changed frozen files;
*   a target with status ``forbidden_axioms``, ``statement_mismatch`` or
    ``build_failed``, or with an unknown status;
*   a target that is ``proved`` at the base and is not ``proved``, or is no
    longer audited at all, in the revision under test;
*   a solution (``loopgt.core.solutions``) that the revision touches, as
    the diff from ``--base`` to ``--head`` in the repository at ``--root``
    says, whose theorem is not ``proved``: a solution is checked by the
    audit alone, so it is complete when it is submitted.

``sorry`` is accepted otherwise: open targets are expected.

Usage::

    python -m ci.lean.audit_gate --head-dir H [--base-dir B] [--summary FILE]
      [--root R --base B --head H]
"""

import argparse
from collections.abc import Sequence
import json
import pathlib
import sys

from loopgt.core import lean_audit
from ci import git
from ci.gate import review_gate
from ci.gate import solution_rules

FAILING = frozenset({
    lean_audit.FORBIDDEN_AXIOMS,
    lean_audit.STATEMENT_MISMATCH,
    lean_audit.BUILD_FAILED,
})
KNOWN = FAILING | {lean_audit.PROVED, lean_audit.SORRY}

# Status by theorem, by domain. A failed build is reported under ''.
Statuses = dict[str, dict[str, str]]


def load(directory: pathlib.Path) -> tuple[Statuses, list[str]]:
    """Reads every ``<domain>.json`` audit output in a directory.

    Args:
        directory: The directory; may be missing.

    Returns:
        The statuses, and one message per unreadable output.
    """
    statuses: Statuses = {}
    problems = []
    if not directory.is_dir():
        return statuses, problems
    for path in sorted(directory.glob('*.json')):
        try:
            report = json.loads(path.read_text(encoding='utf-8'))
            statuses[path.stem] = {
                target['theorem']: target['status']
                for target in report['targets']
            }
        except (ValueError, KeyError, TypeError) as error:
            problems.append(f'{path.stem}: the audit produced no report '
                            f'({type(error).__name__}); see its log')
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
    claim_lean = review_gate.claim_lean_files(root, (base, head))
    touched = {
        review_gate.result_of(path, claim_lean)
        for path in git.changed_between(root, base, head)
    }
    found: dict[str, set[str]] = {}
    for result_id in sorted(touched - {None}):
        solution = solution_rules.solution_at(root, head, result_id)
        if solution is not None and 'theorem' in solution[1]:
            domain, claim = solution
            found.setdefault(domain, set()).add(str(claim.get('theorem')))
    return found


def compare(head: Statuses,
            base: Statuses,
            required: dict[str, set[str]] | None = None) -> list[str]:
    """Applies the rules of the module docstring.

    Args:
        head: Statuses of the revision under test.
        base: Statuses of its base; empty if there is none.
        required: The theorems of the touched solutions, by domain, which
            must be ``proved``.

    Returns:
        One message per violation.
    """
    problems = []
    for domain, theorems in sorted((required or {}).items()):
        for theorem in sorted(theorems):
            status = head.get(domain, {}).get(theorem, 'not audited')
            if status != lean_audit.PROVED:
                problems.append(f'{domain}: {theorem}: a solution is proved '
                                f'when it is submitted, but it is {status}')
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
            print(f'warning: base revision: {problem}; regressions in that '
                  'domain are not checked')
    if not head and not problems:
        problems.append('no audit output found')
    required = {}
    if args.root:
        try:
            required = solutions_touched(pathlib.Path(args.root), args.base,
                                         args.head)
        except git.GitError as error:
            problems.append(f'the touched solutions cannot be found: {error}')
    problems += compare(head, base, required)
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
