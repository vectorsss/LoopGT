"""Audit gate: decides whether the Lean audit of a revision is acceptable.

The input is one file per domain, ``<domain>.json``, holding the output of
``python -m loopgt audit <domain>``, for the revision under test
and optionally for its base. The gate fails on:

*   an output that is not an audit report, for example because the audit
    aborted on changed frozen files;
*   a target with status ``forbidden_axioms``, ``statement_mismatch`` or
    ``build_failed``, or with an unknown status;
*   a target that is ``proved`` at the base and is not ``proved``, or is no
    longer audited at all, in the revision under test.

``sorry`` is accepted: open targets are expected.

Usage::

    python -m ci.lean.audit_gate --head-dir H [--base-dir B] [--summary FILE]
"""

import argparse
from collections.abc import Sequence
import json
import pathlib
import sys

from loopgt.core import lean_audit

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


def compare(head: Statuses, base: Statuses) -> list[str]:
    """Applies the rules of the module docstring.

    Args:
        head: Statuses of the revision under test.
        base: Statuses of its base; empty if there is none.

    Returns:
        One message per violation.
    """
    problems = []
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
    args = parser.parse_args(argv)
    head, problems = load(pathlib.Path(args.head_dir))
    base: Statuses = {}
    if args.base_dir:
        base, base_problems = load(pathlib.Path(args.base_dir))
        for problem in base_problems:
            print(f'warning: base revision: {problem}; regressions in that '
                  'domain are not checked')
    if not head and not problems:
        problems.append('no audit output found')
    problems += compare(head, base)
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
