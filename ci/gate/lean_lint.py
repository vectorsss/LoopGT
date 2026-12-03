"""Lean lint: what a pull request under the strict rules may not write in Lean.

Building Lean code runs it. A Lean file can run code while it is elaborated,
change how the files after it are read, or switch off the kernel's check.
CI builds a pull request on a runner whose token can only read, but the
audit's verdict comes from that runner too, so code that runs during the
build could forge it (``docs/ci.md``, "Lean lint"). This check runs in the
gate, which builds nothing, and reads as text every ``.lean`` file that a
pull request adds or changes. It finds:

*   a word of ``BANNED``: commands that define syntax or notation or run code
    while a file is elaborated, unsafe and external code, ``native_decide``
    and what it rests on, ``sorryAx``, and ``axiom`` (``AGENTS.md``, rule
    5); and a command whose name starts with ``register_`` or ``declare_``;
*   a command that starts with ``#``, such as ``#eval`` or ``#print``;
*   an import whose first component is not one of ``IMPORT_ROOTS``;
*   an option that ``OPTIONS`` or ``OPTION_PREFIXES`` does not allow, in
    ``set_option``;
*   an attribute that ``ATTRIBUTES`` does not allow, in ``@[...]`` or
    ``attribute [...]``.

``sorry`` passes: the audit reports a target that rests on it, and a claim
that is rejected may keep an unfinished proof.

The text is read as it is, comments and strings included: Lean's comments
nest and its strings have escapes, so removing them could hide code from
this check. A comment that names a banned word has to be reworded.

Under the strict rules (``maintainers``) a finding fails the pull request.
Under the owner's rules the findings are only reported.

Usage::

    python -m ci.gate.lean_lint --root <pull request tree> --base B \\
      --head H [--branch x] [--author login]
"""

import argparse
from collections.abc import Sequence
import pathlib
import re
import sys

from ci.gate import maintainers
from ci.gate import stages
from ci import git

# The folder of a challenge's calibration proofs (``loopgt.core.challenges``).
_CALIBRATION_PROOF = re.compile(r'/Challenges/[^/]+/Calibration/')

BANNED = ('axiom', 'unsafe', 'extern', 'implemented_by', 'native',
          'native_decide', 'ofReduceBool', 'ofReduceNat', 'reduceBool',
          'reduceNat', 'trustCompiler', 'sorryAx', 'macro', 'macro_rules',
          'elab', 'elab_rules', 'syntax', 'notation', 'infix', 'infixl',
          'infixr', 'prefix', 'postfix', 'binder_predicate', 'run_cmd',
          'run_tac', 'run_elab', 'run_meta', 'by_elab', 'initialize',
          'builtin_initialize', 'simproc', 'dsimproc', 'meta')
IMPORT_ROOTS = frozenset(
    {'Mathlib', 'LoopGT', 'GameTheory', 'Batteries', 'Aesop'})
OPTIONS = frozenset({
    'maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats',
    'synthInstance.maxSize', 'autoImplicit', 'relaxedAutoImplicit'
})
OPTION_PREFIXES = ('linter.', 'pp.')
ATTRIBUTES = frozenset({
    'simp', 'simps', 'ext', 'reducible', 'irreducible', 'semireducible',
    'instance', 'class', 'inline', 'noinline', 'specialize', 'expose',
    'norm_cast', 'push_cast', 'gcongr', 'fun_prop', 'mono', 'refl', 'symm',
    'trans', 'congr', 'continuity', 'measurability', 'aesop', 'grind',
    'deprecated', 'inherit_doc', 'nolint', 'elab_as_elim', 'match_pattern',
    'induction_eliminator', 'cases_eliminator'
})

# Characters of a Lean name, besides letters and digits.
_NAME = r"\w'!?"
_BANNED = re.compile(r"(?<![\w'])(" + '|'.join(
    re.escape(word) for word in sorted(BANNED, key=len, reverse=True)) +
                     rf')(?![{_NAME}])')
_DECLARING = re.compile(rf"(?<![\w'])((?:register|declare)_\w+)(?![{_NAME}])")
_HASH_COMMAND = re.compile(r"(?<![\w'#])(#[A-Za-z_][\w!?]*)")
_IMPORT = re.compile(r"(?<![\w'])import\s+(?:all\s+)?([^\s]+)")
_OPTION = re.compile(r"(?<![\w'])set_option\s+([^\s]+)")
_ATTRIBUTE_START = re.compile(r"@\[|(?<![\w'])attribute\s*\[")
_ATTRIBUTE_NAME = re.compile(r'[\w.]+')
_OPENING = {'[': ']', '(': ')', '{': '}'}


def _line(text: str, at: int) -> int:
    return text.count('\n', 0, at) + 1


def _bracketed(text: str, start: int) -> str:
    """Returns what stands between a ``[`` and its matching ``]``.

    Args:
        text: The text.
        start: The position just after the ``[``.

    Returns:
        The content, up to the end of the text if the bracket is not closed.
    """
    depth = 0
    for position in range(start, len(text)):
        char = text[position]
        if char in _OPENING:
            depth += 1
        elif char in _OPENING.values():
            if depth == 0:
                return text[start:position]
            depth -= 1
    return text[start:]


def _items(content: str) -> list[str]:
    """Splits the content of an attribute list at its top-level commas."""
    items = []
    depth = 0
    current = []
    for char in content:
        if char in _OPENING:
            depth += 1
        elif char in _OPENING.values():
            depth -= 1
        if char == ',' and depth == 0:
            items.append(''.join(current))
            current = []
        else:
            current.append(char)
    items.append(''.join(current))
    return [item.strip() for item in items if item.strip()]


def _attribute(item: str) -> str:
    """Returns the name of the attribute that an item applies."""
    words = item.lstrip('-').split()
    while words and words[0] in ('local', 'scoped'):
        words = words[1:]
    found = _ATTRIBUTE_NAME.match(words[0].lstrip('-')) if words else None
    return found[0] if found else item


def findings(text: str) -> list[str]:
    """Lists what a Lean file holds that the strict rules forbid.

    Args:
        text: The file's text.

    Returns:
        One message per finding, with its line.
    """
    found = []
    for match in _BANNED.finditer(text):
        found.append(f'line {_line(text, match.start())}: "{match[1]}"')
    for match in _DECLARING.finditer(text):
        found.append(f'line {_line(text, match.start())}: "{match[1]}"')
    for match in _HASH_COMMAND.finditer(text):
        found.append(f'line {_line(text, match.start())}: the command '
                     f'"{match[1]}"')
    roots = ', '.join(sorted(IMPORT_ROOTS))
    for match in _IMPORT.finditer(text):
        if match[1].split('.')[0] not in IMPORT_ROOTS:
            found.append(f'line {_line(text, match.start())}: an import of '
                         f'"{match[1]}", outside {roots}')
    for match in _OPTION.finditer(text):
        name = match[1]
        if name not in OPTIONS and not name.startswith(OPTION_PREFIXES):
            found.append(f'line {_line(text, match.start())}: the option '
                         f'"{name}"')
    for match in _ATTRIBUTE_START.finditer(text):
        for item in _items(_bracketed(text, match.end())):
            name = _attribute(item)
            if name not in ATTRIBUTES:
                found.append(f'line {_line(text, match.start())}: the '
                             f'attribute "{name}"')
    return sorted(found, key=lambda item: int(item.split(':')[0][5:]))


def check(root: pathlib.Path, base: str, head: str) -> dict[str, list[str]]:
    """Lints every Lean file that a pull request adds or changes.

    Args:
        root: A clone that holds both commits.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.

    Returns:
        The findings of each file that has any, by path.
    """
    found = {}
    for path in git.changed_between(root, base, head):
        if not path.endswith('.lean'):
            continue
        content = git.show(root, head, path)
        if content is None:
            continue
        items = findings(content.decode('utf-8', 'replace'))
        if items:
            found[path] = items
    return found


def _report(found: dict[str, list[str]], rules: maintainers.Rules) -> str:
    lines = [f'Lean files of a pull request under {rules}.']
    if not found:
        lines.append('No Lean file holds a word that the strict rules forbid.')
        return '\n'.join(lines) + '\n'
    lines.append(('FAIL: t' if rules.strict else 'Reported, never a failure: '
                  't') + 'hese Lean files hold what the strict rules forbid '
                 '(docs/ci.md, "Lean lint"):')
    for path, items in found.items():
        lines.append(f'    {path}')
        lines.extend(f'        {item}' for item in items)
    if rules.strict:
        lines.append('Remove them, and reword a comment that names one.')
    return '\n'.join(lines) + '\n'


def _calibration_proofs(found: dict[str, list[str]],
                        segment: stages.Segment) -> str:
    """Reports what the strict rules forbid in a challenge's calibration
    proofs that a stage of a challenge adds: a Prover wrote them, so they
    fail the stage whatever its rules (``docs/ci.md``, "Lean lint")."""
    if segment.kind != stages.CHALLENGE:
        return ''
    proofs = {
        path: items
        for path, items in found.items()
        if _CALIBRATION_PROOF.search(path)
    }
    if not proofs:
        return ''
    lines = [
        'FAIL: a Prover wrote these calibration proofs, which are linted '
        'under the strict rules in every stage:'
    ]
    for path, items in proofs.items():
        lines.append(f'    {path}')
        lines.extend(f'        {item}' for item in items)
    return '\n'.join(lines) + '\n'


def main(argv: Sequence[str] | None = None) -> int:
    """Runs the command line interface. Returns the exit code."""
    parser = argparse.ArgumentParser(prog='python -m ci.gate.lean_lint')
    parser.add_argument('--root', default='.', help='pull request tree')
    parser.add_argument('--base', required=True, help='merge base commit')
    parser.add_argument('--head', required=True, help='head commit')
    parser.add_argument('--branch', default='')
    parser.add_argument('--author', default='')
    parser.add_argument('--summary', help='Markdown file to append a report to')
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    report, failed = '', False
    try:
        rules = maintainers.rules(args.branch, args.author, maintainers.load())
        for segment in stages.split(root, args.base, args.head, rules):
            found = check(root, segment.base, segment.head)
            report += segment.heading + _report(found, segment.rules)
            failed = failed or (segment.rules.strict and bool(found))
            proofs = _calibration_proofs(found, segment)
            report += proofs
            failed = failed or bool(proofs)
    except (git.GitError, maintainers.MaintainersError) as error:
        print(f'error: {error}')
        return 2
    print(report, end='')
    if args.summary:
        with open(args.summary, 'a', encoding='utf-8') as summary:
            summary.write('## Lean lint\n\n```\n' + report + '```\n')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
