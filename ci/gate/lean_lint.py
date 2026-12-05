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
*   an import whose first component is not one of ``IMPORT_ROOTS``, read
    with the reader of the seals (``loopgt.core.lean_imports``), which skips
    comments as Lean does, so that none glued to ``import`` hides it;
*   an option that ``OPTIONS`` or ``OPTION_PREFIXES`` does not allow, in
    ``set_option``;
*   an attribute that ``ATTRIBUTES`` does not allow, in ``@[...]`` or
    ``attribute [...]``;
*   what no Lean file of the repository holds, whoever writes it
    (``refusals``).

``sorry`` passes: the audit reports a target that rests on it, and a claim
that is rejected may keep an unfinished proof.

What a file rests on
====================

A seal pins the bytes that a unit's Lean files rest on: the files of the
modules that they import, read from their headers
(``loopgt.core.lean_imports``, ``loopgt.core.units``). A file that reads
other bytes while it is elaborated, or names a module of the library in a
form that the seals do not read, would rest on what no seal pins. So these
are refused in every Lean file that a pull request adds or changes, under
any rules:

*   a word of ``FILE_READERS``: ``include_str``, which puts a file's text
    into a term, and ``bv_check`` and ``bv_decide``, which read a proof from
    a file, or run a solver that writes one, while they elaborate. Lean has
    no ``include_bytes``. The commands that start with ``#`` and those that
    run code, which could read any file, are findings: they fail wherever
    agents wrote the file (below);
*   an option of ``FILE_READING_OPTIONS``, in ``set_option``: it switches on
    a linter of Mathlib that reads files while the file is elaborated;
*   an import that ``loopgt.core.lean_imports`` does not read: in the
    header, a module named in another form than the plain one, ASCII
    components between dots, or a comment that does not end or a tab,
    where Lean stops; anywhere in the text, comments included, an
    ``import`` that is not followed by a plain name, or that names a module
    of the library outside the header. The seals read imports with the same
    reader, and count such a file's unit as a draft.

The text is read as it is, comments and strings included: Lean's comments
nest and its strings have escapes, so removing them could hide code from
this check. A comment that names a banned word has to be reworded.

Under the strict rules (``maintainers``) a finding fails the pull request.
So it does in every Lean file that agents write for the owner's pipelines:

*   in a stage of a paper that a pipeline committed
    (``stages.PIPELINE_KINDS``): a Setup and its lemmas that a Modeler
    wrote, a challenge, its calibration and their proofs;
*   in a challenge's calibration, ``Calibration.lean`` and the proofs in
    ``Calibration/``, in every part of every pull request, a pull request
    that is not staged included.

A seal pins what a file imports, not what its code reads while it is
elaborated, so code that runs there is refused wherever agents wrote it.
Elsewhere under the owner's rules, in the owner's own stage, ``manual``,
and in the owner's pull request that is not staged, the refusals above
fail it too, and the other findings are only reported: the owner reviews
that work, and what it runs.

Usage::

    python -m ci.gate.lean_lint --root <pull request tree> --base B \\
      --head H [--branch x] [--author login]
"""

import argparse
from collections.abc import Sequence
import pathlib
import re
import sys

from loopgt.core import lean_imports
from ci.gate import maintainers
from ci.gate import stages
from ci import git

# A challenge's calibration: its statements and the folder of their proofs
# (``loopgt.core.challenges``).
_CALIBRATION = re.compile(r'/Challenges/[^/]+/Calibration(?:\.lean$|/)')

BANNED = ('axiom', 'unsafe', 'extern', 'implemented_by', 'native',
          'native_decide', 'ofReduceBool', 'ofReduceNat', 'reduceBool',
          'reduceNat', 'trustCompiler', 'sorryAx', 'macro', 'macro_rules',
          'elab', 'elab_rules', 'syntax', 'notation', 'infix', 'infixl',
          'infixr', 'prefix', 'postfix', 'binder_predicate', 'run_cmd',
          'run_tac', 'run_elab', 'run_meta', 'by_elab', 'initialize',
          'builtin_initialize', 'simproc', 'dsimproc', 'meta')
# Terms and tactics that read a file while they elaborate (module
# docstring, "What a file rests on").
FILE_READERS = ('include_str', 'bv_check', 'bv_decide', 'bv_decide?')
# Options that switch on a linter of Mathlib that reads files.
FILE_READING_OPTIONS = ('linter.minImports', 'linter.directoryDependency',
                        'linter.style.header', 'linter.docPrime')
IMPORT_ROOTS = frozenset(
    {'Mathlib', 'LoopGT', 'GameTheory', 'Batteries', 'Aesop'})
# The library's own modules, as the seals read their imports.
_LIBRARY = 'LoopGT'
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
_FILE_READER = re.compile(r"(?<![\w'])(" + '|'.join(
    re.escape(word) for word in sorted(FILE_READERS, key=len, reverse=True)) +
                          rf')(?![{_NAME}])')
_HASH_COMMAND = re.compile(r"(?<![\w'#])(#[A-Za-z_][\w!?]*)")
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


def _by_line(found: list[str]) -> list[str]:
    """Sorts findings by their line; one without a line comes first."""
    return sorted(found,
                  key=lambda item: int(item.split(':')[0][5:])
                  if item.startswith('line ') else 0)


def _reads_files(name: str) -> bool:
    """Whether an option switches on a linter that reads files."""
    return any(name == option or name.startswith(f'{option}.')
               for option in FILE_READING_OPTIONS)


def refusals(text: str) -> list[str]:
    """Lists what a Lean file holds that no rules allow (module docstring,
    "What a file rests on").

    Args:
        text: The file's text.

    Returns:
        One message per finding, with its line where it has one.
    """
    found = [
        f'line {_line(text, match.start())}: "{match[1]}", which reads a '
        'file while it elaborates' for match in _FILE_READER.finditer(text)
    ]
    found += [
        f'line {_line(text, match.start())}: the option "{match[1]}", which '
        'switches on a linter that reads files'
        for match in _OPTION.finditer(text)
        if _reads_files(match[1])
    ]
    try:
        lean_imports.library_imports(text, _LIBRARY)
    except lean_imports.Unreadable as error:
        found.append(f'the file {error}')
    return _by_line(found)


def findings(text: str) -> list[str]:
    """Lists what a Lean file holds that the strict rules forbid, the
    refusals included (``refusals``).

    Args:
        text: The file's text.

    Returns:
        One message per finding, with its line where it has one.
    """
    found = refusals(text)
    for match in _BANNED.finditer(text):
        found.append(f'line {_line(text, match.start())}: "{match[1]}"')
    for match in _DECLARING.finditer(text):
        found.append(f'line {_line(text, match.start())}: "{match[1]}"')
    for match in _HASH_COMMAND.finditer(text):
        found.append(f'line {_line(text, match.start())}: the command '
                     f'"{match[1]}"')
    roots = ', '.join(sorted(IMPORT_ROOTS))
    # Every import, read as the seals read it (``lean_imports``); one that
    # is no plain name is a refusal already.
    for item in lean_imports.scanned_imports(text):
        if item.plain and item.name.split('.')[0] not in IMPORT_ROOTS:
            found.append(f'line {_line(text, item.position)}: an import of '
                         f'"{item.name}", outside {roots}')
    for match in _OPTION.finditer(text):
        name = match[1]
        if (name not in OPTIONS and not name.startswith(OPTION_PREFIXES) and
                not _reads_files(name)):
            found.append(f'line {_line(text, match.start())}: the option '
                         f'"{name}"')
    for match in _ATTRIBUTE_START.finditer(text):
        for item in _items(_bracketed(text, match.end())):
            name = _attribute(item)
            if name not in ATTRIBUTES:
                found.append(f'line {_line(text, match.start())}: the '
                             f'attribute "{name}"')
    return _by_line(found)


def texts(root: pathlib.Path, base: str, head: str) -> dict[str, str]:
    """Reads every Lean file that a pull request adds or changes.

    Args:
        root: A clone that holds both commits.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.

    Returns:
        The text of each file at the head, by path.
    """
    found = {}
    for path in git.changed_between(root, base, head):
        if not path.endswith('.lean'):
            continue
        content = git.show(root, head, path)
        if content is not None:
            found[path] = content.decode('utf-8', 'replace')
    return found


def _lint(read: dict[str, str], lint) -> dict[str, list[str]]:
    """Applies a lint to texts; keeps the files that have findings."""
    found = {}
    for path, text in read.items():
        items = lint(text)
        if items:
            found[path] = items
    return found


def check(root: pathlib.Path, base: str, head: str) -> dict[str, list[str]]:
    """Lints every Lean file that a pull request adds or changes.

    Args:
        root: A clone that holds both commits.
        base: The commit the pull request started from (the merge base).
        head: The pull request's head commit.

    Returns:
        The findings of each file that has any, by path.
    """
    return _lint(texts(root, base, head), findings)


def lints_strictly(segment: stages.Segment) -> bool:
    """Whether every finding fails a segment: one under the strict rules,
    or a stage that a pipeline committed, whose Lean files agents wrote
    (module docstring)."""
    return segment.rules.strict or segment.kind in stages.PIPELINE_KINDS


def _report(found: dict[str, list[str]], segment: stages.Segment) -> str:
    strict = lints_strictly(segment)
    lines = [f'Lean files of a pull request under {segment.rules}.']
    if strict and not segment.rules.strict:
        lines.append('A pipeline committed this stage and agents wrote its '
                     'Lean files, so they are linted under the strict rules.')
    if not found:
        lines.append('No Lean file holds a word that the strict rules forbid.')
        return '\n'.join(lines) + '\n'
    lines.append(('FAIL: t' if strict else 'Reported, never a failure: t') +
                 'hese Lean files hold what the strict rules forbid '
                 '(docs/ci.md, "Lean lint"):')
    for path, items in found.items():
        lines.append(f'    {path}')
        lines.extend(f'        {item}' for item in items)
    if strict:
        lines.append('Remove them, and reword a comment that names one.')
    return '\n'.join(lines) + '\n'


def _calibration_files(found: dict[str, list[str]],
                       segment: stages.Segment) -> str:
    """Reports what the strict rules forbid in the files of a challenge's
    calibration that a segment adds or changes under the owner's rules: a
    Modeler and a Prover wrote them, so they fail the segment whatever its
    rules (``docs/ci.md``, "Lean lint"). Where every finding fails the
    segment (``lints_strictly``), its report fails on them already."""
    if lints_strictly(segment):
        return ''
    files = {
        path: items
        for path, items in found.items()
        if _CALIBRATION.search(path)
    }
    if not files:
        return ''
    lines = [
        'FAIL: agents wrote these files of a calibration, which are linted '
        'under the strict rules in every part of every pull request:'
    ]
    for path, items in files.items():
        lines.append(f'    {path}')
        lines.extend(f'        {item}' for item in items)
    return '\n'.join(lines) + '\n'


def _refused_files(refused: dict[str, list[str]],
                   segment: stages.Segment) -> str:
    """Reports what no rules allow in the Lean files that a segment adds or
    changes under the owner's rules (module docstring, "What a file rests
    on"). Where every finding fails the segment (``lints_strictly``), its
    report fails on them already."""
    if lints_strictly(segment) or not refused:
        return ''
    lines = [
        'FAIL: these Lean files rest on bytes that no seal pins, which no '
        'rules allow (docs/ci.md, "Lean lint"):'
    ]
    for path, items in refused.items():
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
            read = texts(root, segment.base, segment.head)
            found = _lint(read, findings)
            report += segment.heading + _report(found, segment)
            failed = failed or (lints_strictly(segment) and bool(found))
            refused = _refused_files(_lint(read, refusals), segment)
            calibration = _calibration_files(found, segment)
            report += refused + calibration
            failed = failed or bool(refused or calibration)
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
